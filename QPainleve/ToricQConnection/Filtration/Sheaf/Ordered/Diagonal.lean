/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Grade
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Index
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Unit
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Induced
public import TauCeti.Algebra.Module.Primitive.Basic
import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Spec
import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Product
import QPainleve.AlgebraicGeometry.Modules.Subobject.Field
import QPainleve.Algebra.Module.Filtration.Diagonal.Index
import QPainleve.Algebra.Module.Filtration.Diagonal.Lattice
import QPainleve.Algebra.Module.Filtration.Grade.Lattice
import QPainleve.Algebra.Module.Submodule.Directed.Basic
import QPainleve.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import QPainleve.LinearAlgebra.Quotient.Diagonal.Exact

/-! # Diagonal defects of invariant subspaces of ordered modules over a field

Trivialize one weight line at a time. The resulting section acts invertibly
on the ambient module. To see that it maps an invariant subspace onto itself,
apply the inverse of its regular action to the unit. This gives another
algebra section, hence an operator preserving the subspace even in infinite
dimension. The restricted operators give all the lattice shifts needed for
simultaneous approximation and identify the grades at different cuts.
The latter determine the signed change in the diagonal index.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Limits hiding pullback
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open Action RayDiagram

variable {K : Type u} [Field K]

local notation "Y" => Spec (CommRingCat.of K)
local notation "G" => moduleSpecΓFunctor (R := CommRingCat.of K)

variable {A : (Spec (.of K)).Modules} [MonObj A]

variable {I D : Type*} {n : I → ℕ}
    {L : D → (Spec (.of K)).Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {b : I → (𝟙_ (Spec (.of K)).Modules ⟶ A)}
    {t : ∀ i, Fin (n i) → Γ(Spec (.of K), ⊤)} {d : ∀ i, Fin (n i) → ℕ}

namespace Ordered

local notation "Fₛ" X:arg => fun i k ↦
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G
    (Subobject.arrow (filtration (ObjectProperty.FullSubcategory.obj X) i k))))

/-- Each weight line gives a simultaneous shift preserving every invariant
subspace. Only the regular action is required to be invertible. -/
theorem exists_shift (X : Ordered j w b t d) (m : D)
    [SheafOfModules.isInvertible (Y) (L m)] [IsIso (weightAction (Mod.regular A) (j m))] :
    ∃ T : (G).obj X.obj.W.X ≃ₗ[K] (G).obj X.obj.W.X,
      (∀ i k, ((Fₛ X) i k).map T.toLinearMap = (Fₛ X) i (k + w m i)) ∧
      ∀ S : Submodule K ((G).obj X.obj.W.X),
        (∀ a, S ∈ Module.End.invtSubmodule ((G).map (operator X.obj.W a)).hom) →
          S.map T.toLinearMap = S := by
  let B : InvertibleSheaf (Y) := ⟨L m, inferInstance⟩
  obtain ⟨f⟩ := (InvertibleSheaf.nonempty_iso_trivial_iff_free B).mpr (by infer_instance)
  let e : 𝟙_ (Y).Modules ≅ L m :=
    ((SheafOfModules.isInvertible _).ι.mapIso f ≪≫ InvertibleSheaf.trivialObjIsoUnit _).symm
  let c := e.hom ≫ j m
  have : IsIso (operator (Mod.regular A) c) := isIso_operator_of_weight _ (j m) e
  have : IsIso (operator X.obj.W c) := isIso_operator_of_regular _ c
  obtain ⟨z, hz⟩ := exists_inverse_section c
  let a := asIso (operator X.obj.W c)
  let T := ((G).mapIso a).toLinearEquiv
  refine ⟨T, ?_, ?_⟩
  · intro i k
    have h : Subobject.mapIsoToOrderIso a (filtration X.obj i k) =
        filtration X.obj i (k + w m i) := by
      rw [Subobject.mapIsoToOrderIso_apply, ← Subobject.exists_iso_map,
        ← X.property.homogeneous]
      change (Subobject.exists (operator X.obj.W c)).obj _ = _
      rw [← actionImage_section]
      exact actionImage_congr _ (imageSubobject_comp_eq_of_epi e.hom (j m)) _
    dsimp only
    rw [← h, CategoryTheory.Functor.range_map_mapIsoToOrderIso]
    rfl
  · intro S hs
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (hs c)) ?_
    intro x hx
    refine ⟨_, hs z hx, ?_⟩
    change ((G).map (operator X.obj.W z) ≫ (G).map (operator X.obj.W c)) x = x
    rw [← CategoryTheory.Functor.map_comp, (hz X.obj.W).1, CategoryTheory.Functor.map_id]
    rfl

/-- A single shift works simultaneously on all rays of the induced filtration. -/
theorem exists_shift_of_invariant (X : Ordered j w b t d)
    {S : Submodule K ((G).obj X.obj.W.X)}
    (hs : ∀ a, S ∈ Module.End.invtSubmodule ((G).map (operator X.obj.W a)).hom)
    (m : D) [SheafOfModules.isInvertible (Y) (L m)]
    [IsIso (weightAction (Mod.regular A) (j m))] :
    ∃ T : S ≃ₗ[K] S, ∀ i k, (((Fₛ X) i k).comap S.subtype).map T.toLinearMap =
      ((Fₛ X) i (k + w m i)).comap S.subtype := by
  obtain ⟨T, ht, hS⟩ := X.exists_shift m
  exact ⟨T.ofSubmodules S S (hS S hs), fun i k ↦
    T.map_comap_subtype_ofSubmodules (hS S hs) (ht i k)⟩

open Submodule

private theorem antitone_sections (X : Ordered j w b t d) (i : I) :
    Antitone ((Fₛ X) i) := by
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := .of K)
  let E := (G).asEquivalence.symm.subobjectOrderIsoSubmodule X.obj.W.X
  simpa only [E, Function.comp_def, Equivalence.subobjectOrderIsoSubmodule_apply] using!
    E.monotone.comp_antitone (X.property.steps.antitone i)

private theorem finite_grade_sections (X : Ordered j w b t d) (i : I) :
    Module.Finite K (((Fₛ X) i 0).Subquotient ((Fₛ X) i 1)) :=
  ((isVectorBundleOfRank_interval_iff (X.succ_le i 0) _).mp (X.grade_rank i)).1

private theorem isNoetherian_grade_comap (X : Ordered j w b t d)
    (S : Submodule K ((G).obj X.obj.W.X)) (i : I) :
    IsNoetherian K ((((Fₛ X) i 0).comap S.subtype).Subquotient (((Fₛ X) i 1).comap S.subtype)) := by
  have := X.finite_grade_sections i
  exact Subquotient.isNoetherian_comap (A := K) ((Fₛ X) i 0) ((Fₛ X) i 1) S.subtype

variable {N : Type*} [AddCommGroup N] [Module.Projective ℤ N]
    {v : I → N} {U : Module.Dual ℤ N → (Spec (.of K)).Modules}
    {ι : ∀ m, U m ⟶ A}
    (X : Ordered ι (fun m i ↦ m (v i)) b t d)
    [∀ m, SheafOfModules.isInvertible (Spec (.of K)) (U m)]
    [∀ m, IsIso (weightAction (Mod.regular A) (ι m))]
    (hinj : Function.Injective v) (hp : ∀ i, IsPrimitive (v i))
    {S : Submodule K ((moduleSpecΓFunctor (R := .of K)).obj X.obj.W.X)}
    (hs : ∀ a, S ∈ Module.End.invtSubmodule
      ((moduleSpecΓFunctor (R := .of K)).map (operator X.obj.W a)).hom)

include hinj hp hs

/-- The diagonal cokernel of an invariant subspace is finite-dimensional
without any bound on the ambient kernel. -/
theorem finite_cokernel_comap [Finite I] (c : I → ℤ) :
    Module.Finite K ((∀ i, S ⧸ ((Fₛ X) i (c i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i k ↦ ((Fₛ X) i k).comap S.subtype) c)) := by
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := .of K)
  let E := (G).asEquivalence.symm.subobjectOrderIsoSubmodule X.obj.W.X
  let P := fun i k ↦ ((Fₛ X) i k).comap S.subtype
  have he (i : I) : ⨆ k, P i k = ⊤ := by
    have hu : ⨆ k, (Fₛ X) i k = ⊤ := by
      simpa only [E, OrderIso.map_iSup, OrderIso.map_top,
        Equivalence.subobjectOrderIsoSubmodule_apply] using!
        congrArg E (X.property.steps.iSup_eq_top i)
    unfold P
    rw [← comap_iSup_of_directed S.subtype (X.antitone_sections i).directed_le, hu, comap_top]
  exact finite_cokernel_filtrationDiagonal_of_lattice_shifts_of_noetherian_grades
    (F := P) (fun i _ _ h ↦ comap_mono (X.antitone_sections i h)) he
    (fun m ↦ X.exists_shift_of_invariant hs m) (X.isNoetherian_grade_comap S) hinj
    (fun i ↦ isPrimitive_def.mp (hp i)) c

omit hinj hs [Module.Projective ℤ N] in
/-- A single finite ambient kernel bounds the kernels at all cuts on
arbitrary subspaces, even for repeated directions. -/
theorem finite_ker_comap_of_finite_ker [Finite I]
    {l : I → ℤ} (h : Module.Finite K (LinearMap.ker (filtrationDiagonal (Fₛ X) l)))
    (S : Submodule K ((G).obj X.obj.W.X)) (c : I → ℤ) :
    Module.Finite K (LinearMap.ker (filtrationDiagonal
      (fun i k ↦ ((Fₛ X) i k).comap S.subtype) c)) := by
  have hk : Module.Finite K (LinearMap.ker (filtrationDiagonal (Fₛ X) c)) := by
    rw [ker_filtrationDiagonal] at h ⊢
    suffices IsNoetherian K (intersectionStep (Fₛ X) c) by infer_instance
    refine isNoetherian_intersectionStep_of_lattice_shifts X.antitone_sections
      (fun i m ↦ (X.exists_shift m).imp fun _ h ↦ h.1 i)
      ?_ (fun i ↦ isPrimitive_def.mp (hp i)) (b := l) (by infer_instance) c
    intro i
    have := X.finite_grade_sections i
    infer_instance
  rw [filtrationDiagonal_def] at hk ⊢
  exact finiteDimensional_ker_pi_mkQ_comap (fun i ↦ (Fₛ X) i (c i)) S.injective_subtype

/-- The degree-zero grades of the restricted filtrations give the signed
change in the subspace index between any two cuts. -/
theorem diagonalIndex_comap_of_finite_ker [Fintype I]
    {l : I → ℤ} (h : Module.Finite K (LinearMap.ker (filtrationDiagonal (Fₛ X) l)))
    (c : I → ℤ) :
    diagonalIndex (fun i ↦ (Fₛ X) i (c i)) S = diagonalIndex (fun i ↦ (Fₛ X) i (l i)) S -
      ∑ i, (c i - l i) *
        (Module.finrank K ((((Fₛ X) i 0).comap S.subtype).Subquotient
          (((Fₛ X) i 1).comap S.subtype)) : ℤ) := by
  let P := fun i k ↦ ((Fₛ X) i k).comap S.subtype
  have hk := X.finite_ker_comap_of_finite_ker hp h S l
  have hq := X.finite_cokernel_comap hinj hp hs l
  rw [ker_filtrationDiagonal] at hk
  have hg (i : I) (k : ℤ) := nonempty_gradeEquiv_of_lattice_shifts (F := P i)
    (fun m ↦ (X.exists_shift_of_invariant hs m).imp fun _ h ↦ h i)
    (isPrimitive_def.mp (hp i)) k
  rw [diagonalIndex_def, diagonalIndex_def, ← filtrationDiagonal_def P, ← filtrationDiagonal_def P]
  refine index_filtrationDiagonal_weighted (F := P)
    (fun i _ _ h ↦ comap_mono (X.antitone_sections i h)) ?_ ?_ hk hq c
  · intro i k
    obtain ⟨e⟩ := hg i k
    have := X.isNoetherian_grade_comap S i
    exact Module.Finite.equiv e
  · intro i k
    obtain ⟨e⟩ := hg i k
    exact e.finrank_eq.symm

/-- An ambient index witness gives finite defects on every invariant
subspace. This holds for arbitrary index and requires no stability. -/
theorem finite_defects_comap [Fintype I]
    {r : I → ℕ} {e : ℤ} (h : HasDiagonalIndex (filtration X.obj) r e)
    (c : I → ℤ) :
    Module.Finite K (LinearMap.ker (filtrationDiagonal
      (fun i k ↦ ((Fₛ X) i k).comap S.subtype) c)) ∧
    Module.Finite K ((∀ i, S ⧸ ((Fₛ X) i (c i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i k ↦ ((Fₛ X) i k).comap S.subtype) c)) := by
  obtain ⟨l, s, hl, -⟩ := hasDiagonalIndex_iff.mp h
  rw [hasDiagonalRank_iff_moduleSpecΓ, Submodule.hasDiagonalRank_iff_finrank] at hl
  refine ⟨X.finite_ker_comap_of_finite_ker hp (l := fun _ ↦ -(l : ℤ)) ?_ S c,
    X.finite_cokernel_comap hinj hp hs c⟩
  rw [ker_filtrationDiagonal, intersectionStep_def]
  exact hl.2.1

end Ordered

end AlgebraicGeometry.Scheme.Modules.Filtration
