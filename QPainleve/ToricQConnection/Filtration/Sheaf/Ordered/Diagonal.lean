/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Grade
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Index
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Shift
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Induced
public import TauCeti.Algebra.Module.Primitive.Basic
import QPainleve.AlgebraicGeometry.Modules.Subobject.Field
import QPainleve.Algebra.Category.ModuleCat.Subobject
import QPainleve.Algebra.Module.Filtration.Diagonal.Index
import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Spec
import QPainleve.Algebra.Module.Filtration.Diagonal.Lattice
import QPainleve.Algebra.Module.Submodule.Directed.Basic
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
open CategoryTheory.Mod (operator weightAction)
open CategoryTheory.Limits hiding pullback
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open Action RayDiagram

variable {K : Type u} [Field K]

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

open Submodule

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
  let P := fun i k ↦ ((Fₛ X) i k).comap S.subtype
  have ha : ∀ i, Antitone ((Fₛ X) i) :=
    fun i ↦ ((G).monotone_range_map_arrow X.obj.W.X).comp_antitone (X.property.steps.antitone i)
  have he (i : I) : ⨆ k, P i k = ⊤ := by
    unfold P
    rw [← comap_iSup_of_directed S.subtype (ha i).directed_le,
      iSup_sections_eq_top (X.property.steps.iSup_eq_top i), comap_top]
  exact finite_cokernel_filtrationDiagonal_of_lattice_shifts_of_noetherian_grades
    (F := P) (fun i _ _ h ↦ comap_mono (ha i h)) he
    (fun m ↦ exists_shift_of_invariant X.obj.W (ι m) (X.property.homogeneous m) hs)
    (X.isNoetherian_grade_comap S) hinj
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
    refine isNoetherian_intersectionStep_of_lattice_shifts (F := Fₛ X)
      (fun i ↦ ((G).monotone_range_map_arrow X.obj.W.X).comp_antitone
        (X.property.steps.antitone i))
      (fun i m ↦ (exists_shift X.obj.W (ι m) (X.property.homogeneous m)).imp fun _ h ↦ h.1 i)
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
  rw [diagonalIndex_def, diagonalIndex_def, ← filtrationDiagonal_def P, ← filtrationDiagonal_def P]
  refine index_filtrationDiagonal_of_lattice_shifts (F := P) (v := v)
    (fun i _ _ h ↦ comap_mono
      ((G).monotone_range_map_arrow X.obj.W.X (X.property.steps.antitone i h)))
    (fun i m ↦ (exists_shift_of_invariant X.obj.W (ι m)
      (X.property.homogeneous m) hs).imp fun _ h ↦ h i)
    (fun i ↦ isPrimitive_def.mp (hp i)) ?_ hk hq c
  intro i
  have := X.isNoetherian_grade_comap S i
  infer_instance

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
