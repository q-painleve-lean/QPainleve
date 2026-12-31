/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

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

/-! # Diagonal defects of invariant subspaces of homogeneous filtrations over a field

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

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Action

open Submodule

variable {K : Type u} [Field K]

local notation "G" => moduleSpecΓFunctor (R := CommRingCat.of K)

variable {A : (Spec (.of K)).Modules} [MonObj A]

variable {I : Type*}
variable {N : Type*} [AddCommGroup N] [Module.Projective ℤ N]
    {v : I → N} {U : Module.Dual ℤ N → (Spec (.of K)).Modules}
    {ι : ∀ m, U m ⟶ A}
    (W : Mod (Spec (.of K)).Modules A) (P : I → ℤ → Subobject W.X)

local notation "Fₛ" => fun i k ↦ LinearMap.range (ModuleCat.Hom.hom
  (CategoryTheory.Functor.map G (Subobject.arrow (P i k))))

variable
    (haP : ∀ i, Antitone (P i))
    (hex : ∀ i, ⨆ k, P i k = ⊤)
    (hw : ∀ m i k, actionImage W (ι m) (P i k) = P i (k + m (v i)))
    (hfin : ∀ i, Module.Finite K
      ((LinearMap.range ((moduleSpecΓFunctor (R := .of K)).map (P i 0).arrow).hom).Subquotient
        (LinearMap.range ((moduleSpecΓFunctor (R := .of K)).map (P i 1).arrow).hom)))

include hfin in
private theorem isNoetherian_grade_comap
    (S : Submodule K ((G).obj W.X)) (i : I) :
    IsNoetherian K ((((Fₛ) i 0).comap S.subtype).Subquotient (((Fₛ) i 1).comap S.subtype)) := by
  have := hfin i
  exact Subquotient.isNoetherian_comap (A := K) ((Fₛ) i 0) ((Fₛ) i 1) S.subtype

variable
    [∀ m, SheafOfModules.isInvertible (Spec (.of K)) (U m)]
    [∀ m, IsIso (weightAction (Mod.regular A) (ι m))]
    (hinj : Function.Injective v) (hp : ∀ i, IsPrimitive (v i))
    {S : Submodule K ((moduleSpecΓFunctor (R := .of K)).obj W.X)}
    (hs : ∀ a, S ∈ Module.End.invtSubmodule
      ((moduleSpecΓFunctor (R := .of K)).map (operator W a)).hom)

include haP hex hw hfin hinj hp hs

/-- The diagonal cokernel of an invariant subspace is finite-dimensional
without any bound on the ambient kernel. -/
theorem finite_cokernel_comap [Finite I] (c : I → ℤ) :
    Module.Finite K ((∀ i, S ⧸ ((Fₛ) i (c i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i k ↦ ((Fₛ) i k).comap S.subtype) c)) := by
  let Q := fun i k ↦ ((Fₛ) i k).comap S.subtype
  have ha : ∀ i, Antitone ((Fₛ) i) :=
    fun i ↦ ((G).monotone_range_map_arrow W.X).comp_antitone (haP i)
  have he (i : I) : ⨆ k, Q i k = ⊤ := by
    unfold Q
    rw [← comap_iSup_of_directed S.subtype (ha i).directed_le,
      iSup_sections_eq_top (hex i), comap_top]
  exact finite_cokernel_filtrationDiagonal_of_lattice_shifts_of_noetherian_grades
    (F := Q) (fun i _ _ h ↦ comap_mono (ha i h)) he
    (fun m ↦ exists_shift_of_invariant W (ι m) (hw m) hs)
    (isNoetherian_grade_comap W P hfin S) hinj
    (fun i ↦ isPrimitive_def.mp (hp i)) c

omit hex hinj hs [Module.Projective ℤ N] in
/-- A single finite ambient kernel bounds the kernels at all cuts on
arbitrary subspaces, even for repeated directions. -/
theorem finite_ker_comap_of_finite_ker [Finite I]
    {l : I → ℤ} (h : Module.Finite K (LinearMap.ker (filtrationDiagonal (Fₛ) l)))
    (S : Submodule K ((G).obj W.X)) (c : I → ℤ) :
    Module.Finite K (LinearMap.ker (filtrationDiagonal
      (fun i k ↦ ((Fₛ) i k).comap S.subtype) c)) := by
  have hk : Module.Finite K (LinearMap.ker (filtrationDiagonal (Fₛ) c)) := by
    rw [ker_filtrationDiagonal] at h ⊢
    suffices IsNoetherian K (intersectionStep (Fₛ) c) by infer_instance
    refine isNoetherian_intersectionStep_of_lattice_shifts (F := Fₛ)
      (fun i ↦ ((G).monotone_range_map_arrow W.X).comp_antitone
        (haP i))
      (fun i m ↦ (exists_shift W (ι m) (hw m)).imp fun _ h ↦ h.1 i)
      ?_ (fun i ↦ isPrimitive_def.mp (hp i)) (b := l) (by infer_instance) c
    intro i
    have := hfin i
    infer_instance
  rw [filtrationDiagonal_def] at hk ⊢
  exact finiteDimensional_ker_pi_mkQ_comap (fun i ↦ (Fₛ) i (c i)) S.injective_subtype

/-- The degree-zero grades of the restricted filtrations give the signed
change in the subspace index between any two cuts. -/
theorem diagonalIndex_comap_of_finite_ker [Fintype I]
    {l : I → ℤ} (hk : Module.Finite K (LinearMap.ker (filtrationDiagonal
      (fun i k ↦ ((Fₛ) i k).comap S.subtype) l)))
    (c : I → ℤ) :
    diagonalIndex (fun i ↦ (Fₛ) i (c i)) S = diagonalIndex (fun i ↦ (Fₛ) i (l i)) S -
      ∑ i, (c i - l i) *
        (Module.finrank K ((((Fₛ) i 0).comap S.subtype).Subquotient
          (((Fₛ) i 1).comap S.subtype)) : ℤ) := by
  let Q := fun i k ↦ ((Fₛ) i k).comap S.subtype
  have hq := finite_cokernel_comap W P haP hex hw hfin hinj hp hs l
  rw [diagonalIndex_def, diagonalIndex_def, ← filtrationDiagonal_def Q, ← filtrationDiagonal_def Q]
  refine index_filtrationDiagonal_of_lattice_shifts (F := Q) (v := v)
    (fun i _ _ h ↦ comap_mono
      ((G).monotone_range_map_arrow W.X (haP i h)))
    (fun i m ↦ (exists_shift_of_invariant W (ι m)
      (hw m) hs).imp fun _ h ↦ h i)
    (fun i ↦ isPrimitive_def.mp (hp i)) ?_ hk hq c
  intro i
  have := isNoetherian_grade_comap W P hfin S i
  infer_instance

/-- An ambient index witness gives finite defects on every invariant
subspace. This holds for arbitrary index and requires no stability. -/
theorem finite_defects_comap [Fintype I]
    {r : I → ℕ} {e : ℤ} (h : HasDiagonalIndex P r e)
    (c : I → ℤ) :
    Module.Finite K (LinearMap.ker (filtrationDiagonal
      (fun i k ↦ ((Fₛ) i k).comap S.subtype) c)) ∧
    Module.Finite K ((∀ i, S ⧸ ((Fₛ) i (c i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i k ↦ ((Fₛ) i k).comap S.subtype) c)) := by
  obtain ⟨l, s, hl, -⟩ := hasDiagonalIndex_iff.mp h
  rw [hasDiagonalRank_iff_moduleSpecΓ, Submodule.hasDiagonalRank_iff_finrank] at hl
  refine ⟨finite_ker_comap_of_finite_ker W P haP hw hfin hp (l := fun _ ↦ -(l : ℤ)) ?_ S c,
    finite_cokernel_comap W P haP hex hw hfin hinj hp hs c⟩
  rw [ker_filtrationDiagonal, intersectionStep_def]
  exact hl.2.1

end AlgebraicGeometry.Scheme.Modules.Filtration.Action
