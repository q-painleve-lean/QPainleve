/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Elimination
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Induced
public import QPainleve.LinearAlgebra.Submodule.Splitting
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.RingTheory.Finiteness.Finsupp

/-!
# Two contributions to the index defect on a subspace

First solve the selected pair of rows. The remaining system may be compared
with a larger space of solutions to those rows, by an injection with finite
cokernel and an equivalence on targets. The two deficits enter with the same sign.
-/

public section

open Module LinearMap Function

namespace Submodule

variable {ι K M U V : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (P : ι → Submodule K M) (S : Submodule K M) {a b : ι} (hab : a ≠ b)

local notation "T" => {i : ι // ¬ (i = a ∨ i = b)}
local notation "A" => (fun i : ι ↦ Submodule.comap (Submodule.subtype S) (P i))
local notation "D" => LinearMap.pi (fun i : ι ↦ mkQ (A i))
local notation "G" => LinearMap.pi (fun i : T ↦ mkQ (A (Subtype.val i)))
local notation "L" => A a ⊓ A b
local notation "B" => A a ⊔ A b

include hab

/-- Finiteness of the comparison system and the two losses gives both
finite defects on the subspace and computes its index. -/
theorem finite_and_diagonalIndex_eq_sub_sub_of_pair
    {j : ↥(L) →ₗ[K] U} {d : U →ₗ[K] V}
    (e : (∀ i : T, S ⧸ A i.val) ≃ₗ[K] V)
    (h : e.toLinearMap.comp ((G).comp (L).subtype) = d.comp j)
    (hj : Injective j)
    [FiniteDimensional K (S ⧸ (B))] [FiniteDimensional K (U ⧸ LinearMap.range j)]
    [FiniteDimensional K (ker d)] [FiniteDimensional K (V ⧸ LinearMap.range d)] :
    FiniteDimensional K (ker (D)) ∧
    FiniteDimensional K ((∀ i, S ⧸ A i) ⧸ LinearMap.range (D)) ∧
    diagonalIndex P S = d.index - finrank K (U ⧸ LinearMap.range j) - finrank K (S ⧸ (B)) := by
  have hk : FiniteDimensional K (ker j) := by
    rw [ker_eq_bot.mpr hj]
    infer_instance
  have hk' : FiniteDimensional K (ker ((G).comp (L).subtype)) := by
    rw [← LinearEquiv.ker_comp e _, h]
    exact Module.Finite.ker_comp j d
  have hc := (Module.Finite.equiv_iff (cokerEquivOfComp (g := d.comp j)
    (LinearEquiv.refl K _) e h)).mpr
    (Module.Finite.quotient_range_comp j d)
  have hc' := (finite_quotient_range_pi_mkQ_iff_of_pair A hab).mpr ⟨inferInstance, hc⟩
  refine ⟨(finite_ker_pi_mkQ_iff_of_pair A hab).mpr hk', hc', ?_⟩
  rw [diagonalIndex_def, index_pi_mkQ_eq_index_comp_inf_sub A hab, ← index_equiv_comp _ e,
    h, index_comp, index_of_injective hj, sub_eq_add_neg d.index]

/-- The diagonal index cannot exceed the index of the comparison system. -/
theorem diagonalIndex_le_index_of_pair
    {j : ↥(L) →ₗ[K] U} {d : U →ₗ[K] V}
    (e : (∀ i : T, S ⧸ A i.val) ≃ₗ[K] V)
    (h : e.toLinearMap.comp ((G).comp (L).subtype) = d.comp j)
    (hj : Injective j)
    [FiniteDimensional K (S ⧸ (B))] [FiniteDimensional K (U ⧸ LinearMap.range j)]
    [FiniteDimensional K (ker d)] [FiniteDimensional K (V ⧸ LinearMap.range d)] :
    diagonalIndex P S ≤ d.index := by
  rw [(finite_and_diagonalIndex_eq_sub_sub_of_pair P S hab e h hj).2.2]
  omega

/-- Equality means that the comparison loses no sections and each element
of the subspace is a sum of two elements in the indicated steps. -/
theorem diagonalIndex_eq_index_iff_of_pair
    {j : ↥(L) →ₗ[K] U} {d : U →ₗ[K] V}
    (e : (∀ i : T, S ⧸ A i.val) ≃ₗ[K] V)
    (h : e.toLinearMap.comp ((G).comp (L).subtype) = d.comp j)
    (hj : Injective j)
    [FiniteDimensional K (S ⧸ (B))] [FiniteDimensional K (U ⧸ LinearMap.range j)]
    [FiniteDimensional K (ker d)] [FiniteDimensional K (V ⧸ LinearMap.range d)] :
    diagonalIndex P S = d.index ↔ Surjective j ∧ S ⊓ P a ⊔ S ⊓ P b = S := by
  rw [(finite_and_diagonalIndex_eq_sub_sub_of_pair P S hab e h hj).2.2,
    j.surjective_iff_finrank_coker_eq_zero, ← sup_comap_subtype_eq_top_iff,
    ← Submodule.Quotient.subsingleton_iff, ← Module.finrank_zero_iff (R := K)]
  dsimp only
  omega

end Submodule
