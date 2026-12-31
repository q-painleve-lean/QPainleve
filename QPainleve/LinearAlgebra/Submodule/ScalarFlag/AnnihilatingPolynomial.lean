/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.End.AnnihilatingPolynomial
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.Algebra.Group.Action.FiniteProduct
import QPainleve.Algebra.Module.Filtration.Denominator.Basic
import QPainleve.Algebra.Polynomial.Roots
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Annihilating polynomials of scalar flags

Each positive-rank step contributes one factor to a polynomial bound,
regardless of its rank. Vanishing on the whole flag forces vanishing at
each of these scalars. Regular differences suffice for the converse.
-/

public section

open Polynomial Finset Module.End

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {D : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag D c d Q P F)

include H

/-- The product over the nonstationary steps takes the top to the bottom.
No hypothesis on the bottom or on differences of scalars is required. -/
theorem mapsTo_aeval_prod_X_sub_C :
    Set.MapsTo (aeval D (∏ i with d i ≠ 0, (X - C (c i)))) P Q := by
  rw [← H.last, ← H.first, prod_filter]
  refine (aeval D).toMonoidHom.mapsTo_smul_prod (M := M) (F := fun j ↦ F j)
    (p := fun i ↦ if d i ≠ 0 then X - C (c i) else 1) ?_
  intro i
  change Set.MapsTo (aeval D (if d i ≠ 0 then X - C (c i) else 1)) (F i.succ) (F i.castSucc)
  split
  · intro x hx
    simpa [Algebra.algebraMap_eq_smul_one] using H.scalar i x hx
  · rename_i hi
    rw [H.eq_of_rank_eq_zero (not_ne_iff.mp hi), map_one]
    exact fun _ hx ↦ hx

/-- The action of scalars on a positive-rank step is faithful over the
entire base, even in the presence of nilpotents. -/
theorem faithfulSMul_subquotient {i : Fin n} (hi : d i ≠ 0) :
    FaithfulSMul R ((F i.succ).Subquotient (F i.castSucc)) := by
  have := H.finite i
  have := H.projective i
  apply Module.faithfulSMul_of_forall_finrank_residueField_pos
  intro p
  rw [← Module.rankAtStalk_eq, H.rank]
  exact Nat.pos_of_ne_zero hi

/-- Every annihilating polynomial vanishes at the scalars of all
positive-rank steps, including steps with coincident scalars. -/
theorem eval_eq_zero_of_mapsTo_aeval {p : R[X]} (hp : Set.MapsTo (aeval D p) P Q)
    {i : Fin n} (hi : d i ≠ 0) : p.eval (c i) = 0 := by
  have ha := Module.annihilator_eq_bot.mpr (H.faithfulSMul_subquotient hi)
  rw [annihilator_subquotient] at ha
  change p.eval (c i) ∈ (⊥ : Ideal R)
  rw [← ha, mem_colon]
  intro x hx
  have hm := (H.mem_Icc i.castSucc).1 (hp ((H.mem_Icc i.succ).2 hx))
  have hs := aeval_sub_eval_smul_mem (H.monotone (Fin.castSucc_le_succ i))
    (H.scalar i) p hx
  simpa only [restrictScalars_mem, sub_sub_cancel] using (F i.castSucc).sub_mem hm hs

/-- With regular differences on positive-rank steps, the displayed
product generates all polynomials sending the top to the bottom. -/
theorem mapsTo_aeval_iff_prod_dvd_of_regular (ht : P ≤ P.comap D)
    (hc : {i | d i ≠ 0}.Pairwise fun i j ↦ IsRegular (c i - c j)) (p : R[X]) :
    Set.MapsTo (aeval D p) P Q ↔ (∏ i with d i ≠ 0, (X - C (c i))) ∣ p := by
  constructor
  · intro hp
    exact prod_X_sub_C_dvd_of_regular (by simpa using hc)
      (fun _ hi ↦ H.eval_eq_zero_of_mapsTo_aeval hp (mem_filter.mp hi).2)
  · rintro ⟨r, rfl⟩
    rw [map_mul]
    exact fun _ hx ↦ H.mapsTo_aeval_prod_X_sub_C (aeval_apply_smul_mem_of_le_comap hx r D ht)

omit H in
/-- The denominator supplied by a flag between an image and its
intersection with the target clears the original map. -/
theorem mapsTo_aeval_prod_X_sub_C_comp {N : Type*} [AddCommMonoid N] [Module R N]
    {U : Submodule R N} {f : N →ₗ[R] M}
    (h : IsScalarFlag D c d (Q ⊓ U.map f) (U.map f) F) :
    Set.MapsTo (aeval D (∏ i with d i ≠ 0, (X - C (c i))) ∘ₗ f) U Q :=
  fun _ hx ↦ (h.mapsTo_aeval_prod_X_sub_C (mem_map_of_mem hx)).1

omit H in
/-- A flag with regularly separated scalars between an image and its
intersection with the target computes the exact denominator of the map. -/
theorem mapsTo_aeval_comp_iff_prod_dvd_of_regular {N : Type*} [AddCommMonoid N] [Module R N]
    {U : Submodule R N} {f : N →ₗ[R] M}
    (h : IsScalarFlag D c d (Q ⊓ U.map f) (U.map f) F)
    (ht : U.map f ≤ (U.map f).comap D)
    (hc : {i | d i ≠ 0}.Pairwise fun i j ↦ IsRegular (c i - c j)) (p : R[X]) :
    Set.MapsTo (aeval D p ∘ₗ f) U Q ↔ (∏ i with d i ≠ 0, (X - C (c i))) ∣ p :=
  (D.mapsTo_aeval_comp_iff ht p).trans (h.mapsTo_aeval_iff_prod_dvd_of_regular ht hc p)

end Submodule.IsScalarFlag
