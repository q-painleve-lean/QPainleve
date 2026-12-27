/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.End.Preserving
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import TauCeti.LinearAlgebra.Submodule.Filtration

/-!
# Clearing denominators on a family of filtrations

When an operator acts by scalars on successive quotients, a polynomial
in the operator moves a section up through the corresponding steps.
-/

public section

open Polynomial

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {D : Module.End R M} {P Q : Submodule R M} {c : R}

/-- A scalar action on a subquotient determines the action of every polynomial. -/
theorem aeval_sub_eval_smul_mem (hle : Q ≤ P)
    (h : ∀ x ∈ P, D x - c • x ∈ Q) (p : R[X]) {x : M} (hx : x ∈ P) :
    aeval D p x - p.eval c • x ∈ Q := by
  have hd : D ∈ P.endPreserving R := (Submodule.mem_endPreserving R).mpr
    fun _ hx ↦ D.le_comap_of_scalar hle c h hx
  obtain ⟨r, hr⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := c)
  have he := h _ ((Submodule.mem_endPreserving R).mp
    (Submodule.aeval_mem_endPreserving R hd r) x hx)
  have heq := DFunLike.congr_fun (congrArg (aeval D) hr) x
  simp only [map_sub, map_mul, aeval_X, aeval_C, LinearMap.sub_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply] at heq
  exact heq.symm ▸ he

variable {ι : Type*} {N : Type*} [AddCommGroup N] [Module R N]
  {U V : ι → Submodule R M} {e : ι → R} {s : Finset ι}
  {H : Submodule R N} {T : N →ₗ[R] M}

/-- A polynomial that vanishes at the eigenvalues of the active quotients
clears all the corresponding poles simultaneously. -/
theorem mapsTo_aeval_of_eval_eq_zero (hle : ∀ i ∈ s, V i ≤ U i)
    (hd : ∀ i ∉ s, D ∈ (V i).endPreserving R)
    (hc : ∀ i ∈ s, ∀ x ∈ U i, D x - e i • x ∈ V i)
    (hu : ∀ i ∈ s, Set.MapsTo T H (U i))
    (hv : ∀ i ∉ s, Set.MapsTo T H (V i))
    {p : R[X]} (hp : ∀ i ∈ s, p.eval (e i) = 0) :
    Set.MapsTo (aeval D p ∘ₗ T) H (⨅ i, V i : Submodule R M) := by
  intro x hx
  refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
  by_cases hi : i ∈ s
  · simpa only [hp i hi, zero_smul, sub_zero, LinearMap.comp_apply] using
      aeval_sub_eval_smul_mem (hle i hi) (hc i hi) p (hu i hi hx)
  · exact (Submodule.mem_endPreserving R).mp
      (Submodule.aeval_mem_endPreserving R (hd i hi) p) _ (hv i hi hx)

/-- If every active quotient detects scalars on the image and the eigenvalue
differences are units, the product of linear factors is the least denominator
for divisibility. This does not require the coefficient ring to be reduced. -/
theorem mapsTo_aeval_iff_prod_dvd (hle : ∀ i ∈ s, V i ≤ U i)
    (hd : ∀ i ∉ s, D ∈ (V i).endPreserving R)
    (hc : ∀ i ∈ s, ∀ x ∈ U i, D x - e i • x ∈ V i)
    (hu : ∀ i ∈ s, Set.MapsTo T H (U i))
    (hv : ∀ i ∉ s, Set.MapsTo T H (V i))
    (hs : ∀ i ∈ s, ∀ r : R, (∀ x ∈ H, r • T x ∈ V i) → r = 0)
    (he : (s : Set ι).Pairwise fun i j ↦ IsUnit (e i - e j)) (p : R[X]) :
    Set.MapsTo (aeval D p ∘ₗ T) H (⨅ i, V i : Submodule R M) ↔
      (∏ i ∈ s, (X - C (e i))) ∣ p := by
  constructor
  · intro hm
    apply Finset.prod_dvd_of_coprime
      (fun _ hi _ hj h ↦ isCoprime_X_sub_C_of_isUnit_sub (he hi hj h))
    intro i hi
    apply dvd_iff_isRoot.mpr
    apply hs i hi
    intro x hx
    have h : aeval D p (T x) ∈ V i := (Submodule.mem_iInf _).mp (hm hx) i
    simpa using (V i).sub_mem h (aeval_sub_eval_smul_mem (hle i hi) (hc i hi) p (hu i hi hx))
  · intro hp
    apply mapsTo_aeval_of_eval_eq_zero hle hd hc hu hv
    exact fun i hi ↦ dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem _ hi).trans hp)

end Module.End
