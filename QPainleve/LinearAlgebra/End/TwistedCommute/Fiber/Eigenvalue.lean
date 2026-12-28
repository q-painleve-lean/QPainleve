/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.Fiber
public import QPainleve.LinearAlgebra.End.TwistedCommute.Eigenvalue
public import QPainleve.LinearAlgebra.End.TwistedCommute.BaseChange

/-! # The obstruction to nonzero eigenvalues on a fibre -/

public section

open TensorProduct

namespace Module.End

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {q : R} {a : A} {F : Module.End R M}
    {K : Type*} [Field K] [Algebra R K]
    [IsNoetherian (A ⊗[R] K) ((A ⊗[R] K) ⊗[A] M)]

/-- At a field point where the shift is injective, a nonzero eigenvalue
of multiplication by the shifted coordinate forces the parameter to be
a root of unity at that point. -/
theorem HasEigenvalue.isOfFinOrder_fiber_of_twisted_commute {c : K}
    (hc : HasEigenvalue ((Algebra.lsmul R R M a).baseChange K) c) (hc₀ : c ≠ 0)
    (hf : Function.Injective (F.baseChange K)) (h : ∀ x, F (a • x) = q • a • F x) :
    IsOfFinOrder (algebraMap R K q) := by
  have he := LinearMap.twisted_commute_baseChange (U := Algebra.lsmul R R M a) K h
  have hq : algebraMap R K q ≠ 0 := by
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    have hx' := he x
    rw [hx.apply_eq_smul, map_smul] at hx'
    intro hz
    rw [hz, zero_smul] at hx'
    exact smul_ne_zero hc₀ ((map_ne_zero_iff _ hf).mpr hx.2) hx'
  let u := Units.mk0 _ hq
  exact Units.isOfFinOrder_val.mpr (hc.isOfFinOrder_of_twisted_commute (q := u)
    (IsRegular.of_ne_zero hc₀).left
    (finite_hasEigenvalue_baseChange_lsmul K a) hf he)

/-- On a fibre with parameter of infinite order, injectivity of the
coordinate rules out every scalar eigenvalue. -/
theorem eq_zero_of_twisted_commute_baseChange
    (hq : ¬ IsOfFinOrder (algebraMap R K q))
    (hf : Function.Injective (F.baseChange K)) (h : ∀ x, F (a • x) = q • a • F x)
    (ha : Function.Injective ((Algebra.lsmul R R M a).baseChange K))
    (c : K) (x : K ⊗[R] M) (hx : (Algebra.lsmul R R M a).baseChange K x = c • x) :
    x = 0 := by
  by_cases hc : c = 0
  · rw [hc, zero_smul] at hx
    exact (map_eq_zero_iff _ ha).mp hx
  by_contra hn
  have he := hasEigenvalue_of_hasEigenvector
    (f := (Algebra.lsmul R R M a).baseChange K) (μ := c) (x := x)
    ⟨mem_eigenspace_iff.mpr hx, hn⟩
  exact hq (he.isOfFinOrder_fiber_of_twisted_commute hc hf h)

end Module.End
