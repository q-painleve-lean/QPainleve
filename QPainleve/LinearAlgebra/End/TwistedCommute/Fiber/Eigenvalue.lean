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
    {q : Rˣ} {a : A} {F : Module.End R M}
    {K : Type*} [Field K] [Algebra R K]
    [IsNoetherian (A ⊗[R] K) ((A ⊗[R] K) ⊗[A] M)]

/-- At a field point where the shift is injective, a nonzero eigenvalue
of multiplication by the shifted coordinate forces the parameter to be
a root of unity at that point. -/
theorem HasEigenvalue.isOfFinOrder_fiber_of_twisted_commute {c : K}
    (hc : HasEigenvalue ((Algebra.lsmul R R M a).baseChange K) c) (hc₀ : c ≠ 0)
    (hf : Function.Injective (F.baseChange K)) (h : ∀ x, F (a • x) = (q : R) • a • F x) :
    IsOfFinOrder (algebraMap R K (q : R)) := by
  let u := Units.map (algebraMap R K).toMonoidHom q
  exact Units.isOfFinOrder_val.mpr (hc.isOfFinOrder_of_twisted_commute (q := u)
    (IsRegular.of_ne_zero hc₀).left
    (finite_hasEigenvalue_baseChange_lsmul K a) hf
    (LinearMap.twisted_commute_baseChange (U := Algebra.lsmul R R M a) K h))

/-- On a fibre with parameter of infinite order, injectivity of the
coordinate rules out every scalar eigenvalue. -/
theorem eq_zero_of_twisted_commute_baseChange
    (hq : ¬ IsOfFinOrder (algebraMap R K (q : R)))
    (hf : Function.Injective (F.baseChange K)) (h : ∀ x, F (a • x) = (q : R) • a • F x)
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
