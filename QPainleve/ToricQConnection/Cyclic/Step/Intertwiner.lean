/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step.Approximation
public import QPainleve.Algebra.QuantumTorus.Laurent.Expansion

/-! # First-step approximation by a spanning intertwiner -/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule
open QPainleve.IntegralTorus LinearMap.GeneralLinearGroup

namespace QPainleve.ToricQConnection

variable {R W M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {m : ℕ} {a : ℤ} {p q : Rˣ} {F : M ≃ₗ[R] M}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M} [AddCommMonoid W] [Module R W]
    {B : Operators q (Module.End R W)} {f : W →ₗ[R] M}

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

/-- The two generator equations and first-step approximation supplied by a
spanning intertwiner for either choice of local coordinate. -/
theorem HasCyclicStep.generators_and_approximation {u v s : ℤ} (hm : 0 < m)
    (c : HasCyclicStep (coordinate R M) F m a u v (L.toSubmodule.restrictScalars R))
    (hF : ∀ b : R⸨X⸩, ∀ x, F (b • x) = rescale p b • F x)
    {hp : p ^ s = q} (hf : f ∈ B.intertwiners (Operators.ofRescale hF hp))
    (hs : s * s = 1) (hsp : span R⸨X⸩ (Set.range f) = ⊤) :
    (∀ w, f (toLinearEquiv B.X • w) = coordinate R M ^ s • f w) ∧
    (∀ w, f (toLinearEquiv B.F • w) = F • f w) ∧
    L.toSubmodule.restrictScalars R ≤
      (coordinate R M ^ u * F ^ v) • L.toSubmodule.restrictScalars R ⊔ f.range := by
  obtain ⟨hX, hY⟩ := (Operators.mem_intertwiners_ofRescale_iff hF hp B f).mp hf
  have hz := f.coordinate_smul_range_eq_iff.mpr
    (Operators.unitX_smul_range_of_mem_intertwiners hf hs)
  exact ⟨hX, hY, le_top.trans_eq (c.step_sup_range_eq_top hm (mul_coordinate hF)
    L.span_eq_top hz hsp).symm⟩

end QPainleve.ToricQConnection
