/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step
public import QPainleve.RingTheory.LaurentSeries.Rescale.Coordinate
public import QPainleve.RingTheory.LaurentSeries.ScalarTower
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion

/-! # First-quotient approximation for a cyclic step -/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule LinearEquiv

namespace QPainleve.ToricQConnection

variable {R W M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {m : ℕ} {a u v : ℤ} {p : Rˣ} {F : M ≃ₗ[R] M}

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

local notation "z" => coordinate R M
local notation "T" => (z ^ u * F ^ v)

section

variable [AddCommMonoid W] [Module R W] {f : W →ₗ[R] M}

/-- Spanning the punctured factor already gives surjectivity on
the first cyclic quotient, even for a noninjective expansion. -/
theorem HasCyclicStep.step_sup_range_eq_top {U : Submodule R⟦X⟧ M}
    (c : HasCyclicStep z F m a u v (U.restrictScalars R)) (hm : 0 < m)
    (hF : F * z = smulOfUnit p * z * F) (hU : span R⸨X⸩ (U : Set M) = ⊤)
    (hz : z • f.range = f.range) (hf : span R⸨X⸩ (Set.range f) = ⊤) :
    T • U.restrictScalars R ⊔ f.range = ⊤ := by
  have h := c.antitone (show (1 : ℤ) ≤ m by omega)
  change T ^ (m : ℤ) • U.restrictScalars R ≤ T ^ (1 : ℤ) • U.restrictScalars R at h
  rw [zpow_natCast, c.period (smulOfUnit_commute p z) (smulOfUnit_commute p F)
    hF (smulOfUnit_smul p _), zpow_one] at h
  refine top_unique (le_trans ?_ (sup_le_sup_right h _))
  have he := LinearMap.range_sup_restrictScalars_eq_top_of_span_eq_top
    (f.coordinate_smul_range_eq_iff.mp hz) hf hU
  rw [sup_comm, ← hz, ← Submodule.smul_sup', he]
  intro x _
  exact ⟨_, mem_top, smul_inv_smul _ _⟩

end

end QPainleve.ToricQConnection
