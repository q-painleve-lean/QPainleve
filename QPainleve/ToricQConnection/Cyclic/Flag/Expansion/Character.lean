/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage
public import QPainleve.Algebra.QuantumTorus.Character
import QPainleve.Algebra.Group.Action.Pow

/-!
# Character action on the filtration of one ray

Only the two generator identities are needed. Neither a faithful
projection to the factor nor a density hypothesis is required for
the shift law.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule
open LinearEquiv LinearMap.GeneralLinearGroup QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R W M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {m r : ℕ} {a : ℤ} {p : Rˣ} {F : M ≃ₗ[R] M}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

variable [AddCommMonoid W] [Module R W] {q : Rˣ}
    {B : Operators q (Module.End R W)} {f : W →ₗ[R] M}

local notation "z" => coordinate R M
local notation "X" => toLinearEquiv B.X
local notation "Y" => toLinearEquiv B.F

variable (D : CyclicEndFlag p F m a t d L)

private theorem smul_expansionStep_of_intertwine (g : W ≃ₗ[R] W) (i j : ℤ)
    (hg : ∀ w, f (g • w) = (z ^ i * F ^ j) • f w) (k : ℤ) (l : Fin (r + 1)) :
    g • D.expansionStep f k l = D.expansionStep f (k + (m * i + a * j)) l := by
  ext w
  obtain ⟨y, rfl⟩ := g.surjective w
  change g • y ∈ _ ↔ g • y ∈ _
  rw [mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul,
    expansionStep_eq_comap, expansionStep_eq_comap,
    mem_comap, mem_comap, hg, ← D.translate_eq k l i j,
    mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]

/-- Each normalized character translates the full ordered ray
filtration by the degree of the ordered monomial in the local coordinate and shift. -/
theorem map_character_expansionStep {e : ℤ}
    (hX : ∀ w, f (X • w) = (z ^ e) • f w)
    (hY : ∀ w, f (Y • w) = F • f w)
    (k : ℤ) (l : Fin (r + 1)) (i j : ℤ) :
    (D.expansionStep f k l).map (B.lift (Z q (i, j))) =
      D.expansionStep f (k + (m * (e * i) + a * j)) l := by
  rw [← B.characterAction_toLinearMap]
  change B.characterAction (i, j) • D.expansionStep f k l = _
  rw [B.characterAction_smul]
  apply D.smul_expansionStep_of_intertwine (i := e * i) (j := j)
  intro w
  rw [MulAction.apply_ordered_smul hX hY, zpow_mul]

/-- At zero the global coordinate is the local coordinate. -/
theorem map_character_expansionStep_zero
    (hX : ∀ w, f (X • w) = z • f w)
    (hY : ∀ w, f (Y • w) = F • f w)
    (k : ℤ) (l : Fin (r + 1)) (i j : ℤ) :
    (D.expansionStep f k l).map (B.lift (Z q (i, j))) =
      D.expansionStep f (k + (m * i + a * j)) l := by
  simpa only [one_mul] using
    D.map_character_expansionStep (e := 1) (by rwa [zpow_one]) hY k l i j

/-- At infinity the global coordinate is the inverse local coordinate.
The law is unchanged if the starting degree is displaced by one period. -/
theorem map_character_expansionStep_infty
    (hX : ∀ w, f (X • w) = z⁻¹ • f w)
    (hY : ∀ w, f (Y • w) = F • f w)
    (k : ℤ) (l : Fin (r + 1)) (i j : ℤ) :
    (D.expansionStep f (k + m) l).map (B.lift (Z q (i, j))) =
      D.expansionStep f (k + (-(m : ℤ) * i + a * j) + m) l := by
  rw [D.map_character_expansionStep (e := -1) (by rwa [zpow_neg_one]) hY,
    neg_one_mul, mul_neg, neg_mul, add_right_comm]

end QPainleve.ToricQConnection.CyclicEndFlag
