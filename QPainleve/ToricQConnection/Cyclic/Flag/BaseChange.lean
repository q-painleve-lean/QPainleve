/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
public import QPainleve.RingTheory.LaurentSeries.Lattice.Coefficients
public import QPainleve.RingTheory.LaurentSeries.Localization
import QPainleve.RingTheory.LaurentSeries.BaseChange
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.RingTheory.LaurentSeries.Lattice.ScalarFlag
import QPainleve.RingTheory.LaurentSeries.Rescale.Span
import QPainleve.ToricQConnection.Cyclic.Flag.Span

/-!
# Changing coefficients of ordered flags at a cyclic end

Given a scalar extension of the punctured module and a compatible
semilinear automorphism, extend the flag itself. The construction
commutes with all integral translates and uses no choice of parameter.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries Submodule QPainleve.LaurentSeries

namespace QPainleve.ToricQConnection

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra R⸨X⸩ S⸨X⸩] [IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩]
    [AddCommGroup M] [Module R M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module S N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower S S⟦X⟧ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N]
    [Module R⟦X⟧ N] [Module R⸨X⸩ N] [IsScalarTower R⟦X⟧ S⟦X⟧ N]
    [IsScalarTower R⸨X⸩ S⸨X⸩ N]
    {f : M →ₗ[R⸨X⸩] N} (hf : IsBaseChange S⸨X⸩ f)
    {p : Rˣ} {F : M ≃ₗ[R] M} {G : N ≃ₗ[S] N}
    {m r : ℕ} {a u v : ℤ} {t : Fin r → R} {d : Fin r → ℕ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

local notation "T" => Submonoid.powers (PowerSeries.X : R⟦X⟧)

attribute [local instance] QPainleve.LaurentSeries.isLocalization_map_powers_X
  QPainleve.LaurentSeries.isScalarTower_of_powerSeries
  QPainleve.LaurentSeries.isScalarTower_of_powerSeries_map

local notation "Z" => coordinate R M
local notation "Y" => coordinate S N
local notation "q" => Units.map (algebraMap R S : R →* S) p
local notation "small(" K ")" => Submodule.restrictScalars R (ProjectiveLattice.toSubmodule K)

variable (hG : ∀ c : S⸨X⸩, ∀ x, G (c • x) = rescale (Units.map (algebraMap R S : R →* S) p) c • G x)
    (hF : ∀ x, f (F x) = G (f x))

include hG hF in
/-- The same Bézout parameter witnesses the cyclic conditions after
extension. The scalar of the raw turn, including its normalization
factor, is the image of the original scalar. -/
theorem HasCyclicFlag.extendCoefficients
    {K : Fin (r + 1) → ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    (h : HasCyclicFlag p Z F m a u v t d small(L) (fun j ↦ small(K j))) :
    letI := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
    HasCyclicFlag q Y G m a u v (fun i ↦ algebraMap R S (t i)) d
      (Submodule.restrictScalars S (L.baseChange S⟦X⟧ T hf).toSubmodule)
      (fun j ↦ Submodule.restrictScalars S ((K j).baseChange S⟦X⟧ T hf).toSubmodule) := by
  let := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  let H (U : Submodule R M) := (span S⟦X⟧ (f '' U)).restrictScalars S
  have hm : Monotone H := fun _ _ h _ hx ↦ span_mono (Set.image_mono h) hx
  have hc (U : Submodule R M) : H (Z • U) = Y • H U :=
    span_image_smul_coordinate (R := R) (S := S) (b := f)
      ((f.restrictScalars R⟦X⟧).map_unitX_smul (S := S)) U
  have hg (U : Submodule R M) : H (F • U) = G • H U :=
    span_image_smul_rescale (F := F) (G := G) (b := f) hG hF U
  have he (K : ProjectiveLattice R⟦X⟧ R⸨X⸩ M) :
      H small(K) = Submodule.restrictScalars S (K.baseChange S⟦X⟧ T hf).toSubmodule := by
    rw [ProjectiveLattice.toSubmodule_baseChange]
    rfl
  refine ⟨mul_coordinate hG, he L ▸ h.cyclic.transport hm hc hg, ?_⟩
  have hinv (j : Fin (r + 1)) :
      (Z ^ (-a) * F ^ (m : ℤ)) • small(K j) ≤ small(K j) :=
    map_le_iff_le_comap.mpr (h.flag.invariant_of_last (map_le_iff_le_comap.mp h.cyclic.turn.le) j)
  have hz (x : M) : f (Z • x) = Y • f x := by
    change f (Z x) = Y (f x)
    rw [coordinate_apply, coordinate_apply]
    exact (f.restrictScalars R⟦X⟧).map_unitX_smul (S := S) x
  have hg' (x : M) : f (F • x) = G • f x := hF x
  have ht := MulAction.apply_ordered_smul hz hg' (-a) (m : ℤ)
  have hk :
      H small(K 0) ≤ (H small(K 0)).comap (Y ^ (-a) * G ^ (m : ℤ)).toLinearMap := by
    apply map_le_iff_le_comap.mp
    change (Y ^ (-a) * G ^ (m : ℤ)) • H small(K 0) ≤ H small(K 0)
    rw [← MulAction.apply_ordered_smul hc hg]
    exact hm (hinv 0)
  have hs := ProjectiveLattice.isScalarFlag_span hf (K := K) h.flag ht (fun _ ↦ hk)
  rw [← he, ← MulAction.apply_ordered_smul hc hg]
  convert hs using 1
  · funext i
    rw [map_mul, ← map_zpow]
    rfl
  · funext j
    exact (he (K j)).symm

namespace CyclicEndFlag

variable (D : CyclicEndFlag p F m a t d L)

/-- Extend the ordered flag along a change of coefficients of the
punctured module, with its compatible target operator. -/
def extendCoefficients :
    CyclicEndFlag q G m a (fun i ↦ algebraMap R S (t i)) d
      (letI := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N; L.baseChange S⟦X⟧ T hf) where
  m_pos := D.m_pos
  semilinear := hG
  stage j := letI := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N; (D.stage j).baseChange S⟦X⟧ T hf
  flag := by
    obtain ⟨u, v, h⟩ := D.flag
    exact ⟨u, v, h.extendCoefficients hf hG hF⟩

@[simp] theorem stage_extendCoefficients (j : Fin (r + 1)) :
    (D.extendCoefficients hf hG hF).stage j =
      (letI := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N; (D.stage j).baseChange S⟦X⟧ T hf) := by
  unfold extendCoefficients
  rfl

/-- At every integral translate the new lattice is the scalar extension
of the old one, even for an intermediate step of the ordered flag. -/
@[simp] theorem lattice_extendCoefficients (k : ℤ) (j : Fin (r + 1)) :
    (D.extendCoefficients hf hG hF).lattice k j =
      (letI := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N; (D.lattice k j).baseChange S⟦X⟧ T hf) := by
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  have he := (D.span_image_lattice_eq_iff (D.extendCoefficients hf hG hF)
    (b := f) ((f.restrictScalars R⟦X⟧).map_unitX_smul (S := S)) hF k j j).mpr
    (ProjectiveLattice.toSubmodule_baseChange T hf (D.stage j)).symm
  apply ProjectiveLattice.toSubmodule_injective
  rw [ProjectiveLattice.toSubmodule_baseChange, he]

/-- Generation at any one translate of each interior stage characterizes the
extended flag. The test degrees can be different at different stages. -/
theorem eq_extendCoefficients_iff
    (E : CyclicEndFlag q G m a (fun i ↦ algebraMap R S (t i)) d
      (letI := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N; L.baseChange S⟦X⟧ T hf))
    (k : Fin (r + 1) → ℤ) :
    E = D.extendCoefficients hf hG hF ↔ ∀ j, j ≠ 0 → j ≠ Fin.last r →
      span S⟦X⟧ (f '' (D.lattice (k j) j : Set M)) = (E.lattice (k j) j).toSubmodule := by
  refine ⟨fun he j _ _ ↦ ?_, fun he ↦ ?_⟩
  · have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
    rw [he, lattice_extendCoefficients, ProjectiveLattice.toSubmodule_baseChange]
  · apply CyclicEndFlag.ext_of_interior
    intro j hzero hlast
    have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
    apply ProjectiveLattice.toSubmodule_injective
    rw [stage_extendCoefficients, ProjectiveLattice.toSubmodule_baseChange]
    exact ((D.span_image_lattice_eq_iff E (b := f)
      ((f.restrictScalars R⟦X⟧).map_unitX_smul (S := S)) hF (k j) j j).mp (he j hzero hlast)).symm

end CyclicEndFlag

end QPainleve.ToricQConnection
