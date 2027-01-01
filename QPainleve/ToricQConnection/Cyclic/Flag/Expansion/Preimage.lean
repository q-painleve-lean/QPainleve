/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Laurent.Expansion
public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# The filtration induced by expansion at a single cyclic factor

Every stage is indexed in the local parameter. The pullbacks exhaust the
source, and the common intersection is precisely the kernel of expansion.
Each normalized global character transports all stages, including the
intermediate ones, by its signed degree.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule
open QPainleve.IntegralTorus LinearMap.GeneralLinearGroup

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]

attribute [local instance] QPainleve.ToricQConnection.CyclicEndFlag.isScalarTower

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {p q : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    {W : Type*} [AddCommMonoid W] [Module R W]

variable (D : CyclicEndFlag p F m a t d L)

local notation "z" => (unitX : R⸨X⸩ˣ)
local notation "lat(" k "," j ")" => ProjectiveLattice.toSubmodule (lattice D k j)

variable (f : W →ₗ[R] M)

/-- Preimage of a step in the cyclic refinement under a Laurent expansion. -/
def expansionStep (k : ℤ) (j : Fin (r + 1)) : Submodule R W :=
  (lat(k,j).restrictScalars R).comap f

theorem expansionStep_eq_comap (k : ℤ) (j : Fin (r + 1)) :
    D.expansionStep f k j = (lat(k,j).restrictScalars R).comap f := by rfl

@[simp] theorem mem_expansionStep {k : ℤ} {j : Fin (r + 1)} {w : W} :
    w ∈ D.expansionStep f k j ↔ f w ∈ D.lattice k j := by rfl

theorem expansionStep_mono (k : ℤ) : Monotone (D.expansionStep f k) :=
  fun _ _ h _ hw ↦ D.lattice_right_monotone k h hw

theorem expansionStep_antitone (j : Fin (r + 1)) : Antitone fun k ↦ D.expansionStep f k j :=
  fun _ _ h _ hw ↦ D.lattice_left_antitone j h hw

@[simp] theorem expansionStep_first (k : ℤ) :
    D.expansionStep f k 0 = D.expansionStep f (k + 1) (Fin.last r) := by
  rw [expansionStep, expansionStep, lattice_first]

private theorem val_unitX_eq :
    (↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) = algebraMap R⟦X⟧ R⸨X⸩ PowerSeries.X :=
  congrArg Units.val algebraMap_isUnit_X_unit_eq_unitX.symm

/-- All refinements are exhaustive, even for an arbitrary expansion. -/
theorem iSup_expansionStep (j : Fin (r + 1)) :
    ⨆ k : ℤ, D.expansionStep f k j = ⊤ := by
  apply top_unique
  intro w _
  obtain ⟨i, hi⟩ := (fg_span_singleton (R := R⟦X⟧) (f w)).exists_le_zpow_smul
    val_unitX_eq (Q := lat(0,j)) (by rw [(D.lattice 0 j).span_eq_top]; exact Set.subset_univ _)
  apply le_iSup (fun k ↦ D.expansionStep f k j) (0 + m * i)
  change f w ∈ lat(0 + m * i,j)
  rw [lattice_add_mul_period]
  exact hi (mem_span_singleton_self _)

/-- Deep cuts detect exactly the kernel of the individual projection. -/
theorem iInf_expansionStep (j : Fin (r + 1)) :
    ⨅ k : ℤ, D.expansionStep f k j = LinearMap.ker f := by
  have hc := IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
    lat(0,j)
  ext w
  rw [mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h
    apply (mem_bot R⟦X⟧).mp
    rw [← iInf_zpow_smul_eq_bot val_unitX_eq hc.toIsHausdorff]
    exact (mem_iInf _).mpr fun i ↦ by
      rw [← D.lattice_add_mul_period 0 i j]
      exact h (0 + m * i)
  · intro h k
    rw [mem_expansionStep, h]
    exact (D.lattice k j).toSubmodule.zero_mem

variable {f} {B : Operators q (Module.End R W)} {s : ℤ}

/-- The global monomial of exponents `(i,j)` shifts every preimage by
`m * s * i + a * j` when the global coordinate is `z ^ s`. -/
theorem characterAction_smul_expansionStep (hp : p ^ s = q)
    (hf : f ∈ B.intertwiners (Operators.ofRescale D.semilinear hp))
    (k : ℤ) (l : Fin (r + 1)) (i j : ℤ) :
    B.characterAction (i, j) • D.expansionStep f k l =
      D.expansionStep f (k + (m * (s * i) + a * j)) l := by
  let A := Operators.ofRescale D.semilinear hp
  have ht : A.characterAction (i, j) • lat(k,l).restrictScalars R =
      lat(k + (m * (s * i) + a * j),l).restrictScalars R := by
    rw [Operators.characterAction_smul, Operators.toLinearEquiv_ofRescale_X,
      Operators.toLinearEquiv_ofRescale_F, ← zpow_mul]
    exact D.translate_eq k l (s * i) j
  have he (w : W) : f (B.characterAction (i, j) w) = A.characterAction (i, j) (f w) := by
    rw [Operators.characterAction_apply, Operators.characterAction_apply]
    exact (B.mem_intertwiners_iff_semiconj_lift A f).mp hf _ w
  ext w
  obtain ⟨x, rfl⟩ := (B.characterAction (i, j)).surjective w
  rw [expansionStep, expansionStep, ← ht, mem_comap, he]
  change B.characterAction (i, j) x ∈
    (lat(k,l).restrictScalars R |>.comap f).map (B.characterAction (i, j)).toLinearMap ↔
    A.characterAction (i, j) (f x) ∈ (lat(k,l).restrictScalars R).map
      (A.characterAction (i, j)).toLinearMap
  rw [mem_map_equiv, mem_map_equiv, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, mem_comap]

/-- Every intermediate lattice is recovered by taking the power series span
of expansions that meet its bound. -/
theorem span_image_expansionStep (hz : z • Set.range f = Set.range f)
    (hsp : span R⸨X⸩ (Set.range f) = ⊤) (k : ℤ) (j : Fin (r + 1)) :
    span R⟦X⟧ (f '' (D.expansionStep f k j : Set W)) = lat(k,j) := by
  apply f.span_image_preimage_eq_of_span_eq hz
  rw [(D.lattice k j).span_eq_top, hsp]

end QPainleve.ToricQConnection.CyclicEndFlag
