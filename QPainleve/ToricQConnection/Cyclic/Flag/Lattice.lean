/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PowerSeries.ProjectiveModification
public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Basic
public import QPainleve.ToricQConnection.Cyclic.Flag.Quotient
public import QPainleve.ToricQConnection.Cyclic.Flag.Jet
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Projective lattice flags at a cyclic end

The flag on the first quotient recovers an entire periodic chain of
projective lattices, with no freeness assumption on the graded pieces.
The chain needs no distinguished Bézout solution.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti.LaurentSeries TauCeti Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [IsScalarTower R R⸨X⸩ M]

open LinearEquiv

namespace QPainleve.ToricQConnection

/-- Multiplication by the formal coordinate on the punctured module,
viewed over the coefficient ring. -/
def coordinate (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M] : M ≃ₗ[R] M :=
  (smulOfUnit (unitX : R⸨X⸩ˣ)).restrictScalars R

omit [IsScalarTower R R⟦X⟧ M] in
theorem coordinate_apply (x : M) : coordinate R M x = (PowerSeries.X : R⟦X⟧) • x := by
  change (↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) • x = _
  rw [← algebraMap_isUnit_X_unit_eq_unitX, IsUnit.unit_spec, IsScalarTower.algebraMap_smul]

omit [Module R⟦X⟧ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M] in
theorem coordinate_zpow_apply (k : ℤ) (x : M) :
    (coordinate R M ^ k) x = (unitX : R⸨X⸩ˣ) ^ k • x := by
  let f : (M ≃ₗ[R⸨X⸩] M) →* (M ≃ₗ[R] M) :=
    { toFun := restrictScalars R
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  change (f (smulOfUnit unitX) ^ k) x = _
  rw [← map_zpow, smulOfUnit_zpow]
  rfl

variable {p : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a u v : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

local notation "Z" => coordinate R M
local notation "T" => (Z ^ u * F ^ v)
local notation "P" => L.toSubmodule.restrictScalars R

/-- Semilinearity for rescaling implies the cyclic commutation relation. -/
theorem mul_coordinate (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x) :
    F * Z = smulOfUnit p * Z * F := by
  ext x
  have he := rescale_val_unitX_zpow p 1
  rw [zpow_one, zpow_one, mul_comm] at he
  change F ((↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) • x) = (p : R) • Z (F x)
  rw [hF, he, mul_smul, IsScalarTower.algebraMap_smul, ← PowerSeries.algebraMap_eq,
    IsScalarTower.algebraMap_smul]
  rfl

namespace HasCyclicStep

variable (c : HasCyclicStep (coordinate R M) F m a u v (L.toSubmodule.restrictScalars R))
include c

/-- The projective lattice witnesses the slope on the punctured factor. -/
theorem hasLatticeSlope (hm : 0 < m)
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x) :
    QPainleve.LaurentSeries.HasLatticeSlope R F ((a : ℚ) / m) := by
  have hc := IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
    L.toSubmodule
  refine QPainleve.LaurentSeries.HasLatticeSlope.of_rescale hm L.fg hc.toIsHausdorff
    L.span_eq_top hF ?_
  have e := c.turn
  rw [mul_smul, zpow_neg, inv_smul_eq_iff, zpow_natCast] at e
  have he := congrArg (fun U : Submodule R M ↦ (U : Set M)) e
  change (⇑(F ^ m)) '' (L.toSubmodule : Set M) =
    (⇑(Z ^ a)) '' (L.toSubmodule : Set M) at he
  rw [FunLike.coe_pow_eq_iterate, show ⇑(Z ^ a) = fun x ↦ (unitX : R⸨X⸩ˣ) ^ a • x from
    funext (coordinate_zpow_apply a)] at he
  exact he

end HasCyclicStep

namespace HasCyclicFlag

variable {C : Fin (r + 1) → Submodule R M}
    (h : HasCyclicFlag p (coordinate R M) F m a u v t d (L.toSubmodule.restrictScalars R) C)

include h

private theorem exists_lattice_of_lt (n : ℕ) (hn : n < m) (j : Fin (r + 1)) :
    ∃ N : ProjectiveLattice R⟦X⟧ R⸨X⸩ M, N.toSubmodule.restrictScalars R = T ^ (n : ℤ) • C j := by
  have H := h.finite_projective_rankAtStalk_lattice_subquotient 0 n j
  dsimp only at H
  rw [zpow_zero, one_smul, zero_add] at H
  obtain ⟨hl, _, hp, _⟩ := H
  refine (L.existsUnique_of_X_smul_le (IsLocalization.Away.algebraMap_isUnit _) hl ?_).exists
  have he := h.cyclic.period (smulOfUnit_commute p Z) (smulOfUnit_commute p F)
    h.relation (smulOfUnit_smul p _)
  have hs : Z • P ≤ T ^ (n : ℤ) • C j := by
    rw [← he, ← zpow_natCast]
    refine (h.cyclic.antitone (show (n : ℤ) + 1 ≤ m by omega)).trans ?_
    dsimp only
    rw [zpow_add, zpow_one, mul_smul]
    exact smul_mono_right _ (h.flag.mem_Icc j).1
  intro x hx
  rw [← coordinate_apply]
  exact map_le_iff_le_comap.mp hs hx

/-- Each translated step of a cyclic coefficient flag is a projective
lattice. Reducing the degree modulo the period suffices, even for
negative powers of the parameter. -/
theorem existsUnique_lattice (hm : 0 < m) (k : ℤ) (j : Fin (r + 1)) :
    ∃! N : ProjectiveLattice R⟦X⟧ R⸨X⸩ M, N.toSubmodule.restrictScalars R = T ^ k • C j := by
  have h₀ := Int.emod_nonneg k (show (m : ℤ) ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos k (show (0 : ℤ) < m by omega)
  obtain ⟨N, hN⟩ := h.exists_lattice_of_lt (k % m).toNat (by omega) j
  rw [Int.toNat_of_nonneg h₀] at hN
  let q := k / m
  have hq : (m : ℤ) * q + k % m = k := Int.mul_ediv_add_emod k m
  have he : Z ^ q • (N.toSubmodule.restrictScalars R) = T ^ k • C j := by
    have e := (h.shift (k % m)).translate_eq q 0 j
    rw [zpow_zero, mul_one, mul_zero, add_zero,
      ← mul_smul (T ^ ((m : ℤ) * q)), ← zpow_add, hq] at e
    rw [hN]
    exact e
  let e := smulOfUnit (M := M) ((unitX : R⸨X⸩ˣ) ^ q)
  have hz : (e.restrictScalars R) = Z ^ q := by
    ext x
    exact (coordinate_zpow_apply q x).symm
  rw [← hz] at he
  have he' : (N.map e).toSubmodule.restrictScalars R = T ^ k • C j := by
    rw [ProjectiveLattice.toSubmodule_map]
    exact he
  refine ⟨N.map e, he', fun N' hN' ↦ ProjectiveLattice.ext fun x ↦ ?_⟩
  change x ∈ N'.toSubmodule.restrictScalars R ↔ x ∈ (N.map e).toSubmodule.restrictScalars R
  rw [hN', he']

end HasCyclicFlag

/-- The ordered flag on a single ray of a completed end. The values `t`
are in the chosen end chart. Neither a basis nor a Bézout solution is
part of the data. -/
@[ext] structure CyclicEndFlag (p : Rˣ) (F : M ≃ₗ[R] M) (m : ℕ) (a : ℤ)
    (t : Fin r → R) (d : Fin r → ℕ) (L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M) where
  /-- The denominator of the slope is positive. -/
  positive : 0 < m
  /-- The operator is semilinear for rescaling the local coordinate. -/
  semilinear : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x
  /-- The inverse images of the ordered steps in the first quotient. -/
  stage : Fin (r + 1) → ProjectiveLattice R⟦X⟧ R⸨X⸩ M
  /-- The cyclic and graded conditions for some, equivalently every, parameter. -/
  flag : ∃ u v : ℤ, HasCyclicFlag p (coordinate R M) F m a u v t d
    (L.toSubmodule.restrictScalars R) (fun j ↦ (stage j).toSubmodule.restrictScalars R)

namespace CyclicEndFlag

variable (D : CyclicEndFlag p F m a t d L)

/-- Read the flag in any Bézout parameter. -/
theorem hasCyclicFlag (hb : (m : ℤ) * u + a * v = 1) :
    HasCyclicFlag p Z F m a u v t d P (fun j ↦ (D.stage j).toSubmodule.restrictScalars R) := by
  obtain ⟨_, _, h⟩ := D.flag
  exact h.change hb

include D in
/-- The punctured module has the indicated slope, so the intrinsic
slope separation results apply to any two such factors. -/
theorem hasLatticeSlope : QPainleve.LaurentSeries.HasLatticeSlope R F ((a : ℚ) / m) := by
  obtain ⟨_, _, h⟩ := D.flag
  exact h.cyclic.hasLatticeSlope D.positive D.semilinear

private theorem exists_lattice (k : ℤ) (j : Fin (r + 1)) :
    ∃ N : ProjectiveLattice R⟦X⟧ R⸨X⸩ M, ∀ u v : ℤ, (m : ℤ) * u + a * v = 1 →
      N.toSubmodule.restrictScalars R =
        (Z ^ u * F ^ v) ^ k • (D.stage j).toSubmodule.restrictScalars R := by
  obtain ⟨u, v, h⟩ := D.flag
  obtain ⟨N, he, _⟩ := h.existsUnique_lattice D.positive k j
  exact ⟨N, fun _ _ hb ↦ he.trans (h.parameter_eq hb k j).symm⟩

/-- The lattice at integral degree `k` and ordered step `j`. -/
def lattice (k : ℤ) (j : Fin (r + 1)) : ProjectiveLattice R⟦X⟧ R⸨X⸩ M :=
  (D.exists_lattice k j).choose

theorem restrictScalars_lattice (hb : (m : ℤ) * u + a * v = 1) (k : ℤ) (j : Fin (r + 1)) :
    (D.lattice k j).toSubmodule.restrictScalars R =
      T ^ k • (D.stage j).toSubmodule.restrictScalars R :=
  (D.exists_lattice k j).choose_spec u v hb

@[simp] theorem lattice_zero (j : Fin (r + 1)) : D.lattice 0 j = D.stage j := by
  obtain ⟨_, _, h⟩ := D.flag
  apply ProjectiveLattice.ext
  intro x
  change x ∈ (D.lattice 0 j).toSubmodule.restrictScalars R ↔
    x ∈ (D.stage j).toSubmodule.restrictScalars R
  rw [D.restrictScalars_lattice h.cyclic.bezout, zpow_zero, one_smul]

/-- At every degree the translated lattices form a cyclic flag with
the corresponding rescaling of the graded values. -/
theorem shift (hb : (m : ℤ) * u + a * v = 1) (k : ℤ) :
    HasCyclicFlag p Z F m a u v (fun i ↦ (↑(p ^ k) : R) * t i) d
      (T ^ k • P) (fun j ↦ (D.lattice k j).toSubmodule.restrictScalars R) := by
  simp only [D.restrictScalars_lattice hb]
  exact (D.hasCyclicFlag hb).shift k

@[simp] theorem stage_last : D.stage (Fin.last r) = L := by
  obtain ⟨_, _, h⟩ := D.flag
  exact ProjectiveLattice.ext fun x ↦ SetLike.ext_iff.mp h.flag.last x

/-- Consecutive flags share their endpoint. -/
theorem lattice_first (k : ℤ) : D.lattice k 0 = D.lattice (k + 1) (Fin.last r) := by
  obtain ⟨_, _, h⟩ := D.flag
  have he := (D.shift h.cyclic.bezout k).flag.first
  rw [← mul_smul, ← zpow_one_add, add_comm 1 k] at he
  have hl := (D.shift h.cyclic.bezout (k + 1)).flag.last
  exact ProjectiveLattice.ext fun x ↦ SetLike.ext_iff.mp (he.trans hl.symm) x

theorem monotone_lattice (k : ℤ) : Monotone (D.lattice k) := by
  obtain ⟨_, _, h⟩ := D.flag
  exact fun _ _ hij ↦ (D.shift h.cyclic.bezout k).flag.monotone hij

/-- Each Laurent monomial translates the full projective lattice chain
by its weighted degree. In particular a full period is multiplication
by the coordinate, and the difference operator moves by `a` steps. -/
theorem translate (k : ℤ) (l : Fin (r + 1)) (i j : ℤ) :
    (Z ^ i * F ^ j) • (D.lattice k l).toSubmodule.restrictScalars R =
      (D.lattice (k + (m * i + a * j)) l).toSubmodule.restrictScalars R := by
  obtain ⟨_, _, h⟩ := D.flag
  rw [(D.shift h.cyclic.bezout k).translate_eq i j l, D.restrictScalars_lattice h.cyclic.bezout,
    D.restrictScalars_lattice h.cyclic.bezout, ← mul_smul, ← zpow_add, add_comm _ k]

variable (hm : 0 < m) (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x)
    (c : HasCyclicStep (coordinate R M) F m a u v (L.toSubmodule.restrictScalars R))
    (t : Fin r → R) (d : Fin r → ℕ)

private def stageEquiv (hm : 0 < m)
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x)
    (hb : (m : ℤ) * u + a * v = 1) :
    CyclicEndFlag p F m a t d L ≃ {C // HasCyclicFlag p Z F m a u v t d P C} :=
  Equiv.ofBijective (fun D ↦ ⟨_, D.hasCyclicFlag hb⟩) <| by
    constructor
    · intro D E he
      apply CyclicEndFlag.ext
      funext j
      exact ProjectiveLattice.ext fun x ↦ SetLike.ext_iff.mp
        (congrFun (congrArg Subtype.val he) j) x
    · rintro ⟨C, h⟩
      have ex (j) : ∃ N : ProjectiveLattice R⟦X⟧ R⸨X⸩ M, N.toSubmodule.restrictScalars R = C j := by
        simpa only [zpow_zero, one_smul] using (h.existsUnique_lattice hm 0 j).exists
      choose N hN using ex
      have e : (fun j ↦ (N j).toSubmodule.restrictScalars R) = C := funext hN
      exact ⟨⟨hm, hF, N, u, v, e.symm ▸ h⟩, Subtype.ext e⟩

local notation "κ" => (a - 1) * ((m : ℤ) - 1) / 2

/-- For any cyclic parameter, giving a projective lattice flag is
equivalent to giving the ordered scalar flag on the first quotient. -/
def quotientEquiv (hm : 0 < m)
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x)
    (c : HasCyclicStep Z F m a u v P) (t : Fin r → R) (d : Fin r → ℕ) :
    CyclicEndFlag p F m a t d L ≃ {B // IsScalarFlag (c.quotientTurn (mul_coordinate hF))
      (fun i ↦ (↑(p ^ κ) : R) * t i) d ⊥ ⊤ B} :=
  (stageEquiv t d hm hF c.bezout).trans (c.scalarFlagEquiv (mul_coordinate hF) t d).symm

@[simp] theorem quotientEquiv_apply (D : CyclicEndFlag p F m a t d L) (j : Fin (r + 1)) :
    (quotientEquiv hm hF c t d D).val j =
      iccOrderIsoQuotientOfMapEq ((T • P).comap (P).subtype)
        (by rw [map_comap_subtype, inf_eq_right.mpr c.step])
        ⟨(D.stage j).toSubmodule.restrictScalars R, (D.hasCyclicFlag c.bezout).flag.mem_Icc j⟩ :=
  c.scalarFlagEquiv_symm_apply (mul_coordinate hF) t d _ j

@[simp] theorem quotientEquiv_symm_apply
    (B : {B // IsScalarFlag (c.quotientTurn (mul_coordinate hF))
      (fun i ↦ (↑(p ^ κ) : R) * t i) d ⊥ ⊤ B}) (j : Fin (r + 1)) :
    (((quotientEquiv hm hF c t d).symm B).stage j).toSubmodule.restrictScalars R =
      Subquotient.intermediate P (T • P) (B.val j) := by
  let e := stageEquiv (L := L) t d hm hF c.bezout
  have he := e.apply_symm_apply (c.scalarFlagEquiv (mul_coordinate hF) t d B)
  exact (congrFun (congrArg Subtype.val he) j).trans (c.scalarFlagEquiv_apply _ _ _ _ j)

end CyclicEndFlag

end QPainleve.ToricQConnection
