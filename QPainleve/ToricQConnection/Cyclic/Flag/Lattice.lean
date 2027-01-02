/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PowerSeries.ElementaryModification.Projective
public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Projective
public import QPainleve.ToricQConnection.Cyclic.Flag.Quotient
public import QPainleve.ToricQConnection.Cyclic.Flag.Jet

/-!
# Projective lattice flags at a cyclic end

The flag on the first quotient recovers an entire periodic chain of
projective lattices, with no freeness assumption on the graded pieces.
The chain needs no distinguished Bézout solution.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open QPainleve.LaurentSeries TauCeti.LaurentSeries TauCeti Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

open LinearEquiv

namespace QPainleve.ToricQConnection

variable {p : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a u v : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

local notation "Z" => coordinate R M
local notation "T" => (Z ^ u * F ^ v)
local notation "P" => L.toSubmodule.restrictScalars R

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
  refine (L.existsUnique_restrictScalars_eq_of_X_smul_le
    (IsLocalization.Away.algebraMap_isUnit _) hl ?_).exists
  have he := h.cyclic.period (smulOfUnit_commute p Z) (smulOfUnit_commute p F)
    h.relation (smulOfUnit_smul p _)
  have hs := (h.finite_projective_rankAtStalk_stage_subquotient (n : ℤ) (m - n - 1) j
    (Fin.last r)).1
  rw [show (n : ℤ) + 1 + (↑(m - n - 1 : ℕ) : ℤ) = m by omega, h.flag.last,
    zpow_natCast, he] at hs
  intro x hx
  rw [← coordinate_apply_eq_X_smul]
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
    have e := MonomialFiber.ordered_smul_parameter (smulOfUnit_commute p Z)
      (smulOfUnit_commute p F) h.relation (smulOfUnit_smul p (C j)) h.cyclic.bezout (h.turn j)
      q 0 (k % m)
    rw [hN]
    rwa [zpow_zero, mul_one, mul_zero, add_zero, add_comm _ (_ * q), hq] at e
  let e := smulOfUnit (M := M) ((unitX : R⸨X⸩ˣ) ^ q)
  have hz : (e.restrictScalars R) = Z ^ q := by
    ext x
    exact (coordinate_zpow_apply q x).symm
  rw [← hz] at he
  have he' : (N.map e).toSubmodule.restrictScalars R = T ^ k • C j := by
    rw [ProjectiveLattice.toSubmodule_map]
    exact he
  exact ⟨N.map e, he', fun _ hN' ↦ ProjectiveLattice.toSubmodule_injective
    (restrictScalars_injective R _ _ (hN'.trans he'.symm))⟩

end HasCyclicFlag

/-- The ordered flag on a single ray of a completed end. The values `t`
are in the chosen end chart. Neither a basis nor a Bézout solution is
part of the data. -/
@[ext] structure CyclicEndFlag (p : Rˣ) (F : M ≃ₗ[R] M) (m : ℕ) (a : ℤ)
    (t : Fin r → R) (d : Fin r → ℕ) (L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M) where
  /-- The denominator of the slope is positive. -/
  m_pos : 0 < m
  /-- The operator is semilinear for rescaling the local coordinate. -/
  semilinear : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x
  /-- The inverse images of the ordered steps in the first quotient. -/
  stage : Fin (r + 1) → ProjectiveLattice R⟦X⟧ R⸨X⸩ M
  /-- The cyclic and graded conditions for some, equivalently every, parameter. -/
  flag : ∃ u v : ℤ, HasCyclicFlag p (coordinate R M) F m a u v t d
    (L.toSubmodule.restrictScalars R) (fun j ↦ (stage j).toSubmodule.restrictScalars R)

namespace CyclicEndFlag

variable (D : CyclicEndFlag p F m a t d L)

/-- Equality of coefficient submodules suffices to identify the projective flags. -/
theorem ext_of_restrictScalars_stage {E : CyclicEndFlag p F m a t d L}
    (h : ∀ j, (D.stage j).toSubmodule.restrictScalars R =
      (E.stage j).toSubmodule.restrictScalars R) : D = E := by
  apply CyclicEndFlag.ext
  exact funext fun j ↦ ProjectiveLattice.toSubmodule_injective
    (restrictScalars_injective R _ _ (h j))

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
  exact HasLatticeSlope.of_projectiveLattice_turn D.m_pos D.semilinear h.cyclic.turn

private theorem exists_lattice (k : ℤ) (j : Fin (r + 1)) :
    ∃ N : ProjectiveLattice R⟦X⟧ R⸨X⸩ M, ∀ u v : ℤ, (m : ℤ) * u + a * v = 1 →
      N.toSubmodule.restrictScalars R =
        (Z ^ u * F ^ v) ^ k • (D.stage j).toSubmodule.restrictScalars R := by
  obtain ⟨u, v, h⟩ := D.flag
  obtain ⟨N, he, _⟩ := h.existsUnique_lattice D.m_pos k j
  exact ⟨N, fun _ _ hb ↦ he.trans (h.parameter_eq hb k j).symm⟩

/-- The lattice at integral degree `k` and ordered step `j`. -/
def lattice (k : ℤ) (j : Fin (r + 1)) : ProjectiveLattice R⟦X⟧ R⸨X⸩ M :=
  (D.exists_lattice k j).choose

theorem restrictScalars_lattice (hb : (m : ℤ) * u + a * v = 1) (k : ℤ) (j : Fin (r + 1)) :
    (D.lattice k j).toSubmodule.restrictScalars R =
      T ^ k • (D.stage j).toSubmodule.restrictScalars R :=
  (D.exists_lattice k j).choose_spec u v hb

theorem mem_lattice_iff (hb : (m : ℤ) * u + a * v = 1) (k : ℤ) (j : Fin (r + 1)) {x : M} :
    x ∈ D.lattice k j ↔ (T ^ k)⁻¹ x ∈ D.stage j := by
  change x ∈ (D.lattice k j).toSubmodule.restrictScalars R ↔ _
  rw [D.restrictScalars_lattice hb]
  exact mem_pointwise_smul_iff_inv_smul_mem

@[simp] theorem lattice_zero (j : Fin (r + 1)) : D.lattice 0 j = D.stage j := by
  obtain ⟨_, _, h⟩ := D.flag
  apply ProjectiveLattice.toSubmodule_injective
  apply restrictScalars_injective R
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
  exact ProjectiveLattice.toSubmodule_injective (restrictScalars_injective R _ _ h.flag.last)

/-- Consecutive flags share their endpoint. -/
theorem lattice_first (k : ℤ) : D.lattice k 0 = D.lattice (k + 1) (Fin.last r) := by
  obtain ⟨_, _, h⟩ := D.flag
  have he := (D.shift h.cyclic.bezout k).flag.first
  rw [← mul_smul, ← zpow_one_add, add_comm 1 k] at he
  have hl := (D.shift h.cyclic.bezout (k + 1)).flag.last
  exact ProjectiveLattice.toSubmodule_injective
    (restrictScalars_injective R _ _ (he.trans hl.symm))

@[simp] theorem stage_first : D.stage 0 = D.lattice 1 (Fin.last r) := by
  simpa only [lattice_zero, zero_add] using D.lattice_first 0

/-- On a fixed ambient lattice the two endpoint stages are forced.
Only the interior stages need to be compared. -/
theorem ext_of_interior {D E : CyclicEndFlag p F m a t d L}
    (h : ∀ j, j ≠ 0 → j ≠ Fin.last r → D.stage j = E.stage j) : D = E := by
  apply CyclicEndFlag.ext
  funext j
  by_cases hlast : j = Fin.last r
  · rw [hlast, stage_last, stage_last]
  by_cases hzero : j = 0
  · obtain ⟨u, v, hc⟩ := D.flag
    rw [hzero, stage_first, stage_first]
    apply ProjectiveLattice.toSubmodule_injective
    apply restrictScalars_injective R
    rw [D.restrictScalars_lattice hc.cyclic.bezout, E.restrictScalars_lattice hc.cyclic.bezout,
      stage_last, stage_last]
  exact h j hzero hlast

theorem lattice_right_monotone (k : ℤ) : Monotone (D.lattice k) := by
  obtain ⟨_, _, h⟩ := D.flag
  exact fun _ _ hij ↦ (D.shift h.cyclic.bezout k).flag.monotone hij

/-- Increasing the degree shrinks every stage of the refinement. -/
theorem lattice_left_antitone (j : Fin (r + 1)) : Antitone fun k ↦ D.lattice k j := by
  apply antitone_int_of_succ_le
  intro k
  exact (D.lattice_right_monotone (k + 1) (Fin.le_last j)).trans
    ((D.lattice_first k).ge.trans (D.lattice_right_monotone k (Fin.zero_le j)))

/-- Each Laurent monomial translates the full projective lattice chain
by its weighted degree. In particular a full period is multiplication
by the coordinate, and the difference operator moves by `a` steps. -/
theorem translate_eq (k : ℤ) (l : Fin (r + 1)) (i j : ℤ) :
    (Z ^ i * F ^ j) • (D.lattice k l).toSubmodule.restrictScalars R =
      (D.lattice (k + (m * i + a * j)) l).toSubmodule.restrictScalars R := by
  obtain ⟨_, _, h⟩ := D.flag
  rw [D.restrictScalars_lattice h.cyclic.bezout, D.restrictScalars_lattice h.cyclic.bezout]
  exact MonomialFiber.ordered_smul_parameter (smulOfUnit_commute p Z) (smulOfUnit_commute p F)
    h.relation (smulOfUnit_smul p _) h.cyclic.bezout (h.turn l) i j k

/-- An integral number of periods translates a stage by the corresponding
signed power of the local parameter. -/
theorem lattice_add_mul_period (k i : ℤ) (j : Fin (r + 1)) :
    (D.lattice (k + m * i) j).toSubmodule = (unitX : R⸨X⸩ˣ) ^ i • (D.lattice k j).toSubmodule := by
  have he := D.translate_eq k j i 0
  rw [zpow_zero, mul_one, mul_zero, add_zero] at he
  rw [smul_restrictScalars_of_forall (coordinate R M ^ i) ((unitX : R⸨X⸩ˣ) ^ i)
    (coordinate_zpow_apply i)] at he
  exact restrictScalars_injective R _ _ he.symm

/-- One period on the projective chain multiplies each step by the
formal coordinate. -/
@[simp] theorem lattice_add_period (k : ℤ) (j : Fin (r + 1)) :
    (D.lattice (k + m) j).toSubmodule = (PowerSeries.X : R⟦X⟧) • (D.lattice k j).toSubmodule := by
  have he := D.lattice_add_mul_period k 1 j
  rw [mul_one, zpow_one] at he
  exact he.trans (units_smul_eq_smul_of_val_eq
    (val_unitX.trans PowerSeries.coe_X.symm) _)

section

open Set

variable {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N] [Module S⟦X⟧ N]
    [Module S⸨X⸩ N] [IsScalarTower S S⟦X⟧ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N]
    {p' : Sˣ} {F' : N ≃ₗ[S] N} {t' : Fin r → S} {d' : Fin r → ℕ}
    {L' : ProjectiveLattice S⟦X⟧ S⸨X⸩ N} (E : CyclicEndFlag p' F' m a t' d' L')

local notation "Z'" => coordinate S N

/-- Intertwining the two generators propagates membership tests from a
single flag to every translated lattice, in either direction. -/
theorem mapsTo_lattice_iff {b : M → N}
    (hZ : ∀ x, b ((unitX : R⸨X⸩ˣ) • x) = (unitX : S⸨X⸩ˣ) • b x)
    (hF : ∀ x, b (F x) = F' (b x))
    (k : ℤ) (j : Fin (r + 1)) :
    MapsTo b (D.lattice k j) (E.lattice k j) ↔ MapsTo b (D.stage j) (E.stage j) := by
  have := IsScalarTower.to₁₃₄ S S⟦X⟧ S⸨X⸩ N
  obtain ⟨u, v, h⟩ := D.flag
  have hc (x : M) : b (Z x) = Z' (b x) := by simpa only [coordinate_apply] using hZ x
  change MapsTo b ((D.lattice k j).toSubmodule.restrictScalars R)
    ((E.lattice k j).toSubmodule.restrictScalars S) ↔ _
  rw [mapsTo_iff_image_subset, D.restrictScalars_lattice h.cyclic.bezout,
    E.restrictScalars_lattice h.cyclic.bezout,
    image_parameter_zpow_smul (z' := Z') (F' := F') (f := b) h.relation
      h.cyclic.bezout (h.turn j) h.cyclic.bezout hc hF,
    coe_pointwise_smul, Set.smul_set_subset_smul_set_iff, mapsTo_iff_image_subset]
  rfl

end

/-- Each intermediate position can be tested at its own integral degree.
The two endpoints are forced by the initial lattice. -/
theorem ext_of_lattice_eq {E : CyclicEndFlag p F m a t d L}
    (h : ∀ j, j ≠ 0 → j ≠ Fin.last r → ∃ n, D.lattice n j = E.lattice n j) : D = E := by
  apply CyclicEndFlag.ext
  funext j
  by_cases hj : j = Fin.last r
  · rw [hj, stage_last, stage_last]
  by_cases h₀ : j = 0
  · obtain ⟨_, _, H⟩ := D.flag
    apply ProjectiveLattice.toSubmodule_injective
    apply restrictScalars_injective R
    rw [h₀, stage_first, stage_first, D.restrictScalars_lattice H.cyclic.bezout,
      E.restrictScalars_lattice H.cyclic.bezout, stage_last, stage_last]
  obtain ⟨n, he⟩ := h j h₀ hj
  exact le_antisymm
    ((D.mapsTo_lattice_iff E (b := id) (fun _ ↦ rfl) (fun _ ↦ rfl) n j).mp he.le)
    ((E.mapsTo_lattice_iff D (b := id) (fun _ ↦ rfl) (fun _ ↦ rfl) n j).mp he.ge)

variable (hm : 0 < m) (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x)
    (c : HasCyclicStep (coordinate R M) F m a u v (L.toSubmodule.restrictScalars R))
    (t : Fin r → R) (d : Fin r → ℕ)

/-- A projective lattice flag is equivalently a coefficient flag for any chosen
Bézout parameter. All of its lattices are recovered from their underlying submodules. -/
def stageEquiv (hb : (m : ℤ) * u + a * v = 1) :
    CyclicEndFlag p F m a t d L ≃ {C // HasCyclicFlag p Z F m a u v t d P C} :=
  Equiv.ofBijective (fun D ↦ ⟨_, D.hasCyclicFlag hb⟩) <| by
    constructor
    · intro D E he
      exact D.ext_of_restrictScalars_stage (congrFun (congrArg Subtype.val he))
    · rintro ⟨C, h⟩
      have ex (j) : ∃ N : ProjectiveLattice R⟦X⟧ R⸨X⸩ M, N.toSubmodule.restrictScalars R = C j := by
        simpa only [zpow_zero, one_smul] using (h.existsUnique_lattice hm 0 j).exists
      choose N hN using ex
      have e : (fun j ↦ (N j).toSubmodule.restrictScalars R) = C := funext hN
      exact ⟨⟨hm, hF, N, u, v, e.symm ▸ h⟩, Subtype.ext e⟩

@[simp] theorem stageEquiv_apply (hb : (m : ℤ) * u + a * v = 1)
    (D : CyclicEndFlag p F m a t d L) (j : Fin (r + 1)) :
    (stageEquiv hm hF t d hb D).val j = (D.stage j).toSubmodule.restrictScalars R := by rfl

@[simp] theorem stageEquiv_symm_apply (hb : (m : ℤ) * u + a * v = 1)
    (C : {C // HasCyclicFlag p Z F m a u v t d P C}) (j : Fin (r + 1)) :
    (((stageEquiv hm hF t d hb).symm C).stage j).toSubmodule.restrictScalars R = C.val j := by
  exact congrFun (congrArg Subtype.val ((stageEquiv hm hF t d hb).apply_symm_apply C)) j

local notation "κ" => (a - 1) * ((m : ℤ) - 1) / 2

/-- For any cyclic parameter, giving a projective lattice flag is
equivalent to giving the ordered scalar flag on the first quotient. -/
def quotientEquiv :
    CyclicEndFlag p F m a t d L ≃ {B // IsScalarFlag (c.quotientTurn (mul_coordinate hF))
      (fun i ↦ (↑(p ^ κ) : R) * t i) d ⊥ ⊤ B} :=
  (stageEquiv hm hF t d c.bezout).trans (c.scalarFlagEquiv (mul_coordinate hF) t d).symm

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
  rw [quotientEquiv, Equiv.symm_trans_apply, stageEquiv_symm_apply]
  exact c.scalarFlagEquiv_apply _ _ _ _ j

end CyclicEndFlag

end QPainleve.ToricQConnection
