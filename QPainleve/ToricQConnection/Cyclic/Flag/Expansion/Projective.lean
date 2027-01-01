/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import QPainleve.RingTheory.Nakayama.Action
import TauCeti.RingTheory.PowerSeries.Jacobson

/-!
# Recovering a cyclic end flag from the torus

Fix the ambient projective lattice and its cyclic step. An equivariant
expansion hitting the first cyclic quotient identifies cyclic end flags with
ordered scalar flags at any chosen integer degree of the ray. At infinity
the degree on the formal chain is one period ahead of the ray degree.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule
open LinearEquiv LinearMap.GeneralLinearGroup QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection

variable {R W M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {m r : ℕ} {a : ℤ} {p : Rˣ} {F : M ≃ₗ[R] M}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

variable {q : Rˣ}

local notation "z" => coordinate R M

variable {u v : ℤ}

local notation "T" => (z ^ u * F ^ v)
local notation "P" => L.toSubmodule.restrictScalars R

namespace CyclicEndFlag

variable [AddCommGroup W] [Module R W] {B : Operators q (Module.End R W)} {f : W →ₗ[R] M}

local notation "Y" => toLinearEquiv B.F

local notation "X" => toLinearEquiv B.X

private theorem span_range_eq_top_of_step
    (c : HasCyclicStep z F m a u v P) (hF : F * z = smulOfUnit p * z * F)
    (hz : z • f.range = f.range) (hy : F • f.range = f.range)
    (hd : P ≤ T • P ⊔ f.range) : span R⸨X⸩ (Set.range f) = ⊤ := by
  let S := MulAction.stabilizer (M ≃ₗ[R] M) f.range
  have hs : T ∈ S := S.mul_mem (S.zpow_mem hz u) (S.zpow_mem hy v)
  have hp : T ^ m • P ≤ (Ring.jacobson R⟦X⟧ • L.toSubmodule).restrictScalars R := by
    rw [c.period (smulOfUnit_commute p z) (smulOfUnit_commute p F) hF (smulOfUnit_smul p _)]
    intro x hx
    rw [← SetLike.mem_coe, Submodule.coe_coordinate_smul] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change (unitX : R⸨X⸩ˣ) • y ∈ Ring.jacobson R⟦X⟧ • L.toSubmodule
    rw [Units.smul_def, val_unitX, ← PowerSeries.coe_X, ← LaurentSeries.coe_algebraMap,
      IsScalarTower.algebraMap_smul]
    exact smul_mem_smul (PowerSeries.mem_jacobson_iff.mpr (by simp)) hy
  have hl := L.fg.le_span_of_le_smul_sup hd (show T • f.range = f.range from hs).le hp
  have h := span_mono (R := R⸨X⸩) (SetLike.coe_subset_coe.mpr hl)
  rw [span_span_of_tower, L.span_eq_top, LinearMap.coe_range] at h
  exact top_unique h

section Zero

variable (t : Fin r → R) (d : Fin r → ℕ) (hm : 0 < m)
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale q c • F x)
    (c : HasCyclicStep (coordinate R M) F m a u v (L.toSubmodule.restrictScalars R))
    (hX : ∀ w, f (toLinearEquiv B.X • w) = (coordinate R M) • f w)
    (hY : ∀ w, f (toLinearEquiv B.F • w) = F • f w)
    (hd : L.toSubmodule.restrictScalars R ≤
      (coordinate R M ^ u * F ^ v) • L.toSubmodule.restrictScalars R ⊔ f.range)

/-- Scalar flags on any ray grade at zero classify projective cyclic
end flags on the given lattice. -/
def zeroEquiv (hm : 0 < m)
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale q c • F x)
    (c : HasCyclicStep z F m a u v P) (hX : ∀ w, f (X • w) = z • f w)
    (hY : ∀ w, f (Y • w) = F • f w) (hd : P ≤ T • P ⊔ f.range) (n : ℤ) :
    CyclicEndFlag q F m a t d L ≃
      {C // IsScalarFlag (B.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
        ((T ^ (n + 1) • P).comap f) ((T ^ n • P).comap f) C} := by
  let A := Operators.ofLinearEquivs (mul_coordinate hF)
  have hi : f ∈ B.intertwiners A := by
    rw [B.mem_intertwiners_iff, show A.X = ofLinearEquiv z from Operators.ofLinearEquivs_X _,
      show A.F = ofLinearEquiv F from Operators.ofLinearEquivs_F _]
    exact ⟨hY, hX⟩
  have hc : HasCyclicStep (toLinearEquiv A.X) (toLinearEquiv A.F) m a u v P := by
    simpa only [A, Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
      toLinearEquiv_ofLinearEquiv] using c
  have hl : P ≤ ((toLinearEquiv A.X) ^ u * toLinearEquiv A.F ^ v) • P ⊔ f.range := by
    simpa only [A, Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
      toLinearEquiv_ofLinearEquiv] using hd
  refine (stageEquiv (L := L) hm hF t d c.bezout).trans
    ((Equiv.subtypeEquivRight ?_).trans ((Operators.zeroExpansionEquiv t d hi hc hl n).trans
      (Equiv.subtypeEquivRight ?_)))
  all_goals
    intro C
    simp only [A, Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
      toLinearEquiv_ofLinearEquiv]

@[simp] theorem zeroEquiv_apply (n : ℤ)
    (D : CyclicEndFlag q F m a t d L) (j) :
    (zeroEquiv t d hm hF c hX hY hd n D).val j = D.expansionStep f n j := by
  rw [expansionStep_eq_comap, D.restrictScalars_lattice c.bezout,
    ← stageEquiv_apply hm hF _ _ c.bezout]
  simp only [zeroEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    Operators.zeroExpansionEquiv_apply, Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
    toLinearEquiv_ofLinearEquiv]

@[simp] theorem zeroEquiv_symm_apply (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
        ((T ^ (n + 1) • P).comap f) ((T ^ n • P).comap f) C}) (j) :
    (((zeroEquiv t d hm hF c hX hY hd n).symm C).stage j).toSubmodule.restrictScalars R =
      T ^ (-n) • (T ^ (n + 1) • P ⊔ (C.val j).map f) := by
  simp only [zeroEquiv, Equiv.symm_trans_apply, stageEquiv_symm_apply,
    Equiv.subtypeEquivRight_symm_apply,
    Operators.zeroExpansionEquiv_symm_apply,
    Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F, toLinearEquiv_ofLinearEquiv]

/-- Recover the translated lattice by spanning the corresponding torus step. -/
@[simp↓] theorem lattice_zeroEquiv_symm (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
        ((T ^ (n + 1) • P).comap f) ((T ^ n • P).comap f) C}) (j) :
    (((zeroEquiv t d hm hF c hX hY hd n).symm C).lattice n j).toSubmodule =
      span R⟦X⟧ (f '' (C.val j : Set W)) := by
  have hz := (toLinearEquiv B.X).map_range_of_intertwine z f f hX
  have hf := span_range_eq_top_of_step c (mul_coordinate hF) hz
    ((toLinearEquiv B.F).map_range_of_intertwine F f f hY) hd
  exact lattice_symm_of_expansionStep (f.coordinate_smul_range_eq_iff.mp hz) hf n
    (zeroEquiv t d hm hF c hX hY hd n)
    (fun D ↦ funext (zeroEquiv_apply t d hm hF c hX hY hd n D)) C j

variable {t d}

/-- The ordered scalar flag on the positive ray is intrinsic.
No choice of degree-one parameter appears in the statement. -/
theorem isScalarFlag_zero_expansionStep (D : CyclicEndFlag q F m a t d L)
    (hX : ∀ w, f (X • w) = z • f w) (hY : ∀ w, f (Y • w) = F • f w)
    (hd : P ≤ (D.stage 0).toSubmodule.restrictScalars R ⊔ f.range) (n : ℤ) :
    IsScalarFlag (B.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
      (D.expansionStep f (n + 1) (Fin.last r)) (D.expansionStep f n (Fin.last r))
      (D.expansionStep f n) := by
  obtain ⟨u, v, h⟩ := D.flag
  rw [h.flag.first] at hd
  have he := funext (zeroEquiv_apply t d D.m_pos D.semilinear h.cyclic hX hY hd n D)
  have hc := (zeroEquiv t d D.m_pos D.semilinear h.cyclic hX hY hd n D).property
  rw [he] at hc
  rw [expansionStep_eq_comap, expansionStep_eq_comap,
    D.restrictScalars_lattice h.cyclic.bezout, D.restrictScalars_lattice h.cyclic.bezout,
    stage_last]
  exact hc

end Zero

section Infinity

variable (t : Fin r → Rˣ) (d : Fin r → ℕ) (hm : 0 < m)
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale q⁻¹ c • F x)
    (c : HasCyclicStep (coordinate R M) F m a u v (L.toSubmodule.restrictScalars R))
    (hX : ∀ w, f (toLinearEquiv B.X • w) = (coordinate R M)⁻¹ • f w)
    (hY : ∀ w, f (toLinearEquiv B.F • w) = F • f w)
    (hd : L.toSubmodule.restrictScalars R ≤
      (coordinate R M ^ u * F ^ v) • L.toSubmodule.restrictScalars R ⊔ f.range)

/-- The negative ray starts at the lattice multiplied by the inverse global
coordinate. Its normalized boundary values are read in the original order. -/
def inftyEquiv (hm : 0 < m)
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale q⁻¹ c • F x)
    (c : HasCyclicStep z F m a u v P) (hX : ∀ w, f (X • w) = z⁻¹ • f w)
    (hY : ∀ w, f (Y • w) = F • f w) (hd : P ≤ T • P ⊔ f.range) (n : ℤ) :
    CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L ≃
      {C // IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
        ((T ^ (n + m + 1) • P).comap f) ((T ^ (n + m) • P).comap f) C} := by
  let A := Operators.ofLinearEquivs (LinearEquiv.mul_inv_of_mul_eq_smulOfUnit (mul_coordinate hF))
  have hi : f ∈ B.intertwiners A := by
    rw [B.mem_intertwiners_iff, show A.X = ofLinearEquiv z⁻¹ from Operators.ofLinearEquivs_X _,
      show A.F = ofLinearEquiv F from Operators.ofLinearEquivs_F _]
    exact ⟨hY, hX⟩
  have hc : HasCyclicStep (toLinearEquiv A.X)⁻¹ (toLinearEquiv A.F) m a u v P := by
    simpa only [A, Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
      toLinearEquiv_ofLinearEquiv, inv_inv] using c
  have hl : P ≤ ((toLinearEquiv A.X)⁻¹ ^ u * toLinearEquiv A.F ^ v) • P ⊔ f.range := by
    simpa only [A, Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
      toLinearEquiv_ofLinearEquiv, inv_inv] using hd
  refine (stageEquiv (L := L) hm hF (fun i ↦ ↑(t i)⁻¹) d c.bezout).trans
    ((Equiv.subtypeEquivRight ?_).trans ((Operators.inftyExpansionEquiv t d hi hc hl n).trans
      (Equiv.subtypeEquivRight ?_)))
  all_goals
    intro C
    simp only [A, Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
      toLinearEquiv_ofLinearEquiv, inv_inv]

@[simp] theorem inftyEquiv_apply (n : ℤ)
    (D : CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L) (j) :
    (inftyEquiv t d hm hF c hX hY hd n D).val j = D.expansionStep f (n + m) j := by
  rw [expansionStep_eq_comap, D.restrictScalars_lattice c.bezout,
    ← stageEquiv_apply hm hF _ _ c.bezout]
  simp only [inftyEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    Operators.inftyExpansionEquiv_apply, Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
    toLinearEquiv_ofLinearEquiv, inv_inv]

@[simp] theorem inftyEquiv_symm_apply (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
        ((T ^ (n + m + 1) • P).comap f) ((T ^ (n + m) • P).comap f) C}) (j) :
    (((inftyEquiv t d hm hF c hX hY hd n).symm C).stage j).toSubmodule.restrictScalars R =
      T ^ (-(n + m)) • (T ^ (n + m + 1) • P ⊔ (C.val j).map f) := by
  simp only [inftyEquiv, Equiv.symm_trans_apply, stageEquiv_symm_apply,
    Equiv.subtypeEquivRight_symm_apply,
    Operators.inftyExpansionEquiv_symm_apply,
    Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F, toLinearEquiv_ofLinearEquiv, inv_inv]

/-- Recover the translated lattice by spanning the corresponding torus step. -/
@[simp↓] theorem lattice_inftyEquiv_symm (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
        ((T ^ (n + m + 1) • P).comap f) ((T ^ (n + m) • P).comap f) C}) (j) :
    (((inftyEquiv t d hm hF c hX hY hd n).symm C).lattice (n + m) j).toSubmodule =
      span R⟦X⟧ (f '' (C.val j : Set W)) := by
  have hz := (inv_smul_eq_iff.mp (show z⁻¹ • f.range = f.range from
      (toLinearEquiv B.X).map_range_of_intertwine z⁻¹ f f hX)).symm
  have hf := span_range_eq_top_of_step c (mul_coordinate hF) hz
    ((toLinearEquiv B.F).map_range_of_intertwine F f f hY) hd
  exact lattice_symm_of_expansionStep (f.coordinate_smul_range_eq_iff.mp hz) hf (n + m)
    (inftyEquiv t d hm hF c hX hY hd n)
    (fun D ↦ funext (inftyEquiv_apply t d hm hF c hX hY hd n D)) C j

variable {t d}

/-- The ordered scalar flag on the negative ray is intrinsic.
No choice of degree-one parameter appears in the statement. -/
theorem isScalarFlag_infty_expansionStep (D : CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L)
    (hX : ∀ w, f (X • w) = z⁻¹ • f w) (hY : ∀ w, f (Y • w) = F • f w)
    (hd : P ≤ (D.stage 0).toSubmodule.restrictScalars R ⊔ f.range) (n : ℤ) :
    IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
      (D.expansionStep f (n + 1 + m) (Fin.last r)) (D.expansionStep f (n + m) (Fin.last r))
      (D.expansionStep f (n + m)) := by
  obtain ⟨u, v, h⟩ := D.flag
  rw [h.flag.first] at hd
  have he := funext (inftyEquiv_apply t d D.m_pos D.semilinear h.cyclic hX hY hd n D)
  have hc := (inftyEquiv t d D.m_pos D.semilinear h.cyclic hX hY hd n D).property
  rw [he] at hc
  rw [add_right_comm n 1 (m : ℤ), expansionStep_eq_comap, expansionStep_eq_comap,
    D.restrictScalars_lattice h.cyclic.bezout, D.restrictScalars_lattice h.cyclic.bezout,
    stage_last]
  exact hc

end Infinity

end CyclicEndFlag

end QPainleve.ToricQConnection
