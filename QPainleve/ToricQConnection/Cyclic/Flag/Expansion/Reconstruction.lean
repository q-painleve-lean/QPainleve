/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Ray.Step
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Basic
public import TauCeti.Algebra.Module.Equiv.Basic
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion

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

local instance : IsScalarTower R R⸨X⸩ M := .to₁₃₄ R R⟦X⟧ R⸨X⸩ M

variable {q : Rˣ}

local notation "z" => coordinate R M

variable {u v : ℤ}

local notation "T" => (z ^ u * F ^ v)
local notation "P" => L.toSubmodule.restrictScalars R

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
  rw [mem_pointwise_smul_iff_inv_smul_mem]
  exact mem_top

end

namespace CyclicEndFlag

variable [AddCommGroup W] [Module R W] {B : Operators q (Module.End R W)} {f : W →ₗ[R] M}

local notation "Y" => toLinearEquiv B.F

private theorem inv_relation (h : F * z = smulOfUnit q⁻¹ * z * F) :
    F * z⁻¹ = smulOfUnit q * z⁻¹ * F := by
  have he := (Operators.ofLinearEquivs h).F_mul_inv_X
  simpa only [Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
    toLinearEquiv_ofLinearEquiv, inv_inv] using he

local notation "X" => toLinearEquiv B.X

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
def zeroRayEquiv (hm : 0 < m)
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

@[simp] theorem zeroRayEquiv_apply (n : ℤ)
    (D : CyclicEndFlag q F m a t d L) (j) :
    (zeroRayEquiv t d hm hF c hX hY hd n D).val j = D.rayStep f n j := by
  rw [rayStep_def, D.restrictScalars_lattice c.bezout, ← stageEquiv_apply hm hF _ _ c.bezout]
  simp only [zeroRayEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    Operators.zeroExpansionEquiv_apply, Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
    toLinearEquiv_ofLinearEquiv]

@[simp] theorem zeroRayEquiv_symm_apply (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
        ((T ^ (n + 1) • P).comap f) ((T ^ n • P).comap f) C}) (j) :
    (((zeroRayEquiv t d hm hF c hX hY hd n).symm C).stage j).toSubmodule.restrictScalars R =
      T ^ (-n) • (T ^ (n + 1) • P ⊔ (C.val j).map f) := by
  simp only [zeroRayEquiv, Equiv.symm_trans_apply, stageEquiv_symm_apply,
    Equiv.subtypeEquivRight_symm_apply,
    Operators.zeroExpansionEquiv_symm_apply,
    Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F, toLinearEquiv_ofLinearEquiv]

/-- Recover the translated lattice by spanning the corresponding torus step. -/
theorem lattice_zeroRayEquiv_symm (hf : span R⸨X⸩ (Set.range f) = ⊤) (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
        ((T ^ (n + 1) • P).comap f) ((T ^ n • P).comap f) C}) (j) :
    let hz := (toLinearEquiv B.X).map_range_of_intertwine z f f hX
    let hd : P ≤ T • P ⊔ f.range :=
      le_top.trans (c.step_sup_range_eq_top hm (mul_coordinate hF) L.span_eq_top hz hf).ge
    (((zeroRayEquiv t d hm hF c hX hY hd n).symm C).lattice n j).toSubmodule =
      span R⟦X⟧ (f '' (C.val j : Set W)) := by
  intro hz hd
  rw [← span_image_rayStep _ (f.coordinate_smul_range_eq_iff.mp hz) hf,
    ← zeroRayEquiv_apply t d hm hF c hX hY hd, Equiv.apply_symm_apply]

variable {t d}

/-- The ordered scalar flag on the positive ray is intrinsic.
No choice of degree-one parameter appears in the statement. -/
theorem isScalarFlag_zero_rayStep (D : CyclicEndFlag q F m a t d L)
    (hX : ∀ w, f (X • w) = z • f w) (hY : ∀ w, f (Y • w) = F • f w)
    (hd : P ≤ (D.stage 0).toSubmodule.restrictScalars R ⊔ f.range) (n : ℤ) :
    IsScalarFlag (B.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
      (D.rayStep f (n + 1) (Fin.last r)) (D.rayStep f n (Fin.last r))
      (D.rayStep f n) := by
  obtain ⟨u, v, h⟩ := D.flag
  rw [h.flag.first] at hd
  have he := funext (zeroRayEquiv_apply t d D.m_pos D.semilinear h.cyclic hX hY hd n D)
  have hc := (zeroRayEquiv t d D.m_pos D.semilinear h.cyclic hX hY hd n D).property
  rw [he] at hc
  rw [rayStep_def, rayStep_def,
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
def inftyRayEquiv (hm : 0 < m)
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale q⁻¹ c • F x)
    (c : HasCyclicStep z F m a u v P) (hX : ∀ w, f (X • w) = z⁻¹ • f w)
    (hY : ∀ w, f (Y • w) = F • f w) (hd : P ≤ T • P ⊔ f.range) (n : ℤ) :
    CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L ≃
      {C // IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
        ((T ^ (n + m + 1) • P).comap f) ((T ^ (n + m) • P).comap f) C} := by
  let A := Operators.ofLinearEquivs (inv_relation (mul_coordinate hF))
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

@[simp] theorem inftyRayEquiv_apply (n : ℤ)
    (D : CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L) (j) :
    (inftyRayEquiv t d hm hF c hX hY hd n D).val j = D.rayStep f (n + m) j := by
  rw [rayStep_def, D.restrictScalars_lattice c.bezout, ← stageEquiv_apply hm hF _ _ c.bezout]
  simp only [inftyRayEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    Operators.inftyExpansionEquiv_apply, Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
    toLinearEquiv_ofLinearEquiv, inv_inv]

@[simp] theorem inftyRayEquiv_symm_apply (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
        ((T ^ (n + m + 1) • P).comap f) ((T ^ (n + m) • P).comap f) C}) (j) :
    (((inftyRayEquiv t d hm hF c hX hY hd n).symm C).stage j).toSubmodule.restrictScalars R =
      T ^ (-(n + m)) • (T ^ (n + m + 1) • P ⊔ (C.val j).map f) := by
  simp only [inftyRayEquiv, Equiv.symm_trans_apply, stageEquiv_symm_apply,
    Equiv.subtypeEquivRight_symm_apply,
    Operators.inftyExpansionEquiv_symm_apply,
    Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F, toLinearEquiv_ofLinearEquiv, inv_inv]

/-- Recover the translated lattice by spanning the corresponding torus step. -/
theorem lattice_inftyRayEquiv_symm (hf : span R⸨X⸩ (Set.range f) = ⊤) (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
        ((T ^ (n + m + 1) • P).comap f) ((T ^ (n + m) • P).comap f) C}) (j) :
    let hz := (inv_smul_eq_iff.mp (show z⁻¹ • f.range = f.range from
      (toLinearEquiv B.X).map_range_of_intertwine z⁻¹ f f hX)).symm
    let hd : P ≤ T • P ⊔ f.range :=
      le_top.trans (c.step_sup_range_eq_top hm (mul_coordinate hF) L.span_eq_top hz hf).ge
    (((inftyRayEquiv t d hm hF c hX hY hd n).symm C).lattice (n + m) j).toSubmodule =
      span R⟦X⟧ (f '' (C.val j : Set W)) := by
  intro hz hd
  rw [← span_image_rayStep _ (f.coordinate_smul_range_eq_iff.mp hz) hf,
    ← inftyRayEquiv_apply t d hm hF c hX hY hd, Equiv.apply_symm_apply]

variable {t d}

/-- The ordered scalar flag on the negative ray is intrinsic.
No choice of degree-one parameter appears in the statement. -/
theorem isScalarFlag_infty_rayStep (D : CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L)
    (hX : ∀ w, f (X • w) = z⁻¹ • f w) (hY : ∀ w, f (Y • w) = F • f w)
    (hd : P ≤ (D.stage 0).toSubmodule.restrictScalars R ⊔ f.range) (n : ℤ) :
    IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
      (D.rayStep f (n + 1 + m) (Fin.last r)) (D.rayStep f (n + m) (Fin.last r))
      (D.rayStep f (n + m)) := by
  obtain ⟨u, v, h⟩ := D.flag
  rw [h.flag.first] at hd
  have he := funext (inftyRayEquiv_apply t d D.m_pos D.semilinear h.cyclic hX hY hd n D)
  have hc := (inftyRayEquiv t d D.m_pos D.semilinear h.cyclic hX hY hd n D).property
  rw [he] at hc
  rw [add_right_comm n 1 (m : ℤ), rayStep_def, rayStep_def,
    D.restrictScalars_lattice h.cyclic.bezout, D.restrictScalars_lattice h.cyclic.bezout,
    stage_last]
  exact hc

end Infinity

end CyclicEndFlag

end QPainleve.ToricQConnection
