/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Basic
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion

/-!
# Recovering the projective cyclic flag from a Laurent refinement

For a spanning expansion intertwining the two operators, a scalar flag on
any single graded piece is equivalent to the entire projective end flag.
At infinity, ambient degree `n` reads local degree `n + m`. In either chart
the corresponding complete lattices are the power series spans of the
images of the scalar flag.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule
open QPainleve.IntegralTorus LinearMap.GeneralLinearGroup

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {q : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    {W : Type*} [AddCommGroup W] [Module R W]

open Operators

variable {B : Operators q (Module.End R W)} {f : W →ₗ[R] M} {u v : ℤ}

local notation "z" => coordinate R M
local notation "P" => L.toSubmodule.restrictScalars R
local notation "T" => (z ^ u * F ^ v)

private theorem le_sup_range_of_span_eq_top {A : Operators q (Module.End R M)}
    (hf : f ∈ B.intertwiners A) (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hsp : span R⸨X⸩ (Set.range f) = ⊤) (b c : ℤ) :
    P ≤ (toLinearEquiv A.X ^ b * toLinearEquiv A.F ^ c) • P ⊔ f.range := by
  let e := toLinearEquiv A.X ^ b * toLinearEquiv A.F ^ c
  have he : e • f.range = f.range := by
    simpa only [zpow_one] using ordered_zpow_smul_range hf b c 1
  have h := LinearMap.range_sup_restrictScalars_eq_top_of_span_eq_top hz hsp L.span_eq_top
  rw [sup_comm, ← he, ← Submodule.smul_sup', h]
  exact le_top.trans ((Submodule.map_eq_top_iff (e := e)).mpr rfl).ge

variable (hm : 0 < m) (c : HasCyclicStep (coordinate R M) F m a u v
    (L.toSubmodule.restrictScalars R)) (hsp : span R⸨X⸩ (Set.range f) = ⊤)

section Zero

variable (hF : ∀ b : R⸨X⸩, ∀ x, F (b • x) = rescale q b • F x)
local notation "A" => ofRescale hF (zpow_one q)
variable (hf : f ∈ B.intertwiners (ofRescale hF (zpow_one q)))
    (t : Fin r → R) (d : Fin r → ℕ)

include hf in
private theorem zero_range : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f := by
  simpa only [one_mul, zpow_one] using unitX_zpow_smul_range_of_mem_intertwiners hf 1

/-- At zero the global and local degree indices coincide. A scalar refinement
at any degree suffices to reconstruct the projective flag. -/
def zeroEquiv (n : ℤ) : CyclicEndFlag q F m a t d L ≃
    {C // IsScalarFlag (B.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
      ((T ^ (n + 1) • P).comap f) ((T ^ n • P).comap f) C} := by
  have hc : HasCyclicStep (toLinearEquiv (A).X) (toLinearEquiv (A).F) m a u v P := by
    simpa only [toLinearEquiv_ofRescale_X, toLinearEquiv_ofRescale_F, zpow_one] using c
  let e := zeroExpansionEquiv t d hf hc
    (le_sup_range_of_span_eq_top hf (zero_range hF hf) hsp u v) n
  refine (stageEquiv hm hF t d c.bezout).trans
    ((Equiv.subtypeEquivRight ?_).trans (e.trans (Equiv.subtypeEquivRight ?_)))
  all_goals
    intro C
    simp only [toLinearEquiv_ofRescale_X, toLinearEquiv_ofRescale_F, zpow_one]

@[simp] theorem zeroEquiv_apply (n : ℤ) (D : CyclicEndFlag q F m a t d L) (j) :
    (zeroEquiv hm c hsp hF hf t d n D).val j = D.expansionStep f n j := by
  simp only [zeroEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    zeroExpansionEquiv_apply, stageEquiv_apply, toLinearEquiv_ofRescale_X,
    toLinearEquiv_ofRescale_F, zpow_one, expansionStep_eq_comap,
    D.restrictScalars_lattice c.bezout]

/-- The inverse equivalence at zero takes the power series span at the tested degree. -/
@[simp] theorem lattice_zeroEquiv_symm (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
      ((T ^ (n + 1) • P).comap f) ((T ^ n • P).comap f) C}) (j) :
    (((zeroEquiv hm c hsp hF hf t d n).symm C).lattice n j).toSubmodule =
      span R⟦X⟧ (f '' (C.val j : Set W)) := by
  let e := zeroEquiv hm c hsp hF hf t d n
  have he := (e.symm C).span_image_expansionStep (zero_range hF hf) hsp n j
  rw [← zeroEquiv_apply hm c hsp hF hf, show zeroEquiv hm c hsp hF hf t d n = e from rfl,
    e.apply_symm_apply] at he
  exact he.symm

end Zero

section Infinity

variable (hF : ∀ b : R⸨X⸩, ∀ x, F (b • x) = rescale q⁻¹ b • F x)

local notation "A" => ofRescale hF (Eq.trans (zpow_neg_one q⁻¹) (inv_inv q))
variable (hf : f ∈ B.intertwiners (ofRescale hF (Eq.trans (zpow_neg_one q⁻¹) (inv_inv q))))
    (t : Fin r → Rˣ) (d : Fin r → ℕ)

include hf in
private theorem infty_range : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f := by
  simpa only [neg_mul_neg, one_mul, zpow_one] using
    unitX_zpow_smul_range_of_mem_intertwiners hf (-1)

/-- At infinity the global degree `n` corresponds to local degree `n + m`.
This shift gives the same graded values as at zero, with the original labels. -/
def inftyEquiv (n : ℤ) : CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L ≃
    {C // IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
      ((T ^ (n + m + 1) • P).comap f) ((T ^ (n + m) • P).comap f) C} := by
  have hc : HasCyclicStep (toLinearEquiv (A).X)⁻¹ (toLinearEquiv (A).F) m a u v P := by
    simpa only [toLinearEquiv_ofRescale_X, toLinearEquiv_ofRescale_F, zpow_neg_one, inv_inv]
      using c
  have hd := le_sup_range_of_span_eq_top (L := L) hf (infty_range hF hf) hsp (-u) v
  rw [zpow_neg, ← inv_zpow] at hd
  let e := inftyExpansionEquiv t d hf hc hd n
  refine (stageEquiv hm hF _ d c.bezout).trans
    ((Equiv.subtypeEquivRight ?_).trans (e.trans (Equiv.subtypeEquivRight ?_)))
  all_goals
    intro C
    simp only [toLinearEquiv_ofRescale_X, toLinearEquiv_ofRescale_F, zpow_neg_one, inv_inv]

@[simp] theorem inftyEquiv_apply (n : ℤ)
    (D : CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L) (j) :
    (inftyEquiv hm c hsp hF hf t d n D).val j = D.expansionStep f (n + m) j := by
  simp only [inftyEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    inftyExpansionEquiv_apply, stageEquiv_apply, toLinearEquiv_ofRescale_X,
    toLinearEquiv_ofRescale_F, zpow_neg_one, inv_inv, expansionStep_eq_comap,
    D.restrictScalars_lattice c.bezout]

/-- At infinity the power series span recovers the shifted lattice. -/
@[simp↓] theorem lattice_inftyEquiv_symm (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
      ((T ^ (n + m + 1) • P).comap f) ((T ^ (n + m) • P).comap f) C}) (j) :
    (((inftyEquiv hm c hsp hF hf t d n).symm C).lattice (n + m) j).toSubmodule =
      span R⟦X⟧ (f '' (C.val j : Set W)) := by
  let e := inftyEquiv hm c hsp hF hf t d n
  have he := (e.symm C).span_image_expansionStep (infty_range hF hf) hsp (n + m) j
  rw [← inftyEquiv_apply hm c hsp hF hf, show inftyEquiv hm c hsp hF hf t d n = e from rfl,
    e.apply_symm_apply] at he
  exact he.symm

end Infinity

end QPainleve.ToricQConnection.CyclicEndFlag
