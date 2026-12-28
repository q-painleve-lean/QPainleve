/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Basic
import QPainleve.Algebra.Group.OrderedMonomial.Normalization
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rescale

/-! # Changes of coordinates on the cyclic flag -/

public section

open scoped Pointwise
open MonomialFiber LinearEquiv Submodule

namespace QPainleve.ToricQConnection

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

namespace HasCyclicFlag

variable {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : Submodule R M} {C : Fin (r + 1) → Submodule R M}
    (h : HasCyclicFlag p z F m a u v t d L C)

local notation "G" => z ^ (-a) * F ^ (m : ℤ)
local notation "T" => z ^ u * F ^ v
local notation "κ" => (a - 1) * ((m : ℤ) - 1) / 2

include h

/-- Under a change of complement the turn acquires the same factor as
the normalized list of scalar values. The intermediate steps stay fixed. -/
theorem shear (k : ℤ) :
    HasCyclicFlag p z (z ^ k * F) m (a + k * m) (u - k * v) v t d L C := by
  have hz := smulOfUnit_commute p z
  have hf := smulOfUnit_commute p F
  have hp := smulOfUnit_smul p L
  refine ⟨?_, h.cyclic.shear hz hf h.relation hp k, ?_⟩
  · rw [mul_assoc, h.relation, ← mul_assoc, ← mul_assoc, (hz.zpow_right k).symm.eq,
      mul_assoc (smulOfUnit p) (z ^ k) z, (Commute.refl z |>.zpow_left k).eq, ← mul_assoc,
      mul_assoc (smulOfUnit p * z)]
  · have e := ordered_shear_zpow_smul hz hf h.relation hp u v k 1
    rw [zpow_one, zpow_one] at e
    rw [e, neg_add, ← sub_eq_add_neg, ordered_shear hz hf h.relation, turn_exponent_shear,
      add_comm κ, zpow_add, smulOfUnit_zpow]
    simpa only [Units.val_mul, mul_assoc] using!
      h.flag.smul (↑(p ^ (k * ((m : ℤ) * (m - 1 : ℤ) / 2))) : R)

/-- Independent rescalings of the two operators multiply the boundary
values by the character of the turn, with the same intermediate steps. -/
theorem rescale (b c : Rˣ) :
    HasCyclicFlag p (smulOfUnit b * z) (smulOfUnit c * F) m a u v
      (fun i ↦ (↑(b ^ (-a) * c ^ (m : ℤ)) : R) * t i) d L C := by
  have hs := (hasCyclicStep_rescale_iff (smulOfUnit_commute b z) (smulOfUnit_commute b F)
    (smulOfUnit_commute c z) (smulOfUnit_commute c F)
    (smulOfUnit_smul b L) (smulOfUnit_smul c L)).mpr h.cyclic
  refine ⟨?_, hs, ?_⟩
  · ext x
    have H := DFunLike.congr_fun h.relation x
    change F (z x) = (p : R) • z (F x) at H
    change (c : R) • F ((b : R) • z x) = (p : R) • (b : R) • z ((c : R) • F x)
    rw [F.map_smul, z.map_smul, H, smul_comm (c : R), smul_comm (c : R),
      smul_comm (b : R) (p : R)]
  · rw [smulOfUnit_ordered b c z F u v, mul_smul, smulOfUnit_smul, smulOfUnit_ordered]
    have h' := h.flag.smul (↑(b ^ (-a) * c ^ (m : ℤ)) : R)
    simp only [mul_left_comm (↑(b ^ (-a) * c ^ (m : ℤ)) : R) (↑(p ^ κ) : R)] at h'
    exact h'

omit h

/-- Shearing by any integer preserves and reflects the specified end type. -/
theorem shear_iff (k : ℤ) :
    HasCyclicFlag p z (z ^ k * F) m (a + k * m) (u - k * v) v t d L C ↔
      HasCyclicFlag p z F m a u v t d L C := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.shear k⟩
  simpa only [← mul_assoc, zpow_neg, inv_mul_cancel, one_mul, neg_mul, ← sub_eq_add_neg,
    add_sub_cancel_right, sub_neg_eq_add, sub_add_cancel] using H.shear (-k)

/-- A change of frame preserves and reflects the end type with the
corresponding change of boundary values. -/
theorem rescale_iff (b c : Rˣ) :
    HasCyclicFlag p (smulOfUnit b * z) (smulOfUnit c * F) m a u v
      (fun i ↦ (↑(b ^ (-a) * c ^ (m : ℤ)) : R) * t i) d L C ↔
      HasCyclicFlag p z F m a u v t d L C := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.rescale b c⟩
  have hc : b⁻¹ ^ (-a) * c⁻¹ ^ (m : ℤ) = (b ^ (-a) * c ^ (m : ℤ))⁻¹ := by
    rw [inv_zpow, inv_zpow, mul_inv]
  simpa only [← mul_assoc, ← smulOfUnit_mul, inv_mul_cancel, smulOfUnit_one, one_mul, hc,
    Units.inv_mul] using H.rescale b⁻¹ c⁻¹

end HasCyclicFlag

end QPainleve.ToricQConnection
