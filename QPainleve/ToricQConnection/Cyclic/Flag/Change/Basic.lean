/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Basic
import QPainleve.ToricQConnection.Cyclic.Flag.Coordinates
import QPainleve.ToricQConnection.Cyclic.Flag.Transport
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.Algebra.Module.Submodule.Pointwise

/-!
# Changing the complement and the frame at a cyclic end

The convention is to shear the source operator first, then compare it
with the rescaled target operator. In particular the character of the
turn uses the *target* numerator. The second shear in a composite sees
the first coordinate rescaling.
-/

public section

open scoped Pointwise
open MonomialFiber LinearEquiv Submodule

namespace QPainleve.ToricQConnection

section

variable {R M N U : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid U] [Module R U] {r : ℕ}

/-- A change of cyclic end coordinates over the coefficient ring. Here
`k` is the exponent in the local coordinate (the signed shear at infinity).
The labels are the local values, before multiplication by the normalizing
power of the commutation scalar. No Bézout solution is specified. -/
structure IsCyclicCoordinateChange (e : M ≃ₗ[R] N) (k : ℤ) (b c : Rˣ)
    (z F : M ≃ₗ[R] M) (z' F' : N ≃ₗ[R] N) (m : ℕ) (a a' : ℤ)
    (t t' : Fin r → R) (L : Submodule R M) (L' : Submodule R N) : Prop where
  /-- The local coordinate changes by the first unit. -/
  coord : ∀ x, e (z x) = (b : R) • z' (e x)
  /-- The sheared difference operator changes by the second unit. -/
  shift : ∀ x, e ((z ^ k * F) x) = (c : R) • F' (e x)
  /-- Numerator of the transformed slope. -/
  numerator : a' = a + k * m
  /-- The ordered labels transform by the character of the turn. -/
  label : ∀ i, t i = (↑(b ^ (-a') * c ^ (m : ℤ)) : R) * t' i
  /-- The leading lattice is carried onto the new leading lattice. -/
  lattice : L.map e.toLinearMap = L'

namespace IsCyclicCoordinateChange

variable {z F : M ≃ₗ[R] M} {z' F' : N ≃ₗ[R] N} {z'' F'' : U ≃ₗ[R] U}
    {m : ℕ} {a a' a'' k k' : ℤ} {b c b' c' : Rˣ} {e : M ≃ₗ[R] N} {f : N ≃ₗ[R] U}
    {t t' t'' : Fin r → R} {L : Submodule R M} {L' : Submodule R N} {L'' : Submodule R U}
    (h : IsCyclicCoordinateChange e k b c z F z' F' m a a' t t' L L')

/-- Changing only the complement preserves the initial lattice and labels. -/
theorem shear (k : ℤ) :
    IsCyclicCoordinateChange (LinearEquiv.refl R M) k 1 1 z F z (z ^ k * F)
      m a (a + k * m) t t L L := by
  constructor <;> simp

/-- Trivial change of coordinates. -/
theorem refl : IsCyclicCoordinateChange (LinearEquiv.refl R M) 0 1 1 z F z F m a a t t L L := by
  simpa using (shear (z := z) (F := F) (m := m) (a := a) (t := t) (L := L) 0)

/-- Formula for the image of any integral power of the local coordinate. -/
theorem coord_zpow {e : M → N} (hc : ∀ x, e (z x) = (b : R) • z' (e x))
    (i : ℤ) (x : M) :
    e ((z ^ i) x) = (↑(b ^ i) : R) • (z' ^ i) (e x) := by
  have H : ∀ x, e (z • x) = (smulOfUnit b * z') • e x := hc
  have E := TauCeti.apply_zpow_smul H i x
  rw [(smulOfUnit_commute b z').mul_zpow, smulOfUnit_zpow] at E
  exact E

include h

/-- Composition includes the factor `b ^ k'` from shearing in the rescaled
coordinate. This same correction makes the two label changes telescope. -/
theorem trans (g : IsCyclicCoordinateChange f k' b' c' z' F' z'' F'' m a' a'' t' t'' L' L'') :
    IsCyclicCoordinateChange (e.trans f) (k + k') (b * b') (b ^ k' * c * c')
      z F z'' F'' m a a'' t t'' L L'' := by
  constructor
  · intro x
    rw [trans_apply, h.coord, f.map_smul, g.coord, Units.val_mul, mul_smul, trans_apply]
  · intro x
    rw [add_comm, zpow_add, mul_assoc, trans_apply, trans_apply]
    change f (e ((z ^ k') ((z ^ k * F) x))) = _
    rw [coord_zpow h.coord, h.shift, (z' ^ k').map_smul, f.map_smul, f.map_smul,
      show f ((z' ^ k') (F' (e x))) = (c' : R) • F'' (f (e x)) from g.shift (e x),
      Units.val_mul, Units.val_mul, mul_smul, mul_smul]
  · rw [g.numerator, h.numerator, add_mul, add_assoc]
  · intro i
    have H : (b * b') ^ (-a'') * (b ^ k' * c * c') ^ (m : ℤ) =
        b ^ (-a') * c ^ (m : ℤ) * (b' ^ (-a'') * c' ^ (m : ℤ)) := by
      rw [mul_zpow, mul_zpow, mul_zpow, ← zpow_mul,
        show -a' = -a'' + k' * m by rw [g.numerator]; abel, zpow_add]
      ac_rfl
    rw [H, Units.val_mul, mul_assoc, ← g.label, ← h.label]
  · rw [LinearEquiv.coe_trans, Submodule.map_comp, h.lattice, g.lattice]

/-- Reversing the change also reverses the order of rescaling and shearing.
Writing it in source-shear convention accounts for the factor `b ^ k`. -/
theorem symm :
    IsCyclicCoordinateChange e.symm (-k) b⁻¹ (b ^ k * c⁻¹) z' F' z F m a' a t' t L' L := by
  constructor
  · intro y
    rw [LinearEquiv.symm_apply_eq, e.map_smul, h.coord, e.apply_symm_apply,
      ← mul_smul, Units.inv_mul, one_smul]
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearEquiv.symm_apply_eq, e.symm_apply_apply, e.map_smul]
    have H := h.shift x
    change e ((z ^ k) (F x)) = _ at H
    rw [coord_zpow h.coord] at H
    have E := congrArg (z' ^ (-k)) H
    rw [(z' ^ (-k)).map_smul, (z' ^ (-k)).map_smul, zpow_neg] at E
    change (↑(b ^ k) : R) • (z' ^ k).symm ((z' ^ k) (e (F x))) = _ at E
    rw [LinearEquiv.symm_apply_apply] at E
    rw [mul_comm (b ^ k), Units.val_mul, mul_smul, E, ← mul_smul, Units.inv_mul, one_smul,
      zpow_neg]
    rfl
  · rw [h.numerator, neg_mul, ← sub_eq_add_neg, add_sub_cancel_right]
  · intro i
    have H : b⁻¹ ^ (-a) * (b ^ k * c⁻¹) ^ (m : ℤ) =
        (b ^ (-a') * c ^ (m : ℤ))⁻¹ := by
      rw [mul_zpow, ← zpow_mul, inv_zpow, inv_zpow, mul_inv, ← zpow_neg, ← zpow_neg,
        ← mul_assoc, ← zpow_add, neg_neg, ← zpow_neg, neg_neg, h.numerator]
    rw [H, h.label, Units.inv_mul_cancel_left]
  · rw [← h.lattice, ← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]

omit h

variable {p : Rˣ}

/-- The transported parameter acts on every submodule as the image of the
old parameter, including all negative translates. Only the commutation
relation on the source is needed. -/
theorem map_parameter_zpow_smul {e : M →ₗ[R] N}
    (hc : ∀ x, e (z x) = (b : R) • z' (e x))
    (hs : ∀ x, e ((z ^ k * F) x) = (c : R) • F' (e x))
    (hF : F * z = smulOfUnit p * z * F)
    (P : Submodule R M) (u v n : ℤ) :
    ((z ^ u * F ^ v) ^ n • P).map e =
      (z' ^ (u - k * v) * F' ^ v) ^ n • P.map e := by
  rw [← ordered_shear_zpow_smul (smulOfUnit_commute p z) (smulOfUnit_commute p F)
    hF (smulOfUnit_smul p P) u v k n,
    ← ordered_rescale_zpow_smul (smulOfUnit_commute b z') (smulOfUnit_commute b F')
      (smulOfUnit_commute c z') (smulOfUnit_commute c F')
      (smulOfUnit_smul b _) (smulOfUnit_smul c _) (u - k * v) v n]
  have E := MulAction.apply_ordered_smul (f := e) (z := z) (F := z ^ k * F)
    (z' := smulOfUnit b * z') (F' := smulOfUnit c * F') hc hs (u - k * v) v
  exact (Submodule.smul_map_restrictScalars_of_forall (S := R) e _ _
    (fun x ↦ (TauCeti.apply_zpow_smul E n x).symm) P).symm

end IsCyclicCoordinateChange

end

namespace IsCyclicCoordinateChange

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {r : ℕ} {z F : M ≃ₗ[R] M} {z' F' : N ≃ₗ[R] N}
    {m : ℕ} {a a' k : ℤ} {b c : Rˣ} {e : M ≃ₗ[R] N}
    {t t' : Fin r → R} {L : Submodule R M} {L' : Submodule R N}
    (h : IsCyclicCoordinateChange e k b c z F z' F' m a a' t t' L L')

include h

variable {p : Rˣ} {u v : ℤ} {d : Fin r → ℕ} {C : Fin (r + 1) → Submodule R M}

/-- A change of coordinates preserves and reflects the ordered cyclic
condition in the corresponding Bézout parameters. -/
theorem hasCyclicFlag_map_iff :
    HasCyclicFlag p z' F' m a' (u - k * v) v t' d L' (fun j ↦ (C j).map e.toLinearMap) ↔
      HasCyclicFlag p z F m a u v t d L C := by
  rw [← HasCyclicFlag.rescale_iff b c, ← h.lattice, ← funext h.label,
    HasCyclicFlag.map_iff (z := z) (F := z ^ k * F) e h.coord h.shift, h.numerator,
    HasCyclicFlag.shear_iff]

/-- Invariance without a choice of parameter. -/
theorem exists_hasCyclicFlag_map_iff :
    (∃ i j : ℤ, HasCyclicFlag p z' F' m a' i j t' d L' (fun l ↦ (C l).map e.toLinearMap)) ↔
      ∃ u v : ℤ, HasCyclicFlag p z F m a u v t d L C := by
  constructor
  · rintro ⟨i, j, H⟩
    exact ⟨i + k * j, j, h.hasCyclicFlag_map_iff.mp (by simpa using H)⟩
  · rintro ⟨u, v, H⟩
    exact ⟨_, _, h.hasCyclicFlag_map_iff.mpr H⟩

end IsCyclicCoordinateChange

end QPainleve.ToricQConnection
