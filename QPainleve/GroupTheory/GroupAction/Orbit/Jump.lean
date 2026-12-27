/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.Int.Interval
import TauCeti.Algebra.Group.Action.Pow

/-!
# Transport along an integer orbit with a single jump

For a sequence of objects `L i` acted on by `F`, transport to the origin by applying
`F^i`. The sequences of interest satisfy `F • L (i+1) = L i` except at a single edge.
Translating the transported sequence by `d` then changes only a finite interval of
objects in the original coordinates.

For example, in a punctured formal neighbourhood the objects are lattices and the
shift is a semilinear automorphism acting on them.
-/

public section

namespace MulAction

variable {G H α β : Type*} [Group G] [Group H] [MulAction G α] [MulAction H β]

/-- Pull entries back to the origin of the orbit. -/
def orbitTransport (F : G) (L : ℤ → α) (i : ℤ) := F ^ i • L i

/-- Translate by `d` in transported coordinates and return to the original coordinates. -/
def orbitShift (F : G) (d : ℤ) (L : ℤ → α) (i : ℤ) := F ^ d • L (i + d)

/-- Horizontal transport identifies adjacent entries except possibly at the edge
from `s` to `s + 1`. The jump is allowed to be trivial. -/
def HasJumpAt (F : G) (L : ℤ → α) (s : ℤ) : Prop :=
  ∀ i, i ≠ s → F • L (i + 1) = L i

variable (F : G) (L : ℤ → α) (s d e : ℤ)

theorem orbitTransport_apply (i : ℤ) : orbitTransport F L i = F ^ i • L i := by rfl

theorem orbitShift_apply (i : ℤ) : orbitShift F d L i = F ^ d • L (i + d) := by rfl

theorem hasJumpAt_iff : HasJumpAt F L s ↔ ∀ i, i ≠ s → F • L (i + 1) = L i := by rfl

@[simp]
theorem orbitShift_zero : orbitShift F 0 L = L := by
  funext i
  simp only [orbitShift_apply, add_zero, zpow_zero, one_smul]

/-- Transport translations compose by addition, including for negative shifts. -/
theorem orbitShift_add : orbitShift F (d + e) L = orbitShift F e (orbitShift F d L) := by
  funext i
  rw [orbitShift_apply, orbitShift_apply, orbitShift_apply, ← mul_smul, ← zpow_add,
    add_assoc, add_comm e]

@[simp]
theorem orbitShift_neg : orbitShift F (-d) (orbitShift F d L) = L := by
  rw [← orbitShift_add, add_neg_cancel, orbitShift_zero]

/-- In a common chart, a modification is ordinary translation. -/
@[simp]
theorem orbitTransport_orbitShift (i : ℤ) :
    orbitTransport F (orbitShift F d L) i = orbitTransport F L (i + d) := by
  rw [orbitTransport_apply, orbitShift_apply, ← mul_smul, ← zpow_add, orbitTransport_apply]

/-- The transported next entry at a translated edge is the common translate
of the original transported next entry. -/
theorem smul_orbitShift_sub_add_one :
    F • orbitShift F d L (s - d + 1) = F ^ d • (F • L (s + 1)) := by
  rw [orbitShift_apply, add_right_comm, sub_add_cancel, ← mul_smul,
    ((Commute.refl F).zpow_right d).eq, mul_smul]

/-- Moving a jump changes its position from `s` to `s-d` in the old numbering. -/
theorem HasJumpAt.shift {F : G} {L : ℤ → α} {s : ℤ} (h : HasJumpAt F L s) (d : ℤ) :
    HasJumpAt F (orbitShift F d L) (s - d) := by
  rw [hasJumpAt_iff] at h ⊢
  intro i hi
  rw [orbitShift_apply, orbitShift_apply, add_right_comm i, ← mul_smul,
    (Commute.refl F).zpow_right d |>.eq, mul_smul, h (i + d) (by omega)]

/-- A map intertwining transport carries a modification to the same modification
of the image family. This includes changes of coefficients and restrictions. -/
theorem orbitShift_map {F : G} {E : H} (f : α → β)
    (hf : ∀ x, f (F • x) = E • f x) (d : ℤ) (L : ℤ → α) :
    f ∘ orbitShift F d L = orbitShift E d (f ∘ L) := by
  funext i
  exact TauCeti.apply_zpow_smul hf d (L (i + d))

/-- The modified family again has a single jump after centring coordinates at
the new position. -/
theorem HasJumpAt.shift_recenter {F : G} {L : ℤ → α} {s : ℤ} (h : HasJumpAt F L s) (d : ℤ) :
    HasJumpAt F (fun i ↦ orbitShift F d L (i - d)) s := by
  rw [hasJumpAt_iff]
  intro i hi
  rw [add_sub_right_comm]
  exact h.shift d (i - d) (by omega)

/-- A morphism compatible with the shift preserves the allowed jump condition. -/
theorem HasJumpAt.map {F : G} {E : H} {L : ℤ → α} {s : ℤ} (h : HasJumpAt F L s)
    (f : α → β) (hf : ∀ x, f (F • x) = E • f x) : HasJumpAt E (f ∘ L) s := by
  rw [hasJumpAt_iff] at h ⊢
  intro i hi
  rw [Function.comp_apply, Function.comp_apply, ← hf, h i hi]

namespace HasJumpAt

variable {F L s} (h : HasJumpAt F L s)

include h

theorem transport_eq_of_le {i : ℤ} (hi : i ≤ s) :
    orbitTransport F L i = orbitTransport F L s := by
  induction i using Int.inductionOn' (b := s) with
  | zero => rfl
  | succ i hsi _ => omega
  | pred i his ih =>
    rw [← ih his, orbitTransport_apply, ← (hasJumpAt_iff ..).mp h (i - 1) (by omega),
      sub_add_cancel,
      ← mul_smul, ← zpow_add_one, sub_add_cancel, orbitTransport_apply]

theorem transport_eq_of_lt {i : ℤ} (hi : s < i) :
    orbitTransport F L i = orbitTransport F L (s + 1) := by
  induction i using Int.inductionOn' (b := s + 1) with
  | zero => rfl
  | succ i hsi ih =>
    rw [← ih (by omega), orbitTransport_apply, zpow_add_one, mul_smul,
      (hasJumpAt_iff ..).mp h i (by omega), orbitTransport_apply]
  | pred i his _ => omega

/-- The support lies in the interval open at the smaller edge and closed at the
larger. Thus a rightward index shift of one changes the site `s`. -/
theorem shift_eq_of_notMem {i : ℤ}
    (hi : i ∉ Finset.Ioc (min s (s - d)) (max s (s - d))) :
    orbitShift F d L i = L i := by
  refine smul_left_cancel (F ^ i) ?_
  change orbitTransport F _ _ = orbitTransport F _ _
  rw [orbitTransport_orbitShift]
  rw [Finset.mem_Ioc] at hi
  by_cases hle : i ≤ s
  · rw [h.transport_eq_of_le (by omega), h.transport_eq_of_le hle]
  · rw [h.transport_eq_of_lt (i := i + d) (by omega), h.transport_eq_of_lt (i := i) (by omega)]

/-- When the edge really changes the transported value, every site in the indicated
interval changes. This also covers a negative shift without reversing any inequalities
in the statement. -/
theorem shift_ne_iff (hj : F • L (s + 1) ≠ L s) (i : ℤ) :
    orbitShift F d L i ≠ L i ↔ i ∈ Finset.Ioc (min s (s - d)) (max s (s - d)) := by
  refine ⟨fun hne ↦ by_contra fun hn ↦ hne (h.shift_eq_of_notMem d hn), ?_⟩
  intro hi he
  have hne : orbitTransport F L (s + 1) ≠ orbitTransport F L s := by
    rw [orbitTransport_apply, orbitTransport_apply, zpow_add_one, mul_smul]
    exact (MulAction.injective _).ne hj
  have ht := congrArg (fun x ↦ F ^ i • x) he
  change orbitTransport F (orbitShift F d L) i = orbitTransport F L i at ht
  rw [orbitTransport_orbitShift] at ht
  rw [Finset.mem_Ioc] at hi
  by_cases hle : i ≤ s
  · rw [h.transport_eq_of_lt (by omega), h.transport_eq_of_le hle] at ht
    exact hne ht
  · rw [h.transport_eq_of_le (i := i + d) (by omega), h.transport_eq_of_lt (i := i) (by omega)]
      at ht
    exact hne ht.symm

end HasJumpAt

end MulAction
