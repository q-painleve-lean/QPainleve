/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Filtration

/-!
# Adic separation from a separated filtration
-/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If an ideal raises a separated filtration by one step, every submodule
bounded below for this filtration is adically separated. -/
theorem isHausdorff_of_le_step
    {I : Ideal R} {G : ℤ → Submodule R M} {P : Submodule R M}
    {s : ℤ} (hP : P ≤ G s) (ha : Antitone G) (hsep : ⨅ m, G m = ⊥)
    (hs : ∀ m, I • G m ≤ G (m + 1)) : IsHausdorff I P := by
  have hb (n : ℕ) : I ^ n • P ≤ G (s + n) := by
    let F : I.Filtration M := ⟨fun k ↦ G (s + k), fun k ↦ ha (by omega),
      fun k ↦ by simpa [add_assoc] using hs (s + k)⟩
    exact (smul_mono_right (I ^ n) hP).trans (show I ^ n • G s ≤ G (s + n) by
      simpa [F] using F.pow_smul_le n 0)
  refine isHausdorff_iff.mpr fun x hx ↦ Subtype.ext (show (x : M) = 0 from ?_)
  have hle : (⨅ n : ℕ, I ^ n • P) ≤ ⨅ m : ℤ, G m := by
    refine iInf_mono' fun m ↦ ⟨(m - s).toNat, (hb _).trans (ha (by omega))⟩
  rw [← mem_bot R, ← hsep]
  exact hle ((mem_iInf _).mpr fun n ↦ (mem_smul_top_iff _ _ _).mp (SModEq.zero.mp (hx n)))

end Submodule
