/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Adic separation from a separated filtration
-/

public section

open scoped Pointwise

namespace Submodule

section

variable {R S V : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {r : R} {z : Sˣ} (hz : (z : S) = algebraMap R S r)
    {Q : Submodule R V}

include hz in
/-- Separatedness of the lattice implies separatedness of the entire
chain of translates inside the ambient module. -/
theorem iInf_zpow_smul_eq_bot (h : IsHausdorff (Ideal.span {r}) Q) :
    ⨅ n : ℤ, z ^ n • Q = ⊥ := by
  have he := congrArg (Submodule.map Q.subtype) h.iInf_pow_smul_top_eq_bot_of_span_singleton
  rw [map_iInf _ Q.subtype_injective, map_bot] at he
  simp only [map_pointwise_smul, map_subtype_top] at he
  refine eq_bot_iff.mpr ?_
  rw [← he]
  refine le_iInf fun n ↦ (iInf_le _ (n : ℤ)).trans ?_
  rw [zpow_natCast, units_smul_eq_smul_of_val_eq (c := r ^ n)
    (by rw [Units.val_pow_eq_pow_val, hz, map_pow])]

variable {P : Submodule S V} {L : Submodule R V}

include hz in
/-- If the image of the lattice in the quotient is separated, a vector
approximable by the submodule to every order belongs to it. -/
theorem mem_of_forall_exists_sub_mem_zpow_smul
    (hs : IsHausdorff (Ideal.span {r}) (L.map (P.mkQ.restrictScalars R))) {x : V}
    (h : ∀ n : ℤ, ∃ y ∈ P, x - y ∈ z ^ n • L) : x ∈ P := by
  rw [← Submodule.Quotient.mk_eq_zero P, ← mem_bot R, ← iInf_zpow_smul_eq_bot hz hs]
  apply (mem_iInf _).mpr
  intro n
  obtain ⟨y, hy, he⟩ := h n
  obtain ⟨w, hw, hw'⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp he
  refine (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨P.mkQ w, ⟨w, hw, rfl⟩, ?_⟩
  rw [Units.smul_def, ← map_smul, ← Units.smul_def, hw', map_sub, mkQ_apply, mkQ_apply,
    (Submodule.Quotient.mk_eq_zero P).mpr hy, sub_zero]

end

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
