/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection
import QPainleve.Algebra.Module.Filtration.Approximation
public import Mathlib.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Group.Action.Pow
import QPainleve.Algebra.Ring.Units

/-!
# Recovering the ambient module from vertical translates

For a finite family of vertical filtrations, the extreme translates of a
lattice generate the entire interval of translates. Only spectra belonging
to opposite directions need separation. The increasing symmetric intervals
exhaust the ambient module when every label moves and every filtration is
exhaustive.
-/

public section

open scoped Pointwise
open Submodule

namespace QPainleve.ToricQConnection

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {P : ι → ℤ → Submodule R M} {F : M ≃ₗ[R] M} {a : ι → ℤ}
  (hf : ∀ i k, (P i k).map F.toLinearMap = P i (k + a i))

include hf

private theorem translate (l : ι → ℤ) (k : ℤ) :
    F ^ k • intersectionStep P l = intersectionStep P (l + k • a) :=
  TauCeti.zpow_smul_eq_add_zsmul (g := F) (c := intersectionStep P)
    (fun h ↦ map_intersectionStep hf h) k l

variable [Finite ι] (ha : ∀ i, Antitone (P i))
  {D : Module.End R M} {q : Rˣ} {ξ : ι → R} {b : ι → ℤ → ℤ}
  (hc : ∀ i k, ∀ x ∈ P i k, D x - ((↑(q ^ b i k) : R) * ξ i) • x ∈ P i (k + 1))
  (hs : ∀ i j, a i < 0 → 0 < a j → ∀ k : ℤ, IsUnit (ξ i - (↑(q ^ k) : R) * ξ j))

include ha hc hs

/-- Two extreme translates impose the lesser bound at every label. -/
theorem sup_zpow_smul_intersectionStep (l : ι → ℤ) {r s : ℤ} (hrs : r ≤ s) :
    F ^ r • intersectionStep P l ⊔ F ^ s • intersectionStep P l =
      intersectionStep P ((l + r • a) ⊓ (l + s • a)) := by
  rw [translate hf, translate hf, intersectionStep_def, intersectionStep_def,
    intersectionStep_def, Module.End.sup_iInf_eq_iInf_min ha hc]
  · rfl
  intro i j m hm n hn
  simp only [Set.mem_Ico, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm hn
  apply Units.isUnit_sub_of_orbit_separation (hs i j _ _)
  · by_contra! hi
    have := mul_le_mul_of_nonneg_right hrs hi
    omega
  · by_contra! hj
    have := mul_le_mul_of_nonpos_right hrs hj
    omega

/-- For signed unit shifts, the two translates of radius n recover precisely
the lattice obtained by lowering every bound by n. -/
theorem sup_zpow_smul_signed (hsign : ∀ i, a i = 1 ∨ a i = -1) (l : ι → ℤ) (n : ℕ) :
    F ^ (-(n : ℤ)) • intersectionStep P l ⊔ F ^ (n : ℤ) • intersectionStep P l =
      intersectionStep P (fun i ↦ l i - n) := by
  rw [sup_zpow_smul_intersectionStep hf ha hc hs l (by omega)]
  congr 1
  funext i
  simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hsign i with h | h <;> simp only [h, mul_one, mul_neg] <;> omega

/-- Every vector is the sum of two translates at opposite exponents of
equal magnitude. The degrees need only be nonzero. -/
theorem exists_eq_zpow_add_zpow (hne : ∀ i, a i ≠ 0) (hex : ∀ i, ⨆ k, P i k = ⊤)
    (l : ι → ℤ) (x : M) :
    ∃ n : ℕ, ∃ y ∈ intersectionStep P l, ∃ z ∈ intersectionStep P l,
      (F ^ (-(n : ℤ))) y + (F ^ (n : ℤ)) z = x := by
  obtain ⟨h, hx⟩ := exists_mem_intersectionStep_of_iSup_eq_top ha hex x
  obtain ⟨n, hn⟩ := (Set.finite_range fun i ↦ (l i - h i).toNat).bddAbove
  have hm : x ∈ F ^ (-(n : ℤ)) • intersectionStep P l ⊔ F ^ (n : ℤ) • intersectionStep P l := by
    rw [sup_zpow_smul_intersectionStep hf ha hc hs l (by omega)]
    refine antitone_intersectionStep P ha (fun i ↦ ?_) hx
    have hi : (l i - h i).toNat ≤ n := hn (Set.mem_range_self i)
    simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    rcases (hne i).lt_or_gt with hneg | hpos
    · have := mul_le_mul_of_nonneg_left (show a i ≤ -1 by omega) (Int.natCast_nonneg n)
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ a i by omega) (Int.natCast_nonneg n)
      omega
  obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, he⟩ := mem_sup.mp hm
  exact ⟨n, y, hy, z, hz, he⟩

end QPainleve.ToricQConnection
