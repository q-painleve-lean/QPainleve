/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
import Mathlib.Data.Set.Lattice.Image

/-!
# Perturbations of filtered isomorphisms

The source and target can have different filtrations and different initial submodules.
This allows the unperturbed equation to lose precision by a bounded amount.
-/

public section

namespace TauCeti.IsCompleteFiltration

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]
  {F : ℕ → Submodule R M} {G : ℕ → Submodule S N}

/-- A perturbation of strictly higher filtration degree preserves bijectivity between
the initial steps of a complete source and its filtered image. -/
theorem bijOn_sub_of_bijOn (hF : IsCompleteFiltration F) {f g : M →+ N}
    (hf : ∀ n, Set.BijOn f (F n) (G n))
    (hg : ∀ n, Set.MapsTo g (F n) (G (n + 1))) :
    Set.BijOn (f - g) (F 0) (G 0) := by
  have ha : Antitone G := by
    intro m n h
    change (G n : Set N) ⊆ G m
    rw [← (hf n).image_eq, ← (hf m).image_eq]
    exact Set.image_mono (hF.antitone h)
  have hs (y : N) (hy : ∀ n, y ∈ G n) : y = 0 := by
    have hinj := (hf 0).injOn.mono (Set.iUnion_subset fun n ↦
      show (F n : Set M) ⊆ F 0 from hF.antitone (Nat.zero_le n))
    obtain ⟨x, hx, rfl⟩ := Set.surjOn_iInter_iInter (fun n ↦ (hf n).surjOn) hinj
      (Set.mem_iInter.mpr hy)
    rw [hF.eq_zero_of_forall_mem x (Set.mem_iInter.mp hx), map_zero]
  refine (hF.restrictScalars ℤ).bijOn_of_graded (G := fun n ↦ (G n).restrictScalars ℤ)
    hs (f - g).toIntLinearMap (fun n x hx ↦
    (G n).sub_mem ((hf n).mapsTo hx) (ha (Nat.le_succ n) (hg n hx))) ?_ ?_
  · intro n x hx h
    have hu : f x ∈ G (n + 1) := by
      simpa using (G (n + 1)).add_mem h (hg n hx)
    exact (hf n).injOn.mem_of_mem_image (hF.antitone (Nat.le_succ n)) hx
      ((hf (n + 1)).surjOn hu)
  · intro n y hy
    obtain ⟨x, hx, rfl⟩ := (hf n).surjOn hy
    exact ⟨x, hx, by simpa using hg n hx⟩

end TauCeti.IsCompleteFiltration

namespace TauCeti.IsCompleteFiltration

variable {R A : Type*} [Ring R]

section

variable [NonAssocRing A] [Module R A] {F : ℕ → Submodule R A}

/-- Left multiplication by one plus a filtration-raising element is bijective
on the initial step. -/
theorem bijOn_mul_one_add (hF : IsCompleteFiltration F)
    {x : A} (hl : ∀ n, ∀ y ∈ F n, x * y ∈ F (n + 1)) :
    Set.BijOn (fun y ↦ (1 + x) * y) (F 0) (F 0) := by
  refine ((hF.restrictScalars ℤ).bijOn_one_sub (T := -LinearMap.mulLeft ℤ x) (by
    rintro n _ ⟨y, hy, rfl⟩
    exact (F (n + 1)).neg_mem (hl n y hy))).congr ?_
  intro y _
  simp [one_add_mul]

/-- A right inverse congruent to one for a perturbation raising the filtration
by left multiplication. -/
theorem exists_mul_one_add_eq_one (hF : IsCompleteFiltration F)
    {x : A} (hx : x ∈ F 0) (hl : ∀ n, ∀ y ∈ F n, x * y ∈ F (n + 1)) :
    ∃ y ∈ F 0, (1 + x) * (1 + y) = 1 := by
  obtain ⟨y, hy, he⟩ := (hF.bijOn_mul_one_add hl).surjOn ((F 0).neg_mem hx)
  change (1 + x) * y = -x at he
  exact ⟨y, hy, by rw [mul_add, mul_one, he, add_assoc, add_neg_cancel, add_zero]⟩

variable {G : ℕ → Submodule R A} {T : A →+ A} {e : A}

/-- The twisted difference remains bijective after multiplying the twist by
a perturbation of one which raises the target filtration. -/
theorem bijOn_twisted_difference (hF : IsCompleteFiltration F)
    (hle : ∀ n, F n ≤ G n)
    (hT : ∀ n, Set.BijOn (fun x ↦ x - T x) (F n) (G n))
    (he : ∀ n, ∀ x ∈ G n, e * x ∈ G (n + 1)) :
    Set.BijOn (fun x ↦ x - (1 + e) * T x) (F 0) (G 0) := by
  have hb := hF.bijOn_sub_of_bijOn (G := G)
    (f := AddMonoidHom.id A - T) (g := (AddMonoidHom.mulLeft e).comp T)
    hT fun n x hx ↦ he n (T x) (by
      simpa using (G n).sub_mem (hle n hx) ((hT n).mapsTo hx))
  exact hb.congr fun x _ ↦ by simp [add_mul, sub_sub]

end

variable [Ring A] [Module R A] {F : ℕ → Submodule R A}

/-- Left multiplication raises the filtration. For a two-sided inverse it suffices
that right multiplication preserve just the initial step. -/
theorem isUnit_one_add_of_mul_mem
    (hF : IsCompleteFiltration F) {x : A} (hx : x ∈ F 0)
    (hl : ∀ n, ∀ y ∈ F n, x * y ∈ F (n + 1))
    (hr : ∀ y ∈ F 0, y * x ∈ F 0) : IsUnit (1 + x) := by
  obtain ⟨y, hy, he⟩ := hF.exists_mul_one_add_eq_one hx hl
  have hm : (1 + y) * (1 + x) - 1 ∈ F 0 := by
    rw [add_mul, one_mul, mul_add, mul_one, add_assoc, add_sub_cancel_left]
    exact (F 0).add_mem hx ((F 0).add_mem hy (hr y hy))
  have hz := (hF.bijOn_mul_one_add hl).injOn hm (F 0).zero_mem (by
    rw [mul_sub, ← mul_assoc, he, one_mul, mul_one, sub_self, mul_zero])
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨1 + y, he⟩, ⟨1 + y, sub_eq_zero.mp hz⟩⟩

variable {G : ℕ → Submodule R A} {T : A →+ A} {e : A}

/-- An approximate gauge of error e has a unique correction in the source
filtration. The corrected factor is a unit if the source filtration is
multiplicative with a gain of one step. -/
theorem existsUnique_gauge_correction
    (hF : IsCompleteFiltration F)
    (hle : ∀ n, F n ≤ G n) (hm : ∀ n, ∀ x ∈ F 0, ∀ y ∈ F n,
      x * y ∈ F (n + 1))
    (hT : ∀ n, Set.BijOn (fun x ↦ x - T x) (F n) (G n))
    (he : e ∈ G 0) (hmul : ∀ n, ∀ x ∈ G n, e * x ∈ G (n + 1)) :
    ∃! v, v ∈ F 0 ∧ IsUnit (1 + v) ∧ 1 + v = (1 + e) * (1 + T v) := by
  have hb := hF.bijOn_twisted_difference hle hT hmul
  have hi (v : A) : v - (1 + e) * T v = e ↔ 1 + v = (1 + e) * (1 + T v) := by
    rw [mul_add, mul_one, add_assoc, add_right_inj, sub_eq_iff_eq_add]
  obtain ⟨v, hv, heq⟩ := hb.surjOn he
  refine ⟨v, ⟨hv, hF.isUnit_one_add_of_mul_mem hv (fun n ↦ hm n v hv)
    (fun y hy ↦ hF.antitone (Nat.zero_le 1) (hm 0 y hy v hv)), (hi v).mp heq⟩, ?_⟩
  rintro w ⟨hw, _, hw'⟩
  exact hb.injOn hw hv (((hi w).mpr hw').trans heq.symm)

end TauCeti.IsCompleteFiltration
