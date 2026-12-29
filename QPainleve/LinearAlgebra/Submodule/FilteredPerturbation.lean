/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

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

/-- A filtered additive isomorphism remains bijective on the initial submodule after
subtracting a possibly nonlinear perturbation which raises the filtration on differences.
The perturbation may have a nonzero constant term in the initial target submodule. -/
theorem bijOn_sub_of_bijOn_of_sub_mem (hF : IsCompleteFiltration F) {f : M →+ N} {g : M → N}
    (hf : ∀ n, Set.BijOn f (F n) (G n)) (hg0 : g 0 ∈ G 0)
    (hg : ∀ n, ∀ x ∈ F 0, ∀ y ∈ F 0, x - y ∈ F n → g x - g y ∈ G (n + 1)) :
    Set.BijOn (fun x ↦ f x - g x) (F 0) (G 0) := by
  have hg' (x : M) (hx : x ∈ F 0) : g x ∈ G 0 := by
    have h : G 1 ≤ G 0 := by
      change (G 1 : Set N) ⊆ G 0
      rw [← (hf 1).image_eq, ← (hf 0).image_eq]
      exact Set.image_mono (hF.antitone (Nat.zero_le 1))
    exact ((G 0).sub_mem_iff_left hg0).mp
      (h (hg 0 x hx 0 (F 0).zero_mem (by simpa using hx)))
  have lift (n : ℕ) {x : M} (hx : x ∈ F 0) (h : f x ∈ G n) : x ∈ F n :=
    (hf 0).injOn.mem_of_mem_image (hF.antitone (Nat.zero_le n)) hx ((hf n).surjOn h)
  refine ⟨fun x hx ↦ (G 0).sub_mem ((hf 0).mapsTo hx) (hg' x hx), ?_, ?_⟩
  · intro x hx y hy he
    apply sub_eq_zero.mp
    apply hF.eq_zero_of_forall_mem
    intro n
    induction n with
    | zero => exact (F 0).sub_mem hx hy
    | succ n ih =>
      apply lift _ ((F 0).sub_mem hx hy)
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub.mp he]
      exact hg n x hx y hy ih
  intro y hy
  -- Iterate the equation f (T x) = y + g x inside the initial submodule.
  have step (x : F 0) : ∃ z : F 0, f z = y + g x := by
    obtain ⟨z, hz, he⟩ := (hf 0).surjOn ((G 0).add_mem hy (hg' x x.property))
    exact ⟨⟨z, hz⟩, he⟩
  choose T hT using step
  have contract (n : ℕ) (x z : F 0) (h : x.val - z.val ∈ F n) :
      (T x).val - (T z).val ∈ F (n + 1) := by
    apply lift _ ((F 0).sub_mem (T x).property (T z).property)
    rw [map_sub, hT, hT, add_sub_add_left_eq_sub]
    exact hg n x x.property z z.property h
  let u (n : ℕ) := T^[n] 0
  have hs (n : ℕ) : u (n + 1) = T (u n) := Function.iterate_succ_apply' T n _
  have hu (n : ℕ) : (u (n + 1)).val - (u n).val ∈ F n := by
    induction n with
    | zero => exact (F 0).sub_mem (u 1).property (u 0).property
    | succ n ih => simpa only [hs] using contract n _ _ ih
  obtain ⟨L, hL⟩ := hF.exists_limit (fun n ↦ (u n).val) hu
  let a : F 0 := ⟨L, by simpa [u] using hL 0⟩
  have ha : T a = a := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hF.eq_zero_of_forall_mem
    intro n
    apply hF.antitone (Nat.le_succ n)
    rw [← sub_sub_sub_cancel_right _ _ (u (n + 1)).val]
    exact (F (n + 1)).sub_mem (by rw [hs]; exact contract n a _ (hL n)) (hL (n + 1))
  refine ⟨a, a.property, sub_eq_iff_eq_add.mpr ?_⟩
  simpa only [ha] using hT a

/-- A perturbation of strictly higher filtration degree preserves bijectivity between
the initial steps of a complete source and its filtered image. -/
theorem bijOn_sub_of_bijOn (hF : IsCompleteFiltration F) {f g : M →+ N}
    (hf : ∀ n, Set.BijOn f (F n) (G n))
    (hg : ∀ n, Set.MapsTo g (F n) (G (n + 1))) :
    Set.BijOn (f - g) (F 0) (G 0) := by
  refine hF.bijOn_sub_of_bijOn_of_sub_mem (f := f) (g := g) hf (by simp) ?_
  intro n x _ y _ h
  rw [← map_sub]
  exact hg n h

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
