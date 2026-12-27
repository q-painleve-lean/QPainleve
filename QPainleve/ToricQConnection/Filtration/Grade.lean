/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection
public import QPainleve.RingTheory.LocalProperties.Fiber.Exhaustion
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Grade ranks of toric filtrations

Lower the other bounds until both consecutive intersections have positive
expected rank. The images of these pairs exhaust the fixed grade.
-/

public section

open Module TensorProduct LinearMap Submodule Submodule.IntersectionStep

namespace QPainleve.ToricQConnection.Filtration

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {j : ι} {s : ℤ} {h : ι → ℤ}
variable [Fintype ι] {d : ι → ℤ}

/-- Bounds for which both consecutive intersections have positive expected rank. -/
abbrev Bounds (d : ι → ℤ) (j : ι) (s : ℤ) :=
  {h : ι → ℤ // h j = s ∧ h ⬝ᵥ d + d j < 1}

/-- A second positive weight lets us lower the degree while keeping one bound fixed. -/
theorem exists_bounds_le (hk : ∃ k, k ≠ j ∧ 0 < d k) (hj : h j = s) :
    ∃ b : Bounds d j s, b.val ≤ h := by
  classical
  obtain ⟨k, hkj, hk⟩ := hk
  let n := max 0 (h ⬝ᵥ d + d j)
  have hn : 0 ≤ n := le_max_left _ _
  refine ⟨⟨h - Pi.single k n, ?_, ?_⟩, sub_le_self _ ?_⟩
  · simp [Ne.symm hkj, hj]
  · rw [sub_dotProduct, single_dotProduct]
    have := (le_max_right 0 (h ⬝ᵥ d + d j)).trans
      (le_mul_of_one_le_right hn (show 1 ≤ d k by omega))
    unfold n
    omega
  · intro i
    simp only [Pi.zero_apply, Pi.single_apply]
    split <;> simp [hn]

/-- The admissible bounds admit common refinements by lowering coordinates. -/
theorem directed_bounds (hd : 0 ≤ d) :
    Directed (· ≥ ·) (fun b : Bounds d j s ↦ b.val) := by
  intro b c
  have he : (b.val ⊓ c.val) j = s := by simp [b.property.1, c.property.1]
  have hl := dotProduct_le_dotProduct_of_nonneg_right
    (show b.val ⊓ c.val ≤ b.val from inf_le_left) hd
  exact ⟨⟨_, he, lt_of_le_of_lt (add_le_add_left hl _) b.property.2⟩,
    inf_le_left, inf_le_right⟩

/-- Each element of a fixed step lies in a positive intersection at that step. -/
theorem exists_mem_intersectionStep (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hk : ∃ k, k ≠ j ∧ 0 < d k) {x : M} (hx : x ∈ F j s) :
    ∃ b : Bounds d j s, x ∈ intersectionStep F b.val := by
  classical
  obtain ⟨a, ha'⟩ := exists_mem_intersectionStep_of_iSup_eq_top ha hex x
  rw [mem_intersectionStep] at ha'
  obtain ⟨b, hb⟩ := exists_bounds_le hk (Function.update_self j s a)
  refine ⟨b, ?_⟩
  apply antitone_intersectionStep F ha hb
  rw [mem_intersectionStep]
  intro i
  by_cases e : i = j
  · subst i
    simpa using hx
  · simpa [e] using ha' i

/-- Pointwise minima give upper bounds for pairs of images in the grade. -/
theorem directed_range_toGrade (ha : ∀ i, Antitone (F i)) (hd : 0 ≤ d) :
    Directed (· ≤ ·) fun b : Bounds d j s ↦ range (toGrade F b.property.1) := by
  intro b c
  obtain ⟨e, hb, hc⟩ := directed_bounds hd b c
  exact ⟨e, range_toGrade_mono ha _ _ hb, range_toGrade_mono ha _ _ hc⟩

/-- Every grade class can be represented inside some positive intersection. -/
theorem iSup_range_toGrade (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hk : ∃ k, k ≠ j ∧ 0 < d k) (s : ℤ) :
    ⨆ b : Bounds d j s, range (toGrade F b.property.1) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨b, hb⟩ := exists_mem_intersectionStep ha hex hk x.property
  refine le_iSup (fun c : Bounds d j s ↦ range (toGrade F c.property.1)) b
    (show Submodule.Quotient.mk x ∈ range (toGrade F b.property.1) from
      ⟨⟨x.val, hb⟩, by rw [toGrade_apply]⟩)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M}

/-- A positive intersection has the prescribed rank, and tensoring its inclusion
identifies it with the intersection of the images in each maximal residue field. -/
structure HasExpectedFibers (F : ι → ℤ → Submodule R M) (d : ι → ℤ) : Prop where
  finite : ∀ h, h ⬝ᵥ d < 1 → Module.Finite R (intersectionStep F h)
  projective : ∀ h, h ⬝ᵥ d < 1 → Module.Projective R (intersectionStep F h)
  injective : ∀ h, h ⬝ᵥ d < 1 → ∀ (p : Ideal R) [p.IsMaximal],
    Function.Injective ((intersectionStep F h).subtype.lTensor p.ResidueField)
  intersection : ∀ h, h ⬝ᵥ d < 1 → ∀ (p : Ideal R) [p.IsMaximal],
    (⨅ i, range ((F i (h i)).subtype.lTensor p.ResidueField)) =
      range ((intersectionStep F h).subtype.lTensor p.ResidueField)
  rank : ∀ h, h ⬝ᵥ d < 1 → ∀ p : PrimeSpectrum R,
    finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] intersectionStep F h) =
      (1 - h ⬝ᵥ d).toNat

/-- The grade is finite projective of rank `d j`, and every pair of consecutive
positive intersections at this grade presents it. No finiteness is imposed on
individual filtration steps, their quotients, or the ambient module. -/
theorem finite_projective_grade (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hd : 0 ≤ d) (hk : ∃ k, k ≠ j ∧ 0 < d k) (hr : HasExpectedFibers F d) (s : ℤ) :
    Module.Finite R ((F j s).Subquotient (F j (s + 1))) ∧
    Module.Projective R ((F j s).Subquotient (F j (s + 1))) ∧
    (∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[R] (F j s).Subquotient (F j (s + 1))) = (d j).toNat) ∧
    ∀ b : Bounds d j s, Function.Surjective (toGrade F b.property.1) := by
  classical
  let I := Bounds d j s
  have hj : 0 ≤ d j := hd j
  have hp (b : I) : b.val ⬝ᵥ d < 1 := by have := b.property.2; omega
  have hn (b : I) : (b.val + Pi.single j 1) ⬝ᵥ d < 1 := by
    simpa [add_dotProduct, single_dotProduct] using b.property.2
  obtain ⟨i, _⟩ := exists_bounds_le hk (h := fun _ ↦ s) rfl
  have : ∀ b : I, Module.Finite R (intersectionStep F b.val) := fun b ↦ hr.finite _ (hp b)
  have := hr.projective _ (hp i)
  have := hr.finite _ (hn i)
  let f (b : I) := nextInclusion (ha j) b.val
  let g (b : I) := toGrade F b.property.1
  have he (b : I) := exact_toGrade (ha j) b.property.1
  have hc (b : I) : (intersectionStep F b.val).subtype ∘ₗ f b =
      (intersectionStep F (b.val + Pi.single j 1)).subtype := by
    ext x
    simp [f]
  have hi (b : I) (p : Ideal R) [p.IsMaximal] :
      Function.Injective ((f b).lTensor p.ResidueField) := by
    apply Function.Injective.of_comp
      (f := (intersectionStep F b.val).subtype.lTensor p.ResidueField)
    rw [← coe_comp, ← lTensor_comp, hc]
    exact (hr.injective _ (hn b) p)
  have hf (b : I) (p : Ideal R) [p.IsMaximal] :
      Function.Exact ((f b).lTensor p.ResidueField)
        ((g b).lTensor p.ResidueField) := by
    apply exact_lTensor_toGrade (ha j) b.property.1 _ (hr.injective _ (hp b) p)
    rw [← (hr.intersection _ (hn b) p), ← (hr.intersection _ (hp b) p)]
    refine le_iInf fun i ↦ ?_
    by_cases h : i = j
    · subst i
      rw [Pi.add_apply, Pi.single_eq_same, b.property.1]
      exact inf_le_right
    · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
      exact inf_le_left.trans (iInf_le _ i)
  have dim (b : I) (p : PrimeSpectrum R) :
      finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] intersectionStep F b.val) =
      (d j).toNat + finrank p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] intersectionStep F (b.val + Pi.single j 1)) := by
    rw [(hr.rank _ (hp b) p), (hr.rank _ (hn b) p),
      add_dotProduct, single_dotProduct, one_mul]
    have := b.property.2
    omega
  have hd' := directed_range_toGrade (j := j) (s := s) ha hd
  have hex' := iSup_range_toGrade ha hex hk s
  obtain ⟨hfin, hproj, hdim⟩ := finite_projective_of_directed_range_of_exact_fibers
    (d := fun _ ↦ (d j).toNat) f g hd' hex' he hi hf (fun b m hm ↦ dim b ⟨m, hm.isPrime⟩) i (dim i)
  exact ⟨hfin, hproj, hdim, surjective_of_directed_range_of_exact_fibers
    (d := fun _ ↦ (d j).toNat) f g hd' hex' he
      hi hf
      (fun b m hm ↦ dim b ⟨m, hm.isPrime⟩)⟩

end QPainleve.ToricQConnection.Filtration
