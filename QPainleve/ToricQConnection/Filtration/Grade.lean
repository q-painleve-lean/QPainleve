/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection
public import QPainleve.RingTheory.LocalProperties.Fiber.Exhaustion
import QPainleve.LinearAlgebra.TensorProduct.Submodule

/-!
# Grade ranks of toric filtrations

Lower the other bounds until both consecutive intersections have positive
expected rank. The images of these pairs exhaust the fixed grade.
-/

public section

open Module TensorProduct LinearMap Submodule Submodule.IntersectionStep

namespace QPainleve.ToricQConnection.Filtration

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {F : ι → ℤ → Submodule R M} {j : ι} {s : ℤ} {h : ι → ℤ}
variable [Fintype ι] {d : ι → ℤ}

/-- Tuples fixing the step at `j` that retain positive expected rank after a degree
shift of `δ`. The default `δ = d j` tests the next intersection as needed for a
grade. Use `δ = 0` for an individual step. The Euler constant `e` defaults to one. -/
abbrev Bounds (d : ι → ℤ) (j : ι) (s : ℤ) (δ : ℤ := d j) (e : ℤ := 1) :=
  {h : ι → ℤ // h j = s ∧ h ⬝ᵥ d + δ < e}

/-- Lower just one bound of positive weight to put the degree below
any prescribed threshold. -/
theorem exists_lower_bound (hk : 0 < d j) (h : ι → ℤ) (c : ℤ) :
    ∃ b ≤ h, b ⬝ᵥ d < c ∧ ∀ i, i ≠ j → b i = h i := by
  classical
  obtain ⟨n, hn⟩ := exists_lt_nsmul hk (h ⬝ᵥ d - c)
  rw [nsmul_eq_mul] at hn
  refine ⟨h - Pi.single j (n : ℤ), sub_le_self _ (Pi.single_nonneg.mpr (Int.natCast_nonneg _)),
    ?_, fun i hi ↦ by simp [hi]⟩
  rw [sub_dotProduct, single_dotProduct]
  omega

/-- A second positive weight lets us lower the degree while keeping one bound fixed. -/
theorem exists_bounds_le (hk : ∃ k, k ≠ j ∧ 0 < d k) (hj : h j = s)
    (δ : ℤ := d j) (e : ℤ := 1) : ∃ b : Bounds d j s δ e, b.val ≤ h := by
  obtain ⟨k, hkj, hk⟩ := hk
  obtain ⟨b, hb, hl, he⟩ := exists_lower_bound hk h (e - δ)
  exact ⟨⟨b, (he j hkj.symm).trans hj, by omega⟩, hb⟩

/-- Two distinct positive weights suffice to write any tuple as the
pointwise maximum of two tuples of degree below a given threshold. -/
theorem exists_sup_of_lt (h₂ : ∃ j k, j ≠ k ∧ 0 < d j ∧ 0 < d k) (h : ι → ℤ) (e : ℤ) :
    ∃ a b, a ⬝ᵥ d < e ∧ b ⬝ᵥ d < e ∧ a ⊔ b = h := by
  obtain ⟨j, k, hjk, hj, hk⟩ := h₂
  obtain ⟨a, ha, ha', ea⟩ := exists_lower_bound hj h e
  obtain ⟨b, hb, hb', eb⟩ := exists_lower_bound hk h e
  refine ⟨a, b, ha', hb', le_antisymm (sup_le ha hb) fun i ↦ ?_⟩
  by_cases hi : i = j
  · subst i
    exact (eb j hjk).symm.le.trans le_sup_right
  · exact (ea i hi).symm.le.trans le_sup_left

variable {δ e : ℤ}

/-- When all other weights are nonnegative, one admissible bound suffices
to refine every tuple at the chosen step. Its own weight is unrestricted. -/
theorem exists_bounds_le_of_nonempty (hd : ∀ i, i ≠ j → 0 ≤ d i)
    (hb : Nonempty (Bounds d j s δ e))
    (hj : h j = s) : ∃ b : Bounds d j s δ e, b.val ≤ h := by
  obtain ⟨b⟩ := hb
  have he : (b.val ⊓ h) j = s := by simp [b.property.1, hj]
  have hl : (b.val ⊓ h) ⬝ᵥ d ≤ b.val ⬝ᵥ d := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = j
    · simp [hi, he, b.property.1]
    · exact mul_le_mul_of_nonneg_right inf_le_left (hd i hi)
  exact ⟨⟨_, he, lt_of_le_of_lt (add_le_add_left hl _) b.property.2⟩, inf_le_right⟩

/-- Admissible bounds admit common refinements by lowering coordinates. -/
theorem directed_bounds
    (href : ∀ a : ι → ℤ, a j = s → ∃ b : Bounds d j s δ e, b.val ≤ a) :
    Directed (· ≥ ·) (fun b : Bounds d j s δ e ↦ b.val) := by
  intro b c
  obtain ⟨e, he⟩ := href _
    (show (b.val ⊓ c.val) j = s by simp [b.property.1, c.property.1])
  exact ⟨e, he.trans inf_le_left, he.trans inf_le_right⟩

/-- Each element of a fixed step lies in a positive intersection at that step. -/
theorem exists_mem_intersectionStep (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (href : ∀ a : ι → ℤ, a j = s → ∃ b : Bounds d j s δ e, b.val ≤ a)
    {x : M} (hx : x ∈ F j s) :
    ∃ b : Bounds d j s δ e, x ∈ intersectionStep F b.val := by
  classical
  obtain ⟨a, ha'⟩ := exists_mem_intersectionStep_of_iSup_eq_top ha hex x
  rw [mem_intersectionStep] at ha'
  obtain ⟨b, hb⟩ := href _ (Function.update_self j s a)
  refine ⟨b, ?_⟩
  apply antitone_intersectionStep F ha hb
  rw [mem_intersectionStep]
  exact (Function.forall_update_iff a (fun i n ↦ x ∈ F i n)).2 ⟨hx, fun i _ ↦ ha' i⟩

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M}

/-- Common refinements give upper bounds for pairs of images in the grade. -/
theorem directed_range_toGrade (ha : ∀ i, Antitone (F i))
    (href : ∀ a : ι → ℤ, a j = s → ∃ b : Bounds d j s (d j) e, b.val ≤ a) :
    Directed (· ≤ ·) fun b : Bounds d j s (d j) e ↦ range (toGrade F b.property.1) := by
  intro b c
  obtain ⟨e, hb, hc⟩ := directed_bounds href b c
  exact ⟨e, range_toGrade_mono ha _ _ hb, range_toGrade_mono ha _ _ hc⟩

/-- Every grade class has a representative in a positive intersection whenever
admissible bounds refine all tuples fixing this step, even for signed weights. -/
theorem iSup_range_toGrade (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (s : ℤ) (href : ∀ a : ι → ℤ, a j = s → ∃ b : Bounds d j s (d j) e, b.val ≤ a) :
    ⨆ b : Bounds d j s (d j) e, range (toGrade F b.property.1) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨b, hb⟩ := exists_mem_intersectionStep ha hex href x.property
  refine le_iSup (fun c : Bounds d j s (d j) e ↦ range (toGrade F c.property.1)) b
    (show Submodule.Quotient.mk x ∈ range (toGrade F b.property.1) from
      ⟨⟨x.val, hb⟩, by rw [toGrade_apply]⟩)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M}

/-- A positive intersection has the prescribed rank, and tensoring its inclusion
identifies it with the intersection of the images in each maximal residue field. -/
structure HasExpectedFibers (F : ι → ℤ → Submodule R M) (d : ι → ℤ) (e : ℤ := 1) : Prop where
  finite : ∀ h, h ⬝ᵥ d < e → Module.Finite R (intersectionStep F h)
  projective : ∀ h, h ⬝ᵥ d < e → Module.Projective R (intersectionStep F h)
  injective : ∀ h, h ⬝ᵥ d < e → ∀ (p : Ideal R) [p.IsMaximal],
    Function.Injective ((intersectionStep F h).subtype.lTensor p.ResidueField)
  intersection : ∀ h, h ⬝ᵥ d < e → ∀ (p : Ideal R) [p.IsMaximal],
    (⨅ i, range ((F i (h i)).subtype.lTensor p.ResidueField)) =
      range ((intersectionStep F h).subtype.lTensor p.ResidueField)
  rank : ∀ h, h ⬝ᵥ d < e → ∀ p : PrimeSpectrum R,
    finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] intersectionStep F h) =
      (e - h ⬝ᵥ d).toNat

/-- The grade is finite projective of rank `d j`, and every pair of consecutive
positive intersections at this grade presents it. No finiteness is imposed on
individual filtration steps, their quotients, or the ambient module. -/
theorem finite_projective_grade (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hj : 0 ≤ d j) (hr : HasExpectedFibers F d e) (s : ℤ)
    (href : ∀ a : ι → ℤ, a j = s → ∃ b : Bounds d j s (d j) e, b.val ≤ a) :
    Module.Finite R ((F j s).Subquotient (F j (s + 1))) ∧
    Module.Projective R ((F j s).Subquotient (F j (s + 1))) ∧
    (∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[R] (F j s).Subquotient (F j (s + 1))) = (d j).toNat) ∧
    ∀ b : Bounds d j s (d j) e, Function.Surjective (toGrade F b.property.1) := by
  classical
  let I := Bounds d j s (d j) e
  have hp (b : I) : b.val ⬝ᵥ d < e := by have := b.property.2; omega
  have hn (b : I) : (b.val + Pi.single j 1) ⬝ᵥ d < e := by
    simpa [add_dotProduct, single_dotProduct] using b.property.2
  obtain ⟨i, _⟩ := href (fun _ ↦ s) rfl
  have : ∀ b : I, Module.Finite R (intersectionStep F b.val) := fun b ↦ hr.finite _ (hp b)
  have := hr.projective _ (hp i)
  have := hr.finite _ (hn i)
  let f (b : I) := nextInclusion (ha j) b.val
  let g (b : I) := toGrade F b.property.1
  have he (b : I) := exact_toGrade (ha j) b.property.1
  have hi (b : I) (p : Ideal R) [p.IsMaximal] :
      Function.Injective ((f b).lTensor p.ResidueField) := by
    have hle : intersectionStep F (b.val + Pi.single j 1) ≤ intersectionStep F b.val := by
      rw [add_single_eq_inf (ha j)]
      exact inf_le_left
    have heq : f b = inclusion hle := by ext x; simp [f]
    rw [heq]
    exact injective_lTensor_inclusion hle (hr.injective _ (hn b) p)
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
  have hd' := directed_range_toGrade ha href
  have hex' := iSup_range_toGrade ha hex s href
  obtain ⟨hfin, hproj, hdim⟩ := finite_projective_of_directed_range_of_exact_fibers
    (d := fun _ ↦ (d j).toNat) f g hd' hex' he hi hf (fun b m hm ↦ dim b ⟨m, hm.isPrime⟩) i (dim i)
  exact ⟨hfin, hproj, hdim, surjective_of_directed_range_of_exact_fibers
    (d := fun _ ↦ (d j).toNat) f g hd' hex' he
      hi hf
      (fun b m hm ↦ dim b ⟨m, hm.isPrime⟩)⟩

end QPainleve.ToricQConnection.Filtration
