/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import TauCeti.LinearAlgebra.TensorProduct.TensorKer
public import QPainleve.RingTheory.LocalProperties.Fiber.Exhaustion
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Simultaneous lower bounds on decreasing filtrations

For a fixed grade we lower the other bounds until both consecutive intersections
have positive expected rank. These pairs give a directed exhaustion of the grade.
-/

public section

open Module TensorProduct LinearMap

namespace Submodule

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (F : ι → ℤ → Submodule R M)

/-- Impose a separate lower bound on each filtration. -/
@[expose] def intersectionStep (h : ι → ℤ) : Submodule R M := ⨅ i, F i (h i)

@[simp] theorem mem_intersectionStep {h : ι → ℤ} {x : M} :
    x ∈ intersectionStep F h ↔ ∀ i, x ∈ F i (h i) := mem_iInf _

/-- Raising lower bounds shrinks the intersection. -/
theorem antitone_intersectionStep (ha : ∀ i, Antitone (F i)) :
    Antitone (intersectionStep F) :=
  fun _ _ h ↦ iInf_mono fun i ↦ ha i (h i)

namespace IntersectionStep

variable {F} {j : ι} {s : ℤ} {h : ι → ℤ}

/-- The projection of an intersection to one of the grades. -/
def toGrade (F : ι → ℤ → Submodule R M) (hj : h j = s) :
    intersectionStep F h →ₗ[R] (F j s).Subquotient (F j (s + 1)) :=
  ((F j (s + 1)).comap (F j s).subtype).mkQ ∘ₗ inclusion
    (show intersectionStep F h ≤ F j s by rw [← hj]; exact iInf_le _ j)

@[simp] theorem toGrade_apply (hj : h j = s) (x : intersectionStep F h) :
    toGrade F hj x = Submodule.Quotient.mk
      (⟨x.val, hj ▸ (mem_intersectionStep F).mp x.property j⟩ : F j s) := by rfl

/-- Lowering the other bounds enlarges the image in the fixed grade. -/
theorem range_toGrade_mono (ha : ∀ i, Antitone (F i)) {k : ι → ℤ}
    (hj : h j = s) (kj : k j = s) (hk : k ≤ h) :
    range (toGrade F hj) ≤ range (toGrade F kj) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨inclusion (antitone_intersectionStep F ha hk) x, rfl⟩

section
variable [DecidableEq ι]

/-- Raising a single bound cuts out just one further filtration condition. -/
theorem add_single_eq_inf (ha : Antitone (F j)) (h : ι → ℤ) :
    intersectionStep F (h + Pi.single j 1) = intersectionStep F h ⊓ F j (h j + 1) := by
  ext x
  simp only [mem_intersectionStep, mem_inf, Pi.add_apply]
  constructor
  · intro hx
    have hj := hx j
    rw [Pi.single_eq_same] at hj
    refine ⟨fun i ↦ ?_, hj⟩
    by_cases e : i = j
    · subst i
      exact ha (by omega : h j ≤ h j + 1) hj
    · simpa [e] using hx i
  · rintro ⟨hx, hj⟩ i
    by_cases e : i = j
    · subst i
      simpa using hj
    · simpa [e] using hx i

/-- Inclusion when one lower bound increases by one. -/
def nextInclusion (ha : Antitone (F j)) (h : ι → ℤ) :
    intersectionStep F (h + Pi.single j 1) →ₗ[R] intersectionStep F h :=
  inclusion (by rw [add_single_eq_inf ha]; exact inf_le_left)

@[simp] theorem coe_nextInclusion (ha : Antitone (F j))
    (x : intersectionStep F (h + Pi.single j 1)) :
    (nextInclusion ha h x : M) = x := by rfl

/-- The kernel of projection is the intersection with one raised bound. -/
theorem exact_toGrade (ha : Antitone (F j)) (hj : h j = s) :
    Function.Exact (nextInclusion ha h) (toGrade F hj) := by
  subst s
  intro x
  rw [toGrade_apply, Subquotient.mk_eq_zero_iff]
  constructor
  · intro hx
    exact ⟨⟨x.val, by rw [add_single_eq_inf ha]; exact ⟨x.property, hx⟩⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ((show y.val ∈ intersectionStep F h ⊓ F j (h j + 1) by
      rw [← add_single_eq_inf ha]; exact y.property)).2

section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M}

/-- Tensoring preserves exactness if the old intersection embeds and the new one
contains every common image after tensoring. -/
theorem exact_lTensor_toGrade (ha : Antitone (F j)) (hj : h j = s)
    (K : Type*) [AddCommGroup K] [Module R K]
    (hi : Function.Injective ((intersectionStep F h).subtype.lTensor K))
    (he : range ((intersectionStep F h).subtype.lTensor K) ⊓
      range ((F j (s + 1)).subtype.lTensor K) ≤
      range ((intersectionStep F (h + Pi.single j 1)).subtype.lTensor K)) :
    Function.Exact ((nextInclusion ha h).lTensor K) ((toGrade F hj).lTensor K) := by
  subst s
  let L := F j (h j)
  let N := (F j (h j + 1)).comap L.subtype
  let u := inclusion (show intersectionStep F h ≤ L from iInf_le _ j)
  have hc : L.subtype ∘ₗ u = (intersectionStep F h).subtype := rfl
  have hn : (intersectionStep F h).subtype ∘ₗ nextInclusion ha h =
      (intersectionStep F (h + Pi.single j 1)).subtype := rfl
  intro x
  constructor
  · intro hx
    change ((N.mkQ ∘ₗ u).lTensor K) x = 0 at hx
    rw [lTensor_comp, comp_apply] at hx
    obtain ⟨z, hz⟩ := (lTensor_exact K (exact_subtype_mkQ N) N.mkQ_surjective _).mp hx
    let t := L.subtype.comp N.subtype
    let r := t.codRestrict (F j (h j + 1)) (fun y ↦ y.property)
    have ht : (F j (h j + 1)).subtype ∘ₗ r = t := rfl
    have hm : (intersectionStep F h).subtype.lTensor K x ∈
        range ((F j (h j + 1)).subtype.lTensor K) := by
      refine ⟨r.lTensor K z, ?_⟩
      rw [← comp_apply, ← lTensor_comp, ht]
      simp only [t, lTensor_comp, comp_apply, hz, ← hc]
    obtain ⟨w, hw⟩ := he (show _ ∈ _ ⊓ _ from ⟨⟨x, rfl⟩, hm⟩)
    exact ⟨w, hi (by rw [← comp_apply, ← lTensor_comp, hn]; exact hw)⟩
  · rintro ⟨y, rfl⟩
    rw [← comp_apply, ← lTensor_comp, (exact_toGrade ha rfl).linearMap_comp_eq_zero]
    simp


end

end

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

/-- Pointwise minima give upper bounds for pairs of images in the grade. -/
theorem directed_range_toGrade (ha : ∀ i, Antitone (F i)) (hd : 0 ≤ d) :
    Directed (· ≤ ·) fun b : Bounds d j s ↦ range (toGrade F b.property.1) := by
  intro b c
  have he : (b.val ⊓ c.val) j = s := by simp [b.property.1, c.property.1]
  have hl := dotProduct_le_dotProduct_of_nonneg_right
    (show b.val ⊓ c.val ≤ b.val from inf_le_left) hd
  exact ⟨⟨_, he, lt_of_le_of_lt (add_le_add_left hl _) b.property.2⟩,
    range_toGrade_mono ha _ _ inf_le_left, range_toGrade_mono ha _ _ inf_le_right⟩

/-- Every grade class can be represented inside some positive intersection. -/
theorem iSup_range_toGrade (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hk : ∃ k, k ≠ j ∧ 0 < d k) (s : ℤ) :
    ⨆ b : Bounds d j s, range (toGrade F b.property.1) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have he (i : ι) : ∃ n, (x : M) ∈ F i n :=
    (mem_iSup_of_directed _ (ha i).directed_le).mp (by rw [hex]; exact mem_top)
  classical
  choose a ha' using he
  obtain ⟨b, hb⟩ := exists_bounds_le hk (Function.update_self j s a)
  refine le_iSup (fun c : Bounds d j s ↦ range (toGrade F c.property.1)) b
    (show Submodule.Quotient.mk x ∈ range (toGrade F b.property.1) from ⟨⟨x.val, ?_⟩, rfl⟩)
  apply antitone_intersectionStep F ha hb
  rw [mem_intersectionStep]
  intro i
  by_cases e : i = j
  · subst i
    simp
  · simpa [e] using ha' i


variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M}

/-- A positive intersection has the prescribed rank, and tensoring its inclusion
identifies it with the intersection of the images in each residue field. -/
@[expose] def HasExpectedFibers (F : ι → ℤ → Submodule R M) (d : ι → ℤ) : Prop :=
  ∀ h : ι → ℤ, h ⬝ᵥ d < 1 →
    Module.Finite R (intersectionStep F h) ∧ Module.Projective R (intersectionStep F h) ∧
    ∀ p : PrimeSpectrum R,
      let K := p.asIdeal.ResidueField
      Function.Injective ((intersectionStep F h).subtype.lTensor K) ∧
      (⨅ i, range ((F i (h i)).subtype.lTensor K)) =
        range ((intersectionStep F h).subtype.lTensor K) ∧
      finrank K (K ⊗[R] intersectionStep F h) = (1 - h ⬝ᵥ d).toNat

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
  have hp (b : I) := hr b.val (by have := b.property.2; omega)
  have hn (b : I) := hr (b.val + Pi.single j 1)
    (by simpa [add_dotProduct, single_dotProduct] using b.property.2)
  have : Nonempty I := ⟨(exists_bounds_le hk (h := fun _ ↦ s) rfl).choose⟩
  have : ∀ b : I, Module.Finite R (intersectionStep F b.val) := fun b ↦ (hp b).1
  have : ∀ b : I, Module.Projective R (intersectionStep F b.val) := fun b ↦ (hp b).2.1
  have : ∀ b : I, Module.Finite R (intersectionStep F (b.val + Pi.single j 1)) :=
    fun b ↦ (hn b).1
  let f (b : I) := nextInclusion (ha j) b.val
  let g (b : I) := toGrade F b.property.1
  have he (b : I) := exact_toGrade (ha j) b.property.1
  have hc (b : I) : (intersectionStep F b.val).subtype ∘ₗ f b =
      (intersectionStep F (b.val + Pi.single j 1)).subtype := rfl
  have hi (b : I) (p : PrimeSpectrum R) :
      Function.Injective ((f b).lTensor p.asIdeal.ResidueField) := by
    apply Function.Injective.of_comp
      (f := (intersectionStep F b.val).subtype.lTensor p.asIdeal.ResidueField)
    rw [← coe_comp, ← lTensor_comp, hc]
    exact ((hn b).2.2 p).1
  have hf (b : I) (p : PrimeSpectrum R) :
      Function.Exact ((f b).lTensor p.asIdeal.ResidueField)
        ((g b).lTensor p.asIdeal.ResidueField) := by
    apply exact_lTensor_toGrade (ha j) b.property.1 _ ((hp b).2.2 p).1
    rw [← ((hn b).2.2 p).2.1, ← ((hp b).2.2 p).2.1]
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
    rw [((hp b).2.2 p).2.2, ((hn b).2.2 p).2.2, add_dotProduct, single_dotProduct, one_mul]
    have := b.property.2
    omega
  have hd' := directed_range_toGrade (j := j) (s := s) ha hd
  have hex' := iSup_range_toGrade ha hex hk s
  obtain ⟨hfin, hproj, hdim⟩ := finite_projective_of_directed_range_of_exact_fibers
    (d := fun _ ↦ (d j).toNat) f g hd' hex' he hi hf dim
  exact ⟨hfin, hproj, hdim, surjective_of_directed_range_of_exact_fibers
    (d := fun _ ↦ (d j).toNat) f g hd' hex' he hi hf dim⟩

end IntersectionStep
end Submodule
