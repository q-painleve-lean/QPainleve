/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Grade
public import QPainleve.Algebra.Module.Filtration.Simultaneous.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import QPainleve.LinearAlgebra.Exact.BaseChange
import QPainleve.LinearAlgebra.TensorProduct.Submodule
import TauCeti.Algebra.Order.Pi
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting

/-! # Positive intervals of a toric filtration -/

public section

open Module TensorProduct Submodule Submodule.IntersectionStep LinearMap

namespace QPainleve.ToricQConnection.Filtration.HasExpectedFibers

variable {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {d l r : ι → ℤ} {e : ℤ}
  (hf : HasExpectedFibers F d e) (ha : ∀ i, Antitone (F i))
  (hd : 0 ≤ d) (ht : l ⬝ᵥ d < e) (hr : r ⬝ᵥ d < e) (hl : l ≤ r)

include hf ht hr in
/-- In a positive interval the inclusion of intersections is split.
Only injectivity on closed fibers is needed for the splitting. -/
theorem exists_leftInverse_inclusion :
    ∃ t, t ∘ₗ inclusion (antitone_intersectionStep F ha hl) = LinearMap.id := by
  have := hf.finite l ht
  have := hf.projective l ht
  have := hf.finite r hr
  let f := inclusion (antitone_intersectionStep F ha hl)
  exact f.exists_leftInverse_iff_forall_injective_lTensor_residueField.mpr fun p _ ↦
    injective_lTensor_inclusion (antitone_intersectionStep F ha hl) (hf.injective r hr p)

include hf ha ht hr hl in
/-- The window quotient is finite projective even without scalar operators
or exhaustiveness. Its rank is the weighted length of the interval. -/
theorem finite_projective_interval :
    Module.Finite R ((intersectionStep F l).Subquotient (intersectionStep F r)) ∧
    Module.Projective R ((intersectionStep F l).Subquotient (intersectionStep F r)) ∧
    ∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[R] (intersectionStep F l).Subquotient (intersectionStep F r)) =
      ((r - l) ⬝ᵥ d).toNat := by
  have := hf.finite l ht
  have := hf.projective l ht
  let f := inclusion (antitone_intersectionStep F ha hl)
  unfold Subquotient
  rw [← range_inclusion _ _ (antitone_intersectionStep F ha hl)]
  obtain ⟨hfin, hproj, hrank⟩ := finite_projective_of_split_exact
    f.exact_map_mkQ_range (Submodule.mkQ_surjective _) (hf.exists_leftInverse_inclusion ha ht hr hl)
  refine ⟨hfin, hproj, fun p ↦ ?_⟩
  have heq := hrank p.asIdeal.ResidueField
  rw [hf.rank r hr p, hf.rank l ht p] at heq
  rw [sub_dotProduct]
  exact Nat.add_right_cancel (heq.trans (by omega))

include hf ha hd hr in
/-- Each grade below the upper bound lifts while retaining the other upper bounds. -/
theorem hasGradeLifts (hex : ∀ i, ⨆ n, F i n = ⊤) : Subquotient.HasGradeLifts F l r := by
  classical
  rw [Subquotient.hasGradeLifts_iff]
  intro i s hs x hx
  let b := Function.update r i s
  have hb : b i = s := Function.update_self ..
  have he : b + Pi.single i 1 ≤ r := by
    have hb' : b ≤ r := update_le_self_iff.mpr hs.2.le
    rw [← le_sub_iff_add_le', Pi.single_le_iff_of_nonneg (sub_nonneg.mpr hb'), Pi.sub_apply,
      le_sub_iff_add_le', hb]
    exact Int.add_one_le_of_lt hs.2
  have hlt := lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right he hd) hr
  rw [add_dotProduct, single_dotProduct, one_mul] at hlt
  obtain ⟨y, hy⟩ := (finite_projective_grade ha hex (hd i) hf s
    (fun _ ↦ exists_bounds_le_of_nonempty (fun k _ ↦ hd k) ⟨⟨b, hb, hlt⟩⟩)).2.2.2
    ⟨b, hb, hlt⟩ (Submodule.Quotient.mk (⟨x, hx⟩ : F i s))
  have hm := (mem_intersectionStep F).mp y.property
  refine ⟨y.val, by simpa only [hb] using hm i, fun j h ↦ ?_, ?_⟩
  · simpa [b, h] using hm j
  · rw [toGrade_apply] at hy
    have he := (Submodule.Quotient.eq _).mp hy.symm
    exact he

end QPainleve.ToricQConnection.Filtration.HasExpectedFibers
