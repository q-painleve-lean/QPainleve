/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Grade
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting
import TauCeti.LinearAlgebra.Exact

/-! # Positive intervals of a toric filtration -/

public section

open Module TensorProduct Submodule LinearMap

namespace QPainleve.ToricQConnection.Filtration.HasExpectedFibers

variable {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {d l r : ι → ℤ}
  (hf : HasExpectedFibers F d) (ha : ∀ i, Antitone (F i))
  (hd : 0 ≤ d) (hr : r ⬝ᵥ d < 1) (hl : l ≤ r)

include hf hd hr in
/-- In a positive interval the inclusion of intersections is split.
Only injectivity on closed fibers is needed for the splitting. -/
theorem exists_leftInverse_inclusion :
    ∃ t, t ∘ₗ inclusion (antitone_intersectionStep F ha hl) = LinearMap.id := by
  have ht := lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right hl hd) hr
  have := hf.finite l ht
  have := hf.projective l ht
  have := hf.finite r hr
  have := hf.projective r hr
  let f := inclusion (antitone_intersectionStep F ha hl)
  apply f.exists_leftInverse_iff_forall_injective_lTensor_residueField.mpr
  intro p hp
  apply Function.Injective.of_comp (f := (intersectionStep F l).subtype.lTensor p.ResidueField)
  rw [← LinearMap.coe_comp, ← lTensor_comp, subtype_comp_inclusion]
  exact hf.injective r hr p

include hf ha hd hr hl in
/-- The window quotient is finite projective even without scalar operators
or exhaustiveness. Its rank is the weighted length of the interval. -/
theorem finite_projective_interval :
    Module.Finite R ((intersectionStep F l).Subquotient (intersectionStep F r)) ∧
    Module.Projective R ((intersectionStep F l).Subquotient (intersectionStep F r)) ∧
    ∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[R] (intersectionStep F l).Subquotient (intersectionStep F r)) =
      ((r - l) ⬝ᵥ d).toNat := by
  have ht := lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right hl hd) hr
  have := hf.finite l ht
  have := hf.projective l ht
  let f := inclusion (antitone_intersectionStep F ha hl)
  obtain ⟨t, h⟩ := hf.exists_leftInverse_inclusion ha hd hr hl
  change t ∘ₗ f = LinearMap.id at h
  have hi := injective_of_comp_eq_id _ _ h
  have he := ((exact_map_mkQ_range f).split_tfae hi (mkQ_surjective _)).out 2 1
  obtain ⟨s, hs⟩ := he.mp ⟨t, h⟩
  unfold Subquotient
  rw [← range_inclusion _ _ (antitone_intersectionStep F ha hl)]
  refine ⟨inferInstance, Module.Projective.of_split _ _ hs, fun p ↦ ?_⟩
  have hi' : Function.Injective (f.lTensor p.asIdeal.ResidueField) := by
    apply injective_of_comp_eq_id _ (t.lTensor p.asIdeal.ResidueField)
    rw [← lTensor_comp, h, lTensor_id]
  have heq := finrank_baseChange_quotient_range_add f p.asIdeal.ResidueField hi'
  rw [hf.rank r hr p, hf.rank l ht p] at heq
  rw [sub_dotProduct]
  exact Nat.add_right_cancel (heq.trans (by omega))

end QPainleve.ToricQConnection.Filtration.HasExpectedFibers
