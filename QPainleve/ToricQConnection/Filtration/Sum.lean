/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Grade
import QPainleve.RingTheory.LocalProperties.Fiber.Submodule
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Sums of positive windows

At a pair of bounds with positive common refinement, the expected
dimensions force the sum to fill the window at the pointwise minimum.
Only maximal fibers enter the dimension argument.
-/

public section

open Module Submodule LinearMap

namespace QPainleve.ToricQConnection.Filtration.HasExpectedFibers

variable {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {d h g : ι → ℤ} {e : ℤ}

private theorem finrank_image (hr : HasExpectedFibers F d e) (p : Ideal R) [p.IsMaximal]
    (hh : h ⬝ᵥ d < e) :
    finrank p.ResidueField ((intersectionStep F h).baseChange p.ResidueField) =
      (e - h ⬝ᵥ d).toNat := by
  have hi : Function.Injective ((intersectionStep F h).subtype.baseChange p.ResidueField) :=
    hr.injective h hh p
  exact (finrank_range_of_inj hi).trans (hr.rank h hh ⟨p, inferInstance⟩)

private theorem inf_image (hr : HasExpectedFibers F d e) (ha : ∀ i, Antitone (F i))
    (p : Ideal R) [p.IsMaximal] (hh : h ⬝ᵥ d < e) (hg : g ⬝ᵥ d < e)
    (hs : (h ⊔ g) ⬝ᵥ d < e) :
    (intersectionStep F h).baseChange p.ResidueField ⊓
      (intersectionStep F g).baseChange p.ResidueField =
      (intersectionStep F (h ⊔ g)).baseChange p.ResidueField := by
  apply Submodule.restrictScalars_injective R _ _
  change range ((intersectionStep F h).subtype.lTensor p.ResidueField) ⊓
    range ((intersectionStep F g).subtype.lTensor p.ResidueField) =
    range ((intersectionStep F (h ⊔ g)).subtype.lTensor p.ResidueField)
  rw [← hr.intersection _ hh, ← hr.intersection _ hg, ← hr.intersection _ hs, ← iInf_inf_eq]
  refine iInf_congr fun i ↦ ?_
  have hm : Antitone fun n ↦ (F i n).baseChange p.ResidueField :=
    fun _ _ hle ↦ baseChange_mono _ (ha i hle)
  exact congrArg (Submodule.restrictScalars R) (hm.map_sup (h i) (g i)).symm

/-- At positive common refinement the pointwise minimum computes the sum. -/
theorem sup_intersectionStep (hr : HasExpectedFibers F d e) (ha : ∀ i, Antitone (F i))
    (hd : 0 ≤ d) (hs : (h ⊔ g) ⬝ᵥ d < e) :
    intersectionStep F h ⊔ intersectionStep F g = intersectionStep F (h ⊓ g) := by
  have hp {b : ι → ℤ} (hb : b ≤ h ⊔ g) :=
    lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right hb hd) hs
  have hh := hp (b := h) le_sup_left
  have hg := hp (b := g) le_sup_right
  have hi := hp (b := h ⊓ g) inf_le_sup
  have := hr.finite _ hi
  have := hr.finite _ hh
  have := hr.finite _ hg
  have hl := sup_le (antitone_intersectionStep F ha (show h ⊓ g ≤ h from inf_le_left))
    (antitone_intersectionStep F ha inf_le_right)
  apply eq_of_le_of_baseChange_eq_residueField hl (hr.injective _ hi)
  intro p _
  have hf (U : Submodule R M) [Module.Finite R U] :
      Module.Finite p.ResidueField (U.baseChange p.ResidueField) :=
    Module.Finite.range (U.subtype.baseChange p.ResidueField)
  have := hf (intersectionStep F (h ⊓ g))
  have := hf (intersectionStep F h)
  have := hf (intersectionStep F g)
  apply eq_of_le_of_finrank_eq (baseChange_mono _ hl)
  rw [baseChange_sup, finrank_image hr p hi]
  have he := finrank_sup_add_finrank_inf_eq ((intersectionStep F h).baseChange p.ResidueField)
    ((intersectionStep F g).baseChange p.ResidueField)
  rw [inf_image hr ha p hh hg hs, finrank_image hr p hs, finrank_image hr p hh,
    finrank_image hr p hg] at he
  have he' := congrArg (· ⬝ᵥ d) (inf_add_sup h g)
  simp only [add_dotProduct] at he'
  omega

end QPainleve.ToricQConnection.Filtration.HasExpectedFibers
