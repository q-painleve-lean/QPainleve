/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence

/-! # Ranks of finite sums of complexes concentrated in one degree -/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace DerivedCategory.singleDegreeProperty

variable {R : Type u} [CommRing R] [HasDerivedCategory.{v} (ModuleCat.{u} R)]
    {j : ℤ} {ι : Type} [Fintype ι]

/-- A finite sum of complexes of fixed degree has the same degree,
with ranks added. -/
theorem biproduct {X : ι → DerivedCategory (ModuleCat.{u} R)} {r : ι → ℕ}
    (h : ∀ i, singleDegreeProperty R j (r i) (X i)) :
    singleDegreeProperty R j (∑ i, r i) (⨁ X) := by
  choose M hM e using fun i ↦ (singleDegreeProperty_iff R j (r i) _).mp (h i)
  let F := singleFunctor (ModuleCat.{u} R) j
  refine (singleDegreeProperty_iff R j _ _).mpr ⟨ModuleCat.of R (∀ i, M i), ?_,
    ⟨Limits.biproduct.mapIso (g := F.obj ∘ M) (fun i ↦ (e i).some) ≪≫ (F.mapBiproduct M).symm ≪≫
      F.mapIso (ModuleCat.biproductIsoPi M)⟩⟩
  have hm := fun i ↦ TauCeti.CommAlgCat.finiteProjectiveOfRank_prop_iff.mp (hM i)
  have : ∀ i, Module.Finite R (M i) := fun i ↦ (hm i).1.1
  have : ∀ i, Module.Projective R (M i) := fun i ↦ (hm i).1.2
  apply TauCeti.CommAlgCat.finiteProjectiveOfRank_prop_iff.mpr
  refine ⟨⟨inferInstanceAs (Module.Finite R (∀ i, M i)),
    inferInstanceAs (Module.Projective R (∀ i, M i))⟩, fun p ↦ ?_⟩
  change Module.rankAtStalk (R := R) (∀ i, M i) p = _
  rw [Module.rankAtStalk_pi, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ (hm i).2 p

/-- An additive realization sending one copy of the generator to a
line sends a sum of `r` copies to a rank `r` complex in the same degree. -/
theorem of_iso_biproduct {C : Type*} [Category* C] [Preadditive C]
    {E X : C} {r : ℕ} [HasBiproduct (fun _ : Fin r ↦ E)]
    (S : C ⥤ DerivedCategory (ModuleCat.{u} R)) [S.Additive]
    (e : X ≅ ⨁ fun _ : Fin r ↦ E) (h : singleDegreeProperty R j 1 (S.obj E)) :
    singleDegreeProperty R j r (S.obj X) := by
  let t := S.mapIso e ≪≫ S.mapBiproduct _
  apply (singleDegreeProperty R j r).prop_of_iso t.symm
  simpa [Function.comp_def] using biproduct (fun _ : Fin r ↦ h)

end DerivedCategory.singleDegreeProperty
