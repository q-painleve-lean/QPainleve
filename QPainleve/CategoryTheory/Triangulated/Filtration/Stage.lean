/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Diagram
public import QPainleve.CategoryTheory.Triangulated.Filtration.Coefficients
public import QPainleve.CategoryTheory.Linear.HasHomInDegreeZero
import QPainleve.CategoryTheory.Linear.ScalarEndomorphism

/-! # Recovering the coefficient diagram at a filtration stage -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CategoryTheory.ObjectProperty

universe u v w

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {n : ℕ} {E F : C} (k : Type u) [Field k] [Linear k C]
    [HasDerivedCategory.{w} (ModuleCat.{max u v} k)]
    (R : Type u) [CommRing R] [Linear R C]
    [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]
    {J : Type*} [Category* J] {L : J ⥤ ComposableArrows C n}
    (T : ∀ x, (L.obj x).DistinguishedFactors) (i : Fin n)
    (h : ∀ x, (singleton E).triangEnvelope.leftOrthogonal ((L.obj x).obj i.castSucc))
    (ht : ∀ x, (singleton E).triangEnvelope ((T x).obj i))

/-- Projection gives an isomorphism on coefficients when the preceding
stage is left orthogonal to the test. -/
noncomputable def stageCoefficientIso (d : ℤ) :
    (L ⋙ (evaluation (Fin (n + 1)) C).obj i.succ) ⋙ coevaluationCoefficients R E d ≅
      factorFunctor T i h ht ⋙ coevaluationCoefficients R E d := by
  let π := Functor.whiskerRight (factorProjection T i h ht) (coevaluationCoefficients R E d)
  have he (x : J) : IsIso (π.app x) := by
    dsimp only [π, Functor.whiskerRight_app]
    rw [factorProjection_app]
    exact isIso_coevaluationCoefficients_map_of_bijective_precomp R E d _
      ((leftOrthogonal_obj₁_iff_bijective_precomp ((T x).distinguished i) E).mp (h x))
  have := NatIso.isIso_of_isIso_app π
  exact asIso π

@[simp]
lemma stageCoefficientIso_hom_app (d : ℤ) (x : J) :
    (stageCoefficientIso R T i h ht d).hom.app x =
      (coevaluationCoefficients R E d).map ((T x).π i) := by
  simp [stageCoefficientIso, factorProjection_app]
  rfl

@[simp]
lemma stageCoefficientIso_inv_app (d : ℤ) (x : J) :
    (stageCoefficientIso R T i h ht d).inv.app x =
      letI := isIso_coevaluationCoefficients_map_of_bijective_precomp R E d ((T x).π i)
        ((leftOrthogonal_obj₁_iff_bijective_precomp ((T x).distinguished i) E).mp (h x))
      inv ((coevaluationCoefficients R E d).map ((T x).π i)) := by
  have hi : IsIso ((coevaluationCoefficients R E d).map ((T x).π i)) :=
    isIso_coevaluationCoefficients_map_of_bijective_precomp R E d ((T x).π i)
      ((leftOrthogonal_obj₁_iff_bijective_precomp ((T x).distinguished i) E).mp (h x))
  apply (cancel_epi ((stageCoefficientIso R T i h ht d).hom.app x)).mp
  rw [Iso.hom_inv_id_app, stageCoefficientIso_hom_app]
  exact (IsIso.hom_inv_id ((coevaluationCoefficients R E d).map ((T x).π i))).symm

include h ht in
/-- A rank-one dual test on the final objects computes the coefficient
diagram of the generator at its own stage. The comparison depends on
a nonzero pairing map, while its existence is independent of that choice. -/
theorem nonempty_stageCoefficientIso_of_dual
    (ho : ∀ t : ℤ, t ≠ 0 → Subsingleton (E ⟶ E⟦t⟧))
    (he : Function.Surjective (algebraMap k (End E)))
    (hp : HasHomInDegreeZero k E F 1)
    (hz : ∀ x, ∀ t : ℤ, Subsingleton ((L.obj x).left ⟶ F⟦t⟧))
    (hoff : ∀ x, ∀ l, l ≠ i → (singleton F).triangEnvelope.leftOrthogonal ((T x).obj l))
    (d : ℤ) :
    Nonempty ((L ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n)) ⋙
      coevaluationCoefficients k F d ≅
        (L ⋙ (evaluation (Fin (n + 1)) C).obj i.succ) ⋙ coevaluationCoefficients k E d) := by
  have := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank k (E ⟶ F) by rw [hp.finrank]; exact Nat.one_pos)
  obtain ⟨f, hf⟩ := exists_ne (0 : E ⟶ F)
  have hb := Linear.bijective_postcomp_shift_of_finrank_eq_one he ho hp.vanishing hp.finrank hf
  refine ⟨?_ ≪≫ (stageCoefficientIso k T i h ht d).symm⟩
  refine DistinguishedFactors.diagramCoevaluationCoefficientsIso i k hb d T
    (fun _ ↦ Iso.refl _) ?_ ht hz hoff
  intro x y g
  change (T x).π i ≫ 𝟙 ((T x).obj i) ≫ (T x).map (T y) i (h x) (ht y) (L.map g) =
    (L.map g).app i.succ ≫ (T y).π i ≫ 𝟙 ((T y).obj i)
  simp

end CategoryTheory.ComposableArrows
