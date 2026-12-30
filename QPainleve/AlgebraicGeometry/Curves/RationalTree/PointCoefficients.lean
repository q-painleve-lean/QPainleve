/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Coevaluation
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Coefficients.SingleDegree

/-! # The shifted dual coefficient of a point on a rational tree -/

public section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory DerivedCategory
open CategoryTheory.Pretriangulated CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules LineBundleClass

universe u w

namespace AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [IsLocallyNoetherian X] [HasDerivedCategory.{u} X.Modules]
    [HasDerivedCategory.{w} (ModuleCat.{u} k)]
    {p : X} [IsRegularLocalRing (X.presheaf.stalk p)]
    {N : InvertibleSheaf X} {I : X.IdealSheafData} {d : ℕ}
    (hN : HasNonnegativeTreeDegree k N I d) (D : InvertibleSheaf X)
    (h₀ : Function.Surjective (baseRingToGlobalSections k X))
    (hH : ∀ i : ℕ, Subsingleton (Cohomology (𝟙_ X.Modules) (i + 1)))

local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "P" => (Functor.obj F (skyscraperResidueField p))
local notation "B" => (Functor.obj F D.obj)
local notation "C" => (DerivedCategory X.Modules)
local notation "L" => ObjectProperty.triangEnvelope (ObjectProperty.singleton B)

include hN h₀ hH

/-- For any test line on the tree in the restricted class of the coevaluation
line times a nonnegative tree twist, dual maps into its shifted direct image
are concentrated in degree zero. Their rank is independent of the point. -/
theorem singleDegreeProperty_coevaluationCoefficients
    (M : InvertibleSheaf I.subscheme)
    (hm : LineBundleClass.mk M = LineBundleClass.pullback I.subschemeι
      (LineBundleClass.mk D * LineBundleClass.mk N))
    (hd : ringKrullDim (X.presheaf.stalk p) = 2)
    (hr : (X ↘ Spec (.of k)).residueDegree p = 1)
    (hI : p ∈ I.support → ∃ x : X.presheaf.stalk p, IsSMulRegular (X.presheaf.stalk p) x ∧
      I.stalkIdeal p = Ideal.span {x})
    {A Y : C} {π : A ⟶ P} {δ : P ⟶ Y} {w : Y ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk π δ w ∈ distTriang _)
    (hA : (L).leftOrthogonal A) (hY : (L) Y) :
    singleDegreeProperty k 0 (d + 1)
      ((coevaluationCoefficients k ((F).obj ((pushforward I.subschemeι).obj M.obj)) 1).obj A) := by
  let L' := D.tensorProduct N
  obtain ⟨e⟩ := mk_eq_mk_iff.mp
    (show LineBundleClass.mk ((InvertibleSheaf.pullback I.subschemeι).obj L') =
        LineBundleClass.mk M by rw [← pullback_mk, hm, mk_tensorProduct])
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L'
  let u := (F).mapIso ((α_ D.obj N.obj I.pushforwardSubscheme).symm ≪≫
    whiskerRightIso (D.tensorProductObjIso N).symm _ ≪≫
    I.tensorPushforwardSubschemeIso E ≪≫ (pushforward I.subschemeι).mapIso
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj I.subschemeι E) ≪≫
        (eqToIso (InvertibleSheaf.pullback_obj_obj I.subschemeι L')).symm ≪≫ e))
  let v (i : ℤ) := Linear.homCongr k (Iso.refl A) ((shiftFunctor _ i).mapIso u)
  obtain ⟨hf, hrank, hv⟩ := hN.finite_and_finrank_hom_shift_one_and_subsingleton_of_coevaluation
    D h₀ hH hd hr hI hT hA hY
  rw [singleDegreeProperty_coevaluationCoefficients_iff, sub_zero]
  exact ⟨fun i hi ↦ (v i).toEquiv.subsingleton_congr.mp (hv i hi),
    Module.Finite.equiv (v 1), (v 1).finrank_eq.symm.trans hrank⟩

end AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree
