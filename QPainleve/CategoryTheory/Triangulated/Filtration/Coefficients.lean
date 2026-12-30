/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Dual.Basic
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Coefficients.Envelope

/-! # Computing a coevaluation coefficient on a distinguished factor -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CategoryTheory.ObjectProperty

universe u v w

namespace CategoryTheory.ComposableArrows.DistinguishedFactors

variable {C : Type*} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {n m : ℕ} {M : ComposableArrows C n} {N : ComposableArrows C m}
    (T : M.DistinguishedFactors) (U : N.DistinguishedFactors) (i : Fin n) (j : Fin m)
    {E F : C} (hE : (singleton E).triangEnvelope (T.obj i))
    (h₀ : ∀ t : ℤ, Subsingleton (M.left ⟶ F⟦t⟧))
    (h : ∀ l, l ≠ i → (singleton F).triangEnvelope.leftOrthogonal (T.obj l))
    (hE' : (singleton E).triangEnvelope (U.obj j))
    (h₀' : ∀ t : ℤ, Subsingleton (N.left ⟶ F⟦t⟧))
    (h' : ∀ l, l ≠ j → (singleton F).triangEnvelope.leftOrthogonal (U.obj l))
    (R : Type u) [CommRing R] [Linear R C] {f : E ⟶ F}
    (hf : ∀ t : ℤ, Function.Bijective (fun g : E ⟶ E⟦t⟧ ↦ g ≫ f⟦t⟧'))
    {a : M.obj i.succ ⟶ N.obj j.succ} {b : M.right ⟶ N.right} {c : T.obj i ⟶ U.obj j}
    (hb : M.map (homOfLE (Fin.le_last i.succ)) ≫ b =
      a ≫ N.map (homOfLE (Fin.le_last j.succ)))
    (hc : T.π i ≫ c = a ≫ U.π j)

variable (d : ℤ)

/-- The graded test on the last object agrees with the same test on the
selected factor. This requires no generator for the selected factor. -/
def dualShiftGradingIsoFactor :
    (dualShiftGrading R F d).obj M.right ≅ (dualShiftGrading R F d).obj (T.obj i) :=
  GradedObject.isoMk _ _ fun r ↦
    eqToIso (dualShiftGrading_obj R F d M.right r) ≪≫
      (T.homLinearEquiv i (leftOrthogonal_of_subsingleton h₀) h R
        ((singleton F).triangEnvelope.le_shift (d - r) F
          ((singleton F).le_triangEnvelope _ (by simp)))).dualMap.toModuleIso ≪≫
      (eqToIso (dualShiftGrading_obj R F d (T.obj i) r)).symm

@[reassoc (attr := simp)]
lemma dualShiftGradingIsoFactor_hom_apply (r : ℤ) :
    (T.dualShiftGradingIsoFactor i h₀ h R d).hom r ≫
        eqToHom (dualShiftGrading_obj R F d (T.obj i) r) =
      eqToHom (dualShiftGrading_obj R F d M.right r) ≫
        (T.homLinearEquiv i (leftOrthogonal_of_subsingleton h₀) h R
          ((singleton F).triangEnvelope.le_shift (d - r) F
            ((singleton F).le_triangEnvelope _ (by simp)))).dualMap.toModuleIso.hom := by
  simp [dualShiftGradingIsoFactor, GradedObject.isoMk]

/-- The graded comparison is dual to extension through the filtration in every
degree. It is defined over any commutative ring. -/
def dualShiftGradingIso :
    (dualShiftGrading R F d).obj M.right ≅ (dualShiftGrading R E d).obj (T.obj i) :=
  GradedObject.isoMk _ _ fun r ↦
    eqToIso (dualShiftGrading_obj R F d M.right r) ≪≫
      (T.dualHomLinearEquiv i hE h₀ h R hf (d - r)).dualMap.toModuleIso ≪≫
      (eqToIso (dualShiftGrading_obj R E d (T.obj i) r)).symm

@[reassoc (attr := simp)]
lemma dualShiftGradingIso_hom_apply (r : ℤ) :
    (T.dualShiftGradingIso i hE h₀ h R hf d).hom r ≫
        eqToHom (dualShiftGrading_obj R E d (T.obj i) r) =
      eqToHom (dualShiftGrading_obj R F d M.right r) ≫
        (T.dualHomLinearEquiv i hE h₀ h R hf (d - r)).dualMap.toModuleIso.hom := by
  simp [dualShiftGradingIso, GradedObject.isoMk]

include hb hc in
@[reassoc]
lemma dualShiftGradingIso_hom_naturality :
    (dualShiftGrading R F d).map b ≫ (U.dualShiftGradingIso j hE' h₀' h' R hf d).hom =
      (T.dualShiftGradingIso i hE h₀ h R hf d).hom ≫ (dualShiftGrading R E d).map c := by
  apply GradedObject.hom_ext
  intro r
  change (dualShiftGrading R F d).map b r ≫ (U.dualShiftGradingIso j hE' h₀' h' R hf d).hom r =
    (T.dualShiftGradingIso i hE h₀ h R hf d).hom r ≫ (dualShiftGrading R E d).map c r
  rw [← cancel_mono (eqToHom (dualShiftGrading_obj R E d (U.obj j) r))]
  simp only [dualShiftGrading_map, Category.assoc, dualShiftGradingIso_hom_apply,
    dualShiftGradingIso_hom_apply_assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  apply congrArg (fun u ↦ eqToHom (dualShiftGrading_obj R F d M.right r) ≫ u)
  apply ModuleCat.hom_ext
  ext x g
  exact congrArg x (T.dualHomLinearEquiv_naturality i hE h₀ h R hf U j hE' h₀' h' hb hc _ g).symm

variable [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]

/-- The coefficient complex is unchanged when passing to the sole factor
detected by the test. No projectivity or finiteness of the Hom modules is needed. -/
def coevaluationCoefficientsIsoFactor :
    (coevaluationCoefficients R F d).obj M.right ≅
      (coevaluationCoefficients R F d).obj (T.obj i) :=
  (eqToIso (coevaluationCoefficients_def R F d)).app M.right ≪≫
    (ofGradedObject _).mapIso (T.dualShiftGradingIsoFactor i h₀ h R d) ≪≫
      (eqToIso (coevaluationCoefficients_def R F d)).symm.app (T.obj i)

lemma coevaluationCoefficientsIsoFactor_def :
    T.coevaluationCoefficientsIsoFactor i h₀ h R d =
      (eqToIso (coevaluationCoefficients_def R F d)).app M.right ≪≫
        (ofGradedObject _).mapIso (T.dualShiftGradingIsoFactor i h₀ h R d) ≪≫
          (eqToIso (coevaluationCoefficients_def R F d)).symm.app (T.obj i) := by rfl

/-- The coefficient of the entire filtration at a dual test object is the
coefficient of the selected factor at its generator. -/
def coevaluationCoefficientsIso :
    (coevaluationCoefficients R F d).obj M.right ≅
      (coevaluationCoefficients R E d).obj (T.obj i) :=
  (eqToIso (coevaluationCoefficients_def R F d)).app M.right ≪≫
    (ofGradedObject _).mapIso (T.dualShiftGradingIso i hE h₀ h R hf d) ≪≫
      (eqToIso (coevaluationCoefficients_def R E d)).symm.app (T.obj i)

/-- The comparison is the realization of the graded isomorphism, including
over coefficient rings where homology need not determine a morphism. -/
lemma coevaluationCoefficientsIso_def :
    T.coevaluationCoefficientsIso i hE h₀ h R hf d =
      (eqToIso (coevaluationCoefficients_def R F d)).app M.right ≪≫
        (ofGradedObject _).mapIso (T.dualShiftGradingIso i hE h₀ h R hf d) ≪≫
          (eqToIso (coevaluationCoefficients_def R E d)).symm.app (T.obj i) := by rfl

include hb hc in
@[reassoc]
lemma coevaluationCoefficientsIso_hom_naturality :
    (coevaluationCoefficients R F d).map b ≫
        (U.coevaluationCoefficientsIso j hE' h₀' h' R hf d).hom =
      (T.coevaluationCoefficientsIso i hE h₀ h R hf d).hom ≫
        (coevaluationCoefficients R E d).map c := by
  simp only [coevaluationCoefficientsIso_def, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [NatTrans.naturality_assoc, ← NatTrans.naturality
    (eqToIso (coevaluationCoefficients_def R E d)).symm.hom c,
    Functor.comp_map (dualShiftGrading R F d), Functor.comp_map (dualShiftGrading R E d),
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    T.dualShiftGradingIso_hom_naturality U i j hE h₀ h hE' h₀' h' R hf hb hc d]

@[reassoc (attr := simp)]
lemma coevaluationCoefficientsIso_hom_homology (r : ℤ) :
    (homologyFunctor _ r).map (T.coevaluationCoefficientsIso i hE h₀ h R hf d).hom ≫
        (coevaluationCoefficientsHomologyIso R E d (T.obj i) r).hom =
      (coevaluationCoefficientsHomologyIso R F d M.right r).hom ≫
        (T.dualHomLinearEquiv i hE h₀ h R hf (d - r)).dualMap.toModuleIso.hom := by
  have hn := congrFun ((ofGradedObjectCompGradedHomologyFunctorIso _).hom.naturality
    (T.dualShiftGradingIso i hE h₀ h R hf d).hom) r
  simp only [coevaluationCoefficientsIso_def, coevaluationCoefficientsHomologyIso_hom,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, eqToIso.hom,
    eqToIso.inv, eqToHom_app, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← T.dualShiftGradingIso_hom_apply i hE h₀ h R hf d r]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun z ↦ z ≫ eqToHom (dualShiftGrading_obj R E d (T.obj i) r)) hn

@[reassoc (attr := simp)]
lemma coevaluationCoefficientsIso_inv_homology (r : ℤ) :
    (homologyFunctor _ r).map (T.coevaluationCoefficientsIso i hE h₀ h R hf d).inv ≫
        (coevaluationCoefficientsHomologyIso R F d M.right r).hom =
      (coevaluationCoefficientsHomologyIso R E d (T.obj i) r).hom ≫
        (T.dualHomLinearEquiv i hE h₀ h R hf (d - r)).dualMap.toModuleIso.inv := by
  exact (CommSq.horiz_inv
    (f := (homologyFunctor _ r).mapIso (T.coevaluationCoefficientsIso i hE h₀ h R hf d))
    (i := (T.dualHomLinearEquiv i hE h₀ h R hf (d - r)).dualMap.toModuleIso)
    ⟨T.coevaluationCoefficientsIso_hom_homology i hE h₀ h R hf d r⟩).w

include hb hc in
@[reassoc]
lemma coevaluationCoefficientsIso_inv_naturality :
    (coevaluationCoefficients R E d).map c ≫
        (U.coevaluationCoefficientsIso j hE' h₀' h' R hf d).inv =
      (T.coevaluationCoefficientsIso i hE h₀ h R hf d).inv ≫
        (coevaluationCoefficients R F d).map b := by
  exact (CommSq.vert_inv
    (g := T.coevaluationCoefficientsIso i hE h₀ h R hf d)
    (h := U.coevaluationCoefficientsIso j hE' h₀' h' R hf d)
    ⟨T.coevaluationCoefficientsIso_hom_naturality U i j hE h₀ h hE' h₀' h' R hf hb hc d⟩).w

include hb hc hf hE hE' h₀ h₀' h h' in
/-- The arrow on the selected factors is an isomorphism exactly when the
coefficient map on the final objects is an isomorphism. The factors may occur
at different indices and the two filtrations may have different lengths. -/
theorem isIso_coevaluationCoefficients_map_iff_isIso_factor
    (k : Type u) [Field k] [Linear k C] [HasDerivedCategory.{w} (ModuleCat.{max u v} k)]
    (d : ℤ) :
    IsIso ((coevaluationCoefficients k F d).map b) ↔ IsIso c := by
  rw [← isIso_comp_right_iff _
      (U.coevaluationCoefficientsIso j hE' h₀' h' k hf d).hom,
    T.coevaluationCoefficientsIso_hom_naturality U i j hE h₀ h hE' h₀' h' k hf hb hc d,
    isIso_comp_left_iff,
    isIso_coevaluationCoefficients_map_iff_of_mem_triangEnvelope k E d c hE hE']

section

variable {J : Type*} [Category* J] {L : J ⥤ ComposableArrows C n}
    (S : ∀ x, (L.obj x).DistinguishedFactors) {Y : J ⥤ C}
    (e : ∀ x, (S x).obj i ≅ Y.obj x)
    (he : ∀ {x y : J} (g : x ⟶ y),
      (S x).π i ≫ (e x).hom ≫ Y.map g = (L.map g).app i.succ ≫ (S y).π i ≫ (e y).hom)
    (hY : ∀ x, (singleton E).triangEnvelope ((S x).obj i))
    (hz : ∀ x, ∀ t : ℤ, Subsingleton ((L.obj x).left ⟶ F⟦t⟧))
    (ho : ∀ x, ∀ l, l ≠ i → (singleton F).triangEnvelope.leftOrthogonal ((S x).obj l))

/-- The selected factors recover the whole coefficient diagram, including its
transition maps. Only compatibility at the chosen stage is needed. -/
def diagramCoevaluationCoefficientsIso :
    (L ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n)) ⋙ coevaluationCoefficients R F d ≅
      Y ⋙ coevaluationCoefficients R E d :=
  NatIso.ofComponents (fun x ↦
    (S x).coevaluationCoefficientsIso i (hY x) (hz x) (ho x) R hf d ≪≫
      (coevaluationCoefficients R E d).mapIso (e x)) fun {x y} g ↦ by
    let c := (e x).hom ≫ Y.map g ≫ (e y).inv
    have hc : (S x).π i ≫ c = (L.map g).app i.succ ≫ (S y).π i := by
      dsimp only [c]
      rw [← Category.assoc _ (Y.map g), ← Category.assoc, he g]
      simp
    have hb := (L.map g).naturality (homOfLE (Fin.le_last i.succ))
    have hcomp := (S x).coevaluationCoefficientsIso_hom_naturality (S y) i i
      (hY x) (hz x) (ho x) (hY y) (hz y) (ho y) R hf hb hc d
    dsimp only [Functor.comp_map, evaluation_obj_map, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, hcomp, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    simp [c]

@[simp]
lemma diagramCoevaluationCoefficientsIso_hom_app (x : J) :
    (diagramCoevaluationCoefficientsIso i R hf d S e he hY hz ho).hom.app x =
      ((S x).coevaluationCoefficientsIso i (hY x) (hz x) (ho x) R hf d).hom ≫
        (coevaluationCoefficients R E d).map (e x).hom := by rfl

@[simp]
lemma diagramCoevaluationCoefficientsIso_inv_app (x : J) :
    (diagramCoevaluationCoefficientsIso i R hf d S e he hY hz ho).inv.app x =
      (coevaluationCoefficients R E d).map (e x).inv ≫
        ((S x).coevaluationCoefficientsIso i (hY x) (hz x) (ho x) R hf d).inv := by rfl

end

end CategoryTheory.ComposableArrows.DistinguishedFactors
