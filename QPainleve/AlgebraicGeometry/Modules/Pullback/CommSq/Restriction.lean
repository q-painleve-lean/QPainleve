/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.AlgebraicGeometry.Modules.Linear

/-!
# Restricting a morphism between pullbacks

For a commutative square `k ≫ p = t ≫ j`, restrict a map between pullbacks along `p` to
a map between pullbacks along `t`. Both a further restriction and a further base change
can be computed by pasting squares.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Pseudofunctor
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

universe u

namespace CategoryTheory.CommSq

variable {X Y U V : Scheme.{u}} {p : V ⟶ U} {t : Y ⟶ X}
    {j : X ⟶ U} {k : Y ⟶ V} (D : CommSq k t p j)
    {E F : U.Modules}

/-- Restrict a map on the base change to the base change of the restriction along `j`. -/
def restrictPullbackHom (f : (pullback p).obj E ⟶ (pullback p).obj F) :
    (pullback t).obj ((pullback j).obj E) ⟶ (pullback t).obj ((pullback j).obj F) :=
  pullHomMapObj (F := modulesPseudofunctor) j (f₁ := p) (f₂ := p) f k t t D.w D.w

/-- In the canonical pullback comparisons, restriction is pullback along `k`. -/
theorem restrictPullbackHom_eq (f : (pullback p).obj E ⟶ (pullback p).obj F) :
    restrictPullbackHom D f =
      (pullbackCompIsoOfCommSq D).inv.app E ≫ (pullback k).map f ≫
        (pullbackCompIsoOfCommSq D).hom.app F := by
  unfold restrictPullbackHom
  erw [pullHomMapObj_def, modulesPseudofunctor_pullHom,
    modulesPseudofunctor_mapComp'_inv_toNatTrans_app j t _ rfl E,
    modulesPseudofunctor_mapComp'_hom_toNatTrans_app j t _ rfl F]
  simp only [pullbackCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
    Category.comp_id, pullbackCompIsoOfCommSq_inv_app, pullbackCompIsoOfCommSq_hom_app,
    Category.assoc]
  change (pullbackComp t j).hom.app E ≫
    ((pullbackCongr D.w).inv.app E ≫ (pullbackComp k p).inv.app E ≫
      (pullback k).map f ≫ (pullbackComp k p).hom.app F ≫ (pullbackCongr D.w).hom.app F) ≫
        (pullbackComp t j).inv.app F = _
  simp only [Category.assoc]

instance (f : (pullback p).obj E ⟶ (pullback p).obj F) [IsIso f] :
    IsIso (restrictPullbackHom D f) := by
  rw [restrictPullbackHom_eq]
  infer_instance

@[simp]
theorem restrictPullbackHom_add (f g : (pullback p).obj E ⟶ (pullback p).obj F) :
    restrictPullbackHom D (f + g) = restrictPullbackHom D f + restrictPullbackHom D g := by
  simp only [restrictPullbackHom_eq, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

@[simp]
theorem restrictPullbackHom_id (E : U.Modules) :
    restrictPullbackHom D (𝟙 ((pullback p).obj E)) = 𝟙 _ := by
  exact pullHomMapObj_id (F := modulesPseudofunctor) (M := E) j k t D.w

@[simp]
theorem restrictPullbackHom_comp {G : U.Modules} (f : (pullback p).obj E ⟶ (pullback p).obj F)
    (g : (pullback p).obj F ⟶ (pullback p).obj G) :
    restrictPullbackHom D (f ≫ g) = restrictPullbackHom D f ≫ restrictPullbackHom D g := by
  exact (pullHomMapObj_comp (F := modulesPseudofunctor) j f g k t t t D.w D.w D.w).symm

/-- Restricting a map from the original scheme commutes with pullback. -/
@[simp]
theorem restrictPullbackHom_map (f : E ⟶ F) :
    restrictPullbackHom D ((pullback p).map f) = (pullback t).map ((pullback j).map f) := by
  rw [restrictPullbackHom_eq]
  have h := (pullbackCompIsoOfCommSq D).hom.naturality f
  simp only [CategoryTheory.Functor.comp_map] at h
  rw [h, Iso.inv_hom_id_app_assoc]

variable {Z W : Scheme.{u}} {a : Z ⟶ Y} {b : Z ⟶ X}
    {l : W ⟶ V} {q : W ⟶ U} {m : Z ⟶ W} (D' : CommSq m b q j)

/-- Restricting and then pulling back gives the same map as pulling back and then
restricting, including the comparison for each composite. -/
theorem modulesPullHom_restrictPullbackHom (f : (pullback p).obj E ⟶ (pullback p).obj F)
    (w : a ≫ t = b) (e : l ≫ p = q) (c : CommSq a m k l) :
    modulesPullHom (restrictPullbackHom D f) a b b w w =
      restrictPullbackHom D' (modulesPullHom f l q q e e) := by
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
  unfold restrictPullbackHom
  erw [pullHom_pullHomMapObj, pullHomMapObj_pullHom]
  exact pullHomMapObj_congr _ _ _ _ _ _ _ _ c.w

/-- Restriction is compatible with multiplication by scalars on the test scheme. -/
@[simp]
theorem restrictPullbackHom_smul {S : Type u} [CommRing S]
    [V.Over (Spec (.of S))] [Y.Over (Spec (.of S))] [k.IsOver (Spec (.of S))]
    (s : S) (f : (pullback p).obj E ⟶ (pullback p).obj F) :
    restrictPullbackHom D (s • f) = s • restrictPullbackHom D f := by
  rw [smul_eq_comp_globalSectionsSmul, smul_eq_comp_globalSectionsSmul]
  unfold restrictPullbackHom
  erw [← pullHomMapObj_comp (hb := D.w), pullHomMapObj_globalSectionsSmul,
    Scheme.Hom.appTop_baseRingToGlobalSections]
  rfl

end CategoryTheory.CommSq

/-- Pasting the pullback along a morphism over the base gives a pullback over the
same base, with structure map through the second projection. -/
theorem AlgebraicGeometry.Scheme.Hom.isPullback_fst_snd_comp_of_isOver
    {X U V A B : Scheme.{u}} (j : X ⟶ U) [X.Over A] [U.Over A] [j.IsOver A]
    {p : V ⟶ U} {v : V ⟶ B} {f : B ⟶ A} (H : IsPullback p v (U ↘ A) f) :
    IsPullback (Limits.pullback.fst j p) (Limits.pullback.snd j p ≫ v) (X ↘ A) f := by
  simpa only [HomIsOver.comp_over] using (IsPullback.of_hasPullback j p).paste_vert H
