/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # Pullback comparisons on commutative squares -/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- Naturality of the canonical comparison along an arrow into an overlap. -/
@[reassoc] theorem pullbackCompIsoOfCommSq_pullback {Y R X Z : Scheme.{u}}
    {p : R ⟶ X} {q : R ⟶ Z} {g : X ⟶ Y} {h : Z ⟶ Y} (s : CommSq p q g h)
    {S : Scheme.{u}} (r : S ⟶ R)
    (t : CommSq (r ≫ p) (r ≫ q) g h) (A : Y.Modules) :
    (pullback r).map ((pullbackCompIsoOfCommSq s).hom.app A) ≫
      (pullbackComp r q).hom.app ((pullback h).obj A) =
      (pullbackComp r p).hom.app ((pullback g).obj A) ≫
        (pullbackCompIsoOfCommSq t).hom.app A := by
  have he := pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
    r q h rfl A
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at he
  simp only [pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  rw [← he, pullback_map_pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc,
    pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [pullbackCongr]

/-- Comparing two iterated pullbacks of a morphism with a common target
along the two paths of a commutative square. -/
theorem pullbackCompIsoOfCommSq_compare_paths {X Y Z W : Scheme.{u}} {p : X ⟶ Y}
    {q : X ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W} {r : X ⟶ W} (s : CommSq p q f g)
    (hp : p ≫ f = r) (hq : q ≫ g = r) (M : W.Modules) {N : X.Modules}
    (a : N ⟶ (pullback r).obj M) :
    (a ≫ (pullbackCongr hp).inv.app M ≫ (pullbackComp p f).inv.app M) ≫
        (pullbackCompIsoOfCommSq s).hom.app M =
      a ≫ (pullbackCongr hq).inv.app M ≫ (pullbackComp q g).inv.app M := by
  rw [pullbackCompIsoOfCommSq_hom_app, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
  simp only [pullbackCongr, eqToIso.inv, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]

/-- For a commuting square with vertical open immersions, restriction followed by
pullback agrees with pullback followed by restriction. -/
def restrictCompPullbackIso {X Y S T : Scheme.{u}}
    {j : S ⟶ X} {g : S ⟶ T} {f : X ⟶ Y} {i : T ⟶ Y}
    [IsOpenImmersion i] [IsOpenImmersion j] (h : CommSq j g f i) :
    restrictFunctor i ⋙ pullback g ≅ pullback f ⋙ restrictFunctor j :=
  Functor.isoWhiskerRight (restrictFunctorIsoPullback i) _ ≪≫
    pullbackCompIsoOfCommSq h.flip ≪≫ Functor.isoWhiskerLeft _ (restrictFunctorIsoPullback j).symm

variable {X Y S T : Scheme.{u}} {j : S ⟶ X} {g : S ⟶ T} {f : X ⟶ Y} {i : T ⟶ Y}
    [IsOpenImmersion i] [IsOpenImmersion j] (h : CommSq j g f i) (M : Y.Modules)

@[reassoc, simp]
lemma restrictCompPullbackIso_hom_app :
    (restrictCompPullbackIso h).hom.app M =
      (pullback g).map ((restrictFunctorIsoPullback i).hom.app M) ≫
        (pullbackCompIsoOfCommSq h.flip).hom.app M ≫
          (restrictFunctorIsoPullback j).inv.app ((pullback f).obj M) := by
  rfl

@[reassoc, simp]
lemma restrictCompPullbackIso_inv_app :
    (restrictCompPullbackIso h).inv.app M =
      (restrictFunctorIsoPullback j).hom.app ((pullback f).obj M) ≫
        (pullbackCompIsoOfCommSq h.flip).inv.app M ≫
          (pullback g).map ((restrictFunctorIsoPullback i).inv.app M) := by
  simp only [restrictCompPullbackIso, Iso.trans_inv, NatTrans.comp_app, Category.assoc]
  rfl

end AlgebraicGeometry.Scheme.Modules
