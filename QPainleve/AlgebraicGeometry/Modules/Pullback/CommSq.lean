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

/-- A factorization after pullback transports along a commutative square. -/
theorem pullback_map_pullback_map_eq_comp_of_eq_comp {X Y U V : Scheme.{u}} {p : Y ⟶ X} {j : U ⟶ X}
    {k : V ⟶ Y} {t : V ⟶ U} {D M N : X.Modules} (sq : CommSq t k j p)
    (w : D ⟶ M) (a : D ⟶ N) (φ : (pullback j).obj M ⟶ (pullback j).obj N)
    (h : (pullback j).map a = (pullback j).map w ≫ φ) :
    (pullback k).map ((pullback p).map a) = (pullback k).map ((pullback p).map w) ≫
      (pullbackCompIsoOfCommSq sq).inv.app M ≫
      (pullback t).map φ ≫ (pullbackCompIsoOfCommSq sq).hom.app N := by
  let c := pullbackCompIsoOfCommSq sq
  have he := NatIso.naturality_1 c a
  have hw := c.inv.naturality w
  dsimp only [Functor.comp_map] at he hw
  rw [← he, h, Functor.map_comp, Category.assoc, ← reassoc_of% hw]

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
