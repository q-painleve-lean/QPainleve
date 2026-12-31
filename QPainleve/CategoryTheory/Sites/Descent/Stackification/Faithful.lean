/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Sites.Descent.LiftHom
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.OfPseudofunctor.Universal

/-! # Faithfulness of the extension to the associated stack -/

public section

open CategoryTheory Limits Opposite Bicategory Pseudofunctor Pseudofunctor.StrongTrans
open TauCeti.Stack.Prestackification TauCeti.Stack.Stackification

universe w v' u' v u

namespace TauCeti.Stack

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

section

variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- Extending a locally faithful transformation to the Hom-sheafification
gives faithful functors on fibres. -/
theorem faithful_prestackificationLift_app
    [∀ U : C, HasSheafify (J.over U) (Type v')]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type v')]
    [G.IsPrestack J] (ψ : F ⟶ G) [ψ.IsLocallyFaithful J] (a : LocallyDiscrete Cᵒᵖ) :
    ((prestackificationLift J ψ).app a).toFunctor.Faithful := by
  rw [prestackificationLift_app_toFunctor]
  constructor
  intro M N f g h
  exact (toPrestackification J F).liftHom_injective J ψ
    (Fiber.obj (J := J) M) (Fiber.obj (J := J) N) h

/-- Arrows of descent data are determined by their images under faithful
functors on the fibres over the pairwise intersections. -/
theorem Stackification.Obj.faithful_mapFunctor [HasPullbacks C] [F.IsPrestack J] [G.IsPrestack J]
    (ψ : F ⟶ G) (hψ : ∀ U : C, (ψ.app ⟨op U⟩).toFunctor.Faithful) (U : C) :
    (Obj.mapFunctor.{w} J ψ U).Faithful where
  map_injective {A B} f g e := by
    refine Obj.Hom.ext (funext₂ fun i j ↦ ?_)
    apply (hψ _).map_injective
    apply (ψ.mapPullHom_eq_mapPullHom_iff (φ := f.hom i j) (φ' := g.hom i j)).mp
    change Obj.Hom.map ψ f = Obj.Hom.map ψ g at e
    rw [← Obj.Hom.map_hom, ← Obj.Hom.map_hom, e]

end

variable [HasPullbacks C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max w v', max (w + 1) u v v' u'}}
    [∀ U : C, HasSheafify (J.over U) (Type (max w v'))]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type (max w v'))]
    [G.IsStack J] (ψ : F ⟶ G)

/-- A locally faithful transformation into a stack induces a faithful map on
the associated stack, even if the source is not a prestack. -/
theorem faithful_stackificationOfPseudofunctorLift_app [ψ.IsLocallyFaithful J]
    (a : LocallyDiscrete Cᵒᵖ) :
    ((stackificationOfPseudofunctorLift.{w, v', u'} J ψ).app a).toFunctor.Faithful := by
  rw [stackificationOfPseudofunctorLift_app_toFunctor]
  have := Obj.faithful_mapFunctor.{w} J (prestackificationLift J ψ)
    (fun U ↦ faithful_prestackificationLift_app J ψ ⟨op U⟩) a.as.unop
  exact Functor.Faithful.comp (Obj.mapFunctor.{w} J (prestackificationLift J ψ) a.as.unop)
    (Obj.toObjFunctor.{w} J G a.as.unop).inv

/-- Local faithfulness is exactly the condition for faithfulness on the
associated stack. No assumption on local fullness is needed. -/
theorem faithful_stackificationOfPseudofunctorLift_app_iff :
    (∀ a, ((stackificationOfPseudofunctorLift.{w, v', u'} J ψ).app a).toFunctor.Faithful) ↔
      ψ.IsLocallyFaithful J := by
  constructor
  · intro h
    let L := stackificationOfPseudofunctorLift.{w, v', u'} J ψ
    have : L.IsLocallyFaithful J := isLocallyFaithful_of_faithful J L
    have := isLocallyFaithful_toStackificationOfPseudofunctor.{w, v', u'} J F
    exact IsLocallyFaithful.of_iso J
      (toStackificationOfPseudofunctorCompLiftIso.{w, v', u'} J ψ)
  · intro h
    exact faithful_stackificationOfPseudofunctorLift_app.{w, v', u'} J ψ

end TauCeti.Stack
