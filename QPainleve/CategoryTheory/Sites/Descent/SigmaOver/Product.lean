/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.SigmaOver
import QPainleve.CategoryTheory.Bicategory.Functor.SigmaOver.Functor

/-! # The product criterion for a family over a representable presheaf -/

public noncomputable section

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.sigmaOver

universe u v w v'

variable {C : Type u} [Category.{v} C] {S T : C}
    {D : Type*} [Category* D]

/-- A functor out of the total fibre is faithful as soon as its restriction
to each summand is faithful. -/
theorem faithful_of_comp_ι {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', w}}
    (q : Obj F T ⥤ D) (h : ∀ a : T ⟶ S, (ι F a ⋙ q).Faithful) : q.Faithful :=
  Functor.Faithful.of_iso (descFunctorUniq (fun a ↦ ι F a ⋙ q) q (fun _ ↦ Iso.refl _)).symm

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w}} (q : Obj F T ⥤ D)

/-- The first coordinate rules out arrows between different summands,
so fullness can be checked separately on each one. -/
theorem full_fst_prod'_of_comp_ι (h : ∀ a : T ⟶ S, (ι F a ⋙ q).Full) :
    (((fst F).app (.mk (op T))).toFunctor.prod' q).Full where
  map_surjective := by
    rintro ⟨a, x⟩ ⟨b, y⟩ m
    have hab : a = b :=
      (objEquiv_fst_app_toFunctor_obj F (T := op T) ⟨a, x⟩).symm.trans
        ((ofPresheaf.eq_of_hom m.1).trans (objEquiv_fst_app_toFunctor_obj F (T := op T) ⟨b, y⟩))
    subst b
    obtain ⟨f, hf⟩ := (ι F a ⋙ q).map_surjective (X := x) (Y := y) m.2
    exact ⟨(ι F a).map f, Prod.ext (Subsingleton.elim _ _) hf⟩

/-- A preimage of a pair is obtained in the summand specified by the base map. -/
theorem essSurj_fst_prod'_of_comp_ι (h : ∀ a : T ⟶ S, (ι F a ⋙ q).EssSurj) :
    (((fst F).app (.mk (op T))).toFunctor.prod' q).EssSurj where
  mem_essImage := by
    rintro ⟨a, y⟩
    let b := ofPresheaf.objEquiv (P := yoneda.obj S) (op T) a
    let x := (ι F b ⋙ q).objPreimage y
    let e := (ι F b ⋙ q).objObjPreimageIso y
    exact ⟨(ι F b).obj x, ⟨Iso.prod (ofPresheaf.isoMk (objEquiv_fst_app_toFunctor_obj F _)) e⟩⟩

/-- Keeping the base map and a second coordinate gives an equivalence if
the second coordinate is an equivalence on each summand. -/
theorem isEquivalence_fst_prod'_of_comp_ι
    (h : ∀ a : T ⟶ S, (ι F a ⋙ q).IsEquivalence) :
    (((fst F).app (.mk (op T))).toFunctor.prod' q).IsEquivalence where
  faithful := by
    have := faithful_of_comp_ι q (fun a ↦ (h a).faithful)
    constructor
    intro X Y f g hfg
    exact q.map_injective (congrArg (fun z ↦ z.2) hfg)
  full := full_fst_prod'_of_comp_ι q (fun a ↦ (h a).full)
  essSurj := essSurj_fst_prod'_of_comp_ι q (fun a ↦ (h a).essSurj)

end CategoryTheory.Pseudofunctor.sigmaOver
