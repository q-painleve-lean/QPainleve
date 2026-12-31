/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Sites.Descent.LocalImage.BaseChange
public import QPainleve.CategoryTheory.Sites.Descent.LocalImage.Representable

/-! # Testing locality and descent on representables -/

public section

open CategoryTheory Bicategory Opposite TauCeti.Stack
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (η : F ⟶ G)
    (J : GrothendieckTopology C)

/-- It suffices to check locality of the image after base change to the
representable attached to each object of the target family. -/
theorem isLocal_essImage_iff_forall_isLocal_fst_yonedaPullbackObj :
    η.essImageObjectProperty.IsLocal J ↔
      ∀ {U : C} (x : G.obj (.mk (op U))),
        (twoFiberProduct.fst (yonedaPullbackObj G U x) η).essImageObjectProperty.IsLocal J := by
  refine ⟨fun h _ _ ↦ twoFiberProduct.isLocal_essImageObjectProperty_fst _ _ J h, ?_⟩
  intro h
  rw [η.isLocal_essImage_iff_isClosed_localImageSieve]
  intro U x
  let t := (ofPresheaf.objEquiv.{w} (P := yoneda.obj U) (op U)).symm (𝟙 U)
  let p := twoFiberProduct.fst (yonedaPullbackObj G U x) η
  have hc := (p.isLocal_essImage_iff_isClosed_localImageSieve J).mp (h x) t
  dsimp only [p] at hc
  rw [twoFiberProduct.localImageSieve_fst] at hc
  exact (congrArg J.IsClosed (η.localImageSieve_eq_of_iso ((yonedaCounitIso G U).app x))).mp hc

variable [∀ i, (η.app i).toFunctor.Full] [∀ i, (η.app i).toFunctor.Faithful]

/-- On any site, descent of lifts along a test family is the sheaf condition
for its lifting sieve. -/
theorem isStack_twoFiberProduct_yonedaPullbackObj_iff {U : C} (x : G.obj (.mk (op U))) :
    (twoFiberProduct (yonedaPullbackObj G U x) η).IsStack J ↔
      Presieve.IsSheaf J (η.localImageSieve x).functor := by
  obtain ⟨e, _⟩ := η.exists_equivalence_localImageSieve x
  exact (isStack_iff_of_isEquivalence e.hom (fun _ ↦ e.isEquivalence_hom_app _)).symm.trans
    (isStack_ofPresheaf_iff _ J)

/-- Over a subcanonical site, a fully faithful family has local image
precisely when each pullback to a representable is a stack. -/
theorem isLocal_essImage_iff_forall_isStack_twoFiberProduct_yonedaPullbackObj [J.Subcanonical] :
    η.essImageObjectProperty.IsLocal J ↔
      ∀ {U : C} (x : G.obj (.mk (op U))),
        (twoFiberProduct (yonedaPullbackObj G U x) η).IsStack J := by
  rw [η.isLocal_essImage_iff_forall_isSheaf_localImageSieve]
  exact forall_congr' fun _ ↦ forall_congr' fun x ↦
    (η.isStack_twoFiberProduct_yonedaPullbackObj_iff J x).symm

/-- A fully faithful family over a stack is itself a stack exactly when
its base changes to representables satisfy descent. -/
theorem isStack_iff_forall_isStack_twoFiberProduct_yonedaPullbackObj
    [J.Subcanonical] [G.IsStack J] :
    F.IsStack J ↔ ∀ {U : C} (x : G.obj (.mk (op U))),
      (twoFiberProduct (yonedaPullbackObj G U x) η).IsStack J := by
  rw [← η.isLocal_essImage_iff_forall_isStack_twoFiberProduct_yonedaPullbackObj J,
    η.isLocal_essImage_iff_isClosed_localImageSieve J]
  exact η.isStack_iff_isClosed_localImageSieve J (fun _ ↦ .ofFullyFaithful _)

end CategoryTheory.Pseudofunctor.StrongTrans
