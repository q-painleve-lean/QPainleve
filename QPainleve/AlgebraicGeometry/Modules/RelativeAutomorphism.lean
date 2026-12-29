/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Scalar
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.CategoryTheory.Sites.Descent.AutomorphismGroup.Functoriality
public import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup

/-! # Scalar automorphisms of a family of sheaves -/

public noncomputable section

open CategoryTheory Opposite TauCeti.GroupScheme TauCeti.AlgebraicGeometry.Descent
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On scalar automorphisms, restriction is pullback of functions. -/
theorem automorphismPresheaf_map_hom_of_globalSectionsSmul {X : Scheme.{u}}
    (M : X.Modules) {V W : Over X}
    (i : W ⟶ V) (a : Aut ((pullback V.hom).obj M)) (r : Γ(V.left, ⊤))
    (ha : a.asIso.hom = globalSectionsSmul _ r) :
    (Aut.asIso ((modulesPseudofunctor.automorphismPresheaf M).map i.op a)).hom =
      globalSectionsSmul ((pullback W.hom).obj M) (i.left.appTop r) := by
  refine (modulesPseudofunctor.automorphismPresheaf_map_hom M i.op a).trans ?_
  exact (congrArg ((modulesPseudofunctor.presheafHom M M).map i.op) ha).trans
    (pullHom_globalSectionsSmul (M := M) V.hom r i.left W.hom (Over.w i))

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)

/-- The automorphism presheaf of a sheaf on `X`, tested after changing
the base of `X ⟶ S`. -/
abbrev relativeAutPresheaf : (Over S)ᵒᵖ ⥤ GrpCat.{u} :=
  (Over.pullback f).op ⋙ modulesPseudofunctor.automorphismPresheaf M

local notation "π" T:arg => Limits.pullback.fst (Over.hom T) f
local notation "p" T:arg => Limits.pullback.snd (Over.hom T) f

/-- The action of units on a family, evaluated on a test scheme. -/
def relativeScalarAut (T : Over S) :
    Γ(T.left, ⊤)ˣ →* Aut ((pullback (p T)).obj M) :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp
    (Units.map ((globalSectionsAction _).comp (π T).appTop.hom).toMonoidHom)

@[simp] theorem relativeScalarAut_apply_hom (T : Over S) (r : Γ(T.left, ⊤)ˣ) :
    (f.relativeScalarAut M T r).asIso.hom =
      globalSectionsSmul ((pullback (p T)).obj M) ((π T).appTop r) := by
  exact congrArg End.asHom (globalSectionsAction_apply _ _)

@[simp] theorem relativeScalarAut_apply_inv (T : Over S) (r : Γ(T.left, ⊤)ˣ) :
    (f.relativeScalarAut M T r).asIso.inv =
      globalSectionsSmul ((pullback (p T)).obj M) ((π T).appTop ↑r⁻¹) := by
  exact congrArg End.asHom (globalSectionsAction_apply _ _)

/-- The canonical scalar action is natural in the test scheme. -/
theorem relativeScalarAut_naturality {T U : Over S} (i : U ⟶ T) (r : Γ(T.left, ⊤)ˣ) :
    (f.relativeAutPresheaf M).map i.op (f.relativeScalarAut M T r) =
      f.relativeScalarAut M U (Units.map i.left.appTop.hom.toMonoidHom r) := by
  apply Aut.ext
  apply Iso.ext
  refine (automorphismPresheaf_map_hom_of_globalSectionsSmul M ((Over.pullback f).map i)
    _ _ (f.relativeScalarAut_apply_hom M T r)).trans ?_
  refine Eq.trans ?_ (f.relativeScalarAut_apply_hom M U _).symm
  exact congrArg (globalSectionsSmul ((pullback (p U)).obj M))
    ((Over.isPullback_pullback_map_left f i).toCommSq.appTop_apply r)

/-- The canonical action of the multiplicative group on any module
over a relative scheme, as a map of group-valued presheaves. -/
def relativeScalarAction : yonedaGrp.obj (Gm S) ⟶ f.relativeAutPresheaf M where
  app T := GrpCat.ofHom ((f.relativeScalarAut M T.unop).comp
    (Gm.pointsMulEquiv T.unop).toMonoidHom)
  naturality := by
    intro T U i
    apply GrpCat.hom_ext
    apply DFunLike.ext
    intro x
    refine (congrArg (f.relativeScalarAut M U.unop)
      (Gm.pointsMulEquiv_naturality i.unop x)).trans ?_
    exact (f.relativeScalarAut_naturality M i.unop (Gm.pointsMulEquiv T.unop x)).symm

@[simp] theorem relativeScalarAction_app_apply (T : Over S) (x : T ⟶ (Gm S).X) :
    (f.relativeScalarAction M).app (op T) x =
      f.relativeScalarAut M T (Gm.pointsMulEquiv T x) := by rfl

/-- Conjugating scalar automorphisms by any isomorphism of modules
preserves the scalar action as a morphism of presheaves. -/
@[reassoc] theorem relativeScalarAction_naturality {M N : X.Modules}
    (e : M ≅ N) :
    f.relativeScalarAction M ≫ Functor.whiskerLeft (Over.pullback f).op
      (modulesPseudofunctor.automorphismPresheafIso e).hom = f.relativeScalarAction N := by
  apply NatTrans.ext
  funext T
  apply GrpCat.hom_ext
  apply DFunLike.ext
  intro x
  apply Aut.ext
  apply Iso.ext
  refine (modulesPseudofunctor.automorphismPresheafIso_hom_app_hom e
    (op ((Over.pullback f).obj T.unop)) ((f.relativeScalarAction M).app T x)).trans ?_
  let a := (pullback (Limits.pullback.snd T.unop.hom f)).mapIso e
  change a.inv ≫ (Aut.asIso ((f.relativeScalarAction M).app (op T.unop) x)).hom ≫ a.hom =
    (Aut.asIso ((f.relativeScalarAction N).app (op T.unop) x)).hom
  erw [relativeScalarAction_app_apply, relativeScalarAction_app_apply,
    relativeScalarAut_apply_hom, relativeScalarAut_apply_hom,
    globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]
  rfl

end AlgebraicGeometry.Scheme.Hom
