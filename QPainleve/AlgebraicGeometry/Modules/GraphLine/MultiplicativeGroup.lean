/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.RelativeAutomorphism
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Automorphism

/-! # The multiplicative group represents automorphisms of a graph line -/

public noncomputable section

open CategoryTheory Opposite TauCeti.GroupScheme TauCeti.AlgebraicGeometry.Descent
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {M : X.Modules} (h : f.graphLineProperty (Core.mk M))

local notation "p" T:arg => Limits.pullback.snd (Over.hom T) f

include h in
private theorem coe_relativeScalarAut_eq_graphLineAutMulEquiv (T : Over S) :
    ⇑(f.relativeScalarAut M T) =
      ⇑(graphLineAutMulEquiv (M := (pullback (p T)).obj M)
        ((IsPullback.of_hasPullback T.hom f).flip.graphLineProperty_pullback h)) := by
  funext r
  apply Aut.ext
  apply Iso.ext
  exact (f.relativeScalarAut_apply_hom M T r).trans (graphLineAutMulEquiv_apply_hom _ r).symm

include h in
/-- The action of units on every base change of a graph line is
bijective, including on nonreduced test schemes. -/
theorem bijective_relativeScalarAut_of_graphLineProperty (T : Over S) :
    Function.Bijective (f.relativeScalarAut M T) := by
  rw [coe_relativeScalarAut_eq_graphLineAutMulEquiv h T]
  exact MulEquiv.bijective _

include h in
/-- The canonical scalar action is an isomorphism of group presheaves. -/
theorem isIso_relativeScalarAction_of_graphLineProperty : IsIso (f.relativeScalarAction M) := by
  have (T : (Over S)ᵒᵖ) : IsIso ((f.relativeScalarAction M).app T) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have he : ⇑((f.relativeScalarAction M).app T) =
        f.relativeScalarAut M T.unop ∘ Gm.pointsMulEquiv T.unop :=
      funext (f.relativeScalarAction_app_apply M T.unop)
    rw [he]
    exact (bijective_relativeScalarAut_of_graphLineProperty h T.unop).comp
      (Gm.pointsMulEquiv T.unop).bijective
  exact NatIso.isIso_of_isIso_app _

/-- The relative automorphism presheaf of a graph line is represented
by the multiplicative group scheme over the base. -/
def graphLineAutPresheafIso : yonedaGrp.obj (Gm S) ≅ f.relativeAutPresheaf M :=
  letI := isIso_relativeScalarAction_of_graphLineProperty h
  asIso (f.relativeScalarAction M)

@[simp] theorem graphLineAutPresheafIso_hom :
    (graphLineAutPresheafIso h).hom = f.relativeScalarAction M := by rfl

/-- Recover the point of the multiplicative group by reading the
unit of the pulled back graph line. -/
-- Rewrite before simp unfolds the composite presheaf via Functor.comp_obj.
@[simp↓]
theorem graphLineAutPresheafIso_inv_app_apply (T : Over S)
    (a : Aut ((pullback (p T)).obj M)) :
    (graphLineAutPresheafIso h).inv.app (op T) a =
      (Gm.pointsMulEquiv T).symm
        ((graphLineAutMulEquiv (M := (pullback (p T)).obj M)
          ((IsPullback.of_hasPullback T.hom f).flip.graphLineProperty_pullback h)).symm a) := by
  apply (Gm.pointsMulEquiv T).injective
  rw [MulEquiv.apply_symm_apply]
  apply (bijective_relativeScalarAut_of_graphLineProperty h T).injective
  refine Eq.trans (b := a) ?_ ?_
  · refine (f.relativeScalarAction_app_apply M T _).symm.trans ?_
    exact ConcreteCategory.congr_hom ((graphLineAutPresheafIso h).inv_hom_id_app (op T)) a
  · rw [coe_relativeScalarAut_eq_graphLineAutMulEquiv h T, MulEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Hom
