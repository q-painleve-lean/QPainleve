/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Function field maps of integral schemes

Pullback on the generic stalks of affine integral schemes extends the map on
their coordinate rings. An isomorphism on function fields preserves the exact constant field.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Equal dominant morphisms induce equal pullbacks on the generic stalk. -/
theorem functionFieldMap_congr {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y]
    {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) :
    f.functionFieldMap = g.functionFieldMap := by
  subst g
  rfl

/-- Pullback of a regular affine function agrees with the map on coordinate rings. -/
@[simp]
theorem functionFieldMap_SpecMap_algebraMap {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S]
    (f : R ⟶ S) [IsDominant (Spec.map f)] (x : R) :
    (Spec.map f).functionFieldMap (algebraMap R (Spec R).functionField x) =
      algebraMap S (Spec S).functionField (f x) := by
  have h := (Spec.map f).SpecMap_functionFieldMap_fromSpecStalk
  rw [Spec.fromSpecStalk_eq, Spec.fromSpecStalk_eq, ← Spec.map_comp, ← Spec.map_comp,
    Spec.map_inj] at h
  exact ConcreteCategory.congr_hom h x

/-- A dominant morphism inducing an isomorphism of function fields preserves integral
closedness of the base ring in the target function field. -/
theorem isIntegrallyClosedIn_functionField_of_isIso_functionFieldMap
    {R : Type u} [CommRing R] {W X : Scheme.{u}} [IsIntegral W] [IsIntegral X]
    [W.Over (Spec (.of R))] [X.Over (Spec (.of R))]
    (f : W ⟶ X) [f.IsOver (Spec (.of R))]
    [IsDominant f] [IsIso f.functionFieldMap] (hX : IsIntegrallyClosedIn R X.functionField) :
    IsIntegrallyClosedIn R W.functionField :=
  hX.of_ringEquiv (RingEquiv.refl R) f.functionFieldEquiv (fun c ↦ by
    simpa only [functionFieldEquiv_apply, RingEquiv.refl_apply] using
      f.functionFieldMap_algebraMap R c)

end AlgebraicGeometry.Scheme.Hom
