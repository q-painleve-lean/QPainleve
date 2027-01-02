/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Sections
import QPainleve.Algebra.QuantumTorus.Projection.Intertwiner

/-!
# The transverse construction on Laurent presentations

The functor on Laurent presentations requires no choice of pole ideal.
After a choice, its comparison with restriction of the transverse functor
is natural on all horizontal arrows.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Module Submodule TauCeti
open LaurentPolynomial Multiplicative TwistedMonoidAlgebra
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
open QPainleve.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus.RayModule

universe u w

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}

variable [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i))
    {x y : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hy : y (o.transverse h x) = 1) (c : ι → ℤ)

local notation "P(" X ")" => transversePresentation hq hu hb hy c X
local notation "Z(" X ")" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (action X)))
  (Orientation.projectionX o h q x)
local notation "act(" X ")" => Module.compHom (carrier X)
  (AlgHom.toRingHom (laurentEval (R := R) Z(X)))

section

variable {X Y : RayModule.{u, w} o h q v}

/-- On Laurent presentations a ray map acts by its original map of modules. -/
def transversePresentationMap (f : X ⟶ Y) : P(X) ⟶ P(Y) := by
  letI := act(X)
  letI := act(Y)
  have he := (X.action.semiconj_iff_projectionShift Y.action hy f.linear).mp f.intertwine
  refine ⟨{ toFun := f.linear, map_add' := map_add _, map_smul' := he.1 }, he.2, ?_⟩
  intro i
  rw [coe_transversePresentation_chart, coe_transversePresentation_chart]
  split <;> exact fun _ hz j hj ↦ f.mapsTo j _ (hz j hj)

local notation "p(" f ")" => transversePresentationMap hq hu hb hy c f

@[simp] theorem transversePresentationMap_linear_apply (f : X ⟶ Y) (m : X.carrier) :
    p(f).linear m = f.linear m := by rfl

@[simp] theorem transversePresentationMap_id (X : RayModule.{u, w} o h q v) :
    p(𝟙 X) = 𝟙 P(X) := by
  apply LaurentPresentation.Hom.ext
  rw [LaurentPresentation.id_linear]
  apply LinearMap.ext
  intro m
  erw [transversePresentationMap_linear_apply, id_linear]

@[simp] theorem transversePresentationMap_comp {Z : RayModule.{u, w} o h q v}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    p(f ≫ g) = p(f) ≫ p(g) := by
  apply LaurentPresentation.Hom.ext
  rw [LaurentPresentation.comp_linear]
  apply LinearMap.ext
  intro m
  erw [LinearMap.comp_apply, transversePresentationMap_linear_apply,
    transversePresentationMap_linear_apply, transversePresentationMap_linear_apply]

/-- Transverse Laurent presentations at a common cut. -/
def transverseLaurentFunctor :
    RayModule.{u, w} o h q v ⥤ LaurentPresentation.{u, w} q where
  obj X := P(X)
  map f := p(f)
  map_id := transversePresentationMap_id hq hu hb hy c
  map_comp := transversePresentationMap_comp hq hu hb hy c

local notation "T" => transverseLaurentFunctor hq hu hb hy c

@[simp] theorem transverseLaurentFunctor_obj (X : RayModule.{u, w} o h q v) :
    (T).obj X = P(X) := by rfl

local notation "θ(" X ")" => transverseLaurentFunctor_obj hq hu hb hy c X

@[simp] theorem transverseLaurentFunctor_map (f : X ⟶ Y) :
    (T).map f = eqToHom θ(X) ≫ p(f) ≫ eqToHom (θ(Y)).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end

variable
    {I : (projectiveLine R).IdealSheafData}
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

open scoped TorusAtZero

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "M(" E ")" => ObjectProperty.FullSubcategory.obj (sheaf E)
local notation "H(" E ")" => Γ(M(E), U)
local notation "C(" X ")" => connection hq hu hb hy c hI X
local notation "L" => LaurentPresentation.restriction q hI
local notation "T" => transverseLaurentFunctor hq hu hb hy c
local notation "θ(" X ")" => transverseLaurentFunctor_obj hq hu hb hy c X

variable {X Y : RayModule.{u, u} o h q v} (hv : Function.Injective v)

local notation "η(" X ")" => connection_eq_glue hq hu hb hy c X hI
local notation "ε(" X ")" => connection_sheaf hq hu hb hy c hI X
local notation "ζ(" X ")" =>
  congrArg (fun V : FiniteLocallyFreeSheaf (projectiveLine R) ↦ V.obj) ε(X)
local notation "e(" X ")" => connectionSectionsEquiv hq hu hb hy c hI X
local notation "ι₀(" X ")" => restrictionConnectionIso hq hu hb hy c hI X
local notation "G" => transverseFunctor hq hu hb hy c hI hv

/-- In the recovered coordinates, a horizontal morphism acts by the ray
morphism assigned to it by full faithfulness. -/
theorem connectionSectionsEquiv_app (f : C(X) ⟶ C(Y)) (z : H(C(X))) :
    e(Y) (f.hom.hom.hom.app U z) =
      (connectionHomEquiv hq hu hb hy c hI hv X Y f).linear (e(X) z) := by
  let F := RelativeDifferenceConnection.forget (qShift R q).hom I ⋙
    (isFiniteLocallyFree (projectiveLine R)).ι
  rw [connectionSectionsEquiv_apply, connectionSectionsEquiv_apply,
    restrictionConnectionIso_hom_linear_apply, restrictionConnectionIso_hom_linear_apply,
    connectionHomEquiv_apply]
  rw [show (eqToHom η(Y)).hom.hom.hom = eqToHom ζ(Y) from eqToHom_map F η(Y),
    show (eqToHom η(X)).hom.hom.hom = eqToHom ζ(X) from eqToHom_map F η(X)]
  erw [transverseMap_gluedLaurentEquiv]
  exact congrArg P(Y).lattices.gluedLaurentEquiv
    (eqToHom_comp_comp_eqToHom_app (ζ(X)).symm f.hom.hom.hom ζ(Y) U z).symm

local notation "δ(" X ")" => transverseFunctor_obj hq hu hb hy c hI hv X
local notation "cmp(" X ")" =>
  Functor.mapIso L (eqToIso δ(X)) ≪≫ ι₀(X) ≪≫ eqToIso (Eq.symm θ(X))

/-- Restricting the transverse functor to the torus recovers the original
Laurent presentations naturally in the ray module. -/
def restrictionTransverseIso : (G) ⋙ (L) ≅ T :=
  NatIso.ofComponents (fun X ↦ cmp(X)) fun {X Y} f ↦ by
    erw [Functor.comp_map, transverseFunctor_map, transverseLaurentFunctor_map,
      Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
      Functor.mapIso_hom, Functor.mapIso_hom, eqToIso.hom, eqToIso.hom, eqToIso.hom, eqToIso.hom]
    rw [← Functor.map_comp_assoc]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp, Functor.map_comp]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply LaurentPresentation.Hom.ext
    apply LinearMap.ext
    intro z
    erw [LaurentPresentation.comp_linear, LaurentPresentation.comp_linear,
      LinearMap.comp_apply, LinearMap.comp_apply, LaurentPresentation.restriction_map_linear_apply,
      transversePresentationMap_linear_apply]
    have he := connectionSectionsEquiv_app hq hu hb hy c hI hv
      ((connectionHomEquiv hq hu hb hy c hI hv X Y).symm f) z
    erw [Equiv.apply_symm_apply, connectionSectionsEquiv_apply, connectionSectionsEquiv_apply] at he
    exact he

@[simp] theorem restrictionTransverseIso_app (X : RayModule.{u, u} o h q v) :
    (restrictionTransverseIso hq hu hb hy c hI hv).app X = cmp(X) := by
  rfl

@[simp] theorem restrictionTransverseIso_hom_app (X : RayModule.{u, u} o h q v) :
    (restrictionTransverseIso hq hu hb hy c hI hv).hom.app X =
      (L).map (eqToHom δ(X)) ≫ ι₀(X).hom ≫ eqToHom (Eq.symm θ(X)) := by
  change ((restrictionTransverseIso hq hu hb hy c hI hv).app X).hom = _
  rw [restrictionTransverseIso_app]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]

@[simp] theorem restrictionTransverseIso_inv_app (X : RayModule.{u, u} o h q v) :
    (restrictionTransverseIso hq hu hb hy c hI hv).inv.app X =
      eqToHom θ(X) ≫ ι₀(X).inv ≫ (L).map (eqToHom (Eq.symm δ(X))) := by
  change ((restrictionTransverseIso hq hu hb hy c hI hv).app X).inv = _
  rw [restrictionTransverseIso_app]
  simp only [Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]

end QPainleve.IntegralTorus.RayModule
