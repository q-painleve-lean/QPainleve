/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.AffineSections
public import QPainleve.ToricQConnection.Filtration.RayModule
public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Morphism

/-!
# The transverse functor on the affine ray category

Fix a projection, a complement and a common cut. The target consists of
relative difference connections for any ideal cutting out the two ends.
The inverse on morphisms is restriction to the torus. This comparison
uses neither the stability condition nor a choice of flags.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Module Submodule TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

namespace QPainleve.IntegralTorus.RayModule

universe u

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}

local instance (X : RayModule.{u, u} o h q v) :
    Module.Finite R (intersectionStep X.step X.exists_cut.choose) :=
  X.exists_cut.choose_spec.2.1

local instance (X : RayModule.{u, u} o h q v) :
    Module.Projective R (intersectionStep X.step X.exists_cut.choose) :=
  X.exists_cut.choose_spec.2.2

local notation "aff" => IsAffineOpen.inf (isAffineOpen_basicOpen_coord R 0)
  (isAffineOpen_basicOpen_coord R 1)
local notation "σ" => Iso.hom (qShift R q)

variable [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i))
    {x y : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hy : y (o.transverse h x) = 1) (c : ι → ℤ)
    {I : (projectiveLine R).IdealSheafData}
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

local notation "hx" => (
  Module.Dual.isPrimitive_iff_exists_apply_eq_one.mpr
    (Exists.imp (fun _ hw ↦ And.left hw) (o.exists_apply_eq_one_and_intersectionForm_eq h hy)))

local notation "B(" X ")" => transverseBundle (antitone X) (exhaustive X)
  (And.left (Exists.choose_spec (exists_cut X))) hq (equivariant X) hu
  (finite X) (projective X) hx hb c
local notation "A(" X ")" => transverseConnection (antitone X) (exhaustive X)
  (And.left (Exists.choose_spec (exists_cut X))) hq (equivariant X) hu
  (finite X) (projective X) hx hb c hy
local notation "ρ(" X "," Y ")" => transverseMap (antitone X) (exhaustive X)
  (And.left (Exists.choose_spec (exists_cut X))) hq (equivariant X) hu
  (finite X) (projective X) hx hb c
  (antitone Y) (exhaustive Y) (And.left (Exists.choose_spec (exists_cut Y)))
  (equivariant Y) (finite Y) (projective Y) c

/-- Glue the polynomial lattices at the cut and extend the inverse
linearization to an isomorphism on the complement of the pole ideal. -/
def connection (X : RayModule.{u, u} o h q v) : RelativeDifferenceConnection σ I :=
  ofAffineSections aff hI B(X) A(X)

local notation "C(" X ")" => connection hq hu hb hy c hI X

@[simp] theorem connection_sheaf (X : RayModule.{u, u} o h q v) :
    (C(X)).sheaf = B(X) :=
  ofAffineSections_sheaf aff hI B(X) A(X)

local notation "ε(" X ")" => connection_sheaf hq hu hb hy c hI X
local notation "J" => FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)
local notation "S" => FiniteLocallyFreeSheaf.pullback σ

@[simp] theorem connection_iso (X : RayModule.{u, u} o h q v) :
    (C(X)).iso = eqToIso (congrArg (J).obj ε(X)) ≪≫ isoOnAffineComplement aff hI B(X) A(X) ≪≫
      eqToIso (congrArg (fun V ↦ (J).obj ((S).obj V)) (ε(X)).symm) :=
  ofAffineSections_iso aff hI B(X) A(X)

local notation "ζ(" X ")" =>
  congrArg (fun V : FiniteLocallyFreeSheaf (projectiveLine R) ↦ V.obj) ε(X)

variable (hv : Function.Injective v)

/-- Horizontal bundle morphisms are exactly the morphisms of the
original ray modules, including noninvertible ones. -/
def connectionHomEquiv (X Y : RayModule.{u, u} o h q v) : (C(X) ⟶ C(Y)) ≃ (X ⟶ Y) :=
  (ofAffineSectionsHomEquiv aff hI B(X) B(Y) A(X) A(Y)).trans
    ((transverseHomEquiv X.antitone X.exhaustive X.exists_cut.choose_spec.1 hq X.equivariant hu
      X.finite X.projective hx hb c Y.antitone Y.exhaustive Y.exists_cut.choose_spec.1
      Y.equivariant Y.finite Y.projective c hy hv).trans (X.homEquiv Y c).symm)

local notation "e(" X "," Y ")" => connectionHomEquiv hq hu hb hy c hI hv X Y

variable {X Y Z : RayModule.{u, u} o h q v}

@[simp] theorem connectionHomEquiv_apply (f : C(X) ⟶ C(Y)) :
    (e(X,Y) f).linear = ρ(X,Y)
      (eqToHom (ζ(X)).symm ≫ f.hom.hom.hom ≫ eqToHom ζ(Y)) := by
  erw [connectionHomEquiv, Equiv.trans_apply, Equiv.trans_apply, homEquiv_symm_apply,
    transverseHomEquiv_apply, ofAffineSectionsHomEquiv_apply]
  rfl

@[simp] theorem transverseMap_connectionHomEquiv_symm (f : X ⟶ Y) :
    ρ(X,Y) (eqToHom (ζ(X)).symm ≫ ((e(X,Y)).symm f).hom.hom.hom ≫ eqToHom ζ(Y)) =
      f.linear := by
  rw [← connectionHomEquiv_apply (hv := hv), Equiv.apply_symm_apply]

@[simp] theorem connectionHomEquiv_id (X : RayModule.{u, u} o h q v) :
    e(X,X) (𝟙 C(X)) = 𝟙 X := by
  apply hom_ext
  rw [connectionHomEquiv_apply, id_linear]
  simp only [ObjectProperty.FullSubcategory.id_hom, Inserter.id_hom, Category.id_comp,
    eqToHom_trans, eqToHom_refl, transverseMap_id]

@[simp] theorem connectionHomEquiv_comp (f : C(X) ⟶ C(Y)) (g : C(Y) ⟶ C(Z)) :
    e(X,Z) (f ≫ g) = e(X,Y) f ≫ e(Y,Z) g := by
  apply hom_ext
  rw [comp_linear, connectionHomEquiv_apply, connectionHomEquiv_apply, connectionHomEquiv_apply]
  rw [← transverseMap_comp]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[simp] theorem connectionHomEquiv_symm_id (X : RayModule.{u, u} o h q v) :
    (e(X,X)).symm (𝟙 X) = 𝟙 C(X) :=
  (e(X,X)).symm_apply_eq.mpr (connectionHomEquiv_id hq hu hb hy c hI hv X).symm

@[simp] theorem connectionHomEquiv_symm_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (e(X,Z)).symm (f ≫ g) = (e(X,Y)).symm f ≫ (e(Y,Z)).symm g := by
  apply (e(X,Z)).injective
  rw [Equiv.apply_symm_apply, connectionHomEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The transverse realization at a common cut. -/
def transverseFunctor :
    RayModule.{u, u} o h q v ⥤ RelativeDifferenceConnection σ I where
  obj X := C(X)
  map {X Y} := (e(X,Y)).symm
  map_id := connectionHomEquiv_symm_id hq hu hb hy c hI hv
  map_comp := connectionHomEquiv_symm_comp hq hu hb hy c hI hv

local notation "G" => transverseFunctor hq hu hb hy c hI hv

@[simp] theorem transverseFunctor_obj (X : RayModule.{u, u} o h q v) :
    (G).obj X = C(X) := by rfl

local notation "η(" X ")" => transverseFunctor_obj hq hu hb hy c hI hv X

@[simp] theorem transverseFunctor_map (f : X ⟶ Y) :
    (G).map f = eqToHom η(X) ≫ (e(X,Y)).symm f ≫ eqToHom (η(Y)).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Full faithfulness with the prescribed inverse on morphisms, given
by restriction to the open torus in the original modules. -/
def fullyFaithfulTransverseFunctor : (G).FullyFaithful where
  preimage {X Y} := e(X,Y)
  map_preimage {X Y} := (e(X,Y)).symm_apply_apply
  preimage_map {X Y} := (e(X,Y)).apply_symm_apply

@[simp] theorem fullyFaithfulTransverseFunctor_preimage (u : (G).obj X ⟶ (G).obj Y) :
    (fullyFaithfulTransverseFunctor hq hu hb hy c hI hv).preimage u =
      e(X,Y) (eqToHom (η(X)).symm ≫ u ≫ eqToHom η(Y)) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

instance : (G).Full := (fullyFaithfulTransverseFunctor hq hu hb hy c hI hv).full

instance : (G).Faithful := (fullyFaithfulTransverseFunctor hq hu hb hy c hI hv).faithful

end QPainleve.IntegralTorus.RayModule
