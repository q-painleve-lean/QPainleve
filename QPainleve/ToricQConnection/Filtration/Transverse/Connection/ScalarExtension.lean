/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.ScalarExtension
public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Functor
public import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.BaseChange
import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Affine.Pullback
import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Basic
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Linearization.BaseChange

/-! # Geometric pullback of a transverse connection -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Module Submodule LaurentPolynomial TauCeti Multiplicative TwistedMonoidAlgebra
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

universe u

namespace QPainleve.IntegralTorus.RayModule.IsScalarExtension

open scoped QPainleve.IntegralTorus.RayModule

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    {X : RayModule.{u, u} o h q v}
    {Y : RayModule.{u, u} o h (Units.map (algebraMap R S : R →* S) q) v}
    [Module R Y.carrier] [IsScalarTower R S Y.carrier]
    {f : X.carrier →ₗ[R] Y.carrier} (hf : IsScalarExtension X Y f)

variable {x : Dual ℤ N}

local notation "qS" => Units.map (algebraMap R S : R →* S) q
local notation "u(" A "," t ")" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (action A))) (Orientation.projectionX o h t x)
local notation "act(" A "," k "," t ")" =>
  Module.compHom (carrier A) (AlgHom.toRingHom (laurentEval (R := k) u(A,t)))
local notation "tower(" A "," k "," t ")" =>
  AlgHom.isScalarTower_compHom (laurentEval (R := k) u(A,t)) (M := carrier A)

variable [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i)) (hb : ∀ i, x (v i) ≠ 0)
    {y : Dual ℤ N} (hy : y (o.transverse h x) = 1) (c : ι → ℤ)

local notation "hx" => o.isPrimitive_of_apply_transverse_eq_one h hy
local notation "hqS" => fun n hn ↦ Units.isUnit_pow_sub_one_map n (hq n hn) (algebraMap R S)
local notation "L(" A "," H ")" => transverseLattices (antitone A) (exhaustive A)
  (And.left (Exists.choose_spec (exists_cut A))) H (equivariant A) hu
  (finite A) (projective A) hx hb c
local notation "B(" A "," H ")" => transverseBundle (antitone A) (exhaustive A)
  (And.left (Exists.choose_spec (exists_cut A))) H (equivariant A) hu
  (finite A) (projective A) hx hb c

local notation "C(" A "," H ")" => transverseConnection (antitone A) (exhaustive A)
  (And.left (Exists.choose_spec (exists_cut A))) H (equivariant A) hu
  (finite A) (projective A) hx hb c hy
local notation "E(" A "," H ")" => ObjectProperty.FullSubcategory.obj B(A,H)
local notation "π" => baseChangeProjection R S
local notation "D(" A "," j ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A j)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)
local notation "aff(" A ")" => IsAffineOpen.inf
  (isAffineOpen_basicOpen_coord A 0) (isAffineOpen_basicOpen_coord A 1)
local notation "φ" => bundleIso hf hq hu hx hb c
local notation "sq" => CommSq.mk (baseChangeProjection_comp_qShift R S q)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

private theorem bundleIso_horizontal :
    ((((pullbackCompIsoOfCommSq sq).hom.app E(X,hq)) ≫
      (Scheme.Modules.pullback (qShift S qS).hom).map (φ).hom).appₗ U(S)) ∘ₗ
      (Scheme.Hom.pullbackSectionsLinearEquiv π aff(R) aff(S)
        (baseChangeProjection_preimage_inf_basicOpen_coord (R := R) S).ge C(X,hq)).toLinearMap =
      C(Y,hqS).toLinearMap ∘ₗ (φ).hom.appₗ U(S) := by
  let := act(X,R,q)
  have := tower(X,R,q)
  let := act(Y,S,qS)
  have := tower(Y,S,qS)
  rw [bundleIso_def, transverseConnection_def]
  erw [transverseConnection_def Y.antitone Y.exhaustive Y.exists_cut.choose_spec.1 hqS
    Y.equivariant hu Y.finite Y.projective hx hb c hy]
  apply (PolynomialLattices.pullbackIso_comp_gluedConnection_iff S q
    L(X,hq) L(X,hq) (X.action.projectionShift hy) L(Y,hqS) L(Y,hqS)
    (Y.action.projectionShift hy) hf.isBaseChange (hf.map_T_one_smul (x := x))
    hf.isBaseChange (hf.map_T_one_smul (x := x)) (hf.span_image_chart hq hu hx hb c)
    (hf.span_image_chart hq hu hx hb c) _ _).mpr
  rw [IsBaseChange.eq_rescaleLift_iff]
  intro z
  rw [AlgHom.projectionShift_apply, AlgHom.projectionShift_apply]
  exact hf.intertwine (ofAdd y) z

variable {I : (projectiveLine R).IdealSheafData}
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

local notation "hJ" => compl_support_comap_baseChangeProjection S hI

/-- Reconstruction at a common cut commutes with arbitrary scalar
extension, as an isomorphism of relative difference connections. -/
def connectionIso :
    (qShiftPullback q S I).obj (connection hq hu hb hy c hI X) ≅
      connection hqS hu hb hy c hJ Y := by
  refine eqToIso (show _ = (RelativeDifferenceConnection.pullback π
      (baseChangeProjection_comp_qShift R S q) I).obj (ofAffineSections aff(R) hI B(X,hq) C(X,hq))
      by rw [qShiftPullback_def, connection_def]) ≪≫ ?_ ≪≫
    eqToIso (connection_def hqS hu hb hy c hJ Y).symm
  exact pullbackOfAffineSectionsIso π (baseChangeProjection_comp_qShift R S q)
    aff(R) aff(S) hI hJ B(X,hq) B(Y,hqS) C(X,hq) C(Y,hqS) φ
    (hf.bundleIso_horizontal hq hu hb hy c)

local notation "ε(" A "," H "," hP ")" => congrArg
  (fun W ↦ ObjectProperty.FullSubcategory.obj W) (connection_sheaf H hu hb hy c hP A)
local notation "P" => qShiftPullback q S I
local notation "F(" A ")" => connection hq hu hb hy c hI A
local notation "θ(" A ")" => Eq.trans
  (congrArg (fun W ↦ ObjectProperty.FullSubcategory.obj W)
    (qShiftPullback_obj_sheaf q F(A) S))
  (Eq.trans (FiniteLocallyFreeSheaf.pullback_obj_obj π (sheaf F(A)))
    (congrArg (Functor.obj (Scheme.Modules.pullback π)) ε(A,hq,hI)))

/-- The comparison induces the prescribed geometric map on bundles. -/
@[simp] theorem connectionIso_hom_hom_hom_hom :
    (hf.connectionIso hq hu hb hy c hI).hom.hom.hom.hom =
      eqToHom θ(X) ≫ (φ).hom ≫ eqToHom (ε(Y,hqS,hJ)).symm := by
  simp only [connectionIso, Iso.trans_hom, eqToIso.hom,
    ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom]
  erw [eqToHom_hom_hom_hom, eqToHom_hom_hom_hom, pullbackOfAffineSectionsIso_hom_hom_hom_hom,
    eqToHom_map]
  erw [eqToHom_trans_assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- The inverse comparison induces the inverse geometric map on bundles. -/
@[simp] theorem connectionIso_inv_hom_hom_hom :
    (hf.connectionIso hq hu hb hy c hI).inv.hom.hom.hom =
      eqToHom ε(Y,hqS,hJ) ≫ (φ).inv ≫ eqToHom (θ(X)).symm := by
  simp only [connectionIso, Iso.trans_inv, eqToIso.inv,
    ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom]
  erw [eqToHom_hom_hom_hom, eqToHom_hom_hom_hom, pullbackOfAffineSectionsIso_inv_hom_hom_hom,
    eqToHom_map]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_trans]

variable {X' : RayModule.{u, u} o h q v}
    {Y' : RayModule.{u, u} o h (Units.map (algebraMap R S : R →* S) q) v}
    [Module R Y'.carrier] [IsScalarTower R S Y'.carrier]
    {g : X'.carrier →ₗ[R] Y'.carrier} (hg : IsScalarExtension X' Y' g)

local notation "i(" H ")" => connectionIso H hq hu hb hy c hI

private theorem qShiftPullback_map (a : F(X) ⟶ F(X')) :
    ((P).map a).hom.hom.hom = eqToHom θ(X) ≫
      (Scheme.Modules.pullback π).map
        (eqToHom (ε(X,hq,hI)).symm ≫ a.hom.hom.hom ≫ eqToHom ε(X',hq,hI)) ≫
        eqToHom (θ(X')).symm := by
  rw [qShiftPullback_map_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom]
  have e {M N : FiniteLocallyFreeSheaf (projectiveLine S)} (h : M = N) :
      (eqToHom h).hom = eqToHom (congrArg (fun W ↦ W.obj) h) :=
    eqToHom_map (isFiniteLocallyFree (projectiveLine S)).ι h
  simp only [e, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Naturality for any two realizations and any compatible pair of
filtered intertwiners. No flatness is required. -/
@[reassoc] theorem connectionIso_hom_naturality (hv : Function.Injective v)
    (a : X ⟶ X') (b : Y ⟶ Y') (hab : ∀ z, b.linear (f z) = g (a.linear z)) :
    (P).map ((connectionHomEquiv hq hu hb hy c hI hv X X').symm a) ≫ (i(hg)).hom =
      (i(hf)).hom ≫ (connectionHomEquiv hqS hu hb hy c hJ hv Y Y').symm b := by
  let A := (connectionHomEquiv hq hu hb hy c hI hv X X').symm a
  let B' := (connectionHomEquiv hqS hu hb hy c hJ hv Y Y').symm b
  have hn := hf.bundleIso_hom_naturality hq hu hx hb c hg c
    (eqToHom (ε(X,hq,hI)).symm ≫ A.hom.hom.hom ≫ eqToHom ε(X',hq,hI))
    (eqToHom (ε(Y,hqS,hJ)).symm ≫ B'.hom.hom.hom ≫ eqToHom ε(Y',hqS,hJ)) (by
      intro z
      unfold A B'
      erw [transverseMap_connectionHomEquiv_symm, transverseMap_connectionHomEquiv_symm]
      exact hab z)
  apply RelativeDifferenceConnection.hom_ext
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    connectionIso_hom_hom_hom_hom, qShiftPullback_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [reassoc_of% hn]
  simp only [B', eqToHom_trans, eqToHom_refl, Category.comp_id]

end QPainleve.IntegralTorus.RayModule.IsScalarExtension
