/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.ScalarExtension.Basic
public import QPainleve.ToricQConnection.Filtration.Transverse.Coefficients
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Comparison
public import QPainleve.ToricQConnection.Filtration.Transverse.Morphism
public import QPainleve.Algebra.Ring.Units

/-! # Scalar extension of transverse bundles in an arbitrary realization -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Module Submodule LaurentPolynomial TauCeti Multiplicative TwistedMonoidAlgebra
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus.RayModule.IsScalarExtension

open scoped QPainleve.IntegralTorus.RayModule

universe u w s t

section

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R : Type u} {S : Type s}
    [CommRing R] [CommRing S] [Algebra R S]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {q' : Sˣ} {v : ι → N}
    {X : RayModule.{u, w} o h q v} {Y : RayModule.{s, t} o h q' v}
    [Module R Y.carrier] [IsScalarTower R S Y.carrier]
    {f : X.carrier →ₗ[R] Y.carrier} (hf : IsScalarExtension X Y f)

variable {x : Dual ℤ N}

local notation "u(" A "," t ")" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (action A))) (Orientation.projectionX o h t x)
local notation "act(" A "," k "," t ")" =>
  Module.compHom (carrier A) (AlgHom.toRingHom (laurentEval (R := k) u(A,t)))

include hf in
/-- The coefficient map intertwines the Laurent variables, including
the scalar in the transverse generator. -/
theorem map_T_one_smul (z : X.carrier) :
    letI := act(X,R,q)
    letI := act(Y,S,q')
    f ((T 1 : R[T;T⁻¹]) • z) = (T 1 : S[T;T⁻¹]) • f z := by
  change f (laurentEval (R := R) u(X,q) (T 1) z) = laurentEval (R := S) u(Y,q') (T 1) (f z)
  rw [laurentEval_T_one, laurentEval_T_one]
  change f (X.action (o.projectionX h q x) z) = Y.action (o.projectionX h q' x) (f z)
  rw [Orientation.coe_projectionX, Orientation.coe_projectionX, _root_.map_smul, _root_.map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, _root_.map_smul, hf.intertwine (ofAdd x) z,
    ← algebraMap_smul S (q : R), hf.parameter]

variable [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i)) (hx : IsPrimitive x)
    (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "hqS" =>
  fun n hn ↦ Eq.mp (congrArg (fun t : S ↦ IsUnit (t ^ n - 1)) hf.parameter)
    (Units.isUnit_pow_sub_one_map n (hq n hn) (algebraMap R S))
local notation "L(" A "," H ")" => transverseLattices (antitone A) (exhaustive A)
  (And.left (Exists.choose_spec (exists_cut A))) H (equivariant A) hu
  (finite A) (projective A) hx hb c

include hf in
/-- Each polynomial chart is the image span of the old chart, even if
the diagonal at the chosen cut is not surjective or the extension is not flat. -/
theorem span_image_chart (j : Fin 2) :
    letI := act(X,R,q)
    letI := act(Y,S,q')
    (span S (f '' (L(X,hq).chart j : Set X.carrier)) : Set Y.carrier) =
      L(Y,hqS).chart j := by
  let := act(X,R,q)
  let := act(Y,S,q')
  ext z
  rw [SetLike.mem_coe, mem_span_image_transverseLattices_chart_iff X.antitone X.exhaustive
    X.exists_cut.choose_spec.1 hq X.equivariant hu X.finite X.projective hx hb S c
    hf.isBaseChange j z]
  erw [coe_transverseLattices_chart Y.antitone Y.exhaustive Y.exists_cut.choose_spec.1
    hqS Y.equivariant hu Y.finite Y.projective hx hb c j]
  split <;> simp only [Set.mem_ofPred_eq, hf.step_eq]

end

section

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {q' : Sˣ} {v : ι → N}
    {X : RayModule.{u, u} o h q v} {Y : RayModule.{u, u} o h q' v}
    [Module R Y.carrier] [IsScalarTower R S Y.carrier]
    {f : X.carrier →ₗ[R] Y.carrier} (hf : IsScalarExtension X Y f)

variable {x : Dual ℤ N} [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i)) (hx : IsPrimitive x)
    (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "u(" A "," t ")" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (action A))) (Orientation.projectionX o h t x)
local notation "act(" A "," k "," t ")" =>
  Module.compHom (carrier A) (AlgHom.toRingHom (laurentEval (R := k) u(A,t)))
local notation "tower(" A "," k "," t ")" =>
  AlgHom.isScalarTower_compHom (laurentEval (R := k) u(A,t)) (M := carrier A)
local notation "hqS(" H ")" =>
  fun n hn ↦ Eq.mp (congrArg (fun t : S ↦ IsUnit (t ^ n - 1)) (IsScalarExtension.parameter H))
    (Units.isUnit_pow_sub_one_map n (hq n hn) (algebraMap R S))
local notation "L(" A "," H "," d ")" => transverseLattices (antitone A) (exhaustive A)
  (And.left (Exists.choose_spec (exists_cut A))) H (equivariant A) hu
  (finite A) (projective A) hx hb d
local notation "B(" A "," H "," d ")" => transverseBundle (antitone A) (exhaustive A)
  (And.left (Exists.choose_spec (exists_cut A))) H (equivariant A) hu
  (finite A) (projective A) hx hb d
local notation "π" => baseChangeProjection R S
local notation "E(" A "," H "," d ")" => ObjectProperty.FullSubcategory.obj B(A,H,d)
local notation "D(" A "," j ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A j)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)

/-- Reconstruct the pullback bundle from the specified scalar extension.
The two ray modules may use different witnesses to the diagonal condition. -/
def bundleIso : (pullback π).obj E(X,hq,c) ≅ E(Y,hqS(hf),c) := by
  let := act(X,R,q)
  have := tower(X,R,q)
  let := act(Y,S,q')
  have := tower(Y,S,q')
  exact L(X,hq,c).pullbackIso S hf.isBaseChange (hf.map_T_one_smul (x := x))
    L(Y,hqS(hf),c) (hf.span_image_chart hq hu hx hb c)

theorem bundleIso_def :
    letI := act(X,R,q)
    letI := tower(X,R,q)
    letI := act(Y,S,q')
    letI := tower(Y,S,q')
    hf.bundleIso hq hu hx hb c =
      L(X,hq,c).pullbackIso S hf.isBaseChange (hf.map_T_one_smul (x := x))
        L(Y,hqS(hf),c) (hf.span_image_chart hq hu hx hb c) := by rfl

/-- On each original generator the bundle comparison recovers the prescribed
scalar extension map on Laurent sections. -/
@[simp↓] theorem bundleIso_hom_app_pullbackLaurent (z : X.carrier) :
    letI := act(X,R,q)
    letI := tower(X,R,q)
    letI := act(Y,S,q')
    letI := tower(Y,S,q')
    (hf.bundleIso hq hu hx hb c).hom.app U(S) (L(X,hq,c).pullbackLaurent S z) =
      L(Y,hqS(hf),c).gluedLaurentEquiv.symm (f z) := by
  let := act(X,R,q)
  have := tower(X,R,q)
  let := act(Y,S,q')
  have := tower(Y,S,q')
  rw [bundleIso_def]
  exact L(X,hq,c).pullbackIso_hom_app_pullbackLaurent S hf.isBaseChange
    (hf.map_T_one_smul (x := x)) L(Y,hqS(hf),c) (hf.span_image_chart hq hu hx hb c) z

/-- The inverse comparison maps images of original elements back to their
pullback sections. -/
@[simp↓] theorem bundleIso_inv_app_gluedLaurentEquiv_symm (z : X.carrier) :
    letI := act(X,R,q)
    letI := tower(X,R,q)
    letI := act(Y,S,q')
    letI := tower(Y,S,q')
    (hf.bundleIso hq hu hx hb c).inv.app U(S) (L(Y,hqS(hf),c).gluedLaurentEquiv.symm (f z)) =
      L(X,hq,c).pullbackLaurent S z := by
  let := act(X,R,q)
  have := tower(X,R,q)
  let := act(Y,S,q')
  have := tower(Y,S,q')
  rw [bundleIso_def]
  exact L(X,hq,c).pullbackIso_inv_app_gluedLaurentEquiv_symm S hf.isBaseChange
    (hf.map_T_one_smul (x := x)) L(Y,hqS(hf),c) (hf.span_image_chart hq hu hx hb c) z

/-- The bundle comparison is uniquely characterized by its action on the
pulled-back sections of the original ray module. -/
theorem eq_bundleIso_iff (e : (pullback π).obj E(X,hq,c) ≅ E(Y,hqS(hf),c)) :
    letI := act(X,R,q)
    letI := tower(X,R,q)
    letI := act(Y,S,q')
    letI := tower(Y,S,q')
    e = hf.bundleIso hq hu hx hb c ↔
      ∀ z : X.carrier, e.hom.app U(S) (L(X,hq,c).pullbackLaurent S z) =
        L(Y,hqS(hf),c).gluedLaurentEquiv.symm (f z) := by
  let := act(X,R,q)
  have := tower(X,R,q)
  let := act(Y,S,q')
  have := tower(Y,S,q')
  refine ⟨fun h z ↦ h ▸ hf.bundleIso_hom_app_pullbackLaurent hq hu hx hb c z, fun h ↦ ?_⟩
  have hu' := (L(X,hq,c).existsUnique_iso_pullbackLaurent_iff S hf.isBaseChange
    (hf.map_T_one_smul (x := x)) L(Y,hqS(hf),c)).mpr (hf.span_image_chart hq hu hx hb c)
  exact hu'.unique (fun z ↦ by rw [h z, LinearEquiv.apply_symm_apply])
    (fun z ↦ by
      rw [hf.bundleIso_hom_app_pullbackLaurent hq hu hx hb c z, LinearEquiv.apply_symm_apply])

variable {X' : RayModule.{u, u} o h q v} {Y' : RayModule.{u, u} o h q' v}
    [Module R Y'.carrier] [IsScalarTower R S Y'.carrier]
    {g : X'.carrier →ₗ[R] Y'.carrier} (hg : IsScalarExtension X' Y' g)

local notation "r(" A "," B' "," H "," d "," d' ")" => transverseMap (antitone A) (exhaustive A)
  (And.left (Exists.choose_spec (exists_cut A))) H (equivariant A) hu
  (finite A) (projective A) hx hb d
  (antitone B') (exhaustive B') (And.left (Exists.choose_spec (exists_cut B')))
  (equivariant B') (finite B') (projective B') d'

/-- A square on Laurent modules extends to the pulled-back bundles,
allowing independent cuts on the source and target. It suffices to
check the square on the original module. -/
@[reassoc] theorem bundleIso_hom_naturality (c' : ι → ℤ)
    (a : E(X,hq,c) ⟶ E(X',hq,c')) (b : E(Y,hqS(hf),c) ⟶ E(Y',hqS(hg),c'))
    (hfg : ∀ z, r(Y,Y',hqS(hf),c,c') b (f z) = g (r(X,X',hq,c,c') a z)) :
    (pullback π).map a ≫ (hg.bundleIso hq hu hx hb c').hom =
      (hf.bundleIso hq hu hx hb c).hom ≫ b := by
  let := act(X,R,q)
  have := tower(X,R,q)
  let := act(Y,S,q')
  have := tower(Y,S,q')
  let := act(X',R,q)
  have := tower(X',R,q)
  let := act(Y',S,q')
  have := tower(Y',S,q')
  rw [bundleIso_def, bundleIso_def]
  apply PolynomialLattices.pullbackIso_hom_naturality
  intro z
  have H := hfg z
  erw [transverseMap_apply Y.antitone Y.exhaustive Y.exists_cut.choose_spec.1 hqS(hf)
    Y.equivariant hu Y.finite Y.projective hx hb c Y'.antitone Y'.exhaustive
    Y'.exists_cut.choose_spec.1 Y'.equivariant Y'.finite Y'.projective c' b,
    transverseMap_apply] at H
  exact H

end

end QPainleve.IntegralTorus.RayModule.IsScalarExtension
