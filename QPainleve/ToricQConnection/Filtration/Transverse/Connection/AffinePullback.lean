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

universe u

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

include hf in
/-- The coefficient map intertwines the Laurent variables, including
the scalar in the transverse generator. -/
theorem map_T_one_smul (z : X.carrier) :
    letI := act(X,R,q)
    letI := act(Y,S,qS)
    f ((T 1 : R[T;T⁻¹]) • z) = (T 1 : S[T;T⁻¹]) • f z := by
  change f (laurentEval (R := R) u(X,q) (T 1) z) = laurentEval (R := S) u(Y,qS) (T 1) (f z)
  rw [laurentEval_T_one, laurentEval_T_one]
  change f (X.action (o.projectionX h q x) z) = Y.action (o.projectionX h qS x) (f z)
  rw [Orientation.coe_projectionX, Orientation.coe_projectionX, _root_.map_smul, _root_.map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, _root_.map_smul, hf.intertwine (ofAdd x) z,
    ← algebraMap_smul S (q : R)]
  rfl

variable [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i)) (hx : IsPrimitive x)
    (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "hqS" => fun n hn ↦ Units.isUnit_pow_sub_one_map n (hq n hn) (algebraMap R S)
local notation "L(" A "," H ")" => transverseLattices (antitone A) (exhaustive A)
  (And.left (Exists.choose_spec (exists_cut A))) H (equivariant A) hu
  (finite A) (projective A) hx hb c
local notation "B(" A "," H ")" => transverseBundle (antitone A) (exhaustive A)
  (And.left (Exists.choose_spec (exists_cut A))) H (equivariant A) hu
  (finite A) (projective A) hx hb c

include hf in
/-- Each polynomial chart is the image span of the old chart, even if
the diagonal at the chosen cut is not surjective or the extension is not flat. -/
theorem span_image_chart (j : Fin 2) :
    letI := act(X,R,q)
    letI := act(Y,S,qS)
    (span S (f '' (L(X,hq).chart j : Set X.carrier)) : Set Y.carrier) =
      L(Y,hqS).chart j := by
  let := act(X,R,q)
  let := act(Y,S,qS)
  ext z
  rw [SetLike.mem_coe, mem_span_image_transverseLattices_chart_iff X.antitone X.exhaustive
    X.exists_cut.choose_spec.1 hq X.equivariant hu X.finite X.projective hx hb S c
    hf.isBaseChange j z]
  erw [coe_transverseLattices_chart Y.antitone Y.exhaustive Y.exists_cut.choose_spec.1
    hqS Y.equivariant hu Y.finite Y.projective hx hb c j]
  split <;> simp only [Set.mem_ofPred_eq, hf.step_eq]

local notation "π" => baseChangeProjection R S
local notation "E(" A "," H ")" => ObjectProperty.FullSubcategory.obj B(A,H)

/-- Reconstruct the pullback bundle from the specified scalar extension.
The two ray modules may use different witnesses to the diagonal condition. -/
def bundleIso : (pullback π).obj E(X,hq) ≅ E(Y,hqS) := by
  let := act(X,R,q)
  have := tower(X,R,q)
  let := act(Y,S,qS)
  have := tower(Y,S,qS)
  exact L(X,hq).pullbackIso S hf.isBaseChange (hf.map_T_one_smul (x := x))
    L(Y,hqS) (hf.span_image_chart hq hu hx hb c)

theorem bundleIso_def :
    letI := act(X,R,q)
    letI := tower(X,R,q)
    letI := act(Y,S,qS)
    letI := tower(Y,S,qS)
    hf.bundleIso hq hu hx hb c =
      L(X,hq).pullbackIso S hf.isBaseChange (hf.map_T_one_smul (x := x))
        L(Y,hqS) (hf.span_image_chart hq hu hx hb c) := by rfl

variable {X' : RayModule.{u, u} o h q v}
    {Y' : RayModule.{u, u} o h (Units.map (algebraMap R S : R →* S) q) v}
    [Module R Y'.carrier] [IsScalarTower R S Y'.carrier]
    {g : X'.carrier →ₗ[R] Y'.carrier} (hg : IsScalarExtension X' Y' g)

local notation "r(" A "," B' "," H ")" => transverseMap (antitone A) (exhaustive A)
  (And.left (Exists.choose_spec (exists_cut A))) H (equivariant A) hu
  (finite A) (projective A) hx hb c
  (antitone B') (exhaustive B') (And.left (Exists.choose_spec (exists_cut B')))
  (equivariant B') (finite B') (projective B') c

/-- A square on Laurent modules extends to the pulled-back bundles.
It suffices to check the square on the original module. -/
@[reassoc] theorem bundleIso_hom_naturality
    (a : E(X,hq) ⟶ E(X',hq)) (b : E(Y,hqS) ⟶ E(Y',hqS))
    (hfg : ∀ z, r(Y,Y',hqS) b (f z) = g (r(X,X',hq) a z)) :
    (pullback π).map a ≫ (hg.bundleIso hq hu hx hb c).hom =
      (hf.bundleIso hq hu hx hb c).hom ≫ b := by
  let := act(X,R,q)
  have := tower(X,R,q)
  let := act(Y,S,qS)
  have := tower(Y,S,qS)
  let := act(X',R,q)
  have := tower(X',R,q)
  let := act(Y',S,qS)
  have := tower(Y',S,qS)
  rw [bundleIso_def, bundleIso_def]
  apply PolynomialLattices.pullbackIso_hom_naturality
  intro z
  have H := hfg z
  erw [transverseMap_apply Y.antitone Y.exhaustive Y.exists_cut.choose_spec.1 hqS
    Y.equivariant hu Y.finite Y.projective hx hb c Y'.antitone Y'.exhaustive
    Y'.exists_cut.choose_spec.1 Y'.equivariant Y'.finite Y'.projective c b,
    transverseMap_apply] at H
  exact H

end QPainleve.IntegralTorus.RayModule.IsScalarExtension
