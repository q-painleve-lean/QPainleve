/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Tower
public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Linearization.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Map

/-! # Horizontality of the transverse comparisons over a tower of coefficient rings -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Module Submodule LaurentPolynomial TauCeti TensorProduct Multiplicative TwistedMonoidAlgebra
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Finite ι] {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Module.Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Module.Projective R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0)
    (S : Type u) [CommRing S] [Algebra R S]
    (A : Type u) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

attribute [local instance] Submodule.extendedGroup

local notation "q(" B ")" => Units.map (algebraMap R B : R →* B) q
local notation "X(" B ")" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (baseChangeAction a B)))
  (Orientation.projectionX o h q(B) x)
local notation "act(" B ")" =>
  Module.compHom (B ⊗[R] M) (AlgHom.toRingHom (laurentEval (R := B) X(B)))
local notation "tower(" B ")" =>
  AlgHom.isScalarTower_compHom (laurentEval (R := B) X(B)) (M := B ⊗[R] M)
local notation "K(" B "," c ")" => tensorTransverseLattices ha hex hD hq he hu hf hp hx hb B c

variable (c : ι → ℤ) {y : Dual ℤ N} (hy : y (o.transverse h x) = 1)

local notation "W(" B "," k ")" =>
  ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle K(B,k))
local notation "π(" B "," C ")" => baseChangeProjection B C
local notation "D(" B "," j ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule B (Fin 2 → B)) (coord B j)
local notation "U(" B ")" => D(B,0) ⊓ D(B,1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

local notation "e(" B "," C "," r ")" =>
  tensorTransversePullbackIso ha hex hD hq he hu hf hp hx hb B C r
local notation "j(" B "," C ")" =>
  AlgebraTensorModule.rTensor R M (Algebra.linearMap B C)

local notation "E" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb c)
local notation "u(" B ")" => transversePullbackIso ha hex hD hq he hu hf hp hx hb B c

local notation "L" => transverseLattices ha hex hD hq he hu hf hp hx hb c
local notation "F(" B ")" => AlgHom.projectionShift (baseChangeAction a B) hy
local notation "bij(" B ")" => AlgHom.bijective_projectionShift (baseChangeAction a B) hy
local notation "conn(" B ")" => PolynomialLattices.gluedConnection K(B,c) K(B,c) F(B) bij(B)
local notation "aff(" B ")" => IsAffineOpen.inf
  (isAffineOpen_basicOpen_coord B 0) (isAffineOpen_basicOpen_coord B 1)
local notation "bce(" src "," dst ")" =>
  Scheme.Hom.pullbackSectionsLinearEquiv π(src,dst) aff(src) aff(dst)
    (Eq.ge (baseChangeProjection_preimage_inf_basicOpen_coord (R := src) dst))
local notation "shift(" B "," φ "," sq "," V ")" =>
  NatTrans.app (Iso.hom (pullbackCompIsoOfCommSq sq)) V ≫
    CategoryTheory.Functor.map (pullback (Iso.hom (qShift B q(B)))) φ

local notation "sq₀" => CommSq.mk (baseChangeProjection_comp_qShift R S q)

/-- Reconstructing the connection from the extended action intertwines the original
connection with the pullback comparison on each cut. -/
theorem transversePullbackIso_comp_transverseConnection :
    letI := act(S)
    let C := transverseConnection ha hex hD hq he hu hf hp hx hb c hy
    ((shift(S,(u(S)).hom,sq₀,E)).appₗ U(S)).comp (bce(R,S) C).toLinearMap =
      (conn(S)).toLinearMap.comp ((u(S)).hom.appₗ U(S)) := by
  let X₀ := Units.map a.toMonoidHom (Orientation.projectionX o h q x)
  let := Module.compHom M (laurentEval (R := R) X₀).toRingHom
  have := AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)
  let := act(S)
  have := tower(S)
  dsimp only
  rw [transverseConnection_def]
  have heval := transversePullbackIso_hom_app_pullbackLaurent ha hex hD hq he hu hf hp hx hb S c
  refine (PolynomialLattices.comp_pullbackSectionsLinearEquiv_gluedConnection_iff_intertwines
    S q L L (a.projectionShift hy) K(S,c) K(S,c) rfl F(S) (a.bijective_projectionShift hy)
    bij(S) (u(S)).hom ((u(S)).hom.appₗ U(S)) (f := fun m ↦ (1 : S) ⊗ₜ[R] m)
    (g := fun m ↦ (1 : S) ⊗ₜ[R] m) heval (fun m ↦ by rw [Hom.appₗ_apply]; exact heval m)).mpr
    fun m ↦ by
      rw [AlgHom.projectionShift_apply, AlgHom.projectionShift_apply, baseChangeAction_of,
        LinearMap.baseChange_tmul]

/-- The transition between reconstructed bundles over two coefficient rings
is horizontal for the connections from their respective tensor product actions. -/
theorem tensorTransversePullbackIso_comp_gluedConnection :
    letI := act(S)
    letI := act(A)
    let heq : Units.map (algebraMap S A : S →* A) q(S) = q(A) :=
      Units.ext (IsScalarTower.algebraMap_apply R S A (q : R)).symm
    let w : CommSq π(S,A) (qShift A q(A)).hom (qShift S q(S)).hom π(S,A) :=
      ⟨by rw [baseChangeProjection_comp_qShift, heq]⟩
    ((shift(A,(e(S,A,c)).hom,w,W(S,c))).appₗ U(A)).comp (bce(S,A) conn(S)).toLinearMap =
      (conn(A)).toLinearMap.comp ((e(S,A,c)).hom.appₗ U(A)) := by
  intro heq w
  let := act(S)
  have := tower(S)
  let := act(A)
  have := tower(A)
  have heval :=
    tensorTransversePullbackIso_hom_app_pullbackLaurent ha hex hD hq he hu hf hp hx hb S A c
  refine (PolynomialLattices.comp_pullbackSectionsLinearEquiv_gluedConnection_iff_intertwines
    A q(S) K(S,c) K(S,c) F(S) K(A,c) K(A,c) heq F(A) bij(S) bij(A)
    (e(S,A,c)).hom ((e(S,A,c)).hom.appₗ U(A)) (f := j(S,A)) (g := j(S,A))
    heval (fun z ↦ by rw [Hom.appₗ_apply]; exact heval z)).mpr fun z ↦ ?_
  rw [AlgHom.projectionShift_apply, AlgHom.projectionShift_apply,
    baseChangeAction_of, baseChangeAction_of]
  exact LinearMap.congr_fun (AlgebraTensorModule.rTensor_comp_lTensor_comm
    (Algebra.linearMap S A) (a (of (ofAdd y)))) z

end QPainleve.IntegralTorus
