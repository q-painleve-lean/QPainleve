/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Cohomology
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Cuts
import QPainleve.Algebra.Polynomial.Laurent.Action
import QPainleve.LinearAlgebra.Dual.Primitive

/-!
# Twisting a transverse bundle by the two ends

In the common Laurent module, the generator at zero is sent to
`T (-r)` and the generator at infinity to `T s`. The bound on a
negative ray therefore decreases by `s` times its absolute weight.
-/

public noncomputable section

open scoped Pointwise
open CategoryTheory MonoidalCategory Function LinearMap Module Submodule LaurentPolynomial
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

section

variable {ι : Type*} [Finite ι] {R M : Type*} [CommRing R]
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
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ) (r s : ℤ)

local notation "L(" r ")" => transverseLattices ha hex hD hq he hu hf hp hx hb r
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "c'" => transverseTwistCut (fun i ↦ x (v i)) c r s

omit [Finite ι] in
include he hx in
theorem projectionX_smul_step (i : ι) (n : ℤ) :
    X • P i n = P i (n + x (v i)) := by
  obtain ⟨w, hw⟩ := Dual.isPrimitive_iff_exists_apply_eq_one.mp hx
  erw [← o.rayOperatorEquiv_X_eq_map_projectionX h q hw a]
  exact (he i).X_smul a hw n

theorem isDiagonal_transverseLattices :
    letI := act
    PolynomialLattices.IsDiagonal (transverseLattices ha hex hD hq he hu hf hp hx hb)
      P (fun i ↦ x (v i)) :=
  coe_transverseLattices_chart ha hex hD hq he hu hf hp hx hb

/-- The two shifted chart images are exactly the charts at the twisted cut,
with no choice of splitting on the projective line. -/
theorem image_T_smul_transverseLattices_chart (j : Fin 2) :
    letI := act
    (fun z : M ↦ (T (if j = 0 then -r else s) : R[T;T⁻¹]) • z) '' ((L(c)).chart j : Set M) =
      ((L(c')).chart j : Set M) := by
  let := act
  exact PolynomialLattices.IsDiagonal.image_T_smul_chart (projectionX_smul_step he hx)
    (isDiagonal_transverseLattices ha hex hD hq he hu hf hp hx hb) c r s j

end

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
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ) (r s : ℤ)

local notation "L(" r ")" => transverseLattices ha hex hD hq he hu hf hp hx hb r
local notation "E(" r ")" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb r)
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

local notation "c'" => transverseTwistCut (fun i ↦ x (v i)) c r s
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n

local notation "hs" => projectionX_smul_step he hx
local notation "hL" => isDiagonal_transverseLattices ha hex hD hq he hu hf hp hx hb

/-- Twisting by any two integral orders agrees with recomputing the bundle
at the corresponding cut. The comparison is the identity on the common
Laurent module in the specified trivialization. -/
def transverseTwistIso : E(c) ⊗ 𝒪(r + s) ≅ E(c') := by
  let := act
  exact PolynomialLattices.IsDiagonal.twistIso hs hL c r s

local notation "τ" => transverseTwistIso ha hex hD hq he hu hf hp hx hb c r s
local notation "untwist" => untwistOnTorus R E(c) r s

theorem eq_transverseTwistIso_iff (φ : E(c) ⊗ 𝒪(r + s) ≅ E(c')) :
    letI := act
    φ = τ ↔ ∀ z : Γ(E(c) ⊗ 𝒪(r + s), U),
      (L(c')).gluedLaurentEquiv (φ.hom.app U z) = (L(c)).gluedLaurentEquiv ((untwist) z) := by
  let := act
  exact PolynomialLattices.IsDiagonal.eq_twistIso_iff hs hL c r s φ

@[simp] theorem gluedLaurentEquiv_transverseTwistIso_hom_app (z : Γ(E(c) ⊗ 𝒪(r + s), U)) :
    letI := act
    (L(c')).gluedLaurentEquiv ((τ).hom.app U z) = (L(c)).gluedLaurentEquiv ((untwist) z) := by
  let := act
  exact PolynomialLattices.IsDiagonal.gluedLaurentEquiv_twistIso_hom_app hs hL c r s z

@[simp] theorem gluedLaurentEquiv_untwistOnTorus_transverseTwistIso_inv_app (z : Γ(E(c'), U)) :
    letI := act
    (L(c)).gluedLaurentEquiv ((untwist) ((τ).inv.app U z)) = (L(c')).gluedLaurentEquiv z := by
  let := act
  rw [← gluedLaurentEquiv_transverseTwistIso_hom_app, Iso.modules_inv_hom_id_app_apply]

/-- Global sections of the twist are the intersection at the shifted cut. -/
def cohomologyZeroTwistEquivIntersectionStep :
    Cohomology (E(c) ⊗ 𝒪(r + s)) 0 ≃ₗ[R] intersectionStep P c' :=
  PolynomialLattices.IsDiagonal.cohomologyZeroTwistEquiv hs hL c r s hb

@[simp] theorem cohomologyZeroTwistEquivIntersectionStep_apply
    (z : Cohomology (E(c) ⊗ 𝒪(r + s)) 0) :
    letI := act
    (cohomologyZeroTwistEquivIntersectionStep ha hex hD hq he hu hf hp hx hb c r s z).val =
      (L(c)).gluedLaurentEquiv ((untwist) ((E(c) ⊗ 𝒪(r + s)).presheaf.map (U).leTop.op
        (cohomologyZeroEquiv _ z))) := by
  let := act
  exact PolynomialLattices.IsDiagonal.cohomologyZeroTwistEquiv_apply hs hL c r s hb z

@[simp] theorem cohomologyZeroTwistEquivIntersectionStep_symm_apply (w : intersectionStep P c') :
    letI := act
    (untwist) ((E(c) ⊗ 𝒪(r + s)).presheaf.map (U).leTop.op (cohomologyZeroEquiv _
      ((cohomologyZeroTwistEquivIntersectionStep ha hex hD hq he hu hf hp hx hb c r s).symm w))) =
        (L(c)).gluedLaurentEquiv.symm w.val := by
  let := act
  rw [LinearEquiv.eq_symm_apply,
    ← cohomologyZeroTwistEquivIntersectionStep_apply ha hex hD hq he hu hf hp hx hb c r s,
    LinearEquiv.apply_symm_apply]

/-- First cohomology of the twist is the obstruction at the same shifted cut. -/
def cokernelFiltrationDiagonalEquivCohomologyOneTwist :
    ((∀ i, M ⧸ P i (c' i)) ⧸ range (filtrationDiagonal P c')) ≃ₗ[R]
      Cohomology (E(c) ⊗ 𝒪(r + s)) 1 :=
  cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf hp hx hb c' ≪≫ₗ
    (cohomologyBaseLinearEquivOfIso R (τ) 1).symm

attribute [local instance] Scheme.algebraOfOver

theorem cokernelFiltrationDiagonalEquivCohomologyOneTwist_mk
    (w z : M) (y : ∀ i, M ⧸ P i (c' i))
    (hw : ∀ i, 0 < x (v i) → (P i (c' i)).mkQ w = y i)
    (hz : ∀ i, x (v i) < 0 → (P i (c' i)).mkQ z = y i) :
    letI := act
    cokernelFiltrationDiagonalEquivCohomologyOneTwist ha hex hD hq he hu hf hp hx hb c r s
      (Submodule.Quotient.mk y) =
        mayerVietorisBoundaryLinear _ D(0) D(1) (basicOpen_coord_sup_eq_top R)
          ((untwist).symm ((L(c)).gluedLaurentEquiv.symm (z - w))) := by
  let := act
  rw [cokernelFiltrationDiagonalEquivCohomologyOneTwist, LinearEquiv.trans_apply,
    cokernelFiltrationDiagonalEquiv_mk _ _ _ _ _ _ _ _ _ _ _ w z y hw hz,
    LinearEquiv.symm_apply_eq, cohomologyBaseLinearEquivOfIso_apply,
    cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply,
    mayerVietorisBoundaryLinear_naturality]
  congr 1
  apply (L(c')).gluedLaurentEquiv.injective
  rw [gluedLaurentEquiv_transverseTwistIso_hom_app, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- On a boundary, untwist the Laurent representative and take its
principal parts on the negative rays. -/
@[simp] theorem cokernelFiltrationDiagonalEquivCohomologyOneTwist_symm_boundary
    (z : Γ(E(c) ⊗ 𝒪(r + s), U)) :
    letI := act
    (cokernelFiltrationDiagonalEquivCohomologyOneTwist ha hex hD hq he hu hf hp hx hb c r s).symm
      (mayerVietorisBoundaryLinear _ D(0) D(1) (basicOpen_coord_sup_eq_top R) z) =
        Submodule.Quotient.mk (fun i ↦
          if x (v i) < 0 then (P i (c' i)).mkQ ((L(c)).gluedLaurentEquiv ((untwist) z))
          else 0) := by
  let := act
  rw [cokernelFiltrationDiagonalEquivCohomologyOneTwist, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, cohomologyBaseLinearEquivOfIso_apply, cohomologyMapBaseLinear_apply,
    ← cohomologyMapLinear_apply, mayerVietorisBoundaryLinear_naturality,
    cokernelFiltrationDiagonalEquiv_symm_boundary, gluedLaurentEquiv_transverseTwistIso_hom_app]

local notation "vCut" => transverseTwistCut (fun i ↦ x (v i)) c 0 1

/-- For the connection bundle obtained by moving the infinity bounds by one
period, twisting back down recovers the original transverse bundle. -/
theorem nonempty_iso_transverseInfinityTwistDown : Nonempty (E(vCut) ⊗ 𝒪(-1) ≅ E(c)) := by
  let := act
  exact PolynomialLattices.IsDiagonal.nonempty_iso_infinityTwistDown hs hL c

end QPainleve.IntegralTorus
