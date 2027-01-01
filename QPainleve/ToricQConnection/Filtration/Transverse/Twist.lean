/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Inclusion
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Cuts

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

local notation "hs" => fun i ↦ projectionX_smul_step (he i) x
local notation "hL" => coe_transverseLattices_chart ha hex hD hq he hu hf hp hx hb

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
  exact PolynomialLattices.IsDiagonal.gluedLaurentEquiv_untwistOnTorus_twistIso_inv_app
    hs hL c r s z

section

variable {c l : ι → ℤ} (hl : l ≤ c)

local notation "ιₜ(" h ")" => transverseInclusion ha hex hD hq he hu hf hp hx hb h
local notation "τₜ(" d ")" => transverseTwistIso ha hex hD hq he hu hf hp hx hb d r s
local notation "hl'" => monotone_transverseTwistCut (fun i ↦ x (v i)) r s hl

/-- Twisting a cut inclusion is the inclusion of the shifted cuts. -/
@[reassoc (attr := simp)] theorem transverseTwistIso_hom_naturality :
    ιₜ(hl) ▷ 𝒪(r + s) ≫ (τₜ(l)).hom = (τₜ(c)).hom ≫ ιₜ(hl') := by
  let := act
  apply (τₜ(c)).inv_comp_eq.mp
  apply (eq_transverseInclusion_iff ha hex hD hq he hu hf hp hx hb hl' _).mpr
  intro z
  simp only [Hom.comp_app, ConcreteCategory.comp_apply,
    gluedLaurentEquiv_transverseTwistIso_hom_app, untwistOnTorus_naturality,
    gluedLaurentEquiv_transverseInclusion_app,
    gluedLaurentEquiv_untwistOnTorus_transverseTwistIso_inv_app]

@[reassoc (attr := simp)] theorem transverseTwistIso_inv_naturality :
    (τₜ(c)).inv ≫ ιₜ(hl) ▷ 𝒪(r + s) = ιₜ(hl') ≫ (τₜ(l)).inv := by
  symm
  rw [Iso.comp_inv_eq, Category.assoc, transverseTwistIso_hom_naturality, Iso.inv_hom_id_assoc]

end

/-- First cohomology of the twist is the obstruction at the same shifted cut. -/
def cokernelFiltrationDiagonalEquivCohomologyOneTwist :
    ((∀ i, M ⧸ P i (c' i)) ⧸ range (filtrationDiagonal P c')) ≃ₗ[R]
      Cohomology (E(c) ⊗ 𝒪(r + s)) 1 :=
  cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf hp hx hb c' ≪≫ₗ
    (cohomologyBaseLinearEquivOfIso R (τ) 1).symm

theorem cokernelFiltrationDiagonalEquivCohomologyOneTwist_def :
    cokernelFiltrationDiagonalEquivCohomologyOneTwist ha hex hD hq he hu hf hp hx hb c r s =
      cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf hp hx hb c' ≪≫ₗ
        (cohomologyBaseLinearEquivOfIso R (τ) 1).symm := by rfl

/-- Transporting a twisted class to the shifted cut recovers the original obstruction. -/
@[simp]
theorem cohomologyMap_transverseTwistIso_hom_cokernelFiltrationDiagonalEquivCohomologyOneTwist
    (z : (∀ i, M ⧸ P i (c' i)) ⧸ range (filtrationDiagonal P c')) :
    cohomologyMap (τ).hom 1
        (cokernelFiltrationDiagonalEquivCohomologyOneTwist ha hex hD hq he hu hf hp hx hb c r s z) =
      cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf hp hx hb c' z := by
  rw [cokernelFiltrationDiagonalEquivCohomologyOneTwist_def, LinearEquiv.trans_apply]
  rw [← coe_cohomologyMapBaseLinear R (projectiveLine R) (τ).hom 1,
    ← cohomologyBaseLinearEquivOfIso_apply, LinearEquiv.apply_symm_apply]

/-- The obstruction of an arbitrary twisted class can be read after transport. -/
@[simp] theorem cokernelFiltrationDiagonalEquiv_symm_transverseTwistIso_hom
    (z : Cohomology (E(c) ⊗ 𝒪(r + s)) 1) :
    (cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf hp hx hb c').symm
        (cohomologyMap (τ).hom 1 z) =
      (cokernelFiltrationDiagonalEquivCohomologyOneTwist ha hex hD hq he hu hf hp hx hb c r s).symm
        z := by
  rw [cokernelFiltrationDiagonalEquivCohomologyOneTwist_def, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, cohomologyBaseLinearEquivOfIso_apply,
    ← coe_cohomologyMapBaseLinear R (projectiveLine R) (τ).hom 1]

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
  rw [cokernelFiltrationDiagonalEquivCohomologyOneTwist_def, LinearEquiv.trans_apply,
    cokernelFiltrationDiagonalEquiv_mk _ _ _ _ _ _ _ _ _ _ _ w z y hw hz,
    LinearEquiv.symm_apply_eq, cohomologyBaseLinearEquivOfIso_apply,
    cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply,
    mayerVietorisBoundaryLinear_naturality]
  congr 1
  apply (L(c')).gluedLaurentEquiv.injective
  rw [gluedLaurentEquiv_transverseTwistIso_hom_app,
    LinearEquiv.apply_symm_apply,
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
  rw [cokernelFiltrationDiagonalEquivCohomologyOneTwist_def, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, cohomologyBaseLinearEquivOfIso_apply, cohomologyMapBaseLinear_apply,
    ← cohomologyMapLinear_apply, mayerVietorisBoundaryLinear_naturality,
    cokernelFiltrationDiagonalEquiv_symm_boundary,
    gluedLaurentEquiv_transverseTwistIso_hom_app]

local notation "vCut" => transverseTwistCut (fun i ↦ x (v i)) c 0 1

/-- For the connection bundle obtained by moving the infinity bounds by one
period, twisting back down recovers the original transverse bundle. -/
theorem nonempty_iso_transverseInfinityTwistDown : Nonempty (E(vCut) ⊗ 𝒪(-1) ≅ E(c)) := by
  let := act
  exact PolynomialLattices.IsDiagonal.nonempty_iso_infinityTwistDown hs hL c

end QPainleve.IntegralTorus
