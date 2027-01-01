/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Cohomology
public import QPainleve.Algebra.Module.Filtration.Diagonal.Cokernel
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Maps
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Transition

/-! # The transverse bundle as a diagram over the cuts -/

public noncomputable section

open scoped Pointwise
open CategoryTheory CategoryTheory.Limits Function LinearMap Module Submodule LaurentPolynomial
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
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) {c l k : ι → ℤ}

local notation "L(" r ")" => transverseLattices ha hex hD hq he hu hf hp hx hb r
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))

variable (hl : l ≤ c)

include hl in
/-- Lowering any of the bounds enlarges both polynomial lattices. -/
theorem transverseLattices_chart_le (i : Fin 2) :
    letI := act
    letI := chartPolynomialModule R M i
    (L(c)).chart i ≤ (L(l)).chart i := by
  let := act
  have hL : PolynomialLattices.IsDiagonal (transverseLattices ha hex hD hq he hu hf hp hx hb)
      P (fun i ↦ x (v i)) := coe_transverseLattices_chart ha hex hD hq he hu hf hp hx hb
  exact hL.chart_le (c := c) (l := l) (fun j ↦ ha j (hl j)) i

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
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) {c l k : ι → ℤ}

local notation "L(" r ")" => transverseLattices ha hex hD hq he hu hf hp hx hb r
local notation "E(" r ")" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb r)
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

variable (hl : l ≤ c) (hk : k ≤ l)

/-- The map from the tighter transverse bundle to the looser bundle.
Its restriction to the common Laurent module is the identity. -/
def transverseInclusion (h : l ≤ c) : E(c) ⟶ E(l) := by
  let := act
  exact (L(c)).glueMap L(l) LinearMap.id fun i _ hy ↦
    transverseLattices_chart_le ha hex hD hq he hu hf hp hx hb h i hy

local notation "ιₜ(" h ")" => transverseInclusion ha hex hD hq he hu hf hp hx hb h

theorem transverseInclusion_def :
    letI := act
    ιₜ(hl) = (L(c)).glueMap L(l) LinearMap.id fun i _ hy ↦
      transverseLattices_chart_le ha hex hD hq he hu hf hp hx hb hl i hy := by rfl

theorem eq_transverseInclusion_iff (φ : E(c) ⟶ E(l)) :
    letI := act
    φ = ιₜ(hl) ↔ ∀ z : Γ(E(c), U),
      (L(l)).gluedLaurentEquiv (φ.app U z) = (L(c)).gluedLaurentEquiv z := by
  let := act
  erw [transverseInclusion, PolynomialLattices.eq_glueMap_iff, LinearMap.ext_iff]
  apply forall_congr'
  intro z
  rw [← (L(l)).gluedLaurentEquiv.injective.eq_iff, Hom.coe_appₗ,
    PolynomialLattices.gluedLaurentEquiv_gluedTorusMap, LinearMap.id_apply]

@[simp] theorem transverseInclusion_self :
    ιₜ(le_refl c) = 𝟙 E(c) := by
  let := act
  exact (L(c)).glueMap_id

@[simp] theorem transverseInclusion_comp :
    ιₜ(hl) ≫ ιₜ(hk) = ιₜ(hk.trans hl) := by
  let := act
  unfold transverseInclusion
  exact PolynomialLattices.glueMap_comp _ _ _ _ _ _ _

@[simp] theorem gluedLaurentEquiv_transverseInclusion_app (z : Γ(E(c), U)) :
    letI := act
    (L(l)).gluedLaurentEquiv ((ιₜ(hl)).app U z) = (L(c)).gluedLaurentEquiv z := by
  let := act
  unfold transverseInclusion
  erw [PolynomialLattices.gluedLaurentEquiv_glueMap_app, LinearMap.id_apply]

/-- On global sections the bundle transition induces ordinary inclusion
of simultaneous intersections. -/
@[simp] theorem cohomologyZeroEquivIntersectionStep_transverseInclusion (s : Cohomology E(c) 0) :
    cohomologyZeroEquivIntersectionStep ha hex hD hq he hu hf hp hx hb l
      (cohomologyMap ιₜ(hl) 0 s) = inclusion (antitone_intersectionStep P ha hl)
        (cohomologyZeroEquivIntersectionStep ha hex hD hq he hu hf hp hx hb c s) := by
  let := act
  have := AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
  have hAB : (fun i ↦ P i (c i)) ≤ fun i ↦ P i (l i) := fun i ↦ ha i (hl i)
  simp only [cohomologyZeroEquivIntersectionStep_def, LinearEquiv.trans_apply, transverseInclusion]
  have H := (L(c)).cohomologyZeroEquivKer_glueMap_id L(l) hAB (p := fun i ↦ 0 < x (v i))
    (hu := forall_mem_iff_mem_transverseLattices_chart_zero ha hex hD hq he hu hf hp hx hb c)
    (hv := forall_mem_iff_mem_transverseLattices_chart_one ha hex hD hq he hu hf hp hx hb c)
    (hu' := forall_mem_iff_mem_transverseLattices_chart_zero ha hex hD hq he hu hf hp hx hb l)
    (hv' := forall_mem_iff_mem_transverseLattices_chart_one ha hex hD hq he hu hf hp hx hb l) s
  have H' := congrArg Subtype.val H
  exact Subtype.ext H'

local notation "φ(" r ")" => cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf hp hx hb r

attribute [local instance] Scheme.algebraOfOver

/-- On first cohomology the transition simply projects each principal part
to the quotient by the looser step. -/
@[simp] theorem cokernelFiltrationDiagonalEquiv_symm_transverseInclusion (s : Cohomology E(c) 1) :
    (φ(l)).symm (cohomologyMap ιₜ(hl) 1 s) =
      filtrationDiagonalCokernelMap ha hl ((φ(c)).symm s) := by
  let := act
  have := AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
  have hAB : (fun i ↦ P i (c i)) ≤ fun i ↦ P i (l i) := fun i ↦ ha i (hl i)
  simp only [cokernelFiltrationDiagonalEquiv_def, LinearEquiv.symm_trans_apply,
    transverseInclusion, filtrationDiagonalCokernelMap_def, LinearEquiv.arrowCongrAddEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.symm_symm,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  congr 1
  exact (L(c)).cokernelEquivCohomologyOne_symm_glueMap_id L(l) hAB s

/-- Every transition has a relatively flat cokernel, with finite projective
sections compatible with arbitrary base change and no first cohomology. -/
theorem transverseInclusion_shortExact_and_baseChange :
    (ShortComplex.cokernelSequence ιₜ(hl)).ShortExact ∧
      (cokernel ιₜ(hl)).IsFlatOver (projectiveLine R ↘ Spec (.of R)) ∧
      Module.Finite R (Cohomology (cokernel ιₜ(hl)) 0) ∧
      Module.Projective R (Cohomology (cokernel ιₜ(hl)) 0) ∧
      Subsingleton (Cohomology (cokernel ιₜ(hl)) 1) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        Bijective (cohomologyBaseChange (isPullback_baseChangeProjection R S).toCommSq
          (cokernel ιₜ(hl)) 0) := by
  let := act
  unfold transverseInclusion
  exact PolynomialLattices.glueMap_shortExact_and_baseChange _ _ _ _ Function.bijective_id

end QPainleve.IntegralTorus
