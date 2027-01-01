/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Cohomology
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialMaps
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Quotient
public import QPainleve.Algebra.Module.Filtration.Diagonal.Cokernel

/-! # The transverse bundle as a diagram over the cuts -/

public noncomputable section

open scoped Pointwise
open CategoryTheory CategoryTheory.Limits Function LinearMap Module Submodule LaurentPolynomial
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

include hl in
/-- Lowering any of the bounds enlarges both polynomial lattices. -/
theorem transverseLattices_chart_le (i : Fin 2) :
    letI := act
    letI := chartPolynomialModule R M i
    (L(c)).chart i ≤ (L(l)).chart i := by
  let := act
  let := chartPolynomialModule R M i
  rw [← SetLike.coe_subset_coe, coe_transverseLattices_chart, coe_transverseLattices_chart]
  split <;> exact fun _ hy j hj ↦ ha j (hl j) (hy j hj)

/-- The map from the tighter transverse bundle to the looser bundle.
Its restriction to the common Laurent module is the identity. -/
def transverseInclusion (h : l ≤ c) : E(c) ⟶ E(l) := by
  let := act
  exact (L(c)).glueMap L(l) LinearMap.id fun i _ hy ↦
    transverseLattices_chart_le ha hex hD hq he hu hf hp hx hb h i hy

local notation "ιₜ(" h ")" => transverseInclusion ha hex hD hq he hu hf hp hx hb h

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
  apply Subtype.ext
  rw [coe_inclusion, cohomologyZeroEquivIntersectionStep_apply,
    cohomologyZeroEquivIntersectionStep_apply,
    cohomologyZeroEquiv_cohomologyMap, ← Hom.naturality_apply,
    gluedLaurentEquiv_transverseInclusion_app]

local notation "φ(" r ")" => cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf hp hx hb r

attribute [local instance] Scheme.algebraOfOver

/-- On first cohomology the transition simply projects each principal part
to the quotient by the looser step. -/
@[simp] theorem cokernelFiltrationDiagonalEquiv_symm_transverseInclusion (s : Cohomology E(c) 1) :
    (φ(l)).symm (cohomologyMap ιₜ(hl) 1 s) =
      filtrationDiagonalCokernelMap ha hl ((φ(c)).symm s) := by
  let := act
  have := (transverseBundle ha hex hD hq he hu hf hp hx hb c).property.2
  obtain ⟨z, rfl⟩ := projectiveLine.mayerVietorisBoundaryLinear_surjective R E(c) s
  rw [← coe_cohomologyMapLinear, mayerVietorisBoundaryLinear_naturality,
    cokernelFiltrationDiagonalEquiv_symm_boundary, cokernelFiltrationDiagonalEquiv_symm_boundary,
    gluedLaurentEquiv_transverseInclusion_app, filtrationDiagonalCokernelMap_mk]
  congr 1
  funext i
  split <;> simp only [factor_mk, map_zero]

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
  apply shortExact_cokernelSequence_and_baseChange_of_bijective_app_inf R _
    (transverseBundle ha hex hD hq he hu hf hp hx hb c).property
    (transverseBundle ha hex hD hq he hu hf hp hx hb l).property
  unfold transverseInclusion
  erw [PolynomialLattices.bijective_glueMap_app_iff]
  exact Function.bijective_id

end QPainleve.IntegralTorus
