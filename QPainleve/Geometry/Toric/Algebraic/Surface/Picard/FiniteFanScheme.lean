/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import QPainleve.AlgebraicGeometry.CartierDivisor.Excision
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Basic
public import QPainleve.Geometry.Toric.Algebraic.Fan.Ray
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Character
public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Affine

/-!
# The Picard group of a regular fan over a factorial coefficient ring

Over a Noetherian factorial domain, every line bundle class is a sum of classes of
ray divisors. The relations are the principal divisors of lattice characters.
This identifies the Picard group with the quotient of the free abelian group on the
rays by the pairing with the primitive generators.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative
open TauCeti.AlgebraicGeometry (CodimensionOnePoint LineBundleClass SchemeWeilDivisor WeilDivisor)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open TauCeti.AlgebraicGeometry.SchemeWeilDivisor (orderAt_apply)

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
  {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i)

/-- Regard an integer family on the rays as a Weil divisor on the toric scheme. -/
def rayChartDivisorToWeilDivisor :
    (Φ.Ray → ℤ) →+ SchemeWeilDivisor (Φ.finiteFanScheme R) :=
  (WeilDivisor.pushforward (Φ.rayGenericPoint R)).comp
    (Finsupp.linearEquivFunOnFinite ℤ ℤ Φ.Ray).symm.toLinearMap.toAddMonoidHom

@[simp]
theorem coeff_rayChartDivisorToWeilDivisor (a : Φ.Ray → ℤ) (ρ : Φ.Ray) :
    WeilDivisor.coeff (Φ.rayChartDivisorToWeilDivisor R a)
      (Φ.rayGenericPoint R ρ) = a ρ := by
  simpa [rayChartDivisorToWeilDivisor, WeilDivisor.pushforward_apply, WeilDivisor.coeff] using
    Finsupp.mapDomain_apply_of_injective (Fan.rayGenericPoint_injective R)
      ((Finsupp.linearEquivFunOnFinite ℤ ℤ Φ.Ray).symm a) ρ

/-- A ray divisor has zero coefficient at any codimension-one point outside the ray boundary. -/
theorem coeff_rayChartDivisorToWeilDivisor_of_notMem_range
    (a : Φ.Ray → ℤ) {x : CodimensionOnePoint (Φ.finiteFanScheme R)}
    (hx : x ∉ Set.range (Φ.rayGenericPoint R)) :
    WeilDivisor.coeff (Φ.rayChartDivisorToWeilDivisor R a) x = 0 := by
  simpa [rayChartDivisorToWeilDivisor, WeilDivisor.pushforward_apply, WeilDivisor.coeff] using
    Finsupp.mapDomain_of_notMem_range ((Finsupp.linearEquivFunOnFinite ℤ ℤ Φ.Ray).symm a) x hx

variable [h₀ : Nonempty Φ.cones] [UniqueFactorizationMonoid R]

/-- The Picard class of a divisor supported on the toric boundary. -/
def rayChartDivisorToPicard (hΦ : Φ.IsRegular) :
    (Φ.Ray → ℤ) →+ Additive (LineBundleClass (Φ.finiteFanScheme R)) :=
  have := hΦ.uniqueFactorizationMonoid_stalk R
  (weilToLineBundleClassHom (Φ.finiteFanScheme R)).comp (Φ.rayChartDivisorToWeilDivisor R)

/-- The Picard class of a ray divisor is the line-bundle class of the associated Weil divisor. -/
theorem rayChartDivisorToPicard_def (hΦ : Φ.IsRegular) (a : Φ.Ray → ℤ) :
    letI := hΦ.uniqueFactorizationMonoid_stalk R
    Φ.rayChartDivisorToPicard R hΦ a =
      weilToLineBundleClassHom (Φ.finiteFanScheme R) (Φ.rayChartDivisorToWeilDivisor R a) :=
  (rfl)

/-- A divisor supported on a single ray maps to a multiple of its prime class. -/
@[simp]
theorem rayChartDivisorToPicard_single (hΦ : Φ.IsRegular) [DecidableEq Φ.Ray]
    (ρ : Φ.Ray) (n : ℤ) :
    letI := hΦ.uniqueFactorizationMonoid_stalk R
    Φ.rayChartDivisorToPicard R hΦ (Pi.single ρ n) =
      n • Additive.ofMul (LineBundleClass.primeDivisorClass
        (Φ.rayGenericPoint R ρ)) := by
  have := hΦ.uniqueFactorizationMonoid_stalk R
  simp [rayChartDivisorToPicard, rayChartDivisorToWeilDivisor, WeilDivisor.pushforward_apply,
    LineBundleClass.primeDivisorClass_def]

/-- The class of a ray divisor is the sum of the corresponding prime-divisor classes. -/
theorem rayChartDivisorToPicard_apply (hΦ : Φ.IsRegular) [Fintype Φ.Ray] (a : Φ.Ray → ℤ) :
    letI := hΦ.uniqueFactorizationMonoid_stalk R
    Φ.rayChartDivisorToPicard R hΦ a =
      ∑ ρ, a ρ • Additive.ofMul (LineBundleClass.primeDivisorClass
        (Φ.rayGenericPoint R ρ)) := by
  have := hΦ.uniqueFactorizationMonoid_stalk R
  exact LineBundleClass.weilToLineBundleClassHom_pushforward_apply
    (Φ.rayGenericPoint R) a

/-- The boundary divisor classes generate the Picard group of a nonempty regular fan. -/
theorem rayChartDivisorToPicard_surjective (hΦ : Φ.IsRegular) :
    Function.Surjective (Φ.rayChartDivisorToPicard R hΦ) := by
  have := hΦ.uniqueFactorizationMonoid_stalk R
  let hbot := Φ.bot_mem h₀.some.property
  have := (isRegularCone_bot Φ.lattice).subsingleton_lineBundleClass_affineChart Φ.lattice R
  exact LineBundleClass.surjective_weilToLineBundleClassHom_of_complement
    (Φ.affineChartι R ⟨⊥, hbot⟩) (Φ.rayGenericPoint R)
    (Fan.range_rayGenericPoint R hbot)

section Principal

local notation "𝒳" => (Φ.finiteFanScheme R)
local notation "botCone" =>
  (Subtype.mk (⊥ : PointedCone ℝ V) (Φ.bot_mem h₀.some.property) : Φ.cones)
local notation "𝕋" => (affineChart R Φ.lattice (⊥ : PointedCone ℝ V))
local notation "zeroChart" => (Φ.affineChartι R botCone)

local instance : IsLocallyNoetherian 𝕋 := isLocallyNoetherian_of_isOpenImmersion zeroChart

omit [UniqueFactorizationMonoid R] in
/-- The principal Weil divisor of a toric character has the prescribed ray coefficients. -/
theorem rayChartDivisorToWeilDivisor_characterToRayDivisor (m : N →+ ℤ) :
    Φ.rayChartDivisorToWeilDivisor R (Φ.characterToRayDivisor m) =
      (WeilDivisor.OrderSystem.ofScheme 𝒳).principalDivisor
        (Additive.ofMul ((Φ.functionFieldCharacter R).toHomUnits (ofAdd m))) := by
  apply WeilDivisor.ext
  intro x
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    orderAt_apply, toMul_ofMul, MonoidHom.coe_toHomUnits]
  by_cases hx : x ∈ Set.range (Φ.rayGenericPoint R)
  · obtain ⟨ρ, rfl⟩ := hx
    rw [Φ.coeff_rayChartDivisorToWeilDivisor R, Φ.characterToRayDivisor_apply,
      Φ.ord_functionFieldCharacter_rayGenericPoint R]
  · rw [Φ.coeff_rayChartDivisorToWeilDivisor_of_notMem_range R _ hx]
    apply (Φ.ord_functionFieldCharacter R (Subtype.property botCone) m ?_).symm
    simpa [Fan.range_rayGenericPoint R (Subtype.property botCone)] using hx

/-- The character divisor map and the boundary class map are exact. -/
theorem exact_characterToRayDivisor_rayChartDivisorToPicard (hΦ : Φ.IsRegular) :
    Function.Exact Φ.characterToRayDivisor (Φ.rayChartDivisorToPicard R hΦ) := by
  have := hΦ.uniqueFactorizationMonoid_stalk R
  refine LineBundleClass.exact_weilToLineBundleClassHom_of_complement zeroChart
    (Φ.rayGenericPoint R) (Fan.rayGenericPoint_injective R)
    (Fan.range_rayGenericPoint R (Φ.bot_mem h₀.some.property))
    Φ.characterToRayDivisor ?_ ?_
  · intro m
    rw [WeilDivisor.OrderSystem.mem_principalSubgroup]
    exact ⟨Additive.ofMul ((Φ.functionFieldCharacter R).toHomUnits (ofAdd m)),
        (Φ.rayChartDivisorToWeilDivisor_characterToRayDivisor R m).symm⟩
  · intro f hzero
    obtain ⟨c, m, hfm⟩ := Φ.exists_eq_algebraMap_mul_functionFieldCharacter R
        (Subtype.property botCone) f fun x hx ↦ by
      obtain ⟨y, rfl⟩ := (CodimensionOnePoint.mem_range_mapOfIsOpenImmersion zeroChart).2 hx
      rw [CodimensionOnePoint.coe_mapOfIsOpenImmersion,
        ← Scheme.Hom.ord_functionFieldMap_of_isIso_stalkMap zeroChart]
      exact hzero y
    exact ⟨m, fun ρ ↦ by
      rw [hfm, Φ.ord_rayGenericPoint_mul_character R ρ c c.ne_zero,
        Φ.characterToRayDivisor_apply]⟩

end Principal

/-- The Picard group is the quotient of the ray coefficients by principal character divisors. -/
def rayDivisorQuotientEquivPicard (hΦ : Φ.IsRegular) :
    ((Φ.Ray → ℤ) ⧸ Φ.characterToRayDivisor.range.toIntSubmodule) ≃ₗ[ℤ]
      Additive (LineBundleClass (Φ.finiteFanScheme R)) := by
  let f := Φ.characterToRayDivisor.toIntLinearMap
  let g := (Φ.rayChartDivisorToPicard R hΦ).toIntLinearMap
  have hex : Function.Exact f g := by
    simpa only [f, g, AddMonoidHom.coe_toIntLinearMap] using
      Φ.exact_characterToRayDivisor_rayChartDivisorToPicard R hΦ
  have hg : Function.Surjective g := by
    simpa only [g, AddMonoidHom.coe_toIntLinearMap] using Φ.rayChartDivisorToPicard_surjective R hΦ
  exact hex.linearEquivOfSurjective hg

/-- A ray coefficient vector represents the class of its boundary divisor. -/
@[simp]
theorem rayDivisorQuotientEquivPicard_mk (hΦ : Φ.IsRegular) (a : Φ.Ray → ℤ) :
    Φ.rayDivisorQuotientEquivPicard R hΦ (Submodule.Quotient.mk a) =
      Φ.rayChartDivisorToPicard R hΦ a := by
  rfl

end TauCeti.Toric.Fan
