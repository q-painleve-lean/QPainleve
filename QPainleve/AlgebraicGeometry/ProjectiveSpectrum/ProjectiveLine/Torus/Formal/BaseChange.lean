/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.LaurentBaseChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Coefficients
import QPainleve.RingTheory.TensorProduct.IsBaseChange

/-! # Pullback on Laurent expansions at either end of the projective line -/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "B(" M ")" => Functor.obj (pullback (baseChangeProjection R S)) M
local notation "σ" => AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S)
local notation "τ" => HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S)

attribute [local instance] Scheme.algebraOfOver

variable (M : (projectiveLine R).Modules) (i : Fin 2)

/-- Pullback of Laurent expansions by changing the coefficients of series
and pulling back the section in each pure tensor. -/
def baseChangeTorusExpansion :
    torusExpansionModule R M i →ₛₗ[τ] torusExpansionModule S B(M) i := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S B(M) i
  exact (baseChangeTorusSectionsAt S M i).baseChangeₛₗ (mapRingHom_toLaurentSeries (algebraMap R S))

@[simp] theorem baseChangeTorusExpansion_tmul (a : R⸨X⸩) (x : Γ(M, U(R))) :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt S B(M) i
    baseChangeTorusExpansion S M i (a ⊗ₜ[R[T;T⁻¹]] x) =
      τ a ⊗ₜ[S[T;T⁻¹]] baseChangeTorusSections S M x := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S B(M) i
  rw [baseChangeTorusExpansion, LinearMap.baseChangeₛₗ_tmul, baseChangeTorusSectionsAt_apply]

@[simp] theorem baseChangeTorusExpansion_torusExpansion (x : Γ(M, U(R))) :
    baseChangeTorusExpansion S M i (torusExpansion R M i x) =
      torusExpansion S B(M) i (baseChangeTorusSections S M x) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S B(M) i
  rw [torusExpansion_apply, torusExpansion_apply, baseChangeTorusExpansion_tmul, map_one]

open scoped AlgebraMonoidAlgebra

attribute [local instance] HahnSeries.coefficientAlgebra

/-- For a quasicoherent sheaf, passage to the punctured disc of the
pullback is scalar extension along the coefficient map on Laurent series.
No flatness of the coefficient map is required. -/
theorem isBaseChange_baseChangeTorusExpansion [M.IsQuasicoherent] :
    letI := Module.compHom (torusExpansionModule S B(M) i) τ
    letI := IsScalarTower.of_compHom R⸨X⸩ S⸨X⸩ (torusExpansionModule S B(M) i)
    IsBaseChange S⸨X⸩ ((baseChangeTorusExpansion S M i).toLinearMapOfCompHom
      fun _ _ ↦ rfl) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S B(M) i
  let := Module.compHom Γ(B(M), U(S)) σ
  have := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(B(M), U(S))
  let := Module.compHom (torusExpansionModule S B(M) i) τ
  have := IsScalarTower.of_compHom R⸨X⸩ S⸨X⸩ (torusExpansionModule S B(M) i)
  refine (isBaseChange_baseChangeTorusSectionsAt S M i).of_commSq
    (isBaseChange_torusExpansion R M i) (isBaseChange_torusExpansion S B(M) i)
    (mapRingHom_toLaurentSeries (algebraMap R S)) ?_
  intro x
  rw [LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_toLinearMapOfCompHom,
    baseChangeTorusSectionsAt_apply, baseChangeTorusExpansion_torusExpansion]

end TauCeti.AlgebraicGeometry.projectiveLine
