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

open scoped TorusAtZero AlgebraMonoidAlgebra

attribute [local instance] HahnSeries.coefficientAlgebra

attribute [local instance] sectionsBaseModule

section

variable {M : (projectiveLine R).Modules} {N : (projectiveLine S).Modules}
    [Module R Γ(N, U(S))] [IsScalarTower R S Γ(N, U(S))]
    {f : Γ(M, U(R)) →ₗ[R] Γ(N, U(S))} (hf : IsBaseChange S f)
    (ht : ∀ x, f ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • f x)

include hf ht in
/-- A coefficient comparison on sections induces scalar extension on the
punctured discs as soon as it intertwines the Laurent coordinate. -/
theorem isBaseChange_torusExpansion_of_commutes (i : Fin 2)
    (g : torusExpansionModule R M i →ₛₗ[τ] torusExpansionModule S N i)
    (hg : ∀ x, torusExpansion S N i (f x) = g (torusExpansion R M i x)) :
    letI := Module.compHom (torusExpansionModule S N i) τ
    letI := IsScalarTower.of_compHom R⸨X⸩ S⸨X⸩ (torusExpansionModule S N i)
    IsBaseChange S⸨X⸩ (g.toLinearMapOfCompHom fun _ _ ↦ rfl) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S N i
  let := Module.compHom Γ(N, U(S)) σ
  have := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(N, U(S))
  let h : Γ(M, U(R)) →ₛₗ[σ] Γ(N, U(S)) :=
    { f.toAddMonoidHom with map_smul' := map_smul_laurentModuleAt_of_map_T_one_smul S ht i }
  have hb := isBaseChange_laurentModuleAt S hf i h (fun _ ↦ rfl)
  let := Module.compHom (torusExpansionModule S N i) τ
  have := IsScalarTower.of_compHom R⸨X⸩ S⸨X⸩ (torusExpansionModule S N i)
  refine hb.of_commSq (isBaseChange_torusExpansion R M i) (isBaseChange_torusExpansion S N i)
    (mapRingHom_toLaurentSeries (algebraMap R S)) ?_
  intro x
  rw [LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_toLinearMapOfCompHom]
  exact (hg x).symm

end

/-- For a quasicoherent sheaf, passage to the punctured disc of the
pullback is scalar extension along the coefficient map on Laurent series.
No flatness of the coefficient map is required. -/
theorem isBaseChange_baseChangeTorusExpansion [M.IsQuasicoherent] :
    letI := Module.compHom (torusExpansionModule S B(M) i) τ
    letI := IsScalarTower.of_compHom R⸨X⸩ S⸨X⸩ (torusExpansionModule S B(M) i)
    IsBaseChange S⸨X⸩ ((baseChangeTorusExpansion S M i).toLinearMapOfCompHom
      fun _ _ ↦ rfl) := by
  let := Module.compHom Γ(B(M), U(S)) (algebraMap R S)
  have := IsScalarTower.of_compHom R S Γ(B(M), U(S))
  refine isBaseChange_torusExpansion_of_commutes S (isBaseChange_baseChangeTorusSections S M)
    ?_ i (baseChangeTorusExpansion S M i) (fun x ↦
      (baseChangeTorusExpansion_torusExpansion S M i x).symm)
  intro x
  rw [baseChangeTorusSections_smul, mapRingHom_T]

end TauCeti.AlgebraicGeometry.projectiveLine
