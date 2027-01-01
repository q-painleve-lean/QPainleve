/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Shift
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Maps from Laurent expansions to formal factors

Express the universal property of the expanded module in the coordinate
at zero, including the sign change for the chart at infinity. A square
involving semilinear maps is determined by the original torus sections.
-/

public noncomputable section

open scoped LaurentSeries
open TauCeti.LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R] (q : Rˣ)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable (i : Fin 2) {M : (projectiveLine R).Modules}
    {V : Type*} [AddCommMonoid V] [Module R⸨X⸩ V]

local notation "ε" => ite (i = 0) (1 : ℤ) (-1)
local notation "z" => (unitX : R⸨X⸩ˣ)
local notation "p" => ite (i = 0) q q⁻¹

/-- Evaluating the global coordinate at the signed local variable
is the same as changing chart and then taking the Laurent expansion. -/
theorem laurentEval_unitX_zpow_eq_torusCoordinateAlgEquiv_symm (a : R[T;T⁻¹]) :
    TauCeti.laurentEval (z ^ ε) a =
      algebraMap R[T;T⁻¹] R⸨X⸩ ((torusCoordinateAlgEquiv R i).symm
        (torusCoordinateAlgEquiv R 0 a)) := by
  let e := (torusCoordinateAlgEquiv R 0).trans (torusCoordinateAlgEquiv R i).symm
  let g : R[T;T⁻¹] →ₐ[R] R⸨X⸩ :=
    { toLaurentSeries with
      commutes' := fun r ↦ by simp [LaurentPolynomial.algebraMap_apply, algebraMap_eq_C] }
  let f := g.comp e.toAlgHom
  have he : torusCoordinateAlgEquiv R i (T ε) = torusCoordinateAlgEquiv R 0 (T 1) := by
    fin_cases i
    · rfl
    · simp [torusCoordinateAlgEquiv_one_T]
  have hf : f (T 1) = (z ^ ε).val := by
    change algebraMap R[T;T⁻¹] R⸨X⸩ ((torusCoordinateAlgEquiv R i).symm
      (torusCoordinateAlgEquiv R 0 (T 1))) = _
    rw [← he, AlgEquiv.symm_apply_apply, algebraMap_eq_toLaurentSeries,
      toLaurentSeries_T, val_unitX_zpow]
  exact DFunLike.congr_fun (TauCeti.laurentEval_unique _ f hf).symm a

/-- A map on sections is induced by a unique map on the punctured disc
if and only if it respects the signed Laurent evaluation. -/
theorem existsUnique_comp_torusExpansion_iff {H : Type*}
    [FunLike H Γ(M, U) V] [AddMonoidHomClass H Γ(M, U) V] (u : H) :
    (∃! π : torusExpansionModule R M i →ₗ[R⸨X⸩] V, ∀ x, π (torusExpansion R M i x) = u x) ↔
      ∀ a : R[T;T⁻¹], ∀ x, u (a • x) = TauCeti.laurentEval (z ^ ε) a • u x := by
  simp only [laurentModuleAt_smul R M 0,
    laurentEval_unitX_zpow_eq_torusCoordinateAlgEquiv_symm R i]
  rw [((torusCoordinateAlgEquiv R i).trans (torusCoordinateAlgEquiv R 0).symm).surjective.forall]
  simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
  let := laurentModuleAt R M i
  let := Module.compHom V (algebraMap R[T;T⁻¹] R⸨X⸩)
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ V
  simp only [← laurentModuleAt_smul R M i, IsScalarTower.algebraMap_smul]
  constructor
  · rintro ⟨π, h, _⟩ a x
    rw [← h, ← h, _root_.map_smul, π.map_smul_of_tower]
  · intro hu
    let g : Γ(M, U) →ₗ[R[T;T⁻¹]] V :=
      { toFun := u, map_add' := map_add u, map_smul' := hu }
    simpa only [LinearMap.ext_iff, LinearMap.liftBaseChangeEquiv_symm_apply, torusExpansion_apply]
      using! (LinearMap.liftBaseChangeEquiv R⸨X⸩).symm.bijective.existsUnique g

local notation "τ" => (rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])
local notation "δ" => (AlgEquiv.toRingEquiv (TauCeti.LaurentSeries.rescale p) : R⸨X⸩ →+* R⸨X⸩)

/-- A semilinear square between two punctured factors commutes exactly
when it commutes on the expansions of all torus sections. -/
theorem comp_semilinearTorusExpansion_eq_iff {N : (projectiveLine R).Modules}
    {W : Type*} [AddCommMonoid W] [Module R⸨X⸩ W]
    (f : Γ(M, U) →ₛₗ[τ] Γ(N, U)) (G : V →ₛₗ[δ] W)
    (π : torusExpansionModule R M i →ₗ[R⸨X⸩] V)
    (ρ : torusExpansionModule R N i →ₗ[R⸨X⸩] W) :
    ρ.comp (semilinearTorusExpansion R q i f) = G.comp π ↔
      ∀ x, ρ (torusExpansion R N i (f x)) = G (π (torusExpansion R M i x)) := by
  constructor
  · intro h x
    simpa only [LinearMap.comp_apply, semilinearTorusExpansion_torusExpansion]
      using DFunLike.congr_fun h (torusExpansion R M i x)
  · intro h
    let := laurentModuleAt R M i
    apply LinearMap.ext_one_tmul
    intro x
    rw [← torusExpansion_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      semilinearTorusExpansion_torusExpansion, h]

/-- Semiconjugacy on a punctured factor can be tested on sections. -/
theorem semiconj_semilinearTorusExpansion_iff (f : Γ(M, U) →ₛₗ[τ] Γ(M, U))
    (G : V →ₛₗ[δ] V) (π : torusExpansionModule R M i →ₗ[R⸨X⸩] V) :
    Function.Semiconj π (semilinearTorusExpansion R q i f) G ↔
      ∀ x, π (torusExpansion R M i (f x)) = G (π (torusExpansion R M i x)) := by
  rw [← comp_semilinearTorusExpansion_eq_iff R q i f G π π, LinearMap.ext_iff]
  rfl

end TauCeti.AlgebraicGeometry.projectiveLine
