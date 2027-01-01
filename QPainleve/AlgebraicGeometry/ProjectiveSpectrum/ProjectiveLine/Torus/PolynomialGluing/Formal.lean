/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
import QPainleve.RingTheory.TensorProduct.Intermediate

/-!
# Formal expansion of glued polynomial lattices

In the local parameter of either chart, the formal chart of the glued
bundle realizes extension of scalars from polynomials to power series.
The comparison is induced by the Laurent expansion of torus sections.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial
open scoped PowerSeries LaurentSeries

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R[T;T⁻¹] M]
    (L : PolynomialLattices R M) (i : Fin 2)

local notation "D(" i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "E" => ObjectProperty.FullSubcategory.obj (bundle L)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

/-- In either chart coordinate the inverse gluing comparison is polynomial-linear. -/
def gluedSymmAt :
    letI := chartPolynomialModule R M i
    letI := laurentModuleAt R E i
    letI := Module.compHom Γ(E, U) (algebraMap (Polynomial R) R[T;T⁻¹])
    M ≃ₗ[Polynomial R] Γ(E, U) := by
  let := chartPolynomialModule R M i
  let := laurentModuleAt R E i
  let := Module.compHom Γ(E, U) (algebraMap (Polynomial R) R[T;T⁻¹])
  exact {
    toFun := fun x ↦ L.gluedLaurentEquiv.symm x
    invFun := fun x ↦ L.gluedLaurentEquiv x
    left_inv := L.gluedLaurentEquiv.apply_symm_apply
    right_inv := L.gluedLaurentEquiv.symm_apply_apply
    map_add' := _root_.map_add L.gluedLaurentEquiv.symm
    map_smul' p x := by
      change L.gluedLaurentEquiv.symm (p • x) =
        Polynomial.toLaurent p • L.gluedLaurentEquiv.symm x
      rw [chartPolynomialModule_smul,
        ← torusCoordinateAlgEquiv_zero_symm_restrict_affineCoordinateAlgEquiv,
        L.gluedLaurentEquiv.symm.map_smul,
        laurentModuleAt_smul R E 0, AlgEquiv.apply_symm_apply,
        restrict_affineCoordinateAlgEquiv, laurentModuleAt_smul R E i] }

@[simp] theorem gluedSymmAt_apply (x : M) :
    L.gluedSymmAt i x = L.gluedLaurentEquiv.symm x := by rfl

/-- Embedding the polynomial lattice into Laurent expansions of the glued bundle. -/
def chartExpansion : L.chart i →ₗ[Polynomial R] torusExpansionModule R E i := by
  let := chartPolynomialModule R M i
  let := laurentModuleAt R E i
  let := Module.compHom Γ(E, U) (algebraMap (Polynomial R) R[T;T⁻¹])
  have := IsScalarTower.of_compHom (Polynomial R) R[T;T⁻¹] Γ(E, U)
  exact ((torusExpansion R E i).restrictScalars (Polynomial R)).comp
    ((L.gluedSymmAt i).toLinearMap.comp (L.chart i).subtype)

theorem chartExpansion_apply (x : L.chart i) :
    L.chartExpansion i x = torusExpansion R E i (L.gluedLaurentEquiv.symm x.val) := by rfl

/-- The expanded polynomial lattice generates exactly the Laurent module
with no new relations after extension to Laurent series. -/
theorem isBaseChange_chartExpansion : IsBaseChange R⸨X⸩ (L.chartExpansion i) := by
  let := chartPolynomialModule R M i
  let := laurentModuleAt R E i
  let := Module.compHom Γ(E, U) (algebraMap (Polynomial R) R[T;T⁻¹])
  have := IsScalarTower.of_compHom (Polynomial R) R[T;T⁻¹] Γ(E, U)
  have h := (IsLocalizedModule.comp_iff_of_bijective_left _
    (L.gluedSymmAt i).toLinearMap (L.gluedSymmAt i).bijective).mpr (L.localized i)
  exact ((isLocalizedModule_iff_isBaseChange _ R[T;T⁻¹] _).mp h).comp
    (isBaseChange_torusExpansion R E i)

/-- The expansion image is intrinsic to the glued chart. -/
theorem range_chartExpansion :
    Set.range (L.chartExpansion i) = torusExpansion R E i '' chartRange R E i := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨L.gluedLaurentEquiv.symm x.val, ?_, (L.chartExpansion_apply i x).symm⟩
    have hx := x.property
    rw [← SetLike.mem_coe, ← L.gluedLaurentEquiv_image_chartRange] at hx
    exact (Set.mem_image_iff_of_inverse L.gluedLaurentEquiv.symm_apply_apply
      L.gluedLaurentEquiv.apply_symm_apply).mp hx
  · rintro ⟨x, hx, rfl⟩
    have hm : L.gluedLaurentEquiv x ∈ L.chart i := by
      rw [← SetLike.mem_coe, ← L.gluedLaurentEquiv_image_chartRange]
      exact ⟨x, hx, rfl⟩
    exact ⟨⟨_, hm⟩, by simp [chartExpansion_apply]⟩

/-- Polynomial sections expanded into the formal chart at the chosen end. -/
def formalExpansion : L.chart i →ₗ[Polynomial R] formalChart R E i :=
  (L.chartExpansion i).codRestrict ((formalChart R E i).restrictScalars (Polynomial R))
    fun x ↦ by
      change L.chartExpansion i x ∈ formalChart R E i
      rw [formalChart_eq_span, ← L.range_chartExpansion]
      exact Submodule.subset_span ⟨_, rfl⟩

@[simp] theorem coe_formalExpansion (x : L.chart i) :
    (L.formalExpansion i x).val = torusExpansion R E i (L.gluedLaurentEquiv.symm x.val) := by
  rfl

/-- Polynomial sections span the formal chart over the power series ring. -/
theorem span_range_formalExpansion :
    Submodule.span R⟦X⟧ (Set.range (L.formalExpansion i)) = ⊤ := by
  apply Submodule.map_injective_of_injective (formalChart R E i).subtype_injective
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
  change Submodule.span R⟦X⟧ (Set.range (L.chartExpansion i)) = _
  rw [range_chartExpansion, formalChart_eq_span]

/-- Formal expansion exhibits scalar extension from the polynomial lattice
to the formal chart, at zero as well as at infinity. -/
theorem isBaseChange_formalExpansion : IsBaseChange R⟦X⟧ (L.formalExpansion i) := by
  have := L.projective i
  exact IsBaseChange.of_comp_of_span_range_eq_top_of_flat (g := (formalChart R E i).subtype)
    (L.isBaseChange_chartExpansion i) (L.span_range_formalExpansion i)

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
