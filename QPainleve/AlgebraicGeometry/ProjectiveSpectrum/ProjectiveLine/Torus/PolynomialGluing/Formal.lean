/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
import QPainleve.RingTheory.TensorProduct.IsBaseChange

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

/-- Embedding the polynomial lattice into Laurent expansions of the glued bundle. -/
def chartExpansion : L.chart i →ₗ[Polynomial R] torusExpansionModule R E i := by
  let := chartPolynomialModule R M i
  let := laurentModuleAt R E i
  let := Module.compHom Γ(E, U) (algebraMap (Polynomial R) R[T;T⁻¹])
  have := IsScalarTower.of_compHom (Polynomial R) R[T;T⁻¹] Γ(E, U)
  exact ((torusExpansion R E i).restrictScalars (Polynomial R)).comp
    ((L.gluedPolynomialEquiv i).symm.toLinearMap.comp (L.chart i).subtype)

@[simp] theorem chartExpansion_apply (x : L.chart i) :
    L.chartExpansion i x = torusExpansion R E i (L.gluedLaurentEquiv.symm x.val) :=
  congrArg (torusExpansion R E i) (L.gluedPolynomialEquiv_symm_apply i x.val)

/-- The expanded polynomial lattice generates exactly the Laurent module
with no new relations after extension to Laurent series. -/
theorem isBaseChange_chartExpansion : IsBaseChange R⸨X⸩ (L.chartExpansion i) := by
  let := chartPolynomialModule R M i
  let := laurentModuleAt R E i
  let := Module.compHom Γ(E, U) (algebraMap (Polynomial R) R[T;T⁻¹])
  have := IsScalarTower.of_compHom (Polynomial R) R[T;T⁻¹] Γ(E, U)
  have h := (IsLocalizedModule.comp_iff_of_bijective_left _
    (L.gluedPolynomialEquiv i).symm.toLinearMap (L.gluedPolynomialEquiv i).symm.bijective).mpr
      (L.localized i)
  exact ((isLocalizedModule_iff_isBaseChange _ R[T;T⁻¹] _).mp h).comp
    (isBaseChange_torusExpansion R E i)

/-- The expansion image is intrinsic to the glued chart. -/
theorem range_chartExpansion :
    Set.range (L.chartExpansion i) = torusExpansion R E i '' chartRange R E i := by
  have eq : ⇑(L.chartExpansion i) = torusExpansion R E i ∘
      L.gluedLaurentEquiv.symm ∘ (Subtype.val : L.chart i → M) :=
    funext (L.chartExpansion_apply i)
  rw [eq, Set.range_comp, Set.range_comp, Subtype.range_coe, ← L.range_toTorusLattices_res]
  apply congrArg (Set.image (torusExpansion R E i))
  rw [show ⇑L.gluedLaurentEquiv.symm = ⇑(gluedTorusEquiv R L.toTorusLattices).symm from
    funext L.gluedLaurentEquiv_symm_apply]
  exact image_gluedTorusEquiv_symm_range R L.toTorusLattices i

/-- Polynomial sections expanded into the formal chart at the chosen end. -/
def formalExpansion : L.chart i →ₗ[Polynomial R] formalChart R E i :=
  (L.chartExpansion i).codRestrict ((formalChart R E i).restrictScalars (Polynomial R))
    fun x ↦ by
      change L.chartExpansion i x ∈ formalChart R E i
      rw [formalChart_eq_span, ← L.range_chartExpansion]
      exact Submodule.subset_span ⟨_, rfl⟩

@[simp] theorem coe_formalExpansion (x : L.chart i) :
    (L.formalExpansion i x).val = torusExpansion R E i (L.gluedLaurentEquiv.symm x.val) :=
  L.chartExpansion_apply i x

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

open TauCeti.LaurentSeries

local notation "expAt(" x ")" => torusExpansion R E i (L.gluedLaurentEquiv.symm x)
local notation "varUnit" => (unitX : R⸨X⸩ˣ)

/-- An integral shift in the local parameter acts on the common module
with opposite exponents at the two ends. -/
theorem torusExpansion_gluedLaurentEquiv_symm_T_smul (n : ℤ) (x : M) :
    expAt((T (if i = 0 then n else -n) : R[T;T⁻¹]) • x) = varUnit ^ n • expAt(x) := by
  rw [← torusExpansion_T_smul, _root_.map_smul, laurentModuleAt_smul R E 0]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp
  · simp only [one_ne_zero, ite_false, torusCoordinateAlgEquiv_one, invert_T]

/-- Regularity of a Laurent section in the glued coordinates recovers
the original polynomial lattice inside the common module. -/
@[simp high] theorem torusExpansion_gluedLaurentEquiv_symm_mem_formalChart_iff (x : M) :
    expAt(x) ∈ formalChart R E i ↔ x ∈ L.chart i := by
  have := L.bundle.property.2
  rw [torusExpansion_mem_formalChart_iff, ← SetLike.mem_coe,
    ← L.gluedLaurentEquiv_image_chartRange]
  exact (Set.mem_image_iff_of_inverse L.gluedLaurentEquiv.symm_apply_apply
    L.gluedLaurentEquiv.apply_symm_apply).symm

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
