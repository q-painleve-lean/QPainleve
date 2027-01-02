/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Recovery
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.RingTheory.Patching.Polynomial

/-!
# Formal expansion of glued polynomial lattices

In the local parameter of either chart, the formal chart of the glued
bundle realizes extension of scalars from polynomials to power series.
The comparison is induced by the Laurent expansion of torus sections.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial
open scoped PowerSeries LaurentSeries TensorProduct Pointwise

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
  let := chartPolynomialModule R Γ(E, U) i
  let := laurentModuleAt R E i
  have : IsScalarTower (Polynomial R) R[T;T⁻¹] Γ(E, U) :=
    isScalarTower_chartPolynomialModule_laurentModuleAt R E i
  exact ((torusExpansion R E i).restrictScalars (Polynomial R)).comp
    ((L.gluedPolynomialEquiv i).symm.toLinearMap.comp (L.chart i).subtype)

@[simp] theorem chartExpansion_apply (x : L.chart i) :
    L.chartExpansion i x = torusExpansion R E i (L.gluedLaurentEquiv.symm x.val) :=
  congrArg (torusExpansion R E i) (L.gluedPolynomialEquiv_symm_apply i x.val)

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

/-- Formal expansion exhibits scalar extension from the polynomial lattice
to the formal chart, at zero as well as at infinity. -/
theorem isBaseChange_formalExpansion : IsBaseChange R⟦X⟧ (L.formalExpansion i) := by
  let := chartPolynomialModule R M i
  let := chartPolynomialModule R Γ(E, U) i
  let := laurentModuleAt R E i
  have : IsScalarTower (Polynomial R) R[T;T⁻¹] Γ(E, U) :=
    isScalarTower_chartPolynomialModule_laurentModuleAt R E i
  let Λ := chartPolynomialLattice L.bundle.property i
  have h : Λ.toSubmodule.map (L.gluedPolynomialEquiv i).toLinearMap = L.chart i := by
    apply SetLike.coe_injective
    rw [Submodule.map_coe, LinearEquiv.coe_toLinearMap,
      show ⇑(L.gluedPolynomialEquiv i) = ⇑L.gluedLaurentEquiv from
        funext (L.gluedPolynomialEquiv_apply i)]
    change L.gluedLaurentEquiv '' (Λ : Set Γ(E, U)) = (L.chart i : Set M)
    rw [coe_chartPolynomialLattice, L.gluedLaurentEquiv_image_chartRange]
  let eSource := ((L.gluedPolynomialEquiv i).ofSubmodules Λ.toSubmodule (L.chart i) h).symm
  let mkBase {V : Type u} [AddCommGroup V] [Module R[T;T⁻¹] V] [Module R⟦X⟧ V] [Module R⸨X⸩ V]
      [IsScalarTower R[T;T⁻¹] R⸨X⸩ V] [IsScalarTower R⟦X⟧ R⸨X⸩ V]
      {j : Γ(E, U) →ₗ[R[T;T⁻¹]] V} (hj : IsBaseChange R⸨X⸩ j) :
      R⟦X⟧ ⊗[Polynomial R] Λ.toSubmodule ≃ₗ[R⟦X⟧] Submodule.span R⟦X⟧ (j '' (Λ : Set Γ(E, U))) :=
    letI := Module.compHom V (algebraMap (Polynomial R) R⸨X⸩)
    letI := IsScalarTower.of_compHom (Polynomial R) R⸨X⸩ V
    letI := IsScalarTower.to₁₂₄ (Polynomial R) R[T;T⁻¹] R⸨X⸩ V
    letI := IsScalarTower.to₁₂₄ (Polynomial R) R⟦X⟧ R⸨X⸩ V
    (Λ.baseChangeEquiv R⟦X⟧ (Submonoid.powers Polynomial.X) hj).trans
      (LinearEquiv.ofEq _ _ (ProjectiveLattice.toSubmodule_baseChange _ hj Λ))
  let eBase := mkBase (isBaseChange_torusExpansion R E i)
  let eTarget : Submodule.span R⟦X⟧ (torusExpansion R E i '' (Λ : Set Γ(E, U))) ≃ₗ[R⟦X⟧]
      formalChart R E i :=
    LinearEquiv.ofEq _ _ (by rw [formalChart_eq_span, coe_chartPolynomialLattice])
  let e : R⟦X⟧ ⊗[Polynomial R] L.chart i ≃ₗ[R⟦X⟧] formalChart R E i :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R⟦X⟧ R⟦X⟧) eSource).trans
      (eBase.trans eTarget)
  refine IsBaseChange.of_equiv e fun x ↦ Subtype.ext ?_
  change (eBase (1 ⊗ₜ[Polynomial R] eSource x) : torusExpansionModule R E i) =
    (L.formalExpansion i x).val
  have ht : ∀ {V : Type u} [AddCommGroup V] [Module R[T;T⁻¹] V] [Module R⟦X⟧ V] [Module R⸨X⸩ V]
      [IsScalarTower R[T;T⁻¹] R⸨X⸩ V] [IsScalarTower R⟦X⟧ R⸨X⸩ V]
      {j : Γ(E, U) →ₗ[R[T;T⁻¹]] V} (hj : IsBaseChange R⸨X⸩ j)
      (b : R⟦X⟧) (y : Λ.toSubmodule), (mkBase hj (b ⊗ₜ y) : V) = b • j y :=
    fun {V} _ _ _ _ _ _ _ hj b y ↦
      letI := Module.compHom V (algebraMap (Polynomial R) R⸨X⸩)
      letI := IsScalarTower.of_compHom (Polynomial R) R⸨X⸩ V
      letI := IsScalarTower.to₁₂₄ (Polynomial R) R[T;T⁻¹] R⸨X⸩ V
      letI := IsScalarTower.to₁₂₄ (Polynomial R) R⟦X⟧ R⸨X⸩ V
      Λ.baseChangeEquiv_tmul (Submonoid.powers Polynomial.X) hj b y
  rw [ht (isBaseChange_torusExpansion R E i) 1 (eSource x), one_smul, L.coe_formalExpansion]
  exact congrArg (torusExpansion R E i) (L.gluedPolynomialEquiv_symm_apply i x.val)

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

local notation "F" => formalChart R E i
local notation "j" => L.formalExpansion i

/-- A formal condition pulls back to its contraction inside the polynomial lattice. -/
theorem torusExpansion_mem_map_subtype_iff (Q : Submodule R⟦X⟧ F) (x : M) :
    letI := chartPolynomialModule R M i
    expAt(x) ∈ Q.map (Submodule.subtype F) ↔
      x ∈ ((Q.restrictScalars (Polynomial R)).comap j).map (L.chart i).subtype := by
  let := chartPolynomialModule R M i
  constructor
  · rintro ⟨y, hy, he⟩
    have hx : x ∈ L.chart i :=
      (L.torusExpansion_gluedLaurentEquiv_symm_mem_formalChart_iff i x).mp (he ▸ y.property)
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change j ⟨x, hx⟩ ∈ Q
    have eq : j ⟨x, hx⟩ = y := Subtype.ext (by rw [coe_formalExpansion]; exact he.symm)
    rwa [eq]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨j y, hy, L.coe_formalExpansion i y⟩

/-- An integral shift of a formal condition pulls back by the opposite monomial. -/
theorem torusExpansion_mem_zpow_smul_map_subtype_iff (Q : Submodule R⟦X⟧ F) (n : ℤ) (x : M) :
    letI := chartPolynomialModule R M i
    expAt(x) ∈ varUnit ^ n • Q.map (Submodule.subtype F) ↔
      (T (if i = 0 then -n else n) : R[T;T⁻¹]) • x ∈
        ((Q.restrictScalars (Polynomial R)).comap j).map (L.chart i).subtype := by
  let := chartPolynomialModule R M i
  refine (Submodule.mem_pointwise_smul_iff_inv_smul_mem
    (N := Q.map (Submodule.subtype F)) (g := varUnit ^ n) (x := expAt(x))).trans ?_
  rw [← zpow_neg, ← L.torusExpansion_gluedLaurentEquiv_symm_T_smul i (-n) x, neg_neg]
  exact L.torusExpansion_mem_map_subtype_iff i Q _

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
