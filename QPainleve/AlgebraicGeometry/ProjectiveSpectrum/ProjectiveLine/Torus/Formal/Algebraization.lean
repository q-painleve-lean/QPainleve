/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Sections
public import TauCeti.Algebra.Module.ProjectiveLattice
import QPainleve.Algebra.Module.LocalizedModule.Span
import QPainleve.RingTheory.Patching.ProjectiveLattice
import TauCeti.RingTheory.Patching.BeauvilleLaszlo
import TauCeti.RingTheory.Patching.Polynomial

/-!
# Algebraization of two formal lattices on the projective line

The torus module is fixed throughout. Algebraization takes the preimage
of each lattice in the coordinate of its own chart, keeping the Laurent
variable at zero on the common module. In particular no freeness assumption
on the torus module or choice of local bases is needed.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Polynomial
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

section

variable (M : (projectiveLine R).Modules)

local notation "A(" i ")" => torusExpansionModule R M i

/-- The signed polynomial action on the common module agrees with the
polynomials in the local Laurent coordinate, also at infinity. -/
theorem chartPolynomialModule_eq_torusPolynomialModuleAt (i : Fin 2) :
    chartPolynomialModule R Γ(M, U(R)) i = torusPolynomialModuleAt R M i := by
  apply Module.ext'
  intro p x
  rw [chartPolynomialModule_smul, torusPolynomialModuleAt_smul,
    ← restrict_affineCoordinateAlgEquiv, laurentModuleAt_smul,
    ← torusCoordinateAlgEquiv_zero_symm_restrict_affineCoordinateAlgEquiv,
    AlgEquiv.apply_symm_apply]

/-- The signed chart action factors through the corresponding Laurent action. -/
theorem isScalarTower_chartPolynomialModule_laurentModuleAt (i : Fin 2) :
    letI := chartPolynomialModule R Γ(M, U(R)) i
    letI := laurentModuleAt R M i
    IsScalarTower R[X] R[T;T⁻¹] Γ(M, U(R)) := by
  rw [chartPolynomialModule_eq_torusPolynomialModuleAt]
  exact isScalarTower_torusPolynomialModuleAt R M i

variable [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]

local macro "chartActions" R:ident M:ident i:ident : tactic =>
  `(tactic| (
    let := chartPolynomialModule $R Γ($M, U($R)) $i
    let := laurentModuleAt $R $M $i
    have := isScalarTower_chartPolynomialModule_laurentModuleAt $R $M $i))

/-- At one end, expansion identifies polynomial lattices inside the
torus module with power series lattices inside the punctured module. -/
def torusExpansionLatticeOrderIso (i : Fin 2) :
    letI := chartPolynomialModule R Γ(M, U(R)) i
    letI := laurentModuleAt R M i
    letI := isScalarTower_chartPolynomialModule_laurentModuleAt R M i
    ProjectiveLattice R[X] R[T;T⁻¹] Γ(M, U(R)) ≃o ProjectiveLattice R⟦X⟧ R⸨X⸩ A(i) := by
  chartActions R M i
  obtain ⟨hf, hp⟩ := finite_projective_laurentModuleAt R M i
  have h := glueingPair_powerSeries_X R
  exact (h.exactSquare R[T;T⁻¹] R⸨X⸩).projectiveLatticeOrderIso h.universalPatching
    h.coversMaximal (Submonoid.powers Polynomial.X) (isBaseChange_torusExpansion R M i)

@[simp] theorem toSubmodule_torusExpansionLatticeOrderIso (i : Fin 2) :
    letI := chartPolynomialModule R Γ(M, U(R)) i
    letI := laurentModuleAt R M i
    letI := isScalarTower_chartPolynomialModule_laurentModuleAt R M i
    ∀ L, (torusExpansionLatticeOrderIso R M i L).toSubmodule =
      span R⟦X⟧ (torusExpansion R M i '' L) := by
  intro L
  chartActions R M i
  obtain ⟨hf, hp⟩ := finite_projective_laurentModuleAt R M i
  unfold torusExpansionLatticeOrderIso
  exact ExactSquare.toSubmodule_projectiveLatticeOrderIso ..

@[simp] theorem mem_torusExpansionLatticeOrderIso_symm (i : Fin 2)
    (L : ProjectiveLattice R⟦X⟧ R⸨X⸩ A(i)) (x : Γ(M, U(R))) :
    x ∈ (torusExpansionLatticeOrderIso R M i).symm L ↔ torusExpansion R M i x ∈ L := by
  chartActions R M i
  obtain ⟨hf, hp⟩ := finite_projective_laurentModuleAt R M i
  unfold torusExpansionLatticeOrderIso
  exact ExactSquare.mem_projectiveLatticeOrderIso_symm ..

local notation "e(" i ")" => torusExpansionLatticeOrderIso R M i

/-- Polynomial lattice pairs on the fixed torus are equivalent to independent
choices of formal lattice at zero and at infinity. -/
def formalLatticeEquiv : PolynomialLattices R Γ(M, U(R)) ≃
    (∀ i : Fin 2, ProjectiveLattice R⟦X⟧ R⸨X⸩ A(i)) where
  toFun L i := by
    let := chartPolynomialModule R Γ(M, U(R)) i
    let l := L.chart i
    have hl := Module.Finite.iff_fg.mp (L.finite i)
    have hh := L.projective i
    have hs := L.localized i
    let := laurentModuleAt R M i
    have := isScalarTower_chartPolynomialModule_laurentModuleAt R M i
    refine e(i) ⟨l, hl, hh, ?_⟩
    simpa only [← LinearMap.coe_range, Submodule.range_subtype] using
      (LinearMap.isLocalizedModule_iff_span_range_eq_top (A := R[T;T⁻¹])
        (Submonoid.powers Polynomial.X) l.subtype Subtype.val_injective).mp hs
  invFun K :=
    { chart := fun i ↦ by
        chartActions R M i
        exact ((e(i)).symm (K i)).toSubmodule
      finite := fun i ↦ by
        chartActions R M i
        exact Module.Finite.iff_fg.mpr ((e(i)).symm (K i)).fg
      projective := fun i ↦ by
        chartActions R M i
        exact ((e(i)).symm (K i)).projective
      localized := fun i ↦ by
        chartActions R M i
        exact ((e(i)).symm (K i)).toSubmodule.isLocalizedModule_subtype_of_span_eq_top
          (Submonoid.powers Polynomial.X) ((e(i)).symm (K i)).span_eq_top }
  left_inv L := by
    apply PolynomialLattices.ext
    intro i
    simp only [OrderIso.symm_apply_apply]
  right_inv K := by
    funext i
    exact (e(i)).apply_symm_apply (K i)

@[simp] theorem toSubmodule_formalLatticeEquiv (L : PolynomialLattices R Γ(M, U(R)))
    (i : Fin 2) :
    (formalLatticeEquiv R M L i).toSubmodule =
      span R⟦X⟧ (torusExpansion R M i '' (L.chart i : Set Γ(M, U(R)))) := by
  simp only [formalLatticeEquiv, Equiv.coe_fn_mk, toSubmodule_torusExpansionLatticeOrderIso]
  rfl

@[simp] theorem mem_formalLatticeEquiv_symm_chart
    (K : ∀ i : Fin 2, ProjectiveLattice R⟦X⟧ R⸨X⸩ A(i)) (i : Fin 2) (x : Γ(M, U(R))) :
    x ∈ ((formalLatticeEquiv R M).symm K).chart i ↔ torusExpansion R M i x ∈ K i := by
  simp only [formalLatticeEquiv, Equiv.coe_fn_symm_mk, ProjectiveLattice.mem_toSubmodule,
    mem_torusExpansionLatticeOrderIso_symm]

/-- Algebraization preserves and reflects inclusions at each end separately. -/
theorem formalLatticeEquiv_symm_chart_le_iff
    (K J : ∀ i : Fin 2, ProjectiveLattice R⟦X⟧ R⸨X⸩ A(i)) (i : Fin 2) :
    ((formalLatticeEquiv R M).symm K).chart i ≤ ((formalLatticeEquiv R M).symm J).chart i ↔
      K i ≤ J i := by
  simp only [formalLatticeEquiv, Equiv.coe_fn_symm_mk, ProjectiveLattice.toSubmodule_le_toSubmodule,
    OrderIso.le_iff_le]

/-- At each end the expansions of the algebraized sections generate
the whole prescribed lattice over the power series ring. -/
@[simp] theorem span_image_formalLatticeEquiv_symm_chart
    (K : ∀ i : Fin 2, ProjectiveLattice R⟦X⟧ R⸨X⸩ A(i)) (i : Fin 2) :
    span R⟦X⟧ (torusExpansion R M i ''
      (((formalLatticeEquiv R M).symm K).chart i : Set Γ(M, U(R)))) = (K i).toSubmodule := by
  rw [← toSubmodule_formalLatticeEquiv, Equiv.apply_symm_apply]

end

variable {M N : (projectiveLine R).Modules}
    [Module.Finite Γ(projectiveLine R, U(R)) Γ(N, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(N, U(R))]
    (K : ∀ i : Fin 2, ProjectiveLattice R⟦X⟧ R⸨X⸩ (torusExpansionModule R N i))

local notation "L" => Equiv.symm (formalLatticeEquiv R N) K
local notation "E" => ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle L)

local notation "g" => PolynomialLattices.gluedSectionsEquiv R L

/-- Under the canonical identification on the torus, the actual formal
charts of the glued vector bundle are exactly the given lattices. -/
@[simp] theorem map_formalChart_gluedSectionsEquiv (i : Fin 2) :
    (formalChart R E i).map
      ((torusExpansionMap R i (g).toLinearMap).restrictScalars R⟦X⟧) = (K i).toSubmodule := by
  rw [map_formalChart]
  simp only [LinearEquiv.coe_toLinearMap, PolynomialLattices.gluedSectionsEquiv_apply,
    PolynomialLattices.gluedLaurentEquiv_image_chartRange, span_image_formalLatticeEquiv_symm_chart]

private theorem app_eq_comp_symm_iff
    (f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) (φ : M ⟶ E) :
    (∀ x, (L).gluedLaurentEquiv (φ.app U(R) x) = f x) ↔
      φ.appₗ U(R) = (g).symm.toLinearMap.comp f := by
  rw [LinearMap.ext_iff]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.eq_symm_apply,
    PolynomialLattices.gluedSectionsEquiv_apply, Hom.appₗ_apply]

private theorem map_formalChart_comp_symm
    (f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) (i : Fin 2) :
    ((formalChart R M i).map
      ((torusExpansionMap R i ((g).symm.toLinearMap.comp f)).restrictScalars R⟦X⟧)).map
        ((torusExpansionMap R i (g).toLinearMap).restrictScalars R⟦X⟧) =
      (formalChart R M i).map ((torusExpansionMap R i f).restrictScalars R⟦X⟧) := by
  rw [← Submodule.map_comp, ← LinearMap.restrictScalars_comp, ← torusExpansionMap_comp,
    LinearEquiv.comp_symm_assoc]

variable [M.IsQuasicoherent]

/-- A map into the common torus module extends to the algebraized bundle
exactly when its expansions land in the prescribed formal lattices. -/
theorem existsUnique_app_formalLatticeEquiv_symm_iff
    (f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) :
    (∃! φ : M ⟶ E, ∀ x, (L).gluedLaurentEquiv (φ.app U(R) x) = f x) ↔
      ∀ i, (formalChart R M i).map
        ((torusExpansionMap R i f).restrictScalars R⟦X⟧) ≤ (K i).toSubmodule := by
  have := (L).bundle.property.2
  simp only [app_eq_comp_symm_iff R K, existsUnique_appₗ_inf_eq_iff_map_formalChart_le R
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R (L).bundle.property)]
  refine forall_congr' fun i ↦ ?_
  have hi : Function.Injective ((torusExpansionMap R i (g).toLinearMap).restrictScalars R⟦X⟧) :=
    (bijective_torusExpansionMap R i (g)).injective
  rw [← map_le_map_iff_of_injective hi, map_formalChart_comp_symm,
    map_formalChart_gluedSectionsEquiv]

/-- A torus identification with the common module extends to a unique
bundle identification exactly when both formal charts are the given ones. -/
theorem existsUnique_iso_formalLatticeEquiv_symm_iff
    (hm : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (f : Γ(M, U(R)) ≃ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) :
    (∃! φ : M ≅ E, ∀ x, (L).gluedLaurentEquiv (φ.hom.app U(R) x) = f x) ↔
      ∀ i, (formalChart R M i).map
        ((torusExpansionMap R i f.toLinearMap).restrictScalars R⟦X⟧) = (K i).toSubmodule := by
  have := (L).bundle.property.2
  have he := existsUnique_iso_appₗ_inf_eq_iff_map_formalChart_eq R hm
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R (L).bundle.property)
    (f.trans (g).symm)
  simp only [LinearEquiv.coe_trans, ← app_eq_comp_symm_iff R K,
    LinearEquiv.coe_toLinearMap] at he
  rw [he]
  refine forall_congr' fun i ↦ ?_
  have hi : Function.Injective ((torusExpansionMap R i (g).toLinearMap).restrictScalars R⟦X⟧) :=
    (bijective_torusExpansionMap R i (g)).injective
  rw [← (Submodule.map_injective_of_injective hi).eq_iff, map_formalChart_comp_symm,
    map_formalChart_gluedSectionsEquiv]

end TauCeti.AlgebraicGeometry.projectiveLine
