/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.BaseChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Lattice
public import QPainleve.RingTheory.LaurentSeries.Lattice.Coefficients
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.LinearAlgebra.Span.ScalarTower

/-! # Formal chart lattices after arbitrary changes of coefficients -/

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
local notation "τ" => HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S)

attribute [local instance] Scheme.algebraOfOver

variable (M : (projectiveLine R).Modules) (i : Fin 2)

open Submodule

private theorem map_inclusion (a : R⟦X⟧) :
    τ (algebraMap R⟦X⟧ R⸨X⸩ a) = algebraMap S⟦X⟧ S⸨X⸩ (algebraMap R⟦X⟧ S⟦X⟧ a) :=
  DFunLike.congr_fun (LaurentSeries.mapRingHom_comp_algebraMap (algebraMap R S)) a

/-- Pullback carries regular expansions to regular expansions for an
arbitrary sheaf of modules. -/
theorem mapsTo_baseChangeTorusExpansion_formalChart :
    Set.MapsTo (baseChangeTorusExpansion S M i) (formalChart R M i) (formalChart S B(M) i) := by
  let f := (baseChangeTorusExpansion S M i).restrictScalarsₛₗ (map_inclusion S)
  have hf : ⇑f = ⇑(baseChangeTorusExpansion S M i) := LinearMap.coe_restrictScalarsₛₗ _ _
  rw [Set.mapsTo_iff_image_subset, formalChart_eq_span, ← hf, ← span_le (R := S⟦X⟧),
    span_image_span, span_le]
  rintro _ ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
  rw [hf, baseChangeTorusExpansion_torusExpansion]
  apply torusExpansion_mem_formalChart
  have he := (baseChangeProjection_preimage_basicOpen_coord R S i).ge
  refine ⟨(baseChangeProjection R S).pullbackSectionsLE M _ _ he x, ?_⟩
  rw [baseChangeTorusSections_apply, Scheme.Hom.presheaf_map_pullbackSectionsLE,
    Scheme.Hom.pullbackSectionsLE_map]

/-- After pullback the regular expansions are exactly the power series
span of the pulled back regular expansions. This holds even when
restriction from the chart to the common open has a kernel. -/
theorem formalChart_pullback_eq_span [M.IsQuasicoherent] :
    formalChart S B(M) i =
      span S⟦X⟧ (baseChangeTorusExpansion S M i '' formalChart R M i) := by
  let := laurentModuleAt S B(M) i
  let := sectionsBaseModule S B(M) U(S)
  have := isScalarTower_laurentModule S B(M) i
  let f := (baseChangeTorusExpansion S M i).restrictScalarsₛₗ (map_inclusion S)
  let g := (torusExpansion S B(M) i).restrictScalars S
  rw [formalChart_eq_span, formalChart_eq_span, chartRange_pullback_eq_span_baseChangeTorusSections]
  have hf : ⇑f = ⇑(baseChangeTorusExpansion S M i) := LinearMap.coe_restrictScalarsₛₗ _ _
  have hg : ⇑g = ⇑(torusExpansion S B(M) i) := rfl
  rw [← hf, ← hg, span_image_span, span_image_span, Set.image_image, Set.image_image]
  simp only [f, g, LinearMap.restrictScalarsₛₗ_apply, LinearMap.restrictScalars_apply,
    baseChangeTorusExpansion_torusExpansion]

variable {M} (hM : isFiniteLocallyFree (projectiveLine R) M)

private theorem lattice_eq [M.IsQuasicoherent] :
    span S⟦X⟧ (baseChangeTorusExpansion S M i '' formalChartLattice hM i) =
      formalChart S B(M) i := by
  rw [← ProjectiveLattice.coe_toSubmodule, toSubmodule_formalChartLattice,
    formalChart_pullback_eq_span]

/-- Pullback identifies the formal chart of a vector bundle with the
extension of its original lattice over the new power series ring. -/
def formalChartPullbackEquiv (hM : isFiniteLocallyFree (projectiveLine R) M) :
    S⟦X⟧ ⊗[R⟦X⟧] (formalChart R M i) ≃ₗ[S⟦X⟧] formalChart S B(M) i := by
  have := hM.2
  exact (LinearEquiv.baseChange R⟦X⟧ S⟦X⟧ _ _
    (LinearEquiv.ofEq _ _ (toSubmodule_formalChartLattice hM i).symm)).trans
    ((formalChartLattice hM i).coefficientEquiv
      (isBaseChange_baseChangeTorusExpansion S M i) (lattice_eq S i hM))

private theorem formalChartPullbackEquiv_tmul (a : S⟦X⟧) (x : formalChart R M i) :
    (formalChartPullbackEquiv S i hM (a ⊗ₜ[R⟦X⟧] x) : torusExpansionModule S B(M) i) =
      a • baseChangeTorusExpansion S M i x := by
  simp only [formalChartPullbackEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    ProjectiveLattice.coe_coefficientEquiv_apply, LinearMap.liftLaurentCoefficients_tmul,
    LinearEquiv.coe_ofEq_apply]

@[simp] theorem coe_formalChartPullbackEquiv_apply (x : S⟦X⟧ ⊗[R⟦X⟧] (formalChart R M i)) :
    (formalChartPullbackEquiv S i hM x : torusExpansionModule S B(M) i) =
      (baseChangeTorusExpansion S M i).liftLaurentCoefficients (formalChart R M i) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rw [formalChartPullbackEquiv_tmul, LinearMap.liftLaurentCoefficients_tmul]
  | add x y hx hy => rw [map_add, Submodule.coe_add, hx, hy, map_add]

@[simp] theorem liftLaurentCoefficients_formalChartPullbackEquiv_symm
    (x : formalChart S B(M) i) :
    (baseChangeTorusExpansion S M i).liftLaurentCoefficients (formalChart R M i)
      ((formalChartPullbackEquiv S i hM).symm x) = x := by
  rw [← coe_formalChartPullbackEquiv_apply S i hM, LinearEquiv.apply_symm_apply]

end TauCeti.AlgebraicGeometry.projectiveLine
