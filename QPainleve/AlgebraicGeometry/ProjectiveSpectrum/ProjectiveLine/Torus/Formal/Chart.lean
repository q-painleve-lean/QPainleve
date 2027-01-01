/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Expansion
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom

/-! # Formal extension criterion for morphisms on the torus -/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

variable (M : (projectiveLine R).Modules)

variable (i : Fin 2)

/-- The module of Laurent expansions in the coordinate of chart `i`. -/
abbrev torusExpansionModule :=
  letI := laurentModuleAt R M i
  R⸨X⸩ ⊗[R[T;T⁻¹]] Γ(M, U)

/-- Canonical Laurent expansion of sections from the common open. -/
def torusExpansion : letI := laurentModuleAt R M i
    Γ(M, U) →ₗ[R[T;T⁻¹]] torusExpansionModule R M i :=
  letI := laurentModuleAt R M i
  TensorProduct.mk _ _ _ 1

/-- Expansion is the unit tensor in the chosen coordinate. -/
theorem torusExpansion_apply (x : Γ(M, U)) :
    letI := laurentModuleAt R M i
    torusExpansion R M i x = (1 : R⸨X⸩) ⊗ₜ[R[T;T⁻¹]] x := by rfl

open TauCeti.LaurentSeries in
/-- The parameter of the chosen chart becomes the local variable
in the Laurent expansion, including for negative powers. -/
@[simp] theorem torusExpansion_T_smul (n : ℤ) (x : Γ(M, U)) :
    torusExpansion R M i (torusCoordinateAlgEquiv R i (T n) • x) =
      (unitX : R⸨X⸩ˣ) ^ n • torusExpansion R M i x := by
  let := laurentModuleAt R M i
  rw [← laurentModuleAt_smul, _root_.map_smul, ← IsScalarTower.algebraMap_smul R⸨X⸩,
    algebraMap_eq_toLaurentSeries, toLaurentSeries_T, Units.smul_def, val_unitX_zpow]

/-- Expansion uses the whole module at this end. -/
theorem isBaseChange_torusExpansion : letI := laurentModuleAt R M i
    IsBaseChange R⸨X⸩ (torusExpansion R M i) :=
  letI := laurentModuleAt R M i
  TensorProduct.isBaseChange _ _ _

/-- The submodule generated over the formal disc by regular sections. -/
def formalChart : Submodule R⟦X⟧ (torusExpansionModule R M i) :=
  Submodule.span R⟦X⟧ (torusExpansion R M i '' chartRange R M i)

theorem formalChart_eq_span :
    formalChart R M i = Submodule.span R⟦X⟧ (torusExpansion R M i '' chartRange R M i) := by rfl

theorem torusExpansion_mem_formalChart {x : Γ(M, U)} (hx : x ∈ chartRange R M i) :
    torusExpansion R M i x ∈ formalChart R M i :=
  Submodule.subset_span ⟨x, hx, rfl⟩

@[simp] theorem torusExpansion_mem_formalChart_iff [M.IsQuasicoherent] (x : Γ(M, U)) :
    torusExpansion R M i x ∈ formalChart R M i ↔ x ∈ chartRange R M i :=
  (mem_chartRange_iff_mem_span_powerSeries R M i (isBaseChange_torusExpansion R M i) x).symm

variable {M} {N : (projectiveLine R).Modules}

/-- The induced map on the two modules of expansions at a given end. -/
def torusExpansionMap (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    torusExpansionModule R M i →ₗ[R⸨X⸩] torusExpansionModule R N i := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  have := LinearMap.CompatibleSMul.of_compHom
    (σ := (torusCoordinateAlgEquiv R i).toRingEquiv.toRingHom)
    (laurentModuleAt_smul R M i) (laurentModuleAt_smul R N i)
  exact (f.restrictScalars R[T;T⁻¹]).baseChange R⸨X⸩

@[simp] theorem torusExpansionMap_tmul (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U))
    (a : R⸨X⸩) (x : Γ(M, U)) :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt R N i
    torusExpansionMap R i f (a ⊗ₜ[R[T;T⁻¹]] x) = a ⊗ₜ[R[T;T⁻¹]] f x := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  rw [torusExpansionMap, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply]

@[simp] theorem torusExpansionMap_torusExpansion (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U))
    (x : Γ(M, U)) :
    torusExpansionMap R i f (torusExpansion R M i x) = torusExpansion R N i (f x) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  rw [torusExpansion_apply, torusExpansion_apply, torusExpansionMap_tmul]

@[simp] theorem torusExpansionMap_id :
    torusExpansionMap R i (LinearMap.id : Γ(M, U) →ₗ[Γ(P, U)] Γ(M, U)) = LinearMap.id := by
  let := laurentModuleAt R M i
  apply (isBaseChange_torusExpansion R M i).algHom_ext
  intro x
  simp

/-- Laurent expansion respects composition of maps on the common open. -/
@[simp] theorem torusExpansionMap_comp {L : (projectiveLine R).Modules}
    (g : Γ(N, U) →ₗ[Γ(P, U)] Γ(L, U)) (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    torusExpansionMap R i (g.comp f) =
      (torusExpansionMap R i g).comp (torusExpansionMap R i f) := by
  let := laurentModuleAt R M i
  apply (isBaseChange_torusExpansion R M i).algHom_ext
  intro x
  simp

/-- The formal image is generated by the expansions of the ordinary
image, including when the map has a kernel on the torus. -/
theorem map_formalChart (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    (formalChart R M i).map ((torusExpansionMap R i f).restrictScalars R⟦X⟧) =
      Submodule.span R⟦X⟧ (torusExpansion R N i '' (f '' chartRange R M i)) := by
  rw [formalChart, Submodule.map_span, Set.image_image, Set.image_image]
  simp only [LinearMap.restrictScalars_apply, torusExpansionMap_torusExpansion]

/-- Preservation of the formal lattices detects preservation of the
ordinary chart images. Only the target needs to be quasicoherent. -/
theorem map_formalChart_le_iff [N.IsQuasicoherent] (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    (formalChart R M i).map ((torusExpansionMap R i f).restrictScalars R⟦X⟧) ≤
      formalChart R N i ↔ Set.MapsTo f (chartRange R M i) (chartRange R N i) := by
  rw [map_formalChart, Submodule.span_le]
  simp only [Set.subset_def, Set.forall_mem_image, SetLike.mem_coe,
    torusExpansion_mem_formalChart_iff]
  rfl

/-- A morphism on the torus extends uniquely precisely when its expansions
preserve the two formal charts. -/
theorem existsUnique_appₗ_inf_eq_iff_map_formalChart_le [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    (∃! φ : M ⟶ N, φ.appₗ U = f) ↔
      ∀ i, (formalChart R M i).map ((torusExpansionMap R i f).restrictScalars R⟦X⟧) ≤
        formalChart R N i := by
  simp only [map_formalChart_le_iff, existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange R hn]

/-- A torus isomorphism carries one formal chart onto the other exactly
when it is bijective on the corresponding ordinary chart images. -/
theorem map_formalChart_eq_iff [M.IsQuasicoherent] [N.IsQuasicoherent]
    (e : Γ(M, U) ≃ₗ[Γ(P, U)] Γ(N, U)) :
    (formalChart R M i).map
      ((torusExpansionMap R i e.toLinearMap).restrictScalars R⟦X⟧) = formalChart R N i ↔
      Set.BijOn e (chartRange R M i) (chartRange R N i) := by
  constructor
  · intro h
    refine e.toEquiv.bijOn' ((map_formalChart_le_iff R i e.toLinearMap).mp h.le)
      ((map_formalChart_le_iff R i e.symm.toLinearMap).mp ?_)
    rw [← h, ← Submodule.map_comp, ← LinearMap.restrictScalars_comp,
      ← torusExpansionMap_comp, LinearEquiv.symm_comp, torusExpansionMap_id,
      LinearMap.restrictScalars_id, Submodule.map_id]
  · intro h
    rw [map_formalChart, LinearEquiv.coe_toLinearMap, h.image_eq, formalChart]

/-- A torus isomorphism extends uniquely exactly when the two formal
lattices are carried onto their counterparts. -/
theorem existsUnique_iso_appₗ_inf_eq_iff_map_formalChart_eq
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hm : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (e : Γ(M, U) ≃ₗ[Γ(P, U)] Γ(N, U)) :
    (∃! φ : M ≅ N, φ.hom.appₗ U = e.toLinearMap) ↔
      ∀ i, (formalChart R M i).map
        ((torusExpansionMap R i e.toLinearMap).restrictScalars R⟦X⟧) = formalChart R N i := by
  simp only [map_formalChart_eq_iff, existsUnique_iso_appₗ_inf_eq_iff_bijOn_chartRange R hm hn,
    LinearEquiv.coe_toLinearMap]

end TauCeti.AlgebraicGeometry.projectiveLine
