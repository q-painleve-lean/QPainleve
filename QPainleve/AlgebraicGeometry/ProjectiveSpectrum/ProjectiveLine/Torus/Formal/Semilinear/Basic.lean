/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Shift
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Orders of semilinear maps on the formal charts

We measure orders after applying the operator, using the parameter of each
chart. This convention also works for negative orders and does not introduce
a scalar from commuting a monomial past a semilinear map.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open TauCeti.LaurentSeries
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable (q : Rˣ) (i : Fin 2) {M N : (projectiveLine R).Modules}

local notation "τ₀" => (rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])

/-- Pullback carries the full formal chart onto the chart of the shifted sheaf,
even when restriction to the torus has a kernel. -/
@[simp↓] theorem semilinearTorusExpansion_qShiftTorusSections_image_formalChart
    (M : (projectiveLine R).Modules) :
    semilinearTorusExpansion R q i (qShiftTorusSections R q M) '' (formalChart R M i : Set _) =
      (formalChart R ((pullback (qShift R q).hom).obj M) i : Set _) := by
  rw [formalChart_eq_span, image_span_powerSeries, formalChart_eq_span,
    ← qShiftTorusSections_image_chartRange, Set.image_image, Set.image_image]
  simp only [semilinearTorusExpansion_torusExpansion]

variable (n : ℤ)
local notation "z" => (unitX : R⸨X⸩ˣ)
local notation "t" => torusCoordinateAlgEquiv R i (T n)

local notation "σM" => Functor.obj (pullback (Iso.hom (qShift R q))) M
local notation "F(" f ")" => t • qShiftTorusLinearization R q f

private theorem weighted_eq_comp (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    (fun x ↦ t • f x) = F(f) ∘ qShiftTorusSections R q M := by
  funext x
  rw [Function.comp_apply, LinearMap.smul_apply, qShiftTorusLinearization_apply]

private theorem weighted_image (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    (fun x ↦ z ^ n • semilinearTorusExpansion R q i f x) '' (formalChart R M i : Set _) =
      ((formalChart R σM i).map
        ((torusExpansionMap R i F(f)).restrictScalars R⟦X⟧) : Set _) := by
  have he : torusExpansionMap R i F(f) =
      (z ^ n : R⸨X⸩ˣ) • torusExpansionMap R i (qShiftTorusLinearization R q f) := by
    let := laurentModuleAt R σM i
    apply LinearMap.ext_one_tmul
    intro x
    rw [← torusExpansion_apply, LinearMap.smul_apply, torusExpansionMap_torusExpansion,
      torusExpansionMap_torusExpansion, LinearMap.smul_apply, torusExpansion_T_smul]
  rw [Submodule.map_coe, LinearMap.coe_restrictScalars,
    ← semilinearTorusExpansion_qShiftTorusSections_image_formalChart, Set.image_image,
    semilinearTorusExpansion_eq_comp, he]
  rfl

/-- Multiplying the image by the local variable to any integer power is
equivalent to expanding the correspondingly weighted Laurent image. -/
theorem unitX_zpow_smul_semilinearTorusExpansion_image_formalChart
    (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    (fun x ↦ z ^ n • semilinearTorusExpansion R q i f x) '' (formalChart R M i : Set _) =
      (Submodule.span R⟦X⟧
        (torusExpansion R N i '' ((fun x ↦ t • f x) '' chartRange R M i)) : Set _) := by
  rw [weighted_image, map_formalChart, weighted_eq_comp, Set.image_comp,
    qShiftTorusSections_image_chartRange]

/-- The formal image only depends on the images of the ordinary chart sections. -/
theorem semilinearTorusExpansion_image_formalChart (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    semilinearTorusExpansion R q i f '' (formalChart R M i : Set _) =
      (Submodule.span R⟦X⟧ (torusExpansion R N i '' (f '' chartRange R M i)) : Set _) := by
  simpa only [zpow_zero, one_smul, T_zero, map_one] using
    unitX_zpow_smul_semilinearTorusExpansion_image_formalChart R q i 0 f

/-- To check the order bound at one end it suffices to check ordinary chart
sections. Only the target needs to be quasicoherent. -/
theorem mapsTo_formalChart_unitX_zpow_smul_iff [N.IsQuasicoherent]
    (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    Set.MapsTo (fun x ↦ z ^ n • semilinearTorusExpansion R q i f x)
        (formalChart R M i) (formalChart R N i) ↔
      Set.MapsTo (fun x ↦ t • f x) (chartRange R M i) (chartRange R N i) := by
  rw [Set.mapsTo_iff_image_subset, weighted_image, SetLike.coe_subset_coe,
    map_formalChart_le_iff, weighted_eq_comp, ← Set.mapsTo_image_iff,
    qShiftTorusSections_image_chartRange]

/-- For a Laurent isomorphism, equality on the formal lattices detects the
corresponding bijection on ordinary chart images. -/
theorem image_formalChart_unitX_zpow_smul_eq_iff [M.IsQuasicoherent] [N.IsQuasicoherent]
    {f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)} (hf : Function.Bijective f) :
    (fun x ↦ z ^ n • semilinearTorusExpansion R q i f x) '' (formalChart R M i : Set _) =
        (formalChart R N i : Set _) ↔
      Set.BijOn (fun x ↦ t • f x) (chartRange R M i) (chartRange R N i) := by
  have hu : IsUnit t := (isUnit_T n).map (torusCoordinateAlgEquiv R i)
  have hb : Function.Bijective (fun x ↦ t • f x) := hu.smul_bijective.comp hf
  rw [weighted_eq_comp, (bijective_qShiftTorusSections R q M).of_comp_iff] at hb
  rw [weighted_image, SetLike.coe_set_eq, weighted_eq_comp,
    Set.bijOn_comp_iff (bijective_qShiftTorusSections R q M).injective.injOn,
    qShiftTorusSections_image_chartRange]
  exact map_formalChart_eq_iff R i (LinearEquiv.ofBijective _ hb)

end TauCeti.AlgebraicGeometry.projectiveLine
