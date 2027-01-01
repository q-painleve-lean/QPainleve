/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Shift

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

/-- The formal image only depends on the images of the ordinary chart sections. -/
theorem semilinearTorusExpansion_image_formalChart (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    semilinearTorusExpansion R q i f '' (formalChart R M i : Set _) =
      (Submodule.span R⟦X⟧ (torusExpansion R N i '' (f '' chartRange R M i)) : Set _) := by
  rw [formalChart_eq_span, image_span_powerSeries, Set.image_image, Set.image_image]
  simp only [semilinearTorusExpansion_torusExpansion]

/-- Pullback carries the full formal chart onto the chart of the shifted sheaf,
even when restriction to the torus has a kernel. -/
@[simp↓] theorem semilinearTorusExpansion_qShiftTorusSections_image_formalChart
    (M : (projectiveLine R).Modules) :
    semilinearTorusExpansion R q i (qShiftTorusSections R q M) '' (formalChart R M i : Set _) =
      (formalChart R ((pullback (qShift R q).hom).obj M) i : Set _) := by
  rw [semilinearTorusExpansion_image_formalChart, qShiftTorusSections_image_chartRange,
    formalChart_eq_span]

variable (n : ℤ)
local notation "z" => (unitX : R⸨X⸩ˣ)
local notation "t" => torusCoordinateAlgEquiv R i (T n)

/-- Multiplying the image by the local variable to any integer power is
equivalent to expanding the correspondingly weighted Laurent image. -/
theorem unitX_zpow_smul_semilinearTorusExpansion_image_formalChart
    (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    (fun x ↦ z ^ n • semilinearTorusExpansion R q i f x) '' (formalChart R M i : Set _) =
      (Submodule.span R⟦X⟧
        (torusExpansion R N i '' ((fun x ↦ t • f x) '' chartRange R M i)) : Set _) := by
  rw [← Set.image_image (fun x ↦ z ^ n • x) (semilinearTorusExpansion R q i f),
    semilinearTorusExpansion_image_formalChart]
  rw [Set.image_smul, ← Submodule.coe_pointwise_smul, Submodule.smul_span,
    ← Set.image_smul, Set.image_image, Set.image_image, Set.image_image]
  simp only [torusExpansion_T_smul]

/-- To check the order bound at one end it suffices to check ordinary chart
sections. Only the target needs to be quasicoherent. -/
theorem mapsTo_formalChart_unitX_zpow_smul_iff [N.IsQuasicoherent]
    (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) :
    Set.MapsTo (fun x ↦ z ^ n • semilinearTorusExpansion R q i f x)
        (formalChart R M i) (formalChart R N i) ↔
      Set.MapsTo (fun x ↦ t • f x) (chartRange R M i) (chartRange R N i) := by
  rw [Set.mapsTo_iff_image_subset, unitX_zpow_smul_semilinearTorusExpansion_image_formalChart,
    SetLike.coe_subset_coe, Submodule.span_le]
  simp only [Set.subset_def, Set.forall_mem_image, SetLike.mem_coe,
    torusExpansion_mem_formalChart_iff]
  rfl

/-- For a Laurent isomorphism, equality on the formal lattices detects the
corresponding bijection on ordinary chart images. -/
theorem image_formalChart_unitX_zpow_smul_eq_iff [M.IsQuasicoherent] [N.IsQuasicoherent]
    {f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)} (hf : Function.Bijective f) :
    (fun x ↦ z ^ n • semilinearTorusExpansion R q i f x) '' (formalChart R M i : Set _) =
        (formalChart R N i : Set _) ↔
      Set.BijOn (fun x ↦ t • f x) (chartRange R M i) (chartRange R N i) := by
  constructor
  · intro h
    have hu : IsUnit t := (isUnit_T n).map (torusCoordinateAlgEquiv R i)
    have hb : Function.Bijective (fun x ↦ t • f x) := hu.smul_bijective.comp hf
    refine ⟨(mapsTo_formalChart_unitX_zpow_smul_iff R q i n f).mp
      (Set.mapsTo_iff_image_subset.mpr h.le), hb.injective.injOn, ?_⟩
    intro y hy
    obtain ⟨x, rfl⟩ := hb.surjective y
    change t • f x ∈ chartRange R N i at hy
    have he := torusExpansion_mem_formalChart R N i hy
    change torusExpansion R N i (t • f x) ∈ (formalChart R N i : Set _) at he
    rw [← h, torusExpansion_T_smul, ← semilinearTorusExpansion_torusExpansion R q i f] at he
    have hi : Function.Injective (fun w ↦ z ^ n • semilinearTorusExpansion R q i f w) :=
      (MulAction.toPerm (z ^ n)).injective.comp
        (bijective_semilinearTorusExpansion R q i hf).injective
    exact ⟨x, (torusExpansion_mem_formalChart_iff R M i x).mp
      (hi.mem_set_image.mp he), rfl⟩
  · intro h
    rw [unitX_zpow_smul_semilinearTorusExpansion_image_formalChart, h.image_eq, formalChart_eq_span]

end TauCeti.AlgebraicGeometry.projectiveLine
