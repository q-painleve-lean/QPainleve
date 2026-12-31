/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-! # Tensoring with a twisting sheaf on a standard chart -/

public section

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Proj.twistingSheaf

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (M : (Proj 𝒜).Modules) (n : ℤ)
    (f : A) (hf : f ∈ 𝒜 1) {U V : (Proj 𝒜).Opens} (hu : U ≤ basicOpen 𝒜 f)

/-- Tensoring with the standard generator identifies the sections
of a module and its twist on any subopen of the chart. -/
noncomputable def chartTensorEquiv :
    Γ(M, U) ≃ₗ[Γ(Proj 𝒜, U)] Γ(M ⊗ twistingSheaf 𝒜 n, U) :=
  LinearEquiv.ofBijective _ (M.bijective_tmulRight (chartGenerator n f hf U hu) fun W i ↦ by
    rw [res_chartGenerator]
    simpa only [← chartSectionsLinearEquiv_apply] using
      (chartSectionsLinearEquiv n f hf W ((leOfHom i).trans hu)).bijective)

@[simp] theorem chartTensorEquiv_apply (x : Γ(M, U)) :
    chartTensorEquiv M n f hf hu x = M.tmulRight (chartGenerator n f hf U hu) x :=
  by rfl

@[simp] theorem chartTensorEquiv_symm_tmulRight (x : Γ(M, U)) :
    (chartTensorEquiv M n f hf hu).symm (M.tmulRight (chartGenerator n f hf U hu) x) = x :=
  (chartTensorEquiv M n f hf hu).symm_apply_apply x

/-- The chart identification commutes with restriction inside the chart. -/
theorem chartTensorEquiv_map (hv : V ≤ U) (x : Γ(M, U)) :
    chartTensorEquiv M n f hf (hv.trans hu) (M.presheaf.map (homOfLE hv).op x) =
      (M ⊗ twistingSheaf 𝒜 n).presheaf.map (homOfLE hv).op (chartTensorEquiv M n f hf hu x) := by
  rw [chartTensorEquiv_apply, chartTensorEquiv_apply, Scheme.Modules.map_tmulRight,
    res_chartGenerator]

/-- The tensor identification transports the image of restriction
from a larger open inside the same chart. -/
theorem chartTensorEquiv_image_range (hv : V ≤ U) :
    chartTensorEquiv M n f hf (hv.trans hu) '' Set.range (M.presheaf.map (homOfLE hv).op) =
      Set.range ((M ⊗ twistingSheaf 𝒜 n).presheaf.map (homOfLE hv).op) := by
  rw [← Set.range_comp, ← (chartTensorEquiv M n f hf hu).surjective.range_comp]
  congr 1
  exact funext (chartTensorEquiv_map M n f hf hu hv)

include hf hu in
/-- Twisting preserves and reflects injectivity of restriction within a standard chart. -/
theorem injective_map_tensor_twistingSheaf_iff (hv : V ≤ U) :
    Function.Injective ((M ⊗ twistingSheaf 𝒜 n).presheaf.map (homOfLE hv).op) ↔
      Function.Injective (M.presheaf.map (homOfLE hv).op) := by
  rw [← EquivLike.injective_comp (chartTensorEquiv M n f hf hu),
    ← EquivLike.comp_injective _ (chartTensorEquiv M n f hf (hv.trans hu))]
  exact iff_of_eq (congrArg Function.Injective (funext (chartTensorEquiv_map M n f hf hu hv)).symm)

end AlgebraicGeometry.Proj.twistingSheaf
