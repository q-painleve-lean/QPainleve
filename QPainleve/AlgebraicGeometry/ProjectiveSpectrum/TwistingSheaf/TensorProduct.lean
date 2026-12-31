/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-! # Tensor products with twisting sheaves -/

public section

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Proj.twistingSheaf

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤)

section

variable (𝒜 : ℕ → σ) [GradedRing 𝒜] (M : (Proj 𝒜).Modules)

/-- Tensoring on the right with the degree-zero twisting sheaf preserves any module. -/
noncomputable def tensorZeroIso : M ⊗ twistingSheaf 𝒜 0 ≅ M :=
  (tensorLeft M).mapIso (unitIsoTwistingSheafZero 𝒜).symm ≪≫ ρ_ M

@[simp] theorem tensorZeroIso_hom :
    (tensorZeroIso 𝒜 M).hom = M ◁ (unitIsoTwistingSheafZero 𝒜).inv ≫ (ρ_ M).hom := by rfl

@[simp] theorem tensorZeroIso_inv :
    (tensorZeroIso 𝒜 M).inv = (ρ_ M).inv ≫ M ◁ (unitIsoTwistingSheafZero 𝒜).hom := by rfl

end

/-- Under the inverse tensor isomorphism a product of sections becomes a pure tensor. -/
@[simp]
theorem tensorObjIso_inv_app_mul (m n : ℤ) (U : (Proj 𝒜).Opens)
    (s : Γ(twistingSheaf 𝒜 m, U)) (t : Γ(twistingSheaf 𝒜 n, U)) :
    (tensorObjIso f hf hcover m n).inv.app U (mul 𝒜 U m n s t) =
      Scheme.Modules.tmulRight (twistingSheaf 𝒜 m) t s := by
  rw [← tensorObjIso_hom_app_tmulRight f hf hcover m n U s t]
  exact Iso.modules_hom_inv_id_app_apply _ _ _

end AlgebraicGeometry.Proj.twistingSheaf
