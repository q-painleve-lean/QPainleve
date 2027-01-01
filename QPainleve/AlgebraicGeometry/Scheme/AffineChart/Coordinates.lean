/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Scheme.AffineChart.Basic
import TauCeti.AlgebraicGeometry.Scheme.AffineChart

/-! # Coordinate rings of specified affine chart images -/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    {R : Type u} [CommRing R] [Algebra R A] [X.Over (Spec (.of R))]
    {U : X.Opens}

attribute [local instance] Scheme.algebraOfOver

/-- Identify the coordinates of an affine chart with functions on a specified
open. This avoids changing the open in every module of sections over it. -/
def chartAlgEquivOfEq (hj : j ≫ (X ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hU : j ''ᵁ ⊤ = U) : A ≃ₐ[R] Γ(X, U) := by
  subst U
  exact AlgEquiv.ofCommutes j.chartRingEquiv (j.chartRingEquiv_algebraMap hj)

variable (hj : j ≫ (X ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hU : j ''ᵁ ⊤ = U)

/-- On the image itself this recovers the ring equivalence of the chart. -/
@[simp] theorem chartAlgEquivOfEq_rfl (a : A) :
    j.chartAlgEquivOfEq hj rfl a = j.chartRingEquiv a := by
  rfl

/-- Evaluate a section on the spectrum of the chart. -/
theorem chartAlgEquivOfEq_symm_apply (x : Γ(X, U)) :
    (j.chartAlgEquivOfEq hj hU).symm x =
      (ΓSpecIso (.of A)).hom (j.appLE U ⊤ (by rw [← hU, preimage_image_eq]) x) := by
  subst U
  change j.chartRingEquiv.symm x = _
  rw [chartRingEquiv_symm_apply, appIso_hom']

variable (k : Spec (.of B) ⟶ Y) [IsOpenImmersion k]
    {S : Type u} [CommRing S] [Algebra S B] [Y.Over (Spec (.of S))]
    (hk : k ≫ (Y ↘ Spec (.of S)) = Spec.map (CommRingCat.ofHom (algebraMap S B)))
    {V : Y.Opens} (hV : k ''ᵁ ⊤ = V)

/-- A morphism compatible with the two charts pulls back coordinates by the
ring map in the chart square, even when the base rings differ. -/
theorem appLE_chartAlgEquivOfEq (f : X ⟶ Y) (φ : B →+* A)
    (h : j ≫ f = Spec.map (CommRingCat.ofHom φ) ≫ k) (hle : U ≤ f ⁻¹ᵁ V) (b : B) :
    f.appLE V U hle (k.chartAlgEquivOfEq hk hV b) = j.chartAlgEquivOfEq hj hU (φ b) := by
  subst U V
  apply j.chartRingEquiv.symm.injective
  rw [chartAlgEquivOfEq_rfl, chartAlgEquivOfEq_rfl, RingEquiv.symm_apply_apply]
  have he := f.ΓSpecIso_appIso_hom_appLE_of_comp_eq j k (CommRingCat.ofHom φ) h hle
    (k.chartRingEquiv b)
  rw [← chartRingEquiv_symm_apply, ← chartRingEquiv_symm_apply, RingEquiv.symm_apply_apply] at he
  exact he

end AlgebraicGeometry.Scheme.Hom
