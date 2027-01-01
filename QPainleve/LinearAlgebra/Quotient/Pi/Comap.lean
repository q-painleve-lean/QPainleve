/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Pi.Basic

/-! # Simultaneous reduction along a linear map -/

public noncomputable section

open Submodule Function

namespace LinearMap

variable {R W ι : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (f : W →ₗ[R] ∀ i, M i) (P : ∀ i, Submodule R (M i))
    (h : range f ⊔ Submodule.pi Set.univ P = ⊤)

local notation "Δ" => (LinearMap.pi fun i ↦ Submodule.mkQ (P i) ∘ₗ proj i ∘ₗ f)

/-- Simultaneous reduction identifies the quotient by the common
preimage with the product of the local quotients. -/
def quotientComapPiEquivOfSupEqTop :
    (W ⧸ (Submodule.pi Set.univ P).comap f) ≃ₗ[R] ∀ i, M i ⧸ P i :=
  (quotientComapEquivOfSupEqTop f _ h).trans (quotientPiEquiv P)

@[simp] theorem quotientComapPiEquivOfSupEqTop_mk (w : W) (i : ι) :
    quotientComapPiEquivOfSupEqTop f P h (Submodule.Quotient.mk w) i =
      Submodule.Quotient.mk (f w i) := by
  rw [quotientComapPiEquivOfSupEqTop, LinearEquiv.trans_apply,
    quotientComapEquivOfSupEqTop_mk, quotientPiEquiv_mk]

@[simp] theorem quotientComapPiEquivOfSupEqTop_symm_apply (w : W) :
    (quotientComapPiEquivOfSupEqTop f P h).symm (fun i ↦ Submodule.Quotient.mk (f w i)) =
      Submodule.Quotient.mk w := by
  apply (quotientComapPiEquivOfSupEqTop f P h).symm_apply_eq.mpr
  funext i
  rw [quotientComapPiEquivOfSupEqTop_mk]

/-- The comparison intertwines reduction in the source with
coordinatewise reduction after applying the map. -/
theorem quotientComapPiEquivOfSupEqTop_comp_mkQ :
    (quotientComapPiEquivOfSupEqTop f P h).toLinearMap ∘ₗ
      ((Submodule.pi Set.univ P).comap f).mkQ = Δ := by
  ext w i
  exact quotientComapPiEquivOfSupEqTop_mk f P h w i

/-- The kernel of simultaneous reduction is the common preimage.
The index type need not be finite. -/
@[simp] theorem ker_pi_mkQ_comp_proj :
    ker Δ = (Submodule.pi Set.univ P).comap f := by
  change ker ((LinearMap.piMap fun i ↦ (P i).mkQ) ∘ₗ f) = _
  simp only [ker_comp, ker_piMap, ker_mkQ]

/-- All tuples of local classes admit a common representative exactly
when the image spans together with the product of the denominators. -/
theorem surjective_pi_mkQ_comp_proj_iff :
    Surjective Δ ↔ range f ⊔ Submodule.pi Set.univ P = ⊤ := by
  let g := LinearMap.piMap fun i ↦ (P i).mkQ
  have hg : Surjective g := Surjective.piMap fun i ↦ (P i).mkQ_surjective
  change Surjective (g ∘ₗ f) ↔ _
  rw [← range_eq_top, range_comp, LinearMap.map_eq_top_iff (range_eq_top.mpr hg)]
  have hk : ker g = Submodule.pi Set.univ P := by
    exact (ker_pi_mkQ_comp_proj LinearMap.id P).trans (Submodule.comap_id _)
  rw [hk]

end LinearMap
