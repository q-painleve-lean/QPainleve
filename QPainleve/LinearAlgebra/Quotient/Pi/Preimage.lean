/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Pi.Comap

/-!
# Separate and simultaneous quotient tests for preimages

If a map to a product fills all simultaneous residue classes, each
quotient by a single test computes the corresponding local quotient.
The resulting comparison identifies the two diagonal maps on the nose.
-/

public noncomputable section

open Submodule Function

namespace LinearMap

variable {R W ι : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (f : W →ₗ[R] ∀ i, M i) {Q : ∀ i, Submodule R (M i)}

local notation "P(" i ")" => Submodule.comap (LinearMap.comp (proj (φ := M) i) f) (Q i)
local notation "Δ" => (LinearMap.pi fun i : ι ↦ Submodule.mkQ (Q i) ∘ₗ (proj (φ := M) i ∘ₗ f))
local notation "d" => (LinearMap.pi fun i : ι ↦ Submodule.mkQ P(i))

variable (hs : Function.Surjective (LinearMap.pi fun i : ι ↦
  (Q i).mkQ.comp ((LinearMap.proj i).comp f)))

include hs in
/-- Each component map is surjective modulo its denominator. -/
theorem range_proj_comp_sup_eq_top (i : ι) :
    range ((proj i).comp f) ⊔ Q i = ⊤ := by
  have h := (proj_surjective (R := R) (φ := fun a ↦ M a ⧸ Q a) i).comp hs
  change Surjective ((Q i).mkQ.comp ((proj i).comp f)) at h
  rwa [← range_eq_top, range_comp,
    LinearMap.map_eq_top_iff (range_eq_top.mpr (Q i).mkQ_surjective), ker_mkQ] at h

variable (h : ∀ i, range ((proj i).comp f) ⊔ Q i = ⊤)

include h

/-- Classes modulo the preimages are exactly tuples of local classes. -/
def piQuotientComapEquiv (h : ∀ i, range ((proj i).comp f) ⊔ Q i = ⊤) :
    (∀ i, W ⧸ P(i)) ≃ₗ[R] ∀ i, M i ⧸ Q i :=
  LinearEquiv.piCongrRight fun i ↦
    quotientComapEquivOfSupEqTop _ _ (h i)

@[simp] theorem piQuotientComapEquiv_mk (w : ι → W) (i : ι) :
    piQuotientComapEquiv f h (fun j ↦ Submodule.Quotient.mk (w j)) i =
      Submodule.Quotient.mk (f (w i) i) :=
  quotientComapEquivOfSupEqTop_mk _ _ (h i) _

@[simp] theorem piQuotientComapEquiv_symm_mk (w : ι → W) :
    (piQuotientComapEquiv f h).symm (fun i ↦ Submodule.Quotient.mk (f (w i) i)) =
      fun i ↦ Submodule.Quotient.mk (w i) := by
  apply (piQuotientComapEquiv f h).symm_apply_eq.mpr
  funext i
  exact (piQuotientComapEquiv_mk f h w i).symm

/-- The comparison sends the source diagonal to componentwise reduction. -/
theorem piQuotientComapEquiv_comp_pi_mkQ :
    (piQuotientComapEquiv f h).toLinearMap ∘ₗ d = Δ := by
  ext w i
  exact piQuotientComapEquiv_mk f h (fun _ ↦ w) i

/-- When every separate reduction is surjective, simultaneous lifting
can be tested using either the source or the target quotients. -/
theorem surjective_pi_mkQ_comap_proj_comp_iff : Surjective d ↔ Surjective Δ := by
  rw [← piQuotientComapEquiv_comp_pi_mkQ f h]
  exact (Surjective.of_comp_iff' (piQuotientComapEquiv f h).bijective _).symm

omit h
include hs

/-- Separate tests on the source admit simultaneous representatives. -/
theorem surjective_pi_mkQ_comap_proj_comp : Surjective d :=
  (surjective_pi_mkQ_comap_proj_comp_iff f (range_proj_comp_sup_eq_top f hs)).mpr hs

end LinearMap
