/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Pi.Comap

/-!
# Separate and simultaneous quotient tests for preimages

If a family of maps fills all simultaneous residue classes, each
quotient by a single test computes the corresponding local quotient.
The resulting comparison identifies the two diagonal maps on the nose.
-/

public noncomputable section

open Submodule Function

namespace LinearMap

variable {R W ι : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (g : ∀ i, W →ₗ[R] M i) {Q : ∀ i, Submodule R (M i)}

local notation "P(" i ")" => Submodule.comap (g i) (Q i)
local notation "Δ" => (LinearMap.pi fun i : ι ↦ Submodule.mkQ (Q i) ∘ₗ g i)
local notation "d" => (LinearMap.pi fun i : ι ↦ Submodule.mkQ P(i))

variable (hs : Function.Surjective (LinearMap.pi fun i : ι ↦
  (Q i).mkQ.comp (g i)))

include hs in
/-- Each component map is surjective modulo its denominator. -/
theorem range_sup_eq_top_of_surjective_pi_mkQ_comp (i : ι) :
    range (g i) ⊔ Q i = ⊤ := by
  have h := (proj_surjective (R := R) (φ := fun a ↦ M a ⧸ Q a) i).comp hs
  change Surjective ((Q i).mkQ.comp (g i)) at h
  rwa [← range_eq_top, range_comp,
    LinearMap.map_eq_top_iff (range_eq_top.mpr (Q i).mkQ_surjective), ker_mkQ] at h

variable (h : ∀ i, range (g i) ⊔ Q i = ⊤)

include h

/-- Classes modulo the preimages are exactly tuples of local classes. -/
def piQuotientComapEquiv (h : ∀ i, range (g i) ⊔ Q i = ⊤) :
    (∀ i, W ⧸ P(i)) ≃ₗ[R] ∀ i, M i ⧸ Q i :=
  LinearEquiv.piCongrRight fun i ↦
    quotientComapEquivOfSupEqTop _ _ (h i)

@[simp] theorem piQuotientComapEquiv_mk (w : ι → W) (i : ι) :
    piQuotientComapEquiv g h (fun j ↦ Submodule.Quotient.mk (w j)) i =
      Submodule.Quotient.mk (g i (w i)) :=
  quotientComapEquivOfSupEqTop_mk _ _ (h i) _

@[simp] theorem piQuotientComapEquiv_symm_mk (w : ι → W) :
    (piQuotientComapEquiv g h).symm (fun i ↦ Submodule.Quotient.mk (g i (w i))) =
      fun i ↦ Submodule.Quotient.mk (w i) := by
  apply (piQuotientComapEquiv g h).symm_apply_eq.mpr
  funext i
  exact (piQuotientComapEquiv_mk g h w i).symm

/-- The comparison sends the source diagonal to componentwise reduction. -/
theorem piQuotientComapEquiv_comp_pi_mkQ :
    (piQuotientComapEquiv g h).toLinearMap ∘ₗ d = Δ :=
  piCongrRight_quotientComapEquivOfSupEqTop_comp_pi_mkQ Q g h

/-- When every separate reduction is surjective, simultaneous lifting
can be tested using either the source or the target quotients. -/
theorem surjective_pi_mkQ_comap_iff : Surjective d ↔ Surjective Δ := by
  rw [← piQuotientComapEquiv_comp_pi_mkQ g h]
  exact (Surjective.of_comp_iff' (piQuotientComapEquiv g h).bijective _).symm

omit h
include hs

/-- Separate tests on the source admit simultaneous representatives. -/
theorem surjective_pi_mkQ_comap : Surjective d :=
  (surjective_pi_mkQ_comap_iff g (range_sup_eq_top_of_surjective_pi_mkQ_comp g hs)).mpr hs

end LinearMap
