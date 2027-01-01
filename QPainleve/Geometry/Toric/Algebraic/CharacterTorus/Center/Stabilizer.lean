/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Center.Alignment

/-!
# Characters of the stabilizer of a labelled family

Identifies the subgroup of lattice characters trivial on the span of a labelled ray family with
multiplicative characters of the quotient lattice.
-/

public noncomputable section

open Multiplicative

namespace QPainleve.CharacterTorus

variable {N : Type*} [AddCommGroup N] {I : Type*} [Fintype I] (v : I → N)
    {R G : Type*} [CommGroup R] [Group G] (e : G ≃* (Multiplicative N →* R))
    (S : Subgroup G) (h : ∀ g, g ∈ S ↔ ∀ i, e g (ofAdd (v i)) = 1)

local notation "Q" => N ⧸ LinearMap.range (Fintype.linearCombination ℤ v)

/-- Identify the subgroup fixing all labelled coordinates with the character
group of the quotient. The parametrization of the ambient group may itself
come from duality. -/
def stabilizerEquiv : S ≃* (Multiplicative Q →* R) := by
  let a := centerAlignmentEquiv v (fun _ ↦ (1 : R)) (fun _ ↦ 1) 1 (by simp)
  let u : S ≃ {z : Multiplicative N →* R // ∀ i, 1 * z (ofAdd (v i)) = 1} :=
    Equiv.subtypeEquiv e.toEquiv fun g ↦ by simpa only [one_mul] using! h g
  refine ⟨u.trans a, ?_⟩
  intro g g'
  apply MonoidHom.ext
  intro x
  obtain ⟨n, hn⟩ := Submodule.mkQ_surjective (Fintype.linearCombination ℤ v).range x.toAdd
  have hx : x = ofAdd (Submodule.Quotient.mk n : Q) := congrArg ofAdd hn.symm
  rw [hx, mul_apply]
  simp [a, u]

@[simp] theorem stabilizerEquiv_apply (g : S) (n : N) :
    stabilizerEquiv v e S h g (ofAdd (Submodule.Quotient.mk n : Q)) = e g.val (ofAdd n) := by
  simp [stabilizerEquiv]

/-- Every character of the quotient gives a unique translation. -/
@[simp] theorem stabilizerEquiv_symm_apply (χ : Multiplicative Q →* R) (n : N) :
    e ((stabilizerEquiv v e S h).symm χ).val (ofAdd n) =
      χ (ofAdd (Submodule.Quotient.mk n : Q)) := by
  rw [← stabilizerEquiv_apply v e S h, MulEquiv.apply_symm_apply]

end QPainleve.CharacterTorus
