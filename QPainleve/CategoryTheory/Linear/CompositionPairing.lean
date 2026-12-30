/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import TauCeti.Logic.Function.Basic

/-! # The trace pairing on a pair of composable morphisms -/

public noncomputable section

open CategoryTheory

namespace CategoryTheory.Linear

variable {C : Type*} [Category* C] [Preadditive C]
    {k : Type*} [CommSemiring k] [Linear k C]
  {E : Type*} [AddCommMonoid E] [Module k E] {P Q X Y : C}
    (τ : (P ⟶ Q) →ₗ[k] E)

/-- Pair `X ⟶ Q` with `P ⟶ X` by taking the trace of the composite. -/
def compPairing (X : C) : (X ⟶ Q) →ₗ[k] ((P ⟶ X) →ₗ[k] E) :=
  (comp (S := k) P X Q).flip.compr₂ₛₗ τ

@[simp] theorem compPairing_apply (f : X ⟶ Q) (g : P ⟶ X) :
    compPairing τ X f g = τ (g ≫ f) := by rfl

/-- Naturality in the middle object of the pairing. -/
@[simp] theorem compPairing_comp (u : X ⟶ Y) (f : Y ⟶ Q) :
    compPairing τ X (u ≫ f) = LinearMap.lcomp k E (rightComp k P u) (compPairing τ Y f) := by
  ext g
  exact congrArg τ (Category.assoc g u f).symm

/-- The composition pairing is bijective when both Hom modules vanish. -/
theorem bijective_compPairing_of_subsingleton (h₁ : Subsingleton (P ⟶ X))
    (h₂ : Subsingleton (X ⟶ Q)) : Function.Bijective (compPairing τ X) :=
  Function.bijective_of_subsingleton' _

/-- A retract inherits the trace duality of the larger object. -/
theorem bijective_compPairing_of_retract (r : Retract X Y)
    (h : Function.Bijective (compPairing τ Y)) : Function.Bijective (compPairing τ X) := by
  refine Function.bijective_of_retract (a := fun f ↦ r.r ≫ f) (c := fun f ↦ r.i ≫ f)
    (b := LinearMap.lcomp k E (rightComp k P r.r)) (d := LinearMap.lcomp k E (rightComp k P r.i))
    h (compPairing_comp τ r.r) (compPairing_comp τ r.i) (fun f ↦ by simp) ?_
  intro l
  ext g
  change l ((g ≫ r.i) ≫ r.r) = l g
  simp

/-- If every endomorphism of `P` is scalar and the trace is bijective, sending
`f : P ⟶ Q` to `g ↦ τ (g ≫ f)` identifies `P ⟶ Q` with the `E`-valued dual of `P ⟶ P`. -/
theorem bijective_compPairing_self_of_bijective
    (hτ : Function.Bijective τ) (hP : ∀ f : P ⟶ P, ∃ r : k, f = r • 𝟙 P) :
    Function.Bijective (compPairing τ P) := by
  constructor
  · intro f g h
    apply hτ.injective
    simpa using LinearMap.congr_fun h (𝟙 P)
  · intro l
    obtain ⟨f, hf⟩ := hτ.surjective (l (𝟙 P))
    refine ⟨f, LinearMap.ext fun g ↦ ?_⟩
    obtain ⟨r, rfl⟩ := hP g
    simp [hf]

end CategoryTheory.Linear
