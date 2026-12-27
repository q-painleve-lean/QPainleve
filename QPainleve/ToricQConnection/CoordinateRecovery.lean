/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.CokernelPoint
public import QPainleve.RingTheory.TensorProduct.LiftEquiv
import TauCeti.LinearAlgebra.Quotient.MapQ

/-! # Recovering the function field from the projected presentation -/

public section

open Function TensorProduct LinearMap

attribute [local instance low] Algebra.TensorProduct.rightAlgebra

namespace QPainleve.ToricQConnection

variable {K L A M N : Type*} [Field K] [Field L] [CommRing A] [Algebra K L] [Algebra K A]
    [AddCommMonoid M] [AddCommGroup N] [Module A M] [Module A N]

local notation "T" => L ⊗[K] A
local notation "V" => (L ⊗[K] A) ⊗[A] M
local notation "W" => (L ⊗[K] A) ⊗[A] N

/-- On the open torus the projected presentation is defined over the
smaller function field K. After extension to L it has the form ρ − yρe.
If the quotient of the spectral module by the projection direction is
nonzero and carries the given coordinates on generators, then those
coordinates cannot generate a proper extension of K. -/
theorem bijective_algebraMap_of_projected_pencil
    (p : A →ₐ[K] L) (hg : IntermediateField.adjoin K (Set.range p) = ⊤)
    (f : M →ₗ[A] N) [Module.Finite A (N ⧸ range f)]
    (ρ : V →ₗ[T] W) (hρ : Surjective ρ) (e : V ≃ₗ[T] V) (y : T)
    (hf : f.baseChange T = ρ - y • (ρ ∘ₗ e.toLinearMap))
    {Q : Type*} [AddCommMonoid Q] [Module T Q] [Nontrivial Q]
    (i : let D := e.symm.toLinearMap - y • LinearMap.id
         ((V ⧸ range D) ⧸ (ker ρ).map (range D).mkQ) ≃ₗ[T] Q)
    {s : Set A} (hs : Algebra.adjoin K s = ⊤)
    (h : ∀ a ∈ s, ∀ z : Q, (1 ⊗ₜ[K] a : T) • z = (p a ⊗ₜ[K] (1 : A)) • z) :
    Bijective (algebraMap K L) := by
  refine p.bijective_algebraMap_of_cokernel_annihilator f ?_ hg
  let D := e.symm.toLinearMap - y • LinearMap.id
  rw [hf, show ρ - y • (ρ ∘ₗ e.toLinearMap) = (ρ ∘ₗ D) ∘ₗ e.toLinearMap by
    ext x
    simp [D]]
  have he : (range D).map ρ = range ((ρ ∘ₗ D) ∘ₗ e.toLinearMap) := by
    rw [range_comp_of_range_eq_top _ e.range, range_comp]
  exact (p.ker_liftEquiv_eq_annihilator_of_smul hs h).trans
    ((Submodule.mapQEquivOfSurjective he hρ rfl).symm.trans i).annihilator_eq.symm

end QPainleve.ToricQConnection
