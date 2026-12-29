/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Sequence
public import QPainleve.ToricQConnection.ComparisonDiagonal
import QPainleve.Algebra.Category.ModuleCat.QuotientDiagonal
import TauCeti.RingTheory.Flat.Pi

/-!
# The quotient diagonal from a derived gluing comparison

The projection to the common vertex identifies the supporting cohomology
of global sections with the kernel of the quotient diagonal. Flatness of
the local defects makes the presentation pure. We keep the original
projection throughout, so its scalar extension computes the new kernel
without any flatness condition on the base change.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory LinearMap TensorProduct

universe u v w

namespace QPainleve.ToricQConnection

variable {ι : Type*} [Finite ι] {R : Type u} [CommRing R] {d : ℤ}
    [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {Γ W : DerivedCategory (ModuleCat.{v} R)}
    {M : ι → DerivedCategory (ModuleCat.{v} R)} {ρ : ∀ i, M i ⟶ W}
    {α : Γ ⟶ (⨁ M) ⊞ W} {Δ : (⨁ M) ⊞ W ⟶ ⨁ fun _ : ι ↦ W}
    {δ : (⨁ fun _ : ι ↦ W) ⟶ Γ⟦(1 : ℤ)⟧}
    (hT : Triangle.mk α Δ δ ∈ distTriang _)
    (hl : biprod.inl ≫ Δ = biproduct.map ρ)
    (hr : ∀ i, biprod.inr ≫ Δ ≫ biproduct.π (fun _ : ι ↦ W) i = -𝟙 W)
    (hΓ : flatInDegree R d Γ) (hρ : ∀ i, (flatInDegree R d).trW (ρ i))

local notation "H" => homologyFunctor (ModuleCat R) d
local notation "P" i:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map (H) (ρ i)))
local notation "D" => LinearMap.pi fun i ↦ Submodule.mkQ (P i)
local notation "v₀" => ModuleCat.Hom.hom (CategoryTheory.Functor.map (H) (α ≫ biprod.snd))

include hT hl hr hΓ hρ in
/-- The diagonal is surjective, its kernel is the image of the projection
from global sections, and every local quotient is flat and the projection is pure. -/
theorem isPure_projection_and_exact_quotientDiagonal_of_comparison :
    (v₀).IsPure ∧ Function.Exact (v₀) (D) ∧ Function.Surjective (D) ∧
      ∀ i, Module.Flat R ((H).obj W ⧸ P i) := by
  obtain ⟨hw, hm, -⟩ := flatInDegree_torus_of_comparison hT hl hΓ hρ
  have := hw.flat_homology
  have hp (i : ι) := flatInDegree.isPure_homologyMap (hρ i)
    ((hm i).isZero_homology _ (by lia))
  have hq (i : ι) : Module.Flat R ((H).obj W ⧸ P i) :=
    (hp i).flat_of_exact (exact_map_mkQ_range _) (P i).mkQ_surjective
  have hs := (shortExact_quotientDiagonal_of_comparison hT hl hr hΓ hρ).choose_spec
  obtain ⟨he, ht⟩ :=
    ModuleCat.exact_pi_mkQ_of_shortExact_quotientDiagonal (fun i ↦ (H).map (ρ i)) hs
  exact ⟨isPure_of_exact_of_flat hs.moduleCat_injective_f he ht, he, ht, hq⟩

variable (S : Type*) [Ring S] [Algebra R S]

local notation "Dₛ" => LinearMap.pi fun i ↦ Submodule.mkQ (Submodule.baseChange S (P i))

/-- The diagonal kernel over the new base is canonically the scalar
extension of global sections in the supporting degree. -/
def diagonalKernelEquiv :
    S ⊗[R] (H).obj Γ ≃ₗ[S] ker (Dₛ) :=
  let h := isPure_projection_and_exact_quotientDiagonal_of_comparison hT hl hr hΓ hρ
  h.2.1.piMkQKerBaseChangeEquiv S h.2.2.1 h.1

@[simp] theorem coe_diagonalKernelEquiv_apply (x : S ⊗[R] (H).obj Γ) :
    (diagonalKernelEquiv hT hl hr hΓ hρ S x).val = (v₀).baseChange S x := by
  simp [diagonalKernelEquiv]

@[simp↓] theorem baseChange_diagonalKernelEquiv_symm (x : ker (Dₛ)) :
    (v₀).baseChange S ((diagonalKernelEquiv hT hl hr hΓ hρ S).symm x) = x.val := by
  simp [diagonalKernelEquiv]

end QPainleve.ToricQConnection
