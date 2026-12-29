/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.HomologyRank
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Comparison.Diagonal
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank

/-!
# Initial diagonal rank from the comparison triangle

The kernel has the same rank as the supporting cohomology of global
sections after an arbitrary commutative extension of the ground ring.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory LinearMap TensorProduct

namespace DerivedCategory

universe u v w

section Comparison

variable {ι : Type*} [Finite ι] {R : Type u} [CommRing R] {d : ℤ}
    [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {Γ W : DerivedCategory (ModuleCat.{v} R)}
    {M : ι → DerivedCategory (ModuleCat.{v} R)} {ρ : ∀ i, M i ⟶ W}
    {α : Γ ⟶ (⨁ M) ⊞ W} {Δ : (⨁ M) ⊞ W ⟶ ⨁ fun _ : ι ↦ W}
    {δ : (⨁ fun _ : ι ↦ W) ⟶ Γ⟦(1 : ℤ)⟧}
    (hT : Triangle.mk α Δ δ ∈ distTriang _)
    (hl : biprod.inl ≫ Δ = biproduct.map ρ)
    (hr : ∀ i, biprod.inr ≫ Δ ≫ biproduct.π _ i = -𝟙 W)
    (hΓ : flatInDegree R d Γ) (hρ : ∀ i, (flatInDegree R d).trW (ρ i))
    (S : Type*) [CommRing S] [Algebra R S]

local notation "H" => homologyFunctor (ModuleCat R) d

include hT hl hr hΓ hρ in
/-- Surjectivity of the recomputed quotient diagonal and the rank of
its kernel after any commutative base change of a comparison triangle. -/
theorem hasDiagonalRank_of_comparison {s : ℕ} (hΓr : homologyFiniteProjectiveOfRank R d s Γ) :
    Submodule.HasDiagonalRank (fun i ↦ LinearMap.range (((H).map (ρ i)).hom.baseChange S)) s := by
  simp only [range_baseChange]
  let P := fun i ↦ LinearMap.range ((H).map (ρ i)).hom
  have h := isPure_projection_and_exact_quotientDiagonal_of_comparison hT hl hr hΓ hρ
  have hs := Submodule.surjective_pi_mkQ_baseChange S P h.2.2.1
  obtain ⟨hf, hp, hrk⟩ := homologyFiniteProjectiveOfRank_iff.mp hΓr
  have hk : ker (LinearMap.pi fun i ↦ ((P i).baseChange S).mkQ) =
      ⨅ i, (P i).baseChange S := by
    rw [ker_pi, iInf_congr fun i ↦ Submodule.ker_mkQ ((P i).baseChange S)]
  let F := diagonalKernelEquiv hT hl hr hΓ hρ S ≪≫ₗ LinearEquiv.ofEq _ _ hk
  refine ⟨hs, Module.Finite.equiv F, Module.Projective.of_equiv F, fun x ↦ ?_⟩
  rw [← Module.rankAtStalk_eq_of_equiv F, Module.rankAtStalk_baseChange, hrk]

end Comparison

end DerivedCategory
