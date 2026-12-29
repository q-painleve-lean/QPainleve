/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Flat
public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.FiniteFlat
import QPainleve.AlgebraicGeometry.Modules.Flat.Geometric

/-! # Geometric tests for the diagonal obstruction -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*} [Finite I] (U : I → Subobject M)

local notation "Δ" => quotientDiagonal U

/-- For flat principal parts and a finitely presented obstruction, the
geometric intersection test detects flatness of the obstruction. The test
compares images and imposes no injectivity on the pulled intersection. -/
theorem isFlatOver_cokernel_quotientDiagonal_iff_geometric
    [(cokernel (Δ)).IsFinitePresentation]
    (hf : IsFlatOver (∏ᶜ fun i ↦ cokernel (U i).arrow) (𝟙 Y)) :
    IsFlatOver (cokernel (Δ)) (𝟙 Y) ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
        pulled x (⨅ i, U i) = ⨅ i, pulled x (U i) := by
  refine ⟨fun hc _ _ _ x ↦ pulled_iInf_of_flat_cokernel_quotientDiagonal U x
    (fun _ ↦ isFlatOver_id_iff.mp hc _), fun h ↦ ?_⟩
  have hs := TauCeti.kernelSequence_shortExact (cokernel.π (Δ))
  have := hs.epi_g
  have : (ShortComplex.kernelSequence (cokernel.π (Δ))).X₃.IsFinitePresentation :=
    show (cokernel (Δ)).IsFinitePresentation by infer_instance
  exact hs.exact.isFlatOver_X₃_of_mono_geometric hf fun K _ _ x ↦
    (pulled_iInf_eq_iff_mono_pullback_image_ι U x).mp (h K x)

/-- A flat, finite type obstruction is a bundle of rank k exactly
when all geometric diagonals have cokernel rank k. -/
theorem isVectorBundleOfRank_cokernel_quotientDiagonal_iff_geometric
    [(cokernel (quotientDiagonal U)).IsQuasicoherent]
    [(cokernel (quotientDiagonal U)).IsFiniteType]
    (hc : IsFlatOver (cokernel (quotientDiagonal U)) (𝟙 Y)) (k : ℕ) :
    isVectorBundleOfRank Y k (cokernel (quotientDiagonal U)) ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
        isVectorBundleOfRank (Spec (.of K)) k
          (cokernel (quotientDiagonal (fun i ↦ pulled x (U i)))) := by
  constructor
  · intro hk K _ _ x
    exact (isVectorBundleOfRank _ k).prop_of_iso (pulledDiagonalCokernelIso U x)
      (isVectorBundleOfRank_pullback x hk)
  intro h
  exact isVectorBundleOfRank_of_flat_of_geometric hc fun K _ _ x ↦
    (isVectorBundleOfRank _ k).prop_of_iso (pulledDiagonalCokernelIso U x).symm (h K x)

end AlgebraicGeometry.Scheme.Modules
