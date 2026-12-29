/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Obstruction
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Presentation
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Obstruction

/-! # Universal intersections at cuts with nonzero obstruction

There is no need to choose compatible lower bounds. The kernel comparison
uses flatness of the obstruction. The rank calculation is local on the
base and can be tested after any change of base.
-/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*}

namespace Filtration

variable [Fintype I] {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))
    (he : ∀ i, ⨆ n, P i n = ⊤)

local notation "cut" c:arg => fun i ↦ P i (c i)

include ha hg he

/-- The image comparison at geometric points forces flat obstruction
and upgrades to the actual intersection on every test scheme, even
when the obstruction rank varies. -/
theorem HasLocalDiagonalIndex.universal_iInf_of_geometric
    (h : HasLocalDiagonalIndex P d e) (c : I → ℤ)
    (hp : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      pulled x (⨅ i, P i (c i)) = ⨅ i, pulled x (P i (c i))) :
    IsFlatOver (cokernel (quotientDiagonal (cut c))) (𝟙 Y) ∧
      PreservesIntersection (cut c) ∧
      ∀ {T : Scheme.{u}} (g : T ⟶ Y),
        Mono ((pullback g).map (⨅ i, P i (c i) : Subobject M).arrow) := by
  have := h.isFinitePresentation_cokernel ha hg c
  have hf : IsFlatOver (∏ᶜ fun i ↦ cokernel (P i (c i)).arrow) (𝟙 Y) :=
    (flatOver _).prop_product fun i ↦
      isFlatOver_cokernel_of_grade_rank (r := fun _ ↦ d i) (ha i) (he i)
        (c i) (fun n _ ↦ hg i n)
  have hc := (isFlatOver_cokernel_quotientDiagonal_iff_geometric (cut c) hf).mpr hp
  exact ⟨hc, preservesIntersection_of_flat_cokernel_quotientDiagonal _ hc, fun {T} g ↦
    mono_pullback_iInf_of_flat_cokernel_quotientDiagonal _ g (fun x ↦ isFlatOver_id_iff.mp hc _)
      (fun x ↦ isFlatOver_id_iff.mp hf _)⟩

/-- At fixed geometric obstruction rank the intersection is a bundle
of the predicted rank on every component. Only the image comparison
and the rank of the obstruction need to be tested at geometric points. -/
theorem HasLocalDiagonalIndex.universal_iInf_rank_of_geometric
    (h : HasLocalDiagonalIndex P d e) (c : I → ℤ) {k : ℕ}
    (hp : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      pulled x (⨅ i, P i (c i)) = ⨅ i, pulled x (P i (c i)))
    (hk : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      isVectorBundleOfRank (Spec (.of K)) k
        (cokernel (quotientDiagonal (fun i ↦ pulled x (P i (c i)))))) :
    PreservesIntersection (cut c) ∧
      (∀ {T : Scheme.{u}} (g : T ⟶ Y),
        Mono ((pullback g).map (⨅ i, P i (c i) : Subobject M).arrow)) ∧
      isVectorBundleOfRank Y (e - ∑ i, c i * (d i : ℤ) + (k : ℤ)).toNat
        (⨅ i, P i (c i) : Subobject M) := by
  have := h.isFinitePresentation_cokernel ha hg c
  obtain ⟨hc, hi, hm⟩ := h.universal_iInf_of_geometric ha hg he c hp
  refine ⟨hi, hm, ?_⟩
  exact h.rank_of_cokernel ha hg c
    ((isVectorBundleOfRank_cokernel_quotientDiagonal_iff_geometric _ hc k).mpr hk)

end Filtration
end AlgebraicGeometry.Scheme.Modules
