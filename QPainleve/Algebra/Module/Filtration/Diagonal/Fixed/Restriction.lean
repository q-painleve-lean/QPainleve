/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Subtype.Rank

/-! # The moving diagonal inside the fixed intersection -/

public section

open Module Function

namespace Submodule.HasDiagonalRank

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {p : ι → Prop}

local notation "I" => {i // p i}
local notation "J" => {i // ¬p i}

attribute [local instance] Submodule.extendedGroup

variable {l : ι → ℤ}

local notation "U" S:arg =>
  (⨅ i : I, Submodule.baseChange S (F (Subtype.val i) (l (Subtype.val i))))

/-- If the solution module stays embedded after base change, the diagonal
on the remaining rows inside the recomputed fixed kernel has the same
rank. Every further relaxation gives simultaneous lifts. -/
theorem baseChange_moving_of_fixed [Finite ι] {r : ℕ} {a : ι → ℤ}
    (H : HasDiagonalRank (fun i ↦ F i (a i)) r)
    (h₀ : ∀ i, p i → a i = l i)
    (S : Type*) [CommRing S] [Algebra R S]
    (hi : Injective ((⨅ i, F i (a i)).subtype.lTensor S)) :
    let G (i : J) := ((F i (a i)).baseChange S).comap (U S).subtype
    HasDiagonalRank G r ∧
      ∀ V : J → Submodule R M, (∀ i : J, F i (a i) ≤ V i) →
        Bijective (Subquotient.simultaneous (R := S) (M := ↥(U S))
          (fun i : J ↦ ((V i).baseChange S).comap (U S).subtype) G) := by
  intro G
  have he : U S = ⨅ i : I, (F i (a i)).baseChange S := by
    refine iInf_congr fun i ↦ ?_
    rw [h₀ i i.property]
  have hr : HasDiagonalRank G r := by
    unfold G
    rw [he]
    exact ((hasDiagonalRank_iff_subtype _ (fun i ↦ p i) _).mp (H.baseChange_of_injective S hi)).2.2
  refine ⟨hr, fun V hv ↦ ?_⟩
  have h (i : J) : G i ≤ ((V i).baseChange S).comap (U S).subtype :=
    comap_mono (baseChange_mono S (hv i))
  exact ⟨Subquotient.simultaneous_injective _ _,
    Subquotient.surjective_simultaneous_of_surjective_pi_mkQ _ _ h hr.surjective⟩

end Submodule.HasDiagonalRank
