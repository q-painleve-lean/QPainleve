/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Variation.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability

/-! # The stability test after a change of zero steps -/

public section

open LinearMap Module

namespace Submodule

variable {ι Λ K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    {P Q : ι → Submodule K M} {A : Λ → Module.End K M}

/-- Both defects of the diagonal are finite on every nonzero proper
invariant subspace. This condition makes no sign assertion. -/
def HasFiniteDiagonalDefects (A : Λ → Module.End K M) (P : ι → Submodule K M) : Prop :=
  ∀ S : Submodule K M, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (A l).invtSubmodule) →
    FiniteDimensional K (ker (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ)) ∧
    FiniteDimensional K ((∀ i, S ⧸ (P i).comap S.subtype) ⧸
      LinearMap.range (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ))

theorem hasFiniteDiagonalDefects_iff :
    HasFiniteDiagonalDefects A P ↔
      ∀ S : Submodule K M, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (A l).invtSubmodule) →
        FiniteDimensional K (ker (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ)) ∧
        FiniteDimensional K ((∀ i, S ⧸ (P i).comap S.subtype) ⧸
          LinearMap.range (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ)) := by rfl

/-- Stable inputs satisfy the finiteness hypothesis for computing changes. -/
theorem IsIndexStable.finiteDefects (h : IsIndexStable A P) : HasFiniteDiagonalDefects A P := by
  intro S hb ht hs
  obtain ⟨hk, hc, -⟩ := isIndexStable_iff.mp h S hb ht hs
  exact ⟨hk, hc⟩

variable (h : ∀ i, (P i).Commensurable (Q i))

include h

/-- Finiteness of the two defects is preserved under finite changes of
the steps, even when the changed steps are unstable. -/
theorem hasFiniteDiagonalDefects_iff_of_commensurable [Finite ι] :
    HasFiniteDiagonalDefects A P ↔ HasFiniteDiagonalDefects A Q := by
  unfold HasFiniteDiagonalDefects
  refine forall_congr' fun S ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ ?_
  have he (i) := (h i).comap S.subtype
  exact and_congr (finite_ker_pi_mkQ_iff_of_commensurable he)
    (finite_cokernel_pi_mkQ_iff_of_commensurable he)

variable [Fintype ι]

/-- On any submodule with finite defects the index changes by the sum of
the relative dimensions of the intersections with the new and old steps. -/
theorem diagonalIndex_eq_add_sum_lengthIndex (S : Submodule K M)
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ))]
    [FiniteDimensional K ((∀ i, S ⧸ (P i).comap S.subtype) ⧸
      LinearMap.range (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ))] :
    diagonalIndex Q S = diagonalIndex P S + ∑ i, lengthIndex (S ⊓ Q i) (S ⊓ P i) := by
  rw [diagonalIndex_def, diagonalIndex_def,
    index_pi_mkQ_eq_add_sum_lengthIndex (fun i ↦ (h i).comap S.subtype)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← lengthIndex_map S.subtype_injective, map_comap_subtype, map_comap_subtype]

/-- From an input with finite defects, test the output entirely by the old indices and
finite changes of the induced steps. No condition on intermediate steps
or on the total index is required. -/
theorem HasFiniteDiagonalDefects.isIndexStable_iff (hp : HasFiniteDiagonalDefects A P) :
    IsIndexStable A Q ↔
      ∀ S : Submodule K M, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (A l).invtSubmodule) →
        diagonalIndex P S + ∑ i, lengthIndex (S ⊓ Q i) (S ⊓ P i) ≤ 0 := by
  rw [Submodule.isIndexStable_iff]
  refine forall_congr' fun S ↦ forall_congr' fun hb ↦ forall_congr' fun ht ↦
    forall_congr' fun hs ↦ ?_
  obtain ⟨hk, hc⟩ := hp S hb ht hs
  obtain ⟨hk', hc'⟩ := (hasFiniteDiagonalDefects_iff_of_commensurable h).mp hp S hb ht hs
  rw [and_iff_right hk', and_iff_right hc', diagonalIndex_eq_add_sum_lengthIndex h]

end Submodule
