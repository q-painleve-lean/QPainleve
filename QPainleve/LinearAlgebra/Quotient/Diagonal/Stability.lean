/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Image
import TauCeti.Algebra.Module.LinearMap.Index

/-!
# Stability for the index of the induced diagonal

An invariant subspace carries the intersections with the given steps.
Finiteness is included in the stability test so that a totalized finrank
of an infinite dimensional space cannot certify stability.
-/

public section

open LinearMap Module Function

namespace Submodule

section DivisionRing

variable {ι Λ K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]

/-- The diagonal index is defined and nonpositive on all nonzero proper
subspaces invariant under the operators. For toric modules use the family
of zero steps indexed by the distinct rays. -/
def IsIndexStable (A : Λ → Module.End K M) (P : ι → Submodule K M) : Prop :=
  ∀ S : Submodule K M, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (A l).invtSubmodule) →
    FiniteDimensional K (ker (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ)) ∧
    FiniteDimensional K ((∀ i, S ⧸ (P i).comap S.subtype) ⧸
      LinearMap.range (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ)) ∧
    diagonalIndex P S ≤ 0

variable {A : Λ → Module.End K M} {P : ι → Submodule K M}

theorem isIndexStable_iff :
    IsIndexStable A P ↔
    ∀ S : Submodule K M, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (A l).invtSubmodule) →
      FiniteDimensional K (ker (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ)) ∧
      FiniteDimensional K ((∀ i, S ⧸ (P i).comap S.subtype) ⧸
        LinearMap.range (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ)) ∧
      diagonalIndex P S ≤ 0 := by rfl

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

/-- Finiteness for the ambient diagonal extends the proper-subspace
condition to every invariant subspace, including the two endpoints. -/
theorem HasFiniteDiagonalDefects.finite_of_invariant (hf : HasFiniteDiagonalDefects A P)
    [Module.Finite K (ker (LinearMap.pi fun i ↦ (P i).mkQ))]
    [Module.Finite K ((∀ i, M ⧸ P i) ⧸ range (LinearMap.pi fun i ↦ (P i).mkQ))]
    (S : Submodule K M) (hv : ∀ l, S ∈ (A l).invtSubmodule) :
    Module.Finite K (ker (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ)) ∧
      Module.Finite K ((∀ i, S ⧸ (P i).comap S.subtype) ⧸
        range (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ)) := by
  by_cases hb : S = ⊥
  · subst S
    exact ⟨inferInstance, inferInstance⟩
  by_cases ht : S = ⊤
  · subst S
    exact (finite_iff_and_index_pi_mkQ_of_equiv P topEquiv
      (Q := fun i ↦ (P i).comap (⊤ : Submodule K M).subtype) (fun _ ↦ rfl)).1.mpr
        ⟨inferInstance, inferInstance⟩
  exact hasFiniteDiagonalDefects_iff.mp hf S hb ht hv

/-- The inequality extends to the zero subspace. -/
theorem IsIndexStable.nonpos (hp : IsIndexStable A P) {S : Submodule K M}
    (ht : S ≠ ⊤) (hs : ∀ l, S ∈ (A l).invtSubmodule) : diagonalIndex P S ≤ 0 := by
  by_cases hb : S = ⊥
  · rw [hb, diagonalIndex_bot]
  exact (hp S hb ht hs).2.2

end DivisionRing

variable {ι Λ K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

variable {A : Λ → Module.End K M} {B : Λ → Module.End K N}
    {P : ι → Submodule K M} {Q : ι → Submodule K N}

/-- Stability can equally be tested on nonzero proper quotients. The
quotient uses the images of the steps. Its cokernel is automatically
finite and one only has to check finiteness of the intersection.
For ambient index one the bound says that every such quotient has
strictly positive index. -/
theorem isIndexStable_iff_quotient
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ (P i)))]
    [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ mkQ (P i)))] :
    IsIndexStable A P ↔
      ∀ S : Submodule K M, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (A l).invtSubmodule) →
        FiniteDimensional K (ker (LinearMap.pi fun i ↦ ((P i).map S.mkQ).mkQ)) ∧
        (LinearMap.pi fun i ↦ (P i).mkQ).index ≤
          (LinearMap.pi fun i ↦ ((P i).map S.mkQ).mkQ).index := by
  rw [isIndexStable_iff]
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  have he := LinearMap.exact_subtype_mkQ S
  have ht := finite_cokernel_iff_finite_kernel_pi_mkQ P he S.mkQ_surjective
  constructor
  · rintro ⟨hl, hc, hp⟩
    have := ht.mp hc
    have hr := finiteDimensional_coker_pi_mkQ_map P S.mkQ_surjective
    refine ⟨this, ?_⟩
    rw [index_pi_mkQ_of_exact P he S.injective_subtype S.mkQ_surjective]
    exact add_le_of_nonpos_left (by rwa [← diagonalIndex_def])
  · rintro ⟨hr, hq⟩
    obtain ⟨hl, hc, ht'⟩ := finite_pi_mkQ_of_exact P he S.injective_subtype S.mkQ_surjective
    rw [index_pi_mkQ_of_exact P he S.injective_subtype S.mkQ_surjective,
      add_le_iff_nonpos_left, ← diagonalIndex_def] at hq
    exact ⟨hl, hc, hq⟩

namespace IsIndexStable

variable [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ mkQ (P i)))]
    (hp : IsIndexStable A P) (hq : IsIndexStable B Q)
    (hi : 0 < (LinearMap.pi fun i ↦ mkQ (P i)).index)
    {f : M →ₗ[K] N} (hf : f ≠ 0) (hc : ∀ l, f ∘ₗ A l = B l ∘ₗ f)
    (hm : ∀ i, (P i).map f ≤ Q i)
include hp hq hi hf hc hm

omit hq in
private theorem kernel_nonpos_and_defect
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦
      mkQ ((Q i).comap (LinearMap.range f).subtype)))] :
    diagonalIndex P (ker f) ≤ 0 ∧ ∃ n : ℕ,
      diagonalIndex P (ker f) + diagonalIndex Q (LinearMap.range f) =
        (LinearMap.pi fun i ↦ mkQ (P i)).index + n ∧ (n = 0 ↔ f.IsStrict P Q) := by
  have := Module.finite_of_finrank_pos (finrank_ker_pos_of_index_pos hi)
  have := finite_image_defect P Q f hm
  exact ⟨hp.nonpos (mt ker_eq_top.mp hf) (fun l ↦
    LinearMap.ker_le_comap_ker_of_apply_eq (LinearMap.congr_fun (hc l))),
    _, diagonalIndex_ker_add_range P Q f hm, finrank_image_defect_eq_zero_iff P Q f hm⟩

/-- A nonzero intertwiner preserving the steps is onto if the source
has positive index. Stability supplies finiteness on a proper image. -/
theorem surjective : Surjective f := by
  rw [← range_eq_top]
  by_contra ht
  obtain ⟨hr, _, hn⟩ := hq (LinearMap.range f) (mt range_eq_bot.mp hf) ht fun l ↦
    LinearMap.range_le_comap_range_of_apply_eq (LinearMap.congr_fun (hc l))
  obtain ⟨hk, n, hd, _⟩ := hp.kernel_nonpos_and_defect hi hf hc hm
  omega

variable (he : (LinearMap.pi fun i ↦ mkQ (P i)).index =
    (LinearMap.pi fun i ↦ mkQ (Q i)).index)
include he

private theorem map_eq_and_index :
    (∀ i, (P i).map f = Q i) ∧ diagonalIndex P (ker f) = 0 := by
  have hs := hp.surjective hq hi hf hc hm
  have := Module.finite_of_finrank_pos (finrank_ker_pos_of_index_pos (hi.trans_eq he))
  have := finiteDimensional_ker_pi_mkQ_comap Q (LinearMap.range f).injective_subtype
  obtain ⟨hk, n, hd, hn⟩ := hp.kernel_nonpos_and_defect hi hf hc hm
  rw [range_eq_top.mpr hs, diagonalIndex_top, ← he] at hd
  exact ⟨(hn.mp (by omega)).map_eq_of_surjective hs, by omega⟩

/-- At equal positive indices every step maps onto the corresponding target step. -/
theorem map_eq (i : ι) : (P i).map f = Q i :=
  (hp.map_eq_and_index hq hi hf hc hm he).1 i

/-- At equal positive indices the kernel has index zero. -/
theorem diagonalIndex_ker_eq_zero : diagonalIndex P (ker f) = 0 :=
  (hp.map_eq_and_index hq hi hf hc hm he).2

end IsIndexStable

end Submodule
