/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Gluing
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability

/-!
# Index stability and saturation of local subspaces

On a submodule `S` of the common module, the induced steps are the
intersections with `S`. For injective restrictions, replacing smaller
steps by these intersections raises the gluing index by the dimension
of the product of the missing quotients. The ambient spaces and the
family can be infinite.

At index one this gives a test for stability using all proper subdiagrams
with finite obstruction space. It concerns the common space and the
initial local spaces only. Vertices between marked steps are separate data.
-/

public section

open LinearMap Module Function

namespace Submodule

variable {ι Λ K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    {A : Λ → End K W} {P : ι → Submodule K W}

section

variable {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
    {q : ∀ i, N i →ₗ[K] W}

local notation "G" S:arg => gluingDifference (fun i ↦ LinearMap.submoduleComap (q i) S)

/-- For monic restrictions, index stability can be checked by pulling
each local module back over the invariant subspace and testing gluing.
Both finiteness conditions are part of the test. -/
theorem isIndexStable_iff_gluingDifference (hq : ∀ i, Injective (q i)) :
    IsIndexStable A (fun i ↦ LinearMap.range (q i)) ↔
      ∀ S : Submodule K W, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (A l).invtSubmodule) →
        Module.Finite K (ker (G S)) ∧ Module.Finite K ((ι → S) ⧸ LinearMap.range (G S)) ∧
          (G S).index ≤ 0 := by
  rw [isIndexStable_iff]
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  have hp (i : ι) : Injective ((q i).submoduleComap S) :=
    injective_restrict (hq i) (fun _ hx ↦ hx)
  rw [Module.Finite.equiv_iff (kerGluingDifferenceEquiv _ hp),
    Module.Finite.equiv_iff (cokernelGluingDifferenceEquiv _),
    index_gluingDifference_of_injective _ hp, diagonalIndex_def]
  let test (Q : ι → Submodule K S) :=
    Module.Finite K (ker (LinearMap.pi fun i ↦ (Q i).mkQ)) ∧
    Module.Finite K ((∀ i, S ⧸ Q i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (Q i).mkQ)) ∧
      (LinearMap.pi fun i ↦ (Q i).mkQ).index ≤ 0
  exact iff_of_eq (congrArg test (funext fun i ↦ ((q i).range_submoduleComap S).symm))

end

variable {V : Type*} [AddCommGroup V] [Module K V]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {f : V →ₗ[K] W} {p : ∀ i, M i →ₗ[K] V}

local notation "L" => (fun i ↦ Submodule.comap f (P i))
local notation "I" => (LinearMap.pi fun i ↦
  mkQ (Submodule.comap (Submodule.subtype (LinearMap.range f)) (P i)))

section

variable (hf : Injective f)
    (h : (fun i ↦ LinearMap.range (p i)) ≤ (fun i ↦ (P i).comap f))
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦
      mkQ ((P i).comap (LinearMap.range f).subtype)))]
    [FiniteDimensional K ((ι → V) ⧸ LinearMap.range (gluingDifference p))]

include hf h

local notation "D" => (LinearMap.pi fun i ↦ mkQ (LinearMap.range (p i)))

private theorem diagonalIndex_range_comparison :
    diagonalIndex P (LinearMap.range f) = (D).index +
      finrank K (∀ i, ((P i).comap f).Subquotient (LinearMap.range (p i))) ∧
    (diagonalIndex P (LinearMap.range f) = (D).index ↔ (fun i ↦ LinearMap.range (p i)) = L) := by
  have : FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ ((P i).comap f))) :=
    finiteDimensional_ker_pi_mkQ_comap (fun i ↦ (P i).comap (LinearMap.range f).subtype)
      (f := f.rangeRestrict) ((LinearMap.injective_rangeRestrict_iff f).mpr hf)
  have := (Module.Finite.equiv_iff (cokernelGluingDifferenceEquiv p)).mp inferInstance
  have he : diagonalIndex P (LinearMap.range f) =
      (LinearMap.pi fun i ↦ ((P i).comap f).mkQ).index := by
    rw [diagonalIndex_def]
    exact (index_pi_mkQ_comap_equiv _ (LinearEquiv.ofInjective f hf)).symm
  rw [he]
  exact ⟨Subquotient.index_pi_mkQ_eq_add_finrank h, Subquotient.index_pi_mkQ_eq_iff h⟩

/-- Enlarging local images to the induced steps costs the product of the
missing quotients. The local kernels contribute with the opposite sign. -/
theorem diagonalIndex_range_add_finrank_ker
    [FiniteDimensional K (ker (gluingDifference p))] :
    diagonalIndex P (LinearMap.range f) + finrank K (∀ i, ker (p i)) =
      (gluingDifference p).index +
        finrank K (∀ i, ((P i).comap f).Subquotient (LinearMap.range (p i))) := by
  rw [(diagonalIndex_range_comparison hf h).1,
    index_gluingDifference_eq_add_finrank_ker, add_right_comm]

/-- For monic restrictions saturation can only increase the index. Equality
forces the local images to be precisely the full inverse images. -/
theorem index_gluingDifference_le_diagonalIndex_range (hp : ∀ i, Injective (p i)) :
    (gluingDifference p).index ≤ diagonalIndex P (LinearMap.range f) ∧
      (diagonalIndex P (LinearMap.range f) = (gluingDifference p).index ↔
        (fun i ↦ LinearMap.range (p i)) = L) := by
  obtain ⟨he, hiff⟩ := diagonalIndex_range_comparison hf h
  rw [index_gluingDifference_of_injective p hp]
  refine ⟨?_, hiff⟩
  rw [he]
  exact le_add_of_nonneg_right (Int.natCast_nonneg _)

end

namespace IsIndexStable

variable (hs : IsIndexStable A P) (hf : Injective f)
    (hinv : ∀ l, LinearMap.range f ∈ (A l).invtSubmodule)
    (h : (fun i ↦ LinearMap.range (p i)) ≤ (fun i ↦ (P i).comap f))
    (hp : ∀ i, Injective (p i))
    [FiniteDimensional K ((ι → V) ⧸ LinearMap.range (gluingDifference p))]

include hs hf hinv h hp

/-- Stability bounds the gluing index of every subdiagram over a proper
invariant subspace, even if its local images are smaller than the intersections. -/
theorem index_gluingDifference_nonpos (ht : ¬ Surjective f) :
    (gluingDifference p).index ≤ 0 := by
  have ht' := mt range_eq_top.mp ht
  have : FiniteDimensional K (ker I) := by
    by_cases hz : LinearMap.range f = ⊥
    · have : Subsingleton (LinearMap.range f) := by rw [hz]; infer_instance
      infer_instance
    exact (isIndexStable_iff.mp hs _ hz ht' hinv).1
  exact (index_gluingDifference_le_diagonalIndex_range hf h hp).1.trans (hs.nonpos ht' hinv)

/-- In a stable family of index one, positive gluing index is possible
exactly for a subdiagram with full common space and every base step full.
The ambient cokernel is unrestricted. -/
theorem index_gluingDifference_pos_iff
    (hi : (LinearMap.pi fun i ↦ (P i).mkQ).index = 1) :
    0 < (gluingDifference p).index ↔
      Surjective f ∧ (fun i ↦ LinearMap.range (p i)) = L := by
  by_cases ht : Surjective f
  · have := Module.finite_of_finrank_pos (finrank_ker_pos_of_index_pos
      (show 0 < (LinearMap.pi fun i ↦ (P i).mkQ).index by omega))
    have := finiteDimensional_ker_pi_mkQ_comap P (LinearMap.range f).injective_subtype
    obtain ⟨hl, he⟩ := index_gluingDifference_le_diagonalIndex_range hf h hp
    rw [range_eq_top.mpr ht, diagonalIndex_top, hi] at hl he
    rw [and_iff_right ht, ← he]
    omega
  · exact iff_of_false (not_lt.mpr (hs.index_gluingDifference_nonpos hf hinv h hp ht))
      (fun hh ↦ ht hh.1)

end IsIndexStable

section Maps

variable {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
    {q : ∀ i, N i →ₗ[K] W} {m : ∀ i, M i →ₗ[K] N i}

/-- A componentwise injection into a stable diagram of index one has
positive gluing index precisely when it is bijective on the common space
and on every local space. Only the target restrictions must be known to
be injective. -/
theorem IsIndexStable.index_gluingDifference_pos_iff_bijective
    (hs : IsIndexStable A (fun i ↦ LinearMap.range (q i)))
    (hi : (gluingDifference q).index = 1) (hq : ∀ i, Injective (q i))
    (hf : Injective f) (hm : ∀ i, Injective (m i))
    (hinv : ∀ l, LinearMap.range f ∈ (A l).invtSubmodule)
    (hc : ∀ i, f ∘ₗ p i = q i ∘ₗ m i)
    [FiniteDimensional K ((ι → V) ⧸ LinearMap.range (gluingDifference p))] :
    0 < (gluingDifference p).index ↔ Bijective f ∧ ∀ i, Bijective (m i) := by
  have hp (i : ι) : Injective (p i) := by
    apply Injective.of_comp (f := f)
    change Injective (f ∘ₗ p i)
    rw [hc]
    exact (hq i).comp (hm i)
  have he (i : ι) : (LinearMap.range (p i)).map f = (LinearMap.range (m i)).map (q i) := by
    rw [← range_comp, hc, range_comp]
  have h : (fun i ↦ LinearMap.range (p i)) ≤
      (fun i ↦ (LinearMap.range (q i)).comap f) := fun i ↦
    map_le_iff_le_comap.mp ((he i).trans_le map_le_range)
  rw [index_gluingDifference_of_injective q hq] at hi
  rw [hs.index_gluingDifference_pos_iff hf hinv h hp hi, funext_iff]
  rw [show Bijective f ↔ Surjective f from and_iff_right hf]
  refine and_congr_right fun ht ↦ ?_
  apply forall_congr'
  intro i
  rw [← (map_injective_of_injective hf).eq_iff, he, map_comap_eq_of_surjective ht,
    ← map_top (q i), (map_injective_of_injective (hq i)).eq_iff, range_eq_top]
  exact ⟨fun h ↦ ⟨hm i, h⟩, fun h ↦ h.2⟩

local notation "G" T:arg S:arg h:arg =>
  gluingDifference (fun i ↦ LinearMap.restrict (q i) (p := T i) (q := S) (h i))

/-- At index one, stability tests all proper subdiagrams with finite
obstructions. Here proper means that at least one of the common or local
spaces is proper. Finiteness of obstructions on the induced diagrams
ensures that this test sees every nonzero proper invariant subspace. -/
theorem isIndexStable_iff_forall_restrict
    (hi : (gluingDifference q).index = 1) (hq : ∀ i, Injective (q i)) :
    IsIndexStable A (fun i ↦ LinearMap.range (q i)) ↔
      (∀ S : Submodule K W, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (A l).invtSubmodule) →
        Module.Finite K ((ι → S) ⧸ LinearMap.range
          (gluingDifference (fun i ↦ (q i).submoduleComap S)))) ∧
      ∀ (S : Submodule K W) (T : ∀ i, Submodule K (N i))
        (h : ∀ i, ∀ x ∈ T i, q i x ∈ S), (∀ l, S ∈ (A l).invtSubmodule) →
        (S ≠ ⊤ ∨ ∃ i, T i ≠ ⊤) → Module.Finite K ((ι → S) ⧸ LinearMap.range (G T S h)) →
          (G T S h).index ≤ 0 := by
  constructor
  · intro hs
    refine ⟨fun S hb ht hv ↦ ((isIndexStable_iff_gluingDifference hq).mp hs S hb ht hv).2.1, ?_⟩
    intro S T h hv ht hc
    have hu : ∀ l, LinearMap.range S.subtype ∈ (A l).invtSubmodule := by
      rwa [range_subtype]
    apply le_of_not_gt
    intro hpos
    obtain ⟨hb, hm⟩ := (hs.index_gluingDifference_pos_iff_bijective hi hq S.injective_subtype
      (fun i ↦ (T i).injective_subtype) hu (p := fun i ↦ (q i).restrict (h i))
      (fun i ↦ rfl)).mp hpos
    rcases ht with ht | ⟨i, ht⟩
    · exact ht (S.range_subtype.symm.trans (range_eq_top.mpr hb.2))
    · exact ht ((T i).range_subtype.symm.trans (range_eq_top.mpr (hm i).2))
  · rintro ⟨hc, ht⟩
    rw [isIndexStable_iff_gluingDifference hq]
    intro S hb hs hv
    have := Module.finite_of_finrank_pos (finrank_ker_pos_of_index_pos
      (show 0 < (gluingDifference q).index by omega))
    refine ⟨?_, hc S hb hs hv, ht S (fun i ↦ S.comap (q i)) (fun _ _ hx ↦ hx)
      hv (.inl hs) (hc S hb hs hv)⟩
    exact finiteDimensional_ker₁_of_finiteDimensional_ker₂
      (S.injective_subtype.prodMap (Injective.piMap fun i ↦ (S.comap (q i)).injective_subtype))
      (gluingDifference_comp_prodMap (q := q) (f := S.subtype)
        (m := fun i ↦ (S.comap (q i)).subtype)
        (p := fun i ↦ (q i).submoduleComap S) (fun _ ↦ rfl)).symm

end Maps

end Submodule
