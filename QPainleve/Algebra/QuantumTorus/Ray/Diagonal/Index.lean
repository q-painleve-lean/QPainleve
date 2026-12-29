/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability
public import QPainleve.Algebra.Module.Filtration.Diagonal.Index
import QPainleve.Algebra.Module.Filtration.Grade.Lattice

/-!
# Diagonal indices of torus submodules

A finite intersection at one cut suffices for all invariant submodules and
their quotients, at every cut. The numerical stability test can therefore
be used without a separate finiteness hypothesis on the submodules.
-/

public section

open Module Submodule LinearMap

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [Field R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {F : ι → ℤ → Submodule R M} {S : Submodule R M}
    (heq : ∀ i, IsRayEquivariant a (v i) (F i))
    (hs : ∀ l, S ∈ (a l).invtSubmodule)

variable (ha : ∀ i, Antitone (F i)) (he : ∀ i, (⨆ n, F i n) = ⊤)
    (hf : ∀ i, Module.Finite R ((F i 0).Subquotient (F i 1)))
    (hinj : Function.Injective v) (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    {b : ι → ℤ} (hb : Module.Finite R (intersectionStep F b))

include heq ha he hf hinj hprim hb

include hs in
/-- Moving a bound by one subtracts the dimension of the initial grade on
the submodule at that ray. This formula includes arbitrary signed moves. -/
theorem diagonalIndex_of_rayEquivariant [Fintype ι] (c : ι → ℤ) :
    diagonalIndex (fun i ↦ F i (c i)) S = diagonalIndex (fun i ↦ F i (b i)) S -
      ∑ i, (c i - b i) *
        (finrank R (((F i 0).comap S.subtype).Subquotient ((F i 1).comap S.subtype)) : ℤ) := by
  let G i n := (F i n).comap S.subtype
  obtain ⟨hk, hq⟩ := finite_defects_comap_of_rayEquivariant
    heq hs ha he (fun _ ↦ inferInstance) hinj hprim (b := b) inferInstance b
  rw [ker_filtrationDiagonal] at hk
  have hg (i) (n) := nonempty_gradeEquiv_of_lattice_shifts (F := G i)
    (fun m ↦ (exists_ray_shift_on_submodule heq hs m).imp fun _ h ↦ h i) (hprim i) n
  rw [diagonalIndex_def, diagonalIndex_def, ← filtrationDiagonal_def G, ← filtrationDiagonal_def G]
  refine index_filtrationDiagonal_weighted (F := G)
    (fun i _ _ h ↦ comap_mono (ha i h)) ?_ ?_ hk hq c
  · intro i n
    obtain ⟨e⟩ := hg i n
    have := Subquotient.isNoetherian_comap (F i 0) (F i 1) S.subtype
    exact Module.Finite.of_surjective e.toLinearMap e.surjective
  · intro i n
    obtain ⟨e⟩ := hg i n
    exact e.finrank_eq.symm

include hs in
/-- The diagonal on the quotient by an invariant submodule also has finite
defects. Its index is the ambient index minus the submodule index. -/
theorem finite_defects_and_index_map_of_rayEquivariant [Finite ι] (c : ι → ℤ) :
    let D := LinearMap.pi fun i ↦ ((F i (c i)).map S.mkQ).mkQ
    Module.Finite R (ker D) ∧
      Module.Finite R ((∀ i, (M ⧸ S) ⧸ (F i (c i)).map S.mkQ) ⧸ LinearMap.range D) ∧
      D.index = (filtrationDiagonal F c).index - diagonalIndex (fun i ↦ F i (c i)) S := by
  have hk := isNoetherian_ker_filtrationDiagonal_of_rayEquivariant
    heq ha (fun _ ↦ inferInstance) hprim (b := b) inferInstance c
  have hq := finite_cokernel_filtrationDiagonal_of_rayEquivariant heq ha he
    (fun i ↦ inferInstance) hinj hprim c
  obtain ⟨hl, hc⟩ := finite_defects_comap_of_rayEquivariant
    heq hs ha he (fun _ ↦ inferInstance) hinj hprim (b := b) inferInstance c
  rw [filtrationDiagonal_def] at hk hq hl hc ⊢
  let P i := F i (c i)
  have he' := LinearMap.exact_subtype_mkQ S
  have hr := (finite_cokernel_iff_finite_kernel_pi_mkQ P he' S.mkQ_surjective).mp hc
  have ht := finiteDimensional_coker_pi_mkQ_map P S.mkQ_surjective
  refine ⟨hr, ht, ?_⟩
  rw [index_pi_mkQ_of_exact P he' S.injective_subtype S.mkQ_surjective,
    diagonalIndex_def, add_sub_cancel_left]

/-- For a torus action with finite initial grades and one finite intersection,
stability is equivalent to its numerical test on nonzero proper submodules. -/
theorem isIndexStable_iff_of_rayEquivariant [Finite ι] (c : ι → ℤ) :
    IsIndexStable (fun l ↦ a l) (fun i ↦ F i (c i)) ↔
      ∀ S : Submodule R M, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (a l).invtSubmodule) →
        diagonalIndex (fun i ↦ F i (c i)) S ≤ 0 := by
  rw [isIndexStable_iff]
  refine ⟨fun h S h₀ h₁ hs ↦ (h S h₀ h₁ hs).2.2, fun h S h₀ h₁ hs ↦ ?_⟩
  obtain ⟨hk, hq⟩ := finite_defects_comap_of_rayEquivariant
    heq hs ha he (fun _ ↦ inferInstance) hinj hprim (b := b) inferInstance c
  rw [filtrationDiagonal_def] at hk hq
  exact ⟨hk, hq, h S h₀ h₁ hs⟩

end QPainleve.IntegralTorus
