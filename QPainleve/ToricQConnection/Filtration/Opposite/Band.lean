/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.ToricQConnection.Filtration.Opposite.Sum
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed.Basic
import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Basic
import QPainleve.LinearAlgebra.Quotient.Prod.Basic

/-!
# Weighted bands through opposite cuts of a stable module

At an opposite pair of bounds with sum at most one, the fixed rows admit
simultaneous lifts. Widening the remaining rows therefore gives a surjective
diagonal with the rank predicted by the original index. Either fixed ray
may be absent.
-/

public section

open Function LinearMap Module Submodule

namespace QPainleve.IntegralTorus

/-- Spanning opposite cuts solve the simultaneous equations on any
subset of the two rows at these or weaker bounds. -/
theorem surjective_pi_mkQ_ite_top_of_sup_opposite_eq_top
    {ι N R M : Type*} [Neg N] [Ring R] [AddCommGroup M] [Module R M]
    {v : ι → N} {P : ι → ℤ → Submodule R M} {p : ι → Prop} [DecidablePred p]
    (hv : Injective v) (ha : ∀ i, Antitone (P i)) {u : N} {r s : ℤ} {l : ι → ℤ}
    (hb : ∀ i, p i → (v i = u ∧ l i ≤ r) ∨ (v i = -u ∧ l i ≤ s))
    (hsum : extend v P (fun _ ↦ ⊤) u r ⊔ extend v P (fun _ ↦ ⊤) (-u) s = ⊤) :
    Surjective (LinearMap.pi fun i ↦ (if p i then P i (l i) else ⊤).mkQ) := by
  let F := Function.extend v P (fun _ ↦ ⊤)
  have ht := (surjective_prod_mkQ_iff (F u r) (F (-u) s)).mpr hsum
  intro y
  choose z hz using fun i ↦ Submodule.Quotient.mk_surjective _ (y i)
  let Z := Function.extend v z (fun _ ↦ 0)
  obtain ⟨x, hx⟩ := ht (Submodule.Quotient.mk (Z u), Submodule.Quotient.mk (Z (-u)))
  have hr : x - Z u ∈ F u r := (Submodule.Quotient.eq _).mp (congrArg Prod.fst hx)
  have hs' : x - Z (-u) ∈ F (-u) s := (Submodule.Quotient.eq _).mp (congrArg Prod.snd hx)
  refine ⟨x, funext fun i ↦ ?_⟩
  rw [← hz, pi_apply, mkQ_apply, Submodule.Quotient.eq]
  split
  · rcases hb i ‹_› with ⟨hu, hl⟩ | ⟨hu, hl⟩
    · rw [← hu] at hr
      simp only [F, Z, hv.extend_apply] at hr
      exact ha i hl hr
    · rw [← hu] at hs'
      simp only [F, Z, hv.extend_apply] at hs'
      exact ha i hl hs'
  · exact mem_top

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (hv : Injective v) (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hs : IsIndexStable (fun c ↦ a c) (fun i ↦ P i 0))
    (hi : 0 < (filtrationDiagonal P 0).index) {u : N} {r s : ℤ} (hle : r + s ≤ 1)
    {l : ι → ℤ} {b : ι → ℕ}
    (hb : ∀ i, b i = 0 → (v i = u ∧ l i ≤ r) ∨ (v i = -u ∧ l i ≤ s))

include hv ha he hs hi hle hb

/-- The diagonal on the fixed rows is onto. Only these rows need to be
accounted for in the two opposite cuts. -/
theorem surjective_pi_mkQ_fixed_of_isIndexStable
    [FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸ LinearMap.range (filtrationDiagonal P 0))] :
    Surjective (LinearMap.pi fun i ↦ (if b i = 0 then P i (l i) else ⊤).mkQ) := by
  exact surjective_pi_mkQ_ite_top_of_sup_opposite_eq_top (p := fun i ↦ b i = 0) hv ha hb
    (sup_opposite_eq_top hv ha he hs hi u hle)

/-- For a stable positive-index module with finite-dimensional grades
`P i 0 / P i 1`, some band at the prescribed opposite cuts has a surjective
diagonal and a finite-dimensional kernel of the predicted signed index.
The widths of all moving rows are arbitrary positive integers. -/
theorem exists_hasDiagonalRank_of_isIndexStable [Fintype ι]
    (hex : ∀ i, ⨆ j, P i j = ⊤) (hf : ∀ i, Module.Finite K ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1) :
    ∃ n t : ℕ, HasDiagonalRank (fun i ↦ P i (l i - (n : ℤ) * b i)) t ∧
      (t : ℤ) = (filtrationDiagonal P 0).index -
        ∑ i, (l i - (n : ℤ) * b i) * (finrank K ((P i 0).Subquotient (P i 1)) : ℤ) := by
  have hq := finite_cokernel_filtrationDiagonal_of_rayEquivariant he ha hex hf hv hp 0
  have hq' := finite_cokernel_filtrationDiagonal_of_rayEquivariant he ha hex hf hv hp l
  obtain ⟨n, -, hn⟩ := (exists_surjective_filtrationDiagonal_weighted_iff ha
    (l := l) (c := l) (b := b) (fun _ _ ↦ le_rfl) (fun i _ ↦ hex i)).mpr
    (surjective_pi_mkQ_fixed_of_isIndexStable hv ha he hs hi hle hb)
  let c i := l i - (n : ℤ) * b i
  have hk := Module.finite_of_finrank_pos (finrank_ker_pos_of_index_pos hi)
  have hi' := index_filtrationDiagonal_of_lattice_shifts ha
    (fun i m ↦ (exists_ray_shift he m).imp fun _ h ↦ h.1 i) hp hf hk hq c
  rw [index_of_surjective hn, ker_filtrationDiagonal, intersectionStep_def] at hi'
  rw [ker_filtrationDiagonal] at hk
  have ht := isNoetherian_ker_filtrationDiagonal_of_rayEquivariant he ha
    (fun i ↦ by have := hf i; infer_instance) hp (b := 0) inferInstance c
  rw [ker_filtrationDiagonal, intersectionStep_def] at ht
  refine ⟨n, finrank K ↥(⨅ i, P i (c i)), ?_, ?_⟩
  · rw [hasDiagonalRank_iff_finrank, ← filtrationDiagonal_def]
    exact ⟨hn, inferInstance, rfl⟩
  · simpa only [Pi.zero_apply, sub_zero, c] using hi'

end QPainleve.IntegralTorus
