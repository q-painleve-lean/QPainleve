/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Fiber

/-! # Weighted indices of equivariant ray filtrations at field-valued points -/

public section

open Module Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R : Type*} [CommRing R] {M : Type*} {q : Rˣ}
    [AddCommGroup M] [Module R M] {A : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} [Fintype ι]
    (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant A (v i) (P i))
    (hx : ∀ i, ⨆ j, P i j = ⊤)
    (hu : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Module.Flat R ((P i 0).Subquotient (P i 1)))
    {d : ι → ℕ} (hd : ∀ i, ∀ z : PrimeSpectrum R,
      rankAtStalk ((P i 0).Subquotient (P i 1)) z = d i)
    {c : ι → ℤ} {t : ℕ} (H : HasDiagonalRank (fun i ↦ P i (c i)) t)
    {e : ℤ} (hr : (t : ℤ) = e - ∑ i, c i * (d i : ℤ))

attribute [local instance] Submodule.extendedGroup

include ha he hx hu hf hp in
/-- Over a disconnected base the index is computed using the ranks at the image
of the given field point. Neither the grades nor the reference intersection
need have globally constant rank. -/
theorem finite_and_index_at_point_of_isRayEquivariant
    (hs : Function.Surjective (filtrationDiagonal P c))
    (hf₀ : Module.Finite R (intersectionStep P c))
    (hp₀ : Module.Flat R (intersectionStep P c))
    (a : ι → ℤ) (K : Type*) [Field K] [Algebra R K] :
    let p := PrimeSpectrum.comap (algebraMap R K) ⟨⊥, Ideal.isPrime_bot⟩
    let G i j := (P i j).baseChange K
    Module.Finite K (intersectionStep G a) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (a i)) ⧸
        LinearMap.range (filtrationDiagonal G a)) ∧
      (filtrationDiagonal G a).index = (rankAtStalk (intersectionStep P c) p : ℤ) -
        ∑ i, (a i - c i) * (rankAtStalk ((P i 0).Subquotient (P i 1)) p : ℤ) :=
  Submodule.finite_and_index_filtrationDiagonal_baseChange_of_lattice_shifts
    ha hx (fun i m ↦ (exists_ray_shift he m).imp fun _ h ↦ h.1 i) hu hf hp hs hf₀ hp₀ a K

include ha he hx hu hf hp hd H hr in
/-- At every field-valued point, the diagonal of primitive equivariant rays has
finite kernel and cokernel at any cut. Each step subtracts the rank of the
corresponding initial grade from the index. -/
theorem finite_and_index_filtrationDiagonal_baseChange_of_isRayEquivariant
    (a : ι → ℤ) (K : Type*) [Field K] [Algebra R K] :
    let G i j := (P i j).baseChange K
    Module.Finite K (intersectionStep G a) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (a i)) ⧸
        LinearMap.range (filtrationDiagonal G a)) ∧
      (filtrationDiagonal G a).index = e - ∑ i, a i * (d i : ℤ) := by
  rw [hasDiagonalRank_iff, ← intersectionStep_def P c, ← filtrationDiagonal_def P c] at H
  obtain ⟨hs, hf₀, hp₀, hrank⟩ := H
  obtain ⟨hk, hq, hi⟩ := finite_and_index_at_point_of_isRayEquivariant
    ha he hx hu hf hp hs hf₀ inferInstance a K
  refine ⟨hk, hq, hi.trans ?_⟩
  rw [hrank, hr]
  simp only [hd, sub_mul, Finset.sum_sub_distrib]
  omega

end QPainleve.IntegralTorus
