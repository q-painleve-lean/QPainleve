/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Index
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Induced
import QPainleve.Algebra.Module.Filtration.Diagonal.Lattice
import QPainleve.Algebra.Module.Submodule.Directed.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic

/-! # Diagonal defects for filtrations restricted to a submodule -/

public section

open Module LinearMap

namespace Submodule

variable {ι N R M : Type*} [AddCommGroup N] [Ring R] [AddCommGroup M] [Module R M]
    {v : ι → N} {F : ι → ℤ → Submodule R M} {S : Submodule R M}

/-- Simultaneous shifts on the submodule suffice for a finite diagonal
cokernel. The ambient module need not admit shifts. -/
theorem finite_cokernel_filtrationDiagonal_comap_of_lattice_shifts [Projective ℤ N] [Finite ι]
    (ha : ∀ i, Antitone (F i)) (he : ∀ i, (⨆ n, F i n) = ⊤)
    (ht : ∀ m : Dual ℤ N, ∃ T : S ≃ₗ[R] S, ∀ i n,
      ((F i n).comap S.subtype).map T.toLinearMap = (F i (n + m (v i))).comap S.subtype)
    (hf : ∀ i, IsNoetherian R ((F i 0).Subquotient (F i 1)))
    (hinj : Function.Injective v) (hp : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1) (c : ι → ℤ) :
    Module.Finite R ((∀ i, S ⧸ (F i (c i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i n ↦ (F i n).comap S.subtype) c)) := by
  refine finite_cokernel_filtrationDiagonal_of_lattice_shifts_of_noetherian_grades
    (F := fun i n ↦ (F i n).comap S.subtype)
    (fun i _ _ h ↦ comap_mono (ha i h)) ?_ ht ?_ hinj hp c
  · intro i
    rw [← comap_iSup_of_directed S.subtype (ha i).directed_le, he, comap_top]
  · intro i
    have := hf i
    exact Subquotient.isNoetherian_comap (F i 0) (F i 1) S.subtype

/-- With both defects finite at one cut, shifts for each individual ray
compute the index change even when several directions coincide. -/
theorem diagonalIndex_comap_of_lattice_shifts {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Fintype ι]
    {F : ι → ℤ → Submodule K V} {S : Submodule K V}
    (ha : ∀ i, Antitone (F i))
    (ht : ∀ i (m : Dual ℤ N), ∃ T : S ≃ₗ[K] S, ∀ n,
      ((F i n).comap S.subtype).map T.toLinearMap = (F i (n + m (v i))).comap S.subtype)
    (hf : ∀ i, IsNoetherian K ((F i 0).Subquotient (F i 1)))
    (hp : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    {b : ι → ℤ} (hk : Module.Finite K (ker (filtrationDiagonal
      (fun i n ↦ (F i n).comap S.subtype) b)))
    (hq : Module.Finite K ((∀ i, S ⧸ (F i (b i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i n ↦ (F i n).comap S.subtype) b)))
    (c : ι → ℤ) :
    diagonalIndex (fun i ↦ F i (c i)) S = diagonalIndex (fun i ↦ F i (b i)) S -
      ∑ i, (c i - b i) *
        (finrank K (((F i 0).comap S.subtype).Subquotient ((F i 1).comap S.subtype)) : ℤ) := by
  let G i n := (F i n).comap S.subtype
  rw [diagonalIndex_def, diagonalIndex_def, ← filtrationDiagonal_def G, ← filtrationDiagonal_def G]
  refine index_filtrationDiagonal_of_lattice_shifts (F := G) (v := v)
    (fun i _ _ h ↦ comap_mono (ha i h)) ht hp ?_ hk hq c
  intro i
  have := hf i
  have := Subquotient.isNoetherian_comap (F i 0) (F i 1) S.subtype
  infer_instance

end Submodule
