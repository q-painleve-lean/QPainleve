/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
public import QPainleve.RingTheory.Pure.Subquotient
public import QPainleve.RingTheory.Spectrum.Prime.Rank
import TauCeti.LinearAlgebra.Submodule.Filtration

/-!
# Increasing flags with scalar action on the successive quotients

The two endpoints may be any pair of submodules. Multiplicities and
scalar values need not be distinct. The scalar identities are imposed
over the base ring, including its nilpotents.
-/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- An increasing chain from Q to P with finite projective successive
quotients of prescribed ranks, on each of which T acts by the given
scalar. A flag is specified by the chain F together with this predicate. -/
structure IsScalarFlag (T : Module.End R M) (c : Fin n → R) (d : Fin n → ℕ)
    (Q P : Submodule R M) (F : Fin (n + 1) → Submodule R M) : Prop where
  first : F 0 = Q
  last : F (Fin.last n) = P
  monotone : Monotone F
  finite : ∀ i : Fin n, Module.Finite R ((F i.succ).Subquotient (F i.castSucc))
  projective : ∀ i : Fin n, Module.Projective R ((F i.succ).Subquotient (F i.castSucc))
  rank : ∀ (i : Fin n) (p : PrimeSpectrum R),
    Module.rankAtStalk ((F i.succ).Subquotient (F i.castSucc)) p = d i
  scalar : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc

namespace IsScalarFlag

variable {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)

include H

/-- A rank-zero step of a scalar flag is stationary. -/
theorem eq_of_rank_eq_zero {i : Fin n} (hi : d i = 0) : F i.succ = F i.castSucc := by
  have := H.finite i
  have := H.projective i
  exact eq_of_rankAtStalk_subquotient_eq_zero (H.monotone (Fin.castSucc_le_succ i))
    (funext fun p ↦ (H.rank i p).trans hi)

/-- Every stage is between the specified endpoints. -/
theorem mem_Icc (j : Fin (n + 1)) : F j ∈ Set.Icc Q P :=
  ⟨H.first ▸ H.monotone (Fin.zero_le j), H.last ▸ H.monotone (Fin.le_last j)⟩

/-- Every interval in a scalar flag is finite projective, including
the zero quotient when the steps are taken in reverse order. -/
theorem finite_projective_subquotient (i j : Fin (n + 1)) :
    Module.Finite R ((F i).Subquotient (F j)) ∧
      Module.Projective R ((F i).Subquotient (F j)) := by
  by_cases hij : i ≤ j
  · have := Subquotient.subsingleton_iff.mpr (H.monotone hij)
    exact ⟨inferInstance, inferInstance⟩
  let L (k : ℕ) := F ⟨i.val - k, by omega⟩
  have hl (k : ℕ) (_ : k < i.val - j.val) : L (k + 1) ≤ L k :=
    H.monotone (Fin.mk_le_mk.mpr (by omega))
  have hs (k : ℕ) (hk : k < i.val - j.val) :
      L k = F (Fin.succ ⟨i.val - (k + 1), by omega⟩) :=
    congrArg F (Fin.ext (by simp; omega))
  have hf := (finite_subquotient_flag (R := R) L _ hl fun k hk ↦ by
    rw [hs k hk]
    exact H.finite ⟨i.val - (k + 1), by omega⟩).2
  have hp := (projective_subquotient_flag (R := R) L _ hl fun k hk ↦ by
    rw [hs k hk]
    exact H.projective ⟨i.val - (k + 1), by omega⟩).2
  have hj : L (i.val - j.val) = F j := congrArg F (Fin.ext (by simp; omega))
  rw [hj] at hf hp
  exact ⟨hf, hp⟩

/-- Every stage is invariant if the bottom endpoint is invariant. -/
theorem invariant (hQ : Q ≤ Q.comap T) (j : Fin (n + 1)) : F j ≤ (F j).comap T := by
  cases j using Fin.cases with
  | zero => rwa [H.first]
  | succ i =>
    exact T.le_comap_of_scalar (H.monotone (Fin.castSucc_le_succ i)) (c i) (H.scalar i)

/-- The induced action on each graded piece is the specified scalar. -/
theorem map_eq_smul_id (hQ : Q ≤ Q.comap T) (i : Fin n) :
    Subquotient.map T (H.invariant hQ i.succ) (H.invariant hQ i.castSucc) = c i • LinearMap.id :=
  (Subquotient.map_eq_smul_id_iff _ _ _).mpr (H.scalar i)

/-- Each stage is pure inside the last stage, even when the latter
is not pure in the ambient module. -/
theorem isPure_inclusion (j : Fin (n + 1)) : (inclusion (H.mem_Icc j).2).IsPure := by
  let L (k : ℕ) := F ⟨n - k, by omega⟩
  have hs (i : ℕ) (hi : i < n - j.val) :
      L i = F (Fin.succ ⟨n - (i + 1), by omega⟩) :=
    congrArg F (Fin.ext (by simp; omega))
  have hf := flat_subquotient_flag (R := R) L (n - j.val)
    (fun i hi ↦ H.monotone (show (⟨n - (i + 1), by omega⟩ : Fin (n + 1)) ≤
      ⟨n - i, by omega⟩ from Fin.mk_le_mk.mpr (by omega))) (by
        intro i hi
        rw [hs i hi]
        have := H.projective ⟨n - (i + 1), by omega⟩
        exact inferInstanceAs (Module.Flat R
          ((F (Fin.succ ⟨n - (i + 1), by omega⟩)).Subquotient
            (F (Fin.castSucc ⟨n - (i + 1), by omega⟩)))))
  have h₀ : L 0 = P := H.last
  have hj : L (n - j.val) = F j := congrArg F (Fin.ext (by simp; omega))
  rw [h₀, hj] at hf
  have := hf.2
  exact isPure_inclusion_of_flat_subquotient _

/-- Transport the bundle and rank tests along equivalences of the
successive quotients. The scalar identities can be checked directly on
representatives in the target. -/
theorem of_gradeEquiv {N : Type*} [AddCommGroup N] [Module R N] {T' : Module.End R N}
    {c' : Fin n → R} {Q' P' : Submodule R N} {G : Fin (n + 1) → Submodule R N}
    (h₀ : G 0 = Q') (h₁ : G (Fin.last n) = P') (hm : Monotone G)
    (e : ∀ i : Fin n, (F i.succ).Subquotient (F i.castSucc) ≃ₗ[R]
      (G i.succ).Subquotient (G i.castSucc))
    (hs : ∀ (i : Fin n) (x : N), x ∈ G i.succ → T' x - c' i • x ∈ G i.castSucc) :
    IsScalarFlag T' c' d Q' P' G where
  first := h₀
  last := h₁
  monotone := hm
  finite i := by
    have := H.finite i
    exact .equiv (e i)
  projective i := by
    have := H.projective i
    exact .of_equiv' (e i)
  rank i p := (congrFun (Module.rankAtStalk_eq_of_equiv (e i).symm) p).trans (H.rank i p)
  scalar := hs

end IsScalarFlag

end Submodule
