/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Opposite
public import QPainleve.LinearAlgebra.Quotient.Diagonal.InvariantCore
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic

/-! # Opposite rows of a stable module of positive index -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (hv : Injective v) (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hs : IsIndexStable (fun c ↦ a c) (fun i ↦ P i 0))

local notation "F" => Function.extend v P (fun _ ↦ ⊤)

include hv ha he hs in
/-- At complementary cuts with sum at most one the opposite rows
span the whole space. An absent row contributes the whole space.
No assumptions on the order of the parameter are needed. -/
theorem sup_opposite_eq_top
    [hf : FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸
      LinearMap.range (filtrationDiagonal P 0))]
    (hi : 0 < (filtrationDiagonal P 0).index)
    (u : N) {r s : ℤ} (hle : r + s ≤ 1) : F u r ⊔ F (-u) s = ⊤ := by
  rw [filtrationDiagonal_def] at hf hi
  by_cases hu : ∃ i, v i = u
  · obtain ⟨i, rfl⟩ := hu
    rw [hv.extend_apply]
    by_cases hn : ∃ j, v j = -v i
    · obtain ⟨j, hj⟩ := hn
      rw [← hj, hv.extend_apply]
      apply hs.eq_top_of_span_eq_top_of_forall_map_le hi (TwistedMonoidAlgebra.basis K _
        (orientedFactor o h q)).span_eq
      intro m
      rw [TwistedMonoidAlgebra.basis_apply, ← ofAdd_toAdd m]
      by_cases hm : r ≤ m.toAdd (v i)
      · refine ⟨i, ?_⟩
        refine ((isRayEquivariant_def _ _ _).mp (he i) m.toAdd 0).le.trans ?_
        rw [zero_add]
        exact (ha i hm).trans le_sup_left
      · refine ⟨j, ?_⟩
        refine ((isRayEquivariant_def _ _ _).mp (he j) m.toAdd 0).le.trans ?_
        rw [zero_add, hj, map_neg]
        exact (ha j (by omega)).trans le_sup_right
    · rw [extend_apply' _ _ _ hn, Pi.top_apply, sup_top_eq]
  · rw [extend_apply' _ _ _ hu, Pi.top_apply, top_sup_eq]

end QPainleve.IntegralTorus
