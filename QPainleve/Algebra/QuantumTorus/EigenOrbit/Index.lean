/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.EigenOrbit.Quotient
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability
import QPainleve.LinearAlgebra.Quotient.Diagonal.TailBound

/-!
# An orbit quotient bounds the index of its kernel

If the sum at cuts `s,t` is proper, an orbit quotient detects it. The images
at zero are contained in the tails starting at `1 - s` and ending at `t - 1`.
Their signed overlap is `s + t - 1`, including the case of adjacent disjoint
tails. Thus the kernel destabilizes whenever the ambient index is at least
`s + t`. No shift conditions are needed at any other label.
-/

public section

open LinearMap Module Submodule Finsupp Set Function

namespace QPainleve.IntegralTorus.eigenOrbit

variable {ι K M : Type*} [Field K] [IsAlgClosed K] [AddCommGroup M] [Module K M]
    {q : Kˣ} {p : Operators q (Module.End K M)} {P : ι → ℤ → Submodule K M}
    {i j : ι} (hij : i ≠ j) (hq : ¬ IsOfFinOrder q)
    (hi : Antitone (P i)) (hj : Antitone (P j))
    (ei : ⨆ n, P i n = ⊤) (ej : ⨆ n, P j n = ⊤)
    (hp : ∀ n x, p.F • x ∈ P i (n + 1) ↔ x ∈ P i n)
    (hn : ∀ n x, p.F • x ∈ P j (n + -1) ↔ x ∈ P j n)
    {s t : ℤ} [FiniteDimensional K (M ⧸ (P i s ⊔ P j t))]
    (hx : P i s ⊔ P j t ≤ (P i s ⊔ P j t).comap p.X.val)
    [FiniteDimensional K (ker (LinearMap.pi fun k ↦ mkQ (P k 0)))]
    [FiniteDimensional K ((∀ k, M ⧸ P k 0) ⧸ LinearMap.range (LinearMap.pi fun k ↦ mkQ (P k 0)))]

local notation "D" => (LinearMap.pi fun k ↦ mkQ (P k 0))

include hij hq hi hj ei ej hp hn hx

/-- A proper sum of cuts gives an equivariant quotient with an explicit
lower bound on the kernel index. Equality forces the full allowed images
at the two cuts' zero steps and surjectivity at every other zero step. -/
theorem exists_surjective_and_le_diagonalIndex_ker_of_sup_ne_top (hne : P i s ⊔ P j t ≠ ⊤) :
    ∃ (a : Kˣ) (f : M →ₗ[K] (ℤ →₀ K)), Surjective f ∧
      (∀ z, Function.Semiconj f (p.lift z) ((eigenOrbit q a).lift z)) ∧
      (∀ n, (P i n).map f ≤ supported K K (Ioi (n - s))) ∧
      (∀ n, (P j n).map f ≤ supported K K (Iio (t - n))) ∧
      (D).index - (s + t - 1) ≤ diagonalIndex (fun k ↦ P k 0) (ker f) ∧
      ((D).index - (s + t - 1) = diagonalIndex (fun k ↦ P k 0) (ker f) ↔
        (P i 0).map f = supported K K (Ici (1 - s)) ∧
        (P j 0).map f = supported K K (Iic (t - 1)) ∧
        ∀ k, k ≠ i → k ≠ j → (P k 0).map f = ⊤) := by
  obtain ⟨a, f, hf, he, h₁, h₂⟩ :=
    (sup_ne_top_iff_exists_surjective hi hj ei ej hp hn hq hx).mp hne
  have ha := h₁ 0
  have hb := h₂ 0
  rw [show Ioi (0 - s) = Ici (1 - s) by ext; simp; omega] at ha
  rw [show Iio (t - 0) = Iic (t - 1) by ext; simp; omega] at hb
  refine ⟨a, f, hf, he, h₁, h₂, ?_⟩
  have h := index_le_diagonalIndex_ker_add_of_map_le_tails
    (P := fun k ↦ P k 0) hf hij ha hb
  dsimp only at h
  rw [finrank_self, Nat.cast_one, mul_one, show t - 1 - (1 - s) + 1 = s + t - 1 by omega] at h
  rwa [sub_le_iff_le_add, sub_eq_iff_eq_add]

/-- At index `d` every pair of opposite cuts with sum at most `d` spans.
Stability only concerns the zero steps. -/
theorem sup_eq_top_of_le_index
    (hs : IsIndexStable (fun z ↦ p.lift z) (fun k ↦ P k 0))
    (hle : s + t ≤ (D).index) : P i s ⊔ P j t = ⊤ := by
  by_contra hne
  obtain ⟨a, f, hf, he, _, _, hb, _⟩ :=
    exists_surjective_and_le_diagonalIndex_ker_of_sup_ne_top hij hq hi hj ei ej hp hn hx hne
  have ht : ker f ≠ ⊤ := mt ker_eq_top.mp (LinearMap.ne_zero_of_surjective hf)
  have hv (z) : ker f ∈ (p.lift z).invtSubmodule := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x h
    rw [mem_ker, he z x, mem_ker.mp h, map_zero]
  have := hs.nonpos ht hv
  omega

end QPainleve.IntegralTorus.eigenOrbit
