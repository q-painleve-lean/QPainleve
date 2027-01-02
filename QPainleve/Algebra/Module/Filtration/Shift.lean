/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import TauCeti.Algebra.Module.Filtration.Jump
public import TauCeti.LinearAlgebra.Graded.Shift
import TauCeti.Algebra.Group.Surjective
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# Shifting filtrations

Translate the indices at each label by its own increment. Over a commutative
additive semigroup this preserves the degree of homogeneous maps, and over an
additive group it reflects preservation of the steps. Iterating an endomorphism
whose degree is bounded above adds the bounds.
-/

public section

namespace QPainleve

variable {ι G α : Type*}

/-- Reindex the filtration at i by the corresponding component of the shift. -/
def shiftSteps [Add G] (h : ι → G) (P : ι → G → α) : ι → G → α :=
  fun i ↦ TauCeti.Graded.shift (P i) (h i)

@[simp] theorem shiftSteps_apply [Add G] (h : ι → G) (P : ι → G → α) (i : ι) (n : G) :
    shiftSteps h P i n = P i (n + h i) :=
  TauCeti.Graded.shift_apply (P i) (h i) n

@[simp] theorem shiftSteps_zero [AddZeroClass G] (P : ι → G → α) : shiftSteps 0 P = P := by
  funext i
  exact TauCeti.Graded.shift_zero (P i)

@[simp] theorem shiftSteps_add [AddSemigroup G] (h k : ι → G) (P : ι → G → α) :
    shiftSteps h (shiftSteps k P) = shiftSteps (h + k) P := by
  funext i
  exact TauCeti.Graded.shift_shift (P i) (k i) (h i)

variable {R M M' : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M']

/-- Translating the source and target by the same amounts preserves the
degree of a homogeneous map between the two filtered modules. -/
theorem shiftSteps_map [AddCommSemigroup G] (h : ι → G) (P : ι → G → Submodule R M)
    {f : M →ₗ[R] M'} {Q : ι → G → Submodule R M'} {w : ι → G}
    (hf : ∀ i n, (P i n).map f = Q i (n + w i)) (i : ι) (n : G) :
    (shiftSteps h P i n).map f = shiftSteps h Q i (n + w i) := by
  rw [shiftSteps_apply, shiftSteps_apply, hf, add_right_comm]

/-- The same linear map carries every step onto its counterpart after
translation precisely when it did so before translation. In particular
shifting acts identically on the underlying module isomorphisms. -/
@[simp↓]
theorem map_shiftSteps_iff [AddGroup G] {P : ι → G → Submodule R M}
    (h : ι → G) (f : M →ₗ[R] M') (Q : ι → G → Submodule R M') :
    (∀ i n, (shiftSteps h P i n).map f = shiftSteps h Q i n) ↔
      ∀ i n, (P i n).map f = Q i n := by
  simp only [shiftSteps_apply]
  exact Function.surjective_id.forall_apply_add_iff h (fun i n ↦ (P i n).map f = Q i n)

end QPainleve

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {P : ℤ → Submodule R M} {X : Module.End R M} {b : ℤ}

/-- The degree shift of an iterate is additive, including negative shifts. -/
theorem pow_mem_shift (h : ∀ s, (P s).map X ≤ P (s + b))
    {s : ℤ} {x : M} (hx : x ∈ P s) (n : ℕ) :
    (X ^ n) x ∈ P (s + n * b) := by
  have he (k : ℕ) : (P (s + k * b)).map X ≤ P (s + (↑(k + 1 : ℕ) : ℤ) * b) := by
    simpa [add_mul, add_assoc] using h (s + k * b)
  simpa using pow_apply_mem_of_map_le (F := fun k ↦ P (s + k * b)) he
    (m := 0) (y := x) (by simpa using hx) n

end Module.End

open TauCeti

/-- For an eigenvector with unit eigenvalue one bound already implies every
bound when the shift is nonzero. A positive shift only needs forward
transport, and a negative shift only needs reflection of membership. -/
theorem Submodule.mem_of_one_sided_shift {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {F : ℤ → Submodule R M} {b : ℤ} {T : M → M}
    (hpos : 0 < b → ∀ n x, x ∈ F n → T x ∈ F (n + b))
    (hneg : b < 0 → ∀ n x, T x ∈ F (n + b) → x ∈ F n)
    (hF : Antitone F) (hb : b ≠ 0) {x : M} {a : ℤ} (hx : x ∈ F a)
    (u : Rˣ) (heq : T x = (u : R) • x) (m : ℤ) : x ∈ F m := by
  by_contra hm
  obtain ⟨n, _, _, hn⟩ := exists_hasFiltrationJump_of_mem_of_notMem hF hx hm
  have hu := (hasFiltrationJump_smul_iff' u).mpr hn
  rcases lt_or_gt_of_ne hb with h | h
  · apply (hasFiltrationJump_iff.mp hn).2
    exact hneg h (n + 1) _ (by rw [heq]; exact hF (by omega : n + 1 + b ≤ n) hu.mem)
  · apply (hasFiltrationJump_iff.mp hu).2
    change (u : R) • x ∈ _
    rw [← heq]
    exact hF (by omega : n + 1 ≤ n + b) (hpos h n _ hn.mem)

namespace Submodule

/-- Pulling back a shifted filtration along an injective linear map lowers
every step by the shift degree. -/
theorem comap_of_map_eq_shift {G R M M' : Type*} [AddGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    {P : G → Submodule R M} {Q : G → Submodule R M'} {T : M →ₗ[R] M'} {b : G}
    (hinj : Function.Injective T) (hT : ∀ n, (P n).map T = Q (n + b)) (i : G) :
    (Q i).comap T = P (i - b) := by
  have hmap := hT (i - b)
  rw [sub_add_cancel] at hmap
  rw [← hmap]
  exact comap_map_eq_of_injective hinj _

/-- A spanning family of eigenvectors with unit eigenvalues forces every step
of an exhaustive filtration with nonzero shift to be the whole module. -/
theorem eq_top_of_diagonal_shift_step {J R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {T : M → M} {F : ℤ → Submodule R M} {b : ℤ}
    (v : J → M) (hv : span R (Set.range v) = ⊤)
    (hT : ∀ j, ∃ u : Rˣ, T (v j) = (u : R) • v j)
    (hpos : 0 < b → ∀ n x, x ∈ F n → T x ∈ F (n + b))
    (hneg : b < 0 → ∀ n x, T x ∈ F (n + b) → x ∈ F n)
    (ha : Antitone F) (hex : ⨆ n, F n = ⊤) (hb : b ≠ 0) (m : ℤ) :
    F m = ⊤ := by
  apply eq_top_iff.mpr
  rw [← hv, span_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨n, hn⟩ := (mem_iSup_of_directed _ ha.directed_le (x := v j)).mp
    (by rw [hex]; exact mem_top)
  obtain ⟨u, hu⟩ := hT j
  exact mem_of_one_sided_shift (T := T) hpos hneg ha hb hn u hu m

end Submodule
