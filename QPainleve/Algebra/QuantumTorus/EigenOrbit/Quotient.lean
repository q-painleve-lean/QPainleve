/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.EigenOrbit.Filtration
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import QPainleve.LinearAlgebra.Dual.Eigenfunctional
import QPainleve.LinearAlgebra.End.FinsuppSeparation

/-! # The orbit quotient associated to a failed sum of two steps

For opposite exhaustive filtrations, an eigenfunctional vanishing on
one step of each gives an equivariant quotient with explicit support
bounds. At the cuts (1,0) the zero steps land in j ≥ 0 and j < 0,
respectively. The first bound allows the zeroth coordinate.
-/

public section

open Module LinearMap Finsupp Set

namespace QPainleve.IntegralTorus.eigenOrbit

/-- When orbit weights have pairwise unit differences, surjectivity of
an equivariant map into an orbit is detected at position zero alone. -/
theorem surjective_iff_surjective_eval_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q a : Rˣ} {p : Operators q (Module.End R M)} {f : M →ₗ[R] (ℤ →₀ R)}
    (hf : ∀ z, Function.Semiconj f (p.lift z) ((eigenOrbit q a).lift z))
    (hq : Pairwise fun i j : ℤ ↦ IsUnit ((↑(q ^ (-i)) : R) - ↑(q ^ (-j)))) :
    Function.Surjective f ↔ Function.Surjective fun x ↦ f x 0 := by
  constructor
  · exact fun hs ↦ (Finsupp.apply_surjective 0).comp hs
  · intro hs
    have he := ((Operators.semiconj_lift_iff _ _ _).mp hf).1
    apply End.surjective_finsupp_of_separated (D := fun _ : Unit ↦ p.X.val)
      (c := fun _ i ↦ (↑(q ^ (-i) * a) : R))
    · intro _ j x
      exact (congrArg (fun y : ℤ →₀ R ↦ y j) (he x)).trans (X_apply q a _ _)
    · intro i k h
      refine ⟨(), ?_⟩
      rw [Units.val_mul, Units.val_mul, ← sub_mul]
      exact (hq h.symm).mul a.isUnit
    · intro i
      simp only [apply_eq_translate_at_zero hf _ i]
      exact hs.comp (MulAction.surjective (p.F ^ (-i)))

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {q a : Kˣ} {p : Operators q (Module.End K V)} {l : Dual K V}

/-- A nonzero eigenfunctional with pointwise finite support gives a
quotient orbit when q has infinite order. -/
theorem surjective_toOrbit (h : HasFiniteTranslates p l) (hq : ¬ IsOfFinOrder q)
    (hl : ∀ x, l (p.X • x) = (a : K) * l x) (hne : l ≠ 0) :
    Function.Surjective (toOrbit h) := by
  apply (surjective_iff_surjective_eval_zero (semiconj_toOrbit h hl) ?_).mpr
  · simpa using (surjective_of_ne_zero_of_finrank_eq_one (finrank_self K) hne)
  · intro i j hij
    apply isUnit_iff_ne_zero.mpr
    apply sub_ne_zero.mpr
    simpa using (injective_weights 1 hq).ne hij

variable {P Q : ℤ → Submodule K V} (ha : Antitone P) (hb : Antitone Q)
    (ep : ⨆ n, P n = ⊤) (eq : ⨆ n, Q n = ⊤)
    (hp : ∀ i x, p.F • x ∈ P (i + 1) ↔ x ∈ P i)
    (hn : ∀ i x, p.F • x ∈ Q (i + -1) ↔ x ∈ Q i)

include ha hb ep eq hp hn

/-- A proper sum of cuts of finite codimension produces a quotient orbit.
Only the sum needs to be invariant under X. -/
theorem sup_ne_top_iff_exists_surjective [IsAlgClosed K] (hq : ¬ IsOfFinOrder q)
    {s t : ℤ} [FiniteDimensional K (V ⧸ (P s ⊔ Q t))]
    (hx : P s ⊔ Q t ≤ (P s ⊔ Q t).comap p.X.val) :
    P s ⊔ Q t ≠ ⊤ ↔
    ∃ (a : Kˣ) (f : V →ₗ[K] (ℤ →₀ K)), Function.Surjective f ∧
      (∀ z, Function.Semiconj f (p.lift z) ((eigenOrbit q a).lift z)) ∧
      (∀ n, (P n).map f ≤ supported K K (Ioi (n - s))) ∧
      (∀ n, (Q n).map f ≤ supported K K (Iio (t - n))) := by
  constructor
  · intro hne
    obtain ⟨a, l, hl, hker, he⟩ :=
      exists_eigenfunctional_of_finite_quotient (X := p.X.val)
        (MulAction.surjective p.X) hne hx
    have h := hasFiniteTranslates_of_cuts ha hb hp hn ep eq hker
    refine ⟨a, toOrbit h, surjective_toOrbit h hq (a := a) he hl, semiconj_toOrbit h he,
      fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [show Ioi (n - s) = {j : ℤ | n - j * 1 < s} by ext; simp; omega]
      exact (le_ker_iff_map_le_supported ha hp h).mp (sup_le_iff.mp hker).1 n
    · rw [show Iio (t - n) = {j : ℤ | n - j * (-1) < t} by ext; simp; omega]
      exact (le_ker_iff_map_le_supported hb hn h).mp (sup_le_iff.mp hker).2 n
  · rintro ⟨_, f, hf, _, hP, hQ⟩ htop
    have H := sup_le_sup (hP s) (hQ t)
    rw [← Submodule.map_sup, htop, Submodule.map_top, range_eq_top.mpr hf, ← supported_union,
      sub_self, sub_self] at H
    have hh := (mem_supported' K _).mp (H (Submodule.mem_top (x := single 0 1))) 0 (by simp)
    simp at hh

end QPainleve.IntegralTorus.eigenOrbit
