/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Projective
public import QPainleve.Algebra.QuantumTorus.Laurent.Expansion
import QPainleve.Logic.Equiv

/-!
# Detecting the full cyclic flag on one graded piece

The index of the given chain is global. At infinity its zero lattice
is one period deeper than the starting lattice of the local flag.
Consequently the test at global degree n is at local degree n + m.
-/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti QPainleve.LaurentSeries QPainleve.IntegralTorus Submodule

attribute [local instance] isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R A W : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Module R⟦X⟧ A] [Module R⸨X⸩ A] [IsScalarTower R R⟦X⟧ A] [IsScalarTower R⟦X⟧ R⸨X⸩ A]
    [AddCommGroup W] [Module R W] {q : Rˣ} {r m : ℕ} {a u v : ℤ}
    {B : Operators q (Module.End R W)} {F : A ≃ₗ[R] A} {f : W →ₗ[R] A}
    (i : Fin 2) (L : ℤ → ProjectiveLattice R⟦X⟧ R⸨X⸩ A)

local notation "ε" => ite (i = 0) (1 : ℤ) (-1)
local notation "p" => ite (i = 0) q q⁻¹
local notation "offset" => ite (i = 0) (0 : ℤ) (m : ℤ)
local notation "cut(" n ")" =>
  Submodule.restrictScalars R (ProjectiveLattice.toSubmodule (L n))
local notation "z" => coordinate R A

/-- A scalar refinement on a single global grade gives exactly one
ordered cyclic flag. Its last stages at all degrees recover the
prescribed lattice chain, with the original global indexing. Only
surjectivity on the first quotient is required of the expansion. -/
theorem isScalarFlag_iff_existsUnique_expansionStep
    (hm : 0 < m) (hc : HasCyclicStep z F m a u v cut(-offset))
    (ht : ∀ l : ℤ, (z ^ u * F ^ v) ^ l • cut(-offset) = cut(-offset + l))
    (hd : cut(-offset) ≤ (z ^ u * F ^ v) • cut(-offset) ⊔ f.range)
    (hF : ∀ b : R⸨X⸩, ∀ x, F (b • x) = TauCeti.LaurentSeries.rescale p b • F x)
    (hf : f ∈ B.intertwiners (Operators.ofRescale hF (q := q) (s := ε) (by split <;> simp)))
    (t : Fin r → Rˣ) (d : Fin r → ℕ) (n : ℤ) (C : Fin (r + 1) → Submodule R W) :
    IsScalarFlag (B.lift (Z q (-a, (m : ℤ) * ε))) (fun j ↦ (↑(q ^ n) : R) * ↑(t j)) d
      ((cut(n + 1)).comap f) ((cut(n)).comap f) C ↔
      ∃! D : CyclicEndFlag p F m a (fun j ↦ ↑(t j ^ ε)) d (L (-offset)),
        D.expansionStep f (n + offset) = C ∧ ∀ l, D.lattice (l + offset) (Fin.last r) = L l := by
  have he (D : CyclicEndFlag p F m a (fun j ↦ ↑(t j ^ ε)) d (L (-offset))) (l : ℤ) :
      D.lattice (l + offset) (Fin.last r) = L l := by
    apply ProjectiveLattice.toSubmodule_injective
    apply Submodule.restrictScalars_injective R
    rw [D.restrictScalars_lattice hc.bezout, D.stage_last, ht]
    congr 3
    omega
  simp only [he, implies_true, and_true]
  obtain ⟨hX, hY⟩ := (Operators.mem_intertwiners_ofRescale_iff hF _ B f).mp hf
  clear hf
  revert hF hX
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte, mul_one, add_zero, neg_zero, zpow_one] at hc ht hd ⊢
    intro hF hX
    rw [show (fun j ↦ ↑(t j ^ ε) : Fin r → R) = (fun j ↦ (t j : R)) by simp [hi],
      ite_eq_left hi, ite_eq_left hi, neg_zero]
    have H := Equiv.existsUnique_val_eq_iff
      (zeroEquiv (fun j ↦ (t j : R)) d hm hF hc hX hY hd n) C
    simpa only [zeroEquiv_apply, ht, zero_add] using H.symm
  · simp only [hi, ↓reduceIte, mul_neg_one, zpow_neg_one] at hc ht hd ⊢
    intro hF hX
    rw [show (fun j ↦ ↑(t j ^ ε) : Fin r → R) = (fun j ↦ ↑(t j)⁻¹) by simp [hi],
      ite_eq_right hi, ite_eq_right hi]
    have H := Equiv.existsUnique_val_eq_iff (inftyEquiv t d hm hF hc hX hY hd n) C
    simpa only [inftyEquiv_apply, ht, ← add_assoc, show -(m : ℤ) + n + m = n by omega]
      using H.symm

end QPainleve.ToricQConnection.CyclicEndFlag
