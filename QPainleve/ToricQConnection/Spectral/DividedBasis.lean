/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdjoinRoot.Triangular

/-!
# An ordered basis with a divided difference in the last position

At rank two there are only the constant and the corrected divided difference.
At rank three the intervening section is the generator shifted by a scalar.
The criterion also works in larger rank, with arbitrary shifts of the powers.
-/

public noncomputable section

open Polynomial Module AdjoinRoot

namespace QPainleve.ToricQConnection.Spectral

variable {R : Type*} [CommRing R] {n : ℕ} (f : R[X]) (a w b : R) (c : Fin (n + 1) → R)

/-- Polynomial representatives in ascending degree. The first column is a
constant and the last uses the divided difference of the defining equation. -/
def dividedColumn (i : Fin (n + 2)) : R[X] :=
  if hi : i = 0 then C a
  else if i = Fin.last (n + 1) then C b * (f /ₘ (X - C w)) - C (c (i.pred hi))
  else X ^ i.val - C (c (i.pred hi))

local notation "P" => dividedColumn f a w b c

@[simp] theorem dividedColumn_zero : P 0 = C a := by simp [dividedColumn]

@[simp] theorem dividedColumn_last :
    P (Fin.last (n + 1)) = C b * (f /ₘ (X - C w)) - C (c (Fin.last n)) := by
  simp [dividedColumn, Fin.pred_last]

/-- Every intervening column is a shifted power. -/
@[simp] theorem dividedColumn_of_ne (i : Fin (n + 2)) (h : i ≠ 0) (h' : i ≠ Fin.last (n + 1)) :
    P i = X ^ i.val - C (c (i.pred h)) := by simp [dividedColumn, h, h']

variable {f} (hf : f.Monic) (hd : f.natDegree = n + 2)

include hd in
/-- Each column has degree bounded by its index, even with nonunit scale factors. -/
theorem natDegree_dividedColumn_le (i : Fin (n + 2)) : (P i).natDegree ≤ i.val := by
  by_cases hi : i = 0
  · simp [hi]
  by_cases hj : i = Fin.last (n + 1)
  · subst i
    rw [dividedColumn_last]
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_C_mul_le _ _).trans ?_) (by simp)
    nontriviality R
    rw [natDegree_divByMonic _ (monic_X_sub_C w), hd, natDegree_X_sub_C, Fin.val_last]
    omega
  rw [dividedColumn_of_ne _ _ _ _ _ i hi hj]
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) (by simp))

include hf hd in
/-- The diagonal of the transition matrix has entries `a, 1, …, 1, b`. -/
theorem coeff_dividedColumn (i : Fin (n + 2)) :
    (P i).coeff i.val = if i = 0 then a else if i = Fin.last (n + 1) then b else 1 := by
  by_cases hi : i = 0
  · simp [hi]
  have hi' : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  by_cases hj : i = Fin.last (n + 1)
  · subst i
    have hc : f.coeff (n + 2) = 1 := hd ▸ hf.coeff_natDegree
    have hl : (f /ₘ (X - C w)).natDegree < n + 2 := by
      nontriviality R
      rw [natDegree_divByMonic _ (monic_X_sub_C w), hd, natDegree_X_sub_C]
      omega
    rw [dividedColumn_last, coeff_sub, coeff_C_of_ne_zero hi', coeff_C_mul, Fin.val_last,
      coeff_divByMonic_X_sub_C_rec, hc, coeff_eq_zero_of_natDegree_lt hl]
    simp
  rw [dividedColumn_of_ne _ _ _ _ _ i hi hj, coeff_sub, coeff_X_pow_self,
    coeff_C_of_ne_zero hi']
  simp [hi, hj]

include hf hd in
/-- The two outer scale factors are the only obstructions to a basis. -/
theorem isBasis_dividedColumn_iff :
    LinearIndependent R (fun i ↦ mk f (P i)) ∧
      Submodule.span R (Set.range fun i ↦ mk f (P i)) = ⊤ ↔ IsUnit a ∧ IsUnit b := by
  rw [isBasis_mk_iff_of_natDegree_le hf hd P (natDegree_dividedColumn_le a w b c hd)]
  simp_rw [coeff_dividedColumn a w b c hf hd]
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h (Fin.last (n + 1))⟩, ?_⟩
  rintro ⟨ha, hb⟩ i
  split_ifs <;> first | assumption | exact isUnit_one

/-- Ordered basis of the monogenic algebra with the last power replaced
by the corrected divided difference. -/
def dividedBasis (ha : IsUnit a) (hb : IsUnit b) (hf : f.Monic) (hd : f.natDegree = n + 2) :
    Basis (Fin (n + 2)) R (AdjoinRoot f) :=
  let h := (isBasis_dividedColumn_iff a w b c hf hd).mpr ⟨ha, hb⟩
  Basis.mk h.1 h.2.ge

@[simp] theorem dividedBasis_apply (ha : IsUnit a) (hb : IsUnit b) (i : Fin (n + 2)) :
    dividedBasis a w b c ha hb hf hd i = mk f (P i) := by
  unfold dividedBasis
  exact Basis.mk_apply _ _ _

end QPainleve.ToricQConnection.Spectral
