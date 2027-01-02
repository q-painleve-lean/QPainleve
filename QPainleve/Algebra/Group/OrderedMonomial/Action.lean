/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Group.OrderedMonomial.Bezout
import TauCeti.Algebra.Group.Action.Pow

/-!
# Transport along the cyclic lattice chain

An action on the space of lattices remembers the stabilizer of the
starting lattice. The central scalar need only fix this lattice. The
degree-zero turn then fixes every stage, and the degree of an ordered
monomial determines its translation of the chain.
-/

public section

open MulAction

namespace MonomialFiber

section

variable {G X : Type*} [Group G] [MulAction G X] {z F : G} {m a u v : ℤ} {L : ℤ → X}
    (hz : ∀ n, z • L n = L (n + m)) (hF : ∀ n, F • L n = L (n + a))
    (hb : m * u + a * v = 1)

include hz hF in
/-- If the generators translate a family by fixed integers, each ordered
monomial translates it by the corresponding linear combination. -/
theorem ordered_smul_eq_add_of_shift (i j n : ℤ) :
    (z ^ i * F ^ j) • L n = L (n + (m * i + a * j)) := by
  rw [mul_smul, TauCeti.zpow_smul_eq_add_zsmul hF, TauCeti.zpow_smul_eq_add_zsmul hz,
    smul_eq_mul, smul_eq_mul]
  congr 1
  ring

include hz hF hb

/-- The parameter acts on the entire family by a single step,
regardless of the choice of Bézout coefficients. -/
theorem parameter_smul_eq_add_one_of_shift (n : ℤ) :
    (z ^ u * F ^ v) • L n = L (n + 1) := by
  rw [ordered_smul_eq_add_of_shift hz hF, hb]

end

section

variable {H X : Type*} [Group H] [MulAction H X] {p z F : H} {L : X}
    (hz : Commute p z) (hf : Commute p F) (h : F * z = p * z * F)
    (hp : p • L = L)

include hz hf h in
/-- Moving the base variable past an ordered monomial introduces
the central scalar to the power of the second exponent. -/
theorem _root_.Commute.ordered_smul_variable (i j : ℤ) (x : X) :
    (z ^ i * F ^ j) • (z • x) = p ^ j • z • ((z ^ i * F ^ j) • x) := by
  have he := hz.ordered_comm hf h i j 1 0
  rw [zpow_one, zpow_zero, mul_one, mul_one, zero_mul, sub_zero] at he
  rw [← mul_smul, he, mul_smul, mul_smul]

/-- Rescaling the generators by commuting symmetries of a point preserves
all its translates by powers of ordered monomials. -/
theorem ordered_rescale_zpow_smul {b c : H} (hbz : Commute b z) (hbF : Commute b F)
    (hcz : Commute c z) (hcF : Commute c F) (hb : b • L = L) (hc : c • L = L)
    (i j n : ℤ) :
    ((b * z) ^ i * (c * F) ^ j) ^ n • L = (z ^ i * F ^ j) ^ n • L := by
  have he := ((hbz.zpow_zpow i i).mul_right (hbF.zpow_zpow i j)).mul_left
    ((hcz.zpow_zpow j i).mul_right (hcF.zpow_zpow j j))
  have hs : (b ^ i * c ^ j) • L = L := by
    rw [mul_smul, mem_fixedBy.mp (mem_fixedBy_zpow (mem_fixedBy.mpr hc) j),
      mem_fixedBy.mp (mem_fixedBy_zpow (mem_fixedBy.mpr hb) i)]
  rw [hbz.ordered_rescale hcF hcz, he.mul_zpow, (he.zpow_zpow n n).eq, mul_smul,
    mem_fixedBy.mp (mem_fixedBy_zpow (mem_fixedBy.mpr hs) n)]

include hz hf hp in
/-- Central corrections on the orbit of the lattice may be removed
without assuming a trivial action on the whole space. -/
theorem correction_smul (i j k : ℤ) :
    (p ^ k * (z ^ i * F ^ j)) • L = (z ^ i * F ^ j) • L := by
  rw [((hz.zpow_zpow k i).mul_right (hf.zpow_zpow k j)).eq, mul_smul,
    mem_fixedBy.mp (mem_fixedBy_zpow (mem_fixedBy.mpr hp) k)]

include hz hf h hp in
/-- The compensating change of the first exponent after a shear
preserves the whole orbit, for parameters and turns alike. -/
theorem ordered_shear_zpow_smul (i j k n : ℤ) :
    (z ^ (i - k * j) * (z ^ k * F) ^ j) ^ n • L = (z ^ i * F ^ j) ^ n • L := by
  rw [ordered_shear hz hf h,
    ((hz.zpow_zpow _ _).mul_right (hf.zpow_zpow _ _)).mul_zpow,
    ← zpow_mul, hz.ordered_zpow hf h, ← mul_assoc, ← zpow_add,
    correction_smul hz hf hp, correction_smul hz hf hp]

include hz hf h hp in
/-- Raising an ordered monomial to a signed power scales both exponents
on a point fixed by the central factor. -/
theorem ordered_zpow_smul (i j n : ℤ) :
    (z ^ i * F ^ j) ^ n • L = (z ^ (i * n) * F ^ (j * n)) • L := by
  rw [hz.ordered_zpow hf h, correction_smul hz hf hp]

variable {m a u v : ℤ} (hb : m * u + a * v = 1)
    (hg : (z ^ (-a) * F ^ m) • L = L)

include hz hf h hp hb hg

/-- On the starting lattice every monomial acts as the power of
the parameter given by its degree. -/
theorem ordered_smul (i j : ℤ) :
    (z ^ i * F ^ j) • L = (z ^ u * F ^ v) ^ (m * i + a * j) • L := by
  have he := congrArg (fun g : H ↦ g • L) (parameter_mul_turn hz hf h hb i j)
  rwa [correction_smul hz hf hp, mul_smul,
    mem_fixedBy.mp (mem_fixedBy_zpow (mem_fixedBy.mpr hg) _), eq_comm] at he

/-- Every monomial acts on the entire chain by translation through
its degree, including at negative stages. -/
theorem ordered_smul_parameter (i j n : ℤ) :
    (z ^ i * F ^ j) • ((z ^ u * F ^ v) ^ n • L) =
      (z ^ u * F ^ v) ^ (n + (m * i + a * j)) • L := by
  have hn : n = m * (u * n) + a * (v * n) := by
    rw [← mul_assoc, ← mul_assoc, ← add_mul, hb, one_mul]
  rw [ordered_zpow_smul hz hf h hp u v n, ← mul_smul, hz.ordered_mul hf h,
    correction_smul hz hf hp, ordered_smul hz hf h hp hb hg]
  congr 2
  rw [mul_add, mul_add, add_add_add_comm, add_comm, ← hn]

/-- Every choice of degree-one parameter generates the same chain. -/
theorem parameter_zpow_smul_eq {u' v' : ℤ} (hb' : m * u' + a * v' = 1) (n : ℤ) :
    (z ^ u' * F ^ v') ^ n • L = (z ^ u * F ^ v) ^ n • L := by
  rw [ordered_zpow_smul hz hf h hp, ordered_smul hz hf h hp hb hg,
    ← mul_assoc, ← mul_assoc, ← add_mul, hb', one_mul]

/-- The turn fixes every member of the lattice chain. -/
theorem turn_smul_parameter (n : ℤ) :
    (z ^ (-a) * F ^ m) • ((z ^ u * F ^ v) ^ n • L) = (z ^ u * F ^ v) ^ n • L := by
  rw [ordered_smul_parameter hz hf h hp hb hg, mul_neg, mul_comm m a, neg_add_cancel, add_zero]

/-- One step in the base variable is a full period of the chain. -/
theorem variable_smul_parameter (n : ℤ) :
    z • ((z ^ u * F ^ v) ^ n • L) = (z ^ u * F ^ v) ^ (n + m) • L := by
  simpa using ordered_smul_parameter hz hf h hp hb hg 1 0 n

/-- The difference operator translates by the signed numerator. -/
theorem frobenius_smul_parameter (n : ℤ) :
    F • ((z ^ u * F ^ v) ^ n • L) = (z ^ u * F ^ v) ^ (n + a) • L := by
  simpa using ordered_smul_parameter hz hf h hp hb hg 0 1 n

end

/-- If the degree-one parameter generates a family from a starting point fixed by
the central commutator and the degree-zero turn, then the two generators translate
the family by `m` and `a`. -/
theorem smul_eq_of_parameter_zpow {H X : Type*} [Group H] [MulAction H X]
    {p z F : H} {m a u v : ℤ} {L : ℤ → X} {k : ℤ}
    (hz : Commute p z) (hf : Commute p F) (h : F * z = p * z * F)
    (hp : p • L k = L k) (hb : m * u + a * v = 1) (ht : (z ^ (-a) * F ^ m) • L k = L k)
    (he : ∀ t : ℤ, (z ^ u * F ^ v) ^ t • L k = L (k + t)) :
    (∀ n, z • L n = L (n + m)) ∧ ∀ n, F • L n = L (n + a) := by
  constructor
  · intro n
    have H := variable_smul_parameter hz hf h hp hb ht (n - k)
    rwa [he, he, ← add_assoc, add_sub_cancel] at H
  · intro n
    have H := frobenius_smul_parameter hz hf h hp hb ht (n - k)
    rwa [he, he, ← add_assoc, add_sub_cancel] at H

end MonomialFiber
