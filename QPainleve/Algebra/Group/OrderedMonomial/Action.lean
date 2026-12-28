/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Group.OrderedMonomial.Bezout
public import Mathlib.Algebra.Group.Action.Defs
import TauCeti.Algebra.Group.Action.Pow
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Algebra.Ring.Int.Defs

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

variable {H X : Type*} [Group H] [MulAction H X] {p z F : H} {L : X}
    (hz : Commute p z) (hf : Commute p F) (h : F * z = p * z * F)
    (hp : p • L = L)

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
  have e := ordered_smul hz hf h hp hb hg (u * n) (v * n)
  rw [← hn] at e
  rw [← e, ← mul_smul, hz.ordered_mul hf h, correction_smul hz hf hp,
    ordered_smul hz hf h hp hb hg]
  congr 2
  rw [mul_add, mul_add, add_add_add_comm, add_comm, ← hn]

/-- Every choice of degree-one parameter generates the same chain. -/
theorem parameter_zpow_smul_eq {u' v' : ℤ} (hb' : m * u' + a * v' = 1) (n : ℤ) :
    (z ^ u' * F ^ v') ^ n • L = (z ^ u * F ^ v) ^ n • L := by
  rw [hz.ordered_zpow hf h, correction_smul hz hf hp, ordered_smul hz hf h hp hb hg,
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

end MonomialFiber

namespace MulAction

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    {f : X → Y} {z F : G} {z' F' : H}

/-- Intertwining both generators intertwines every ordered monomial. -/
theorem apply_ordered_smul (hz : ∀ x, f (z • x) = z' • f x)
    (hf : ∀ x, f (F • x) = F' • f x) (i j : ℤ) (x : X) :
    f ((z ^ i * F ^ j) • x) = (z' ^ i * F' ^ j) • f x := by
  rw [mul_smul, TauCeti.apply_zpow_smul hz, TauCeti.apply_zpow_smul hf, mul_smul]

end MulAction
