/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
public import QPainleve.Algebra.Module.Submodule.Pointwise

/-! # The action of an integral torus operator pair on submodules -/

public section

open scoped Pointwise

namespace QPainleve.IntegralTorus

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    {q : Rˣ} (p : Operators q A)

/-- The two operators commute on the lattice of submodules, including for
negative powers. -/
theorem Operators.zpow_smul_comm (i j : ℤ) (L : Submodule R M) :
    p.F ^ i • p.X ^ j • L = p.X ^ j • p.F ^ i • L := by
  rw [← mul_smul, p.zpow_comm, mul_smul, mul_smul, Submodule.units_map_algebraMap_smul]

namespace Operators

variable (p : Operators q (Module.End R M))

/-- Torus invariance can be checked on the two families of pure powers.
The integral normalization uses only units, so this also works over rings. -/
theorem mapsTo_lift_iff (P : Submodule R M) :
    (∀ a, Set.MapsTo (p.lift a) P P) ↔
      (∀ i : ℤ, Set.MapsTo (p.X ^ i).val P P) ∧
      (∀ j : ℤ, Set.MapsTo (p.F ^ j).val P P) := by
  have h (m : ℤ × ℤ) (x : M) : p.lift (Z q m) x ∈ P ↔
      (p.X ^ m.1).val ((p.F ^ m.2).val x) ∈ P := by
    rw [lift_Z, LinearMap.smul_apply, P.smul_mem_iff_of_isUnit (q ^ weight m).isUnit]
    rfl
  constructor
  · intro hp
    constructor
    · intro i x hx
      simpa using (h (i, 0) x).mp (hp _ hx)
    · intro j x hx
      simpa using (h (0, j) x).mp (hp _ hx)
  · rintro ⟨hu, hv⟩ a x hx
    change p.lift a x ∈ P
    have ha : a ∈ Submodule.span R (Set.range (basis q)) := by
      rw [(basis q).span_eq]
      exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨m, rfl⟩ := ha
      rw [basis_apply]
      exact (h m x).mpr (hu _ (hv _ hx))
    | zero => simp
    | add a b _ _ ha hb => simpa only [map_add, LinearMap.add_apply] using P.add_mem ha hb
    | smul c a _ ha => simpa only [map_smul, LinearMap.smul_apply] using P.smul_mem c ha

end Operators

end QPainleve.IntegralTorus
