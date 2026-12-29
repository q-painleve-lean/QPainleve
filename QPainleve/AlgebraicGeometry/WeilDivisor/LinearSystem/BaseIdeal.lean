/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.CartierDivisor.Support
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.BaseIdeal
public import QPainleve.AlgebraicGeometry.CartierDivisor.ZeroDivisor
public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.FixedPart
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.IdealSheaf

import QPainleve.AlgebraicGeometry.IdealSheaf.Stalk.Basic
import TauCeti.Topology.NoetherianSpace.ClosedPoints
import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.Topology.KrullDimension.Basic

/-!
# Base ideals and multiplicities of linear systems

For a family of effective Weil divisors on a locally factorial scheme, the base ideal is the
sum of their Cartier ideals. The fixed divisor contributes a common invertible factor.
The residual ideal cuts out the base scheme of the moving system. Its order at a point is
the least order attained by a member of that system.

## References

* P. Hacking, *583C Lecture notes*, §7.2 and Proposition 7.3.
-/

public section

open AlgebraicGeometry TopologicalSpace Order

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk

/-- For a family cut out by nonzero sections, the base ideal is the sum of their actual
zero ideals. In particular the family may consist of all nonzero sections of a subsystem. -/
theorem baseIdeal_range_toWeilDivisor_zeroDivisor (L : InvertibleSheaf X) {ι : Type*}
    (s : ι → Γ(L.obj, ⊤)) (hs : ∀ i, s i ≠ 0) :
    baseIdeal (Set.range fun i ↦ (L.zeroDivisor (hs i)).toWeilDivisor)
      (fun _ ⟨i, hi⟩ ↦ hi ▸
        (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg _).mp
          (L.isEffective_zeroDivisor (hs i))) = L.baseIdeal s := by
  have hzero (i : ι) :
      idealSheaf (L.zeroDivisor (hs i)).toWeilDivisor
        ((Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg _).mp
          (L.isEffective_zeroDivisor (hs i))) = L.zeroIdealSheaf (s i) :=
    (idealSheaf_toWeilDivisor (L.isEffective_zeroDivisor (hs i))).trans
      (L.idealSheaf_zeroDivisor (hs i))
  apply eq_of_forall_ge_iff
  intro I
  rw [baseIdeal_le_iff, L.baseIdeal_le_iff]
  constructor
  · intro h i
    exact (hzero i).symm.trans_le (h _ (Set.mem_range_self i))
  · rintro h D ⟨i, rfl⟩
    exact (hzero i).trans_le (h i)

end

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor
