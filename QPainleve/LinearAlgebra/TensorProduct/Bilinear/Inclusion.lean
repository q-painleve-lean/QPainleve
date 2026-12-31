/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Bilinear images on generators after scalar extension

Test an inclusion on the second argument using generators over the
original ring, even if the first argument is a new submodule that only
appears after extending scalars.
-/

public section

open scoped TensorProduct

namespace Submodule

variable {R S M V W κ : Type*}

section Semiring

variable [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]

/-- The images of the original generators suffice to compute the
bilinear image against any submodule over the new base. -/
theorem map₂_baseChange₂_span_range (b : M →ₗ[R] V →ₗ[R] W) (v : κ → V)
    (L : Submodule S (S ⊗[R] M)) :
    map₂ (b.baseChange₂ S) L ((span R (Set.range v)).baseChange S) =
      ⨆ j, L.map ((b.flip (v j)).baseChange S) := by
  rw [baseChange_span, ← Set.range_comp, span_range_eq_iSup, map₂_iSup_right]
  refine iSup_congr fun j ↦ ?_
  rw [map₂_span_singleton_eq_map_flip, LinearMap.flip_baseChange₂, Function.comp_apply,
    TensorProduct.mk_apply, LinearMap.baseChange₂_tmul, one_smul]

end Semiring

variable [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid V] [Module R V] [AddCommGroup W] [Module R W]

/-- Testing the equations obtained by projection to the original target
quotient detects the inclusion of images over any test algebra. -/
theorem map₂_baseChange₂_span_range_le_baseChange_iff (b : M →ₗ[R] V →ₗ[R] W)
    (v : κ → V) (Q : Submodule R W) (L : Submodule S (S ⊗[R] M)) :
    map₂ (b.baseChange₂ S) L ((span R (Set.range v)).baseChange S) ≤ Q.baseChange S ↔
      ∀ j, L ≤ LinearMap.ker ((Q.mkQ.comp (b.flip (v j))).baseChange S) := by
  rw [map₂_baseChange₂_span_range, iSup_le_iff]
  apply forall_congr'
  intro j
  rw [LinearMap.baseChange_comp, LinearMap.ker_comp, LinearMap.ker_baseChange_of_surjective S
    Q.mkQ Q.mkQ_surjective, ker_mkQ, map_le_iff_le_comap]

end Submodule
