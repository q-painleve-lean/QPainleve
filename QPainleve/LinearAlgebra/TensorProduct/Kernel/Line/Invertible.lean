/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Kernel.Line.Normalized
public import QPainleve.RingTheory.FittingIdeal.Kernel

/-! # The kernel line in normalized coordinates -/

public section

open Module TauCeti Submodule

namespace LinearMap.KernelLine

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N) (c : Dual R M) (hc : span R {(range d.dualMap).mkQ c} = ⊤)
    (S : Type*) [CommRing S] [Algebra R S]

include hc in
/-- In a chart given by a cyclic generator of the dual cokernel, the
kernel is a line precisely when there is a unique solution with that
coordinate equal to one. The chart hypothesis supplies the dimension bound. -/
theorem invertible_ker_baseChange_iff_existsUnique_normalized :
    Module.Invertible S (ker (d.baseChange S)) ↔
      ∃! x : ker (d.rTensor S), tensorEquivDualHom R M S x.val c = 1 := by
  let Q := Dual R M ⧸ range d.dualMap
  have hs : Function.Surjective (toSpanSingleton R Q ((range d.dualMap).mkQ c)) := by
    rw [← range_eq_top, range_toSpanSingleton]
    exact hc
  have hd := (d.fittingIdeal_coker_dualMap_eq_top_iff 1).mp
    (fittingIdeal_eq_top_of_surjective hs (CommSemiring.finrank_self R).le)
  rw [existsUnique_normalized_iff d c hc, d.invertible_ker_baseChange_iff_annihilator_le_ker hd]

/-- Over a local base a single coordinate, chosen on the closed fibre,
tests invertibility simultaneously for all test algebras. -/
theorem exists_coordinate_invertible_ker_baseChange_iff [IsLocalRing R]
    (hd : finrank (IsLocalRing.ResidueField R)
      (ker (d.baseChange (IsLocalRing.ResidueField R))) ≤ 1) :
    ∃ c : Dual R M, ∀ (S : Type*) [CommRing S] [Algebra R S],
      Module.Invertible S (ker (d.baseChange S)) ↔
        ∃! x : ker (d.rTensor S), tensorEquivDualHom R M S x.val c = 1 := by
  obtain ⟨c, hc⟩ := d.exists_generator_dualCokernel hd
  exact ⟨c, fun S _ _ ↦ invertible_ker_baseChange_iff_existsUnique_normalized d c hc S⟩

end LinearMap.KernelLine
