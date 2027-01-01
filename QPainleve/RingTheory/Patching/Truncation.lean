/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.FormalGlueing.Torsion

/-! # Truncation of isomorphisms modulo ideals -/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {I J : Ideal R}

/-- An isomorphism modulo an ideal descends to every larger ideal, in particular
from a thickening to any lower order. No flatness assumption is needed. -/
theorem quotientMap_bijective_of_le (h : I ≤ J)
    (hq : Function.Bijective (quotientMap (I.map (algebraMap R S)) (algebraMap R S) le_comap_map)) :
    Function.Bijective (quotientMap (J.map (algebraMap R S)) (algebraMap R S) le_comap_map) := by
  have ht : Module.IsTorsionBySet R (R ⧸ J) I :=
    (Module.isTorsionBySet_quotient_iff _ _).mpr fun x _ ha ↦ J.mul_mem_right x (h ha)
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J
  have hb := e.symm.bijective.comp
    (TauCeti.tensorProduct_mk_bijective_of_isTorsionBySet hq ht)
  convert hb using 1
  funext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [quotientMap_mk, Function.comp_apply, TensorProduct.mk_apply, e,
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, Algebra.smul_def, mul_one]
  exact (IsScalarTower.algebraMap_apply R S (S ⧸ J.map (algebraMap R S)) x).symm

end Ideal
