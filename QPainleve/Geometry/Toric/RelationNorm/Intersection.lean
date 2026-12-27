/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.Order.Extension.Refine

/-!
# The intersection pairing of a charge family

Restrict the ordered determinant pairing to integral relations and take the
intersection sign. Symmetry on the kernel makes the pairing unique given its
diagonal, so neither the basis nor the order refining angular ties matters.
-/

public noncomputable section

open LinearMap (BilinForm)

namespace QPainleve.Toric

variable {N ι : Type*} [AddCommGroup N] (b : Module.Basis (Fin 2) ℤ N)
  [Fintype ι] (v : ι → N)

local notation "K" => LinearMap.ker (Fintype.linearCombination ℤ v)

/-- The integral intersection form on relations of the labeled charges. -/
def relationIntersectionForm : BilinForm ℤ K :=
  let := TauCeti.refineLinearOrder (chargeAngle b ∘ v)
  (-((BilinForm.orderedForm (-b.detDualEquiv.toLinearMap) v).restrict K))

/-- The alternating part of the ordered pairing vanishes on relations. -/
theorem isSymm_relationIntersectionForm : (relationIntersectionForm b v).IsSymm := by
  let := TauCeti.refineLinearOrder (chargeAngle b ∘ v)
  have h := BilinForm.isSymm_orderedForm_restrict_ker (ω := -b.detDualEquiv.toLinearMap)
    (fun z ↦ by simp [b.detDualEquiv_self]) v
  exact ⟨fun x y ↦ congrArg Neg.neg (h.eq x y)⟩

/-- The diagonal has the intersection sign, opposite to the relation norm. -/
@[simp] theorem relationIntersectionForm_self (x : K) :
    relationIntersectionForm b v x x = -relationNorm b v x := by
  let := TauCeti.refineLinearOrder (chargeAngle b ∘ v)
  rw [relationNorm_apply, chargeNorm_eq_orderedForm]
  · rfl
  · intro i j h
    have hne : chargeAngle b (v i) ≠ chargeAngle b (v j) :=
      mt (detDualEquiv_eq_zero_of_chargeAngle_eq b) h
    simp [TauCeti.refineLinearOrder_lt_iff, hne]

/-- The polar form is twice the negative intersection pairing, even when some
charges are nonprimitive. -/
theorem polarBilin_relationNorm (x y : K) :
    (relationNorm b v).polarBilin x y = -(2 * relationIntersectionForm b v x y) := by
  have h := (isSymm_relationIntersectionForm b v).apply_add_self x y
  simp only [relationIntersectionForm_self] at h
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  omega

/-- A symmetric integral pairing with the prescribed squares is the intersection form.
This comparison requires no division in the coefficient ring. -/
theorem eq_relationIntersectionForm {B : BilinForm ℤ K} (hB : B.IsSymm)
    (h : ∀ x, B x x = -relationNorm b v x) : B = relationIntersectionForm b v := by
  ext x y
  have hx := hB.apply_add_self x y
  rw [h, h, h] at hx
  have hp := polarBilin_relationNorm b v x y
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] at hp
  omega

/-- Changing the integral basis, including reversing orientation, preserves the pairing. -/
theorem relationIntersectionForm_eq (c : Module.Basis (Fin 2) ℤ N) :
    relationIntersectionForm c v = relationIntersectionForm b v :=
  eq_relationIntersectionForm b v (isSymm_relationIntersectionForm c v)
    fun x ↦ by rw [relationIntersectionForm_self, relationNorm_eq b v c]

/-- The polar radical of the relation norm is the kernel of the integral pairing. -/
theorem radical_relationNorm :
    (relationNorm b v).radical = (relationIntersectionForm b v).ker := by
  rw [QuadraticMap.radical_eq_ker_polarBilin_of_isAddTorsionFree]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, polarBilin_relationNorm]
  exact forall_congr' fun y ↦ by omega

/-- Relabeling the charges gives an isometry through the induced kernel equivalence. -/
theorem relationIntersectionForm_reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι) (x y : K) :
    let f := (Fintype.kerLinearCombinationCompEquiv ℤ e v).symm
    relationIntersectionForm b (v ∘ e) (f x) (f y) = relationIntersectionForm b v x y := by
  intro f
  let B := relationIntersectionForm b (v ∘ e)
  suffices B.compl₁₂ f.toLinearMap f.toLinearMap = relationIntersectionForm b v from
    LinearMap.congr_fun₂ this x y
  apply eq_relationIntersectionForm _ _ ((isSymm_relationIntersectionForm b (v ∘ e)).compl₁₂ _)
  intro z
  change B (f z) (f z) = _
  simp only [B, relationIntersectionForm_self, relationNorm_apply, chargeNorm_apply, f,
    Fintype.coe_kerLinearCombinationCompEquiv_symm_apply, Finset.sum_filter, Function.comp_apply]
  congr 2
  · exact e.sum_comp (fun i ↦ z.val i ^ 2)
  · refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    exact Fintype.sum_equiv e _ _ fun j ↦ rfl

end QPainleve.Toric
