/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Basic
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Order.Extension.Refine

import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The intersection pairing of a charge family

Restrict the ordered determinant pairing to integral relations and take the
intersection sign. Symmetry on the kernel makes the pairing unique given its
diagonal, so neither the basis nor the order refining angular ties matters.
-/

public noncomputable section

open LinearMap (BilinForm)

namespace QPainleve.Toric

section Pairing

variable {N ι : Type*} [AddCommGroup N] (b : Module.Basis (Fin 2) ℤ N)
  [Fintype ι] (v : ι → N)

local notation "K" => LinearMap.ker (Fintype.linearCombination ℤ v)

/-- The integral intersection form on relations of the labeled charges. -/
def relationIntersectionForm : BilinForm ℤ K :=
  let := TauCeti.refineLinearOrder (chargeAngle b ∘ v)
  (-((BilinForm.orderedForm (-b.detDualEquiv.toLinearMap) v).restrict K))

/-- The angular order gives the intersection pairing by restricting the negative
of the ordered form to the charge kernel. -/
theorem relationIntersectionForm_def :
    letI := TauCeti.refineLinearOrder (chargeAngle b ∘ v)
    relationIntersectionForm b v =
      -((BilinForm.orderedForm (-b.detDualEquiv.toLinearMap) v).restrict K) := (rfl)

/-- The alternating part of the ordered pairing vanishes on relations. -/
theorem isSymm_relationIntersectionForm : (relationIntersectionForm b v).IsSymm := by
  let := TauCeti.refineLinearOrder (chargeAngle b ∘ v)
  rw [relationIntersectionForm_def]
  have h := BilinForm.isSymm_orderedForm_restrict_ker (ω := -b.detDualEquiv.toLinearMap)
    (fun z ↦ by simp [b.detDualEquiv_self]) v
  exact h.neg

/-- Mutual intersection in the labeled charge coordinates. Equal angles contribute
nothing to the determinant sum, including repeated charges. -/
theorem relationIntersectionForm_apply (x y : K) :
    relationIntersectionForm b v x y = -(∑ i, x.val i * y.val i) +
      ∑ i, ∑ j with chargeAngle b (v i) < chargeAngle b (v j),
        b.detDualEquiv (v i) (v j) * x.val i * y.val j := by
  let := TauCeti.refineLinearOrder (chargeAngle b ∘ v)
  rw [relationIntersectionForm_def, BilinForm.neg_apply, BilinForm.restrict_apply,
    LinearMap.domRestrict_apply]
  rw [orderedForm_apply_of_det_ne_zero b v (chargeAngle b ∘ v), neg_sub, sub_eq_neg_add]
  · rfl
  · intro i j h
    have hne : chargeAngle b (v i) ≠ chargeAngle b (v j) :=
      mt (detDualEquiv_eq_zero_of_chargeAngle_eq b) h
    simp [TauCeti.refineLinearOrder_lt_iff, hne]

/-- The diagonal has the intersection sign, opposite to the relation norm. -/
@[simp] theorem relationIntersectionForm_self (x : K) :
    relationIntersectionForm b v x x = -relationNorm b v x := by
  rw [relationIntersectionForm_apply, relationNorm_apply, chargeNorm_apply, neg_sub,
    sub_eq_neg_add]
  simp only [Function.comp_apply, sq]

/-- The diagonal quadratic form is the negative of the integral relation norm. -/
@[simp] theorem toQuadraticMap_relationIntersectionForm :
    (relationIntersectionForm b v).toQuadraticMap = -relationNorm b v := by
  ext x
  exact relationIntersectionForm_self b v x

/-- The polar form is twice the negative intersection pairing, even when some
charges are nonprimitive. -/
@[simp] theorem polarBilin_relationNorm :
    (relationNorm b v).polarBilin = -((2 : ℤ) • relationIntersectionForm b v) := by
  have h : relationNorm b v = (-relationIntersectionForm b v).toQuadraticMap := by
    rw [LinearMap.BilinMap.toQuadraticMap_neg, toQuadraticMap_relationIntersectionForm, neg_neg]
  ext x y
  rw [h, QuadraticMap.polarBilin_apply_apply,
    (isSymm_relationIntersectionForm b v).neg.polar_toQuadraticMap]
  simp

/-- A symmetric integral pairing is the pullback of the relation pairing as soon as
its squares are the negatives of the corresponding relation norms. -/
theorem eq_relationIntersectionForm_comp {M : Type*} [AddCommGroup M] [Module ℤ M]
    {B : BilinForm ℤ M} (hB : B.IsSymm) (f : M →ₗ[ℤ] K)
    (h : ∀ x, B x x = -relationNorm b v (f x)) :
    B = (relationIntersectionForm b v).compl₁₂ f f := by
  apply sub_eq_zero.mp
  apply TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt
    (IsRegular.of_ne_zero (by decide : (2 : ℤ) ≠ 0)).left
    (hB.sub ((isSymm_relationIntersectionForm b v).compl₁₂ f))
  intro x
  change B x x - relationIntersectionForm b v (f x) (f x) = 0
  rw [h, relationIntersectionForm_self, sub_self]

/-- Changing the integral basis, including reversing orientation, preserves the pairing. -/
theorem relationIntersectionForm_eq (c : Module.Basis (Fin 2) ℤ N) :
    relationIntersectionForm c v = relationIntersectionForm b v :=
  eq_relationIntersectionForm_comp b v (isSymm_relationIntersectionForm c v) LinearMap.id
    fun x ↦ by rw [relationIntersectionForm_self, relationNorm_eq b v c, LinearMap.id_apply]

/-- The polar radical of the relation norm is the kernel of the integral pairing. -/
theorem radical_relationNorm :
    (relationNorm b v).radical = (relationIntersectionForm b v).ker := by
  rw [QuadraticMap.radical_eq_ker_polarBilin_of_isAddTorsionFree]
  ext x
  simp [LinearMap.mem_ker, LinearMap.ext_iff]

/-- Every relation is orthogonal to the polar radical of the norm. -/
theorem relationIntersectionForm_eq_zero_of_mem_radical (x : K) {d : K}
    (hd : d ∈ (relationNorm b v).radical) : relationIntersectionForm b v x d = 0 :=
  (LinearMap.BilinForm.isSymm_iff.mp
    (isSymm_relationIntersectionForm b v)).isRefl.apply_eq_zero_of_mem_ker x
      (radical_relationNorm b v ▸ hd)

/-- Relabeling the charges gives an isometry through the induced kernel equivalence. -/
theorem relationIntersectionForm_reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι) :
    BilinForm.congr (Fintype.kerLinearCombinationCompEquiv ℤ e v)
      (relationIntersectionForm b (v ∘ e)) = relationIntersectionForm b v := by
  ext x y
  let := TauCeti.refineLinearOrder (chargeAngle b ∘ v)
  let := TauCeti.refineLinearOrder (chargeAngle b ∘ (v ∘ e))
  simp only [BilinForm.congr_apply, relationIntersectionForm_def, BilinForm.neg_apply,
    BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    Fintype.coe_kerLinearCombinationCompEquiv_symm_apply]
  apply congrArg Neg.neg
  apply BilinForm.orderedForm_comp_equiv
  intro i j h
  have hne : chargeAngle b (v (e i)) ≠ chargeAngle b (v (e j)) := by
    intro he
    exact h (by simp [detDualEquiv_eq_zero_of_chargeAngle_eq b he])
  simp [TauCeti.refineLinearOrder_lt_iff, hne]

end Pairing

variable {N ι : Type*} [AddCommGroup N] [Fintype ι] (v : ι → N)
    [hN : Nonempty (Module.Basis (Fin 2) ℤ N)]

local notation "K" => LinearMap.ker (Fintype.linearCombination ℤ v)

/-- An integral lift of the negative intersection functional to label
coordinates. Such a lift is auxiliary and need not be unique. -/
def IsCorootLift (α : K) (l : ι → ℤ) : Prop :=
  ∀ x : K, l ⬝ᵥ x.val = -relationIntersectionForm (Classical.choice hN) v α x

variable {α d : LinearMap.ker (Fintype.linearCombination ℤ v)} {l : ι → ℤ}

theorem isCorootLift_iff (b : Module.Basis (Fin 2) ℤ N) :
    IsCorootLift v α l ↔ ∀ x : K, l ⬝ᵥ x.val = -relationIntersectionForm b v α x := by
  rw [IsCorootLift, relationIntersectionForm_eq (Classical.choice hN) v b]

open scoped Matrix in
/-- The transpose of the ordered pairing sends a relation to a coroot lift. -/
theorem exists_isCorootLift (α : K) : ∃ l, IsCorootLift v α l := by
  let b := Classical.choice hN
  let := TauCeti.refineLinearOrder (chargeAngle b ∘ v)
  let M := BilinForm.orderedFormMatrix (-b.detDualEquiv.toLinearMap) v
  refine ⟨Mᵀ *ᵥ α.val, fun x ↦ ?_⟩
  have he := relationIntersectionForm_def b v
  rw [he, LinearMap.neg_apply, LinearMap.neg_apply, neg_neg]
  change Mᵀ *ᵥ α.val ⬝ᵥ x.val = BilinForm.orderedForm (-b.detDualEquiv.toLinearMap) v α.val x.val
  rw [BilinForm.orderedForm_def, Matrix.toBilin'_apply', dotProduct_comm,
    Matrix.dotProduct_transpose_mulVec]

namespace IsCorootLift

variable {v} {b : Module.Basis (Fin 2) ℤ N} (hl : IsCorootLift v α l)

include hl in
theorem orthogonal (hd : d ∈ (relationNorm b v).radical) : l ⬝ᵥ d.val = 0 := by
  rw [(isCorootLift_iff v b).mp hl,
    relationIntersectionForm_eq_zero_of_mem_radical b v _ hd, neg_zero]

end IsCorootLift

end QPainleve.Toric
