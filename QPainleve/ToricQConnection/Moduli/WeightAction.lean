/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.WeightAction.Basic
public import QPainleve.ToricQConnection.Filtration.Weight.Basic
public import QPainleve.ToricQConnection.Moduli.Translation

/-!
# Weight lines of a trivialized filtered module

Evaluation at a boundary multiplies the section coordinate by the
corresponding centre coordinate. The normalized operator acts on each
grade by the prescribed power of the quantum parameter.
-/

public noncomputable section

open Module TauCeti Multiplicative
open TwistedMonoidAlgebra (of)
open CategoryTheory QPainleve.IntegralTorus

universe w u

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {hN : finrank ℤ N = 2}

namespace QPainleve.ToricQConnection

variable {ι R : Type*} [Fintype ι] [CommRing R] {v : ι → N} {d : ι → ℤ}
    {q : Rˣ} {t : ι → Rˣ}

/-- In a chosen origin the weight filtration is exactly the affine toric
filtration. The section with coordinate `b` evaluates to `b * t i`. -/
theorem hasWeightFiltration_iff_of_action {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R M) (P : ι → ℤ → Submodule R M) :
    HasWeightFiltration.{w} (L := fun _ ↦ R) (weightAction ρ)
        (fun m i ↦ m (v i)) (fun i ↦ o.intersectionForm (v i))
        (fun i ↦ (Units.mulRightLinearEquiv R (t i)).toLinearMap) d q P ↔
      HasToricFiltration.{w} (fun m ↦ ρ (of (ofAdd m))) (fun (m : Dual ℤ N) i ↦ m (v i))
        (fun i ↦ ρ (of (ofAdd (o.intersectionForm (v i))))) d q t P := by
  rw [HasWeightFiltration.iff_chart (fun _ ↦ 1)
    (fun _ ↦ Ideal.span_singleton_one) t (fun i ↦ one_mul _)]
  simp only [weightAction_one]

namespace FilteredModule

variable (X : FilteredModule.{w, u} o hN v d q t)

/-- Every filtered torus module gives the bilinear action on its weight lines. -/
theorem weightFiltration :
    HasWeightFiltration.{w} (L := fun _ ↦ R) (weightAction X.action)
      (fun m i ↦ m (v i)) (fun i ↦ o.intersectionForm (v i))
      (fun i ↦ (Units.mulRightLinearEquiv R (t i)).toLinearMap) d q X.step :=
  (hasWeightFiltration_iff_of_action _ _).mpr X.filtration

/-- The normalized boundary operator acts by the section evaluating to one. -/
def normalized (i : ι) : Module.End R X.carrier :=
  weightAction X.action (o.intersectionForm (v i)) ((Units.mulRightLinearEquiv R (t i)).symm 1)

/-- The normalized operator is the weight action at the inverse image of one. -/
theorem normalized_def (i : ι) :
    X.normalized i = weightAction X.action (o.intersectionForm (v i))
      ((Units.mulRightLinearEquiv R (t i)).symm 1) := by rfl

/-- The chosen origin gives the inverse centre coordinate as the normalizing factor. -/
theorem normalized_eq_smul (i : ι) :
    X.normalized i = ((t i)⁻¹ : Rˣ).val • X.action (of (ofAdd (o.intersectionForm (v i)))) := by
  rw [normalized_def, Units.symm_mulRightLinearEquiv_apply, one_mul, weightAction_eq_smul]

/-- On the successive quotient the normalized action is the degree power of `q`. -/
theorem normalized_sub_mem (i : ι) (n : ℤ) {x : X.carrier} (hx : x ∈ X.step i n) :
    X.normalized i x - (q ^ n : Rˣ).val • x ∈ X.step i (n + 1) := by
  rw [normalized_def]
  exact (HasWeightFiltration.scalar_iff_normalized _
    (Units.mulRightLinearEquiv R (t i)) _ _ _).mp
    (X.weightFiltration.scalar i n x hx)

/-- Normalized boundary operators commute past homogeneous sections with
the factor determined by the value of the character on the ray. -/
theorem normalized_mul_weightAction (i : ι) (m : Dual ℤ N) (b : R) :
    X.normalized i * weightAction X.action m b = (q ^ m (v i) : Rˣ).val •
      (weightAction X.action m b * X.normalized i) := by
  rw [normalized_eq_smul, weightAction_eq_smul, smul_mul_assoc, mul_smul_comm,
    ← map_mul, oriented_boundary_mul, map_smul, smul_mul_assoc, mul_smul_comm, ← map_mul]
  simp only [smul_smul]
  congr 1
  ac_rfl

section Translation

variable {s : ι → Rˣ} (γ : Multiplicative (Dual ℤ N) →* Rˣ)
    (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i)

/-- Changing the origin scales both the monomial and its evaluation
by the same character, leaving the normalized operator unchanged. -/
@[simp] theorem translate_obj_normalized (i : ι) :
    ((translate γ hs).obj X).normalized i = X.normalized i := by
  rw [normalized_eq_smul, translate_obj_action_of, normalized_eq_smul, ← hs,
    mul_inv_rev, ← mul_smul, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- Simplify on the original carrier before rewriting the functor. -/
@[simp↓] theorem translateEquivalence_functor_obj_normalized (i : ι) :
    ((translateEquivalence γ hs).functor.obj X).normalized i = X.normalized i :=
  X.translate_obj_normalized γ hs i

/-- The inverse change of origin also preserves the normalized operator. -/
@[simp↓] theorem translateEquivalence_inverse_obj_normalized
    (Y : FilteredModule.{w, u} o hN v d q s) (i : ι) :
    ((translateEquivalence γ hs).inverse.obj Y).normalized i = Y.normalized i :=
  Y.translate_obj_normalized γ⁻¹ (fun j ↦ by rw [← hs, inv_apply, inv_mul_cancel_left]) i

end Translation

section Shift

variable {h : ι → ℤ} {s : ι → Rˣ} (hh : h ⬝ᵥ d = 0) (hs : SplitTorus.shiftCenters q h t = s)

/-- Shifting each step by its label's index rescales the normalized operator
by the inverse power of the quantum parameter. -/
@[simp] theorem shift_obj_normalized (i : ι) :
    ((shift hh hs).obj X).normalized i = (q ^ (-h i) : Rˣ).val • X.normalized i := by
  subst s
  rw [normalized_eq_smul, shift_obj_action, normalized_eq_smul, SplitTorus.shiftCenters_apply,
    mul_inv, Units.val_mul, mul_smul, zpow_neg]

/-- The forward shift rescales the normalized operator on the original carrier. -/
@[simp↓] theorem shiftEquivalence_functor_obj_normalized (i : ι) :
    ((shiftEquivalence hh hs).functor.obj X).normalized i =
      (q ^ (-h i) : Rˣ).val • X.normalized i :=
  X.shift_obj_normalized hh hs i

/-- The inverse shift rescales the normalized operator by the opposite power. -/
@[simp↓] theorem shiftEquivalence_inverse_obj_normalized
    (Y : FilteredModule.{w, u} o hN v d q s) (i : ι) :
    ((shiftEquivalence hh hs).inverse.obj Y).normalized i =
      (q ^ h i : Rˣ).val • Y.normalized i := by
  simpa only [Pi.neg_apply, neg_neg] using! Y.shift_obj_normalized (h := -h)
    (by rw [neg_dotProduct, hh, neg_zero])
    (by rw [← hs, SplitTorus.shiftCenters_add, neg_add_cancel, SplitTorus.shiftCenters_zero]) i

end Shift

variable {X} {Y : FilteredModule.{w, u} o hN v d q t}

/-- A filtered intertwiner respects every homogeneous section. -/
theorem Arrow.intertwine_weightAction (f : X ⟶ Y) (m : Dual ℤ N) (b : R) :
    Function.Semiconj f.equiv (weightAction X.action m b) (weightAction Y.action m b) :=
  (intertwines_iff_weightAction _ _ f.equiv.toLinearMap).mp f.intertwine m b

/-- The normalized operators are natural in filtered intertwiners. -/
theorem Arrow.intertwine_normalized (f : X ⟶ Y) (i : ι) :
    Function.Semiconj f.equiv (X.normalized i) (Y.normalized i) := by
  rw [normalized_def, normalized_def]
  exact f.intertwine_weightAction _ _

end FilteredModule
end QPainleve.ToricQConnection
