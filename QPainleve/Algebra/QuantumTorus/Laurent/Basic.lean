/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.OperatorAction
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import QPainleve.Algebra.Polynomial.Laurent.Submodule
import QPainleve.RingTheory.Noetherian.Semilinear

/-! # Integral torus submodules in Laurent coordinates -/

public noncomputable section

open scoped LaurentPolynomial Pointwise
open LaurentPolynomial TauCeti

namespace QPainleve.IntegralTorus.Operators

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {q : Rˣ}
    (p : Operators q (Module.End R M))

variable [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    (hx : Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = p.X.val)

/-- The shift of a torus representation is semilinear for the Laurent action
whose variable acts as the coordinate operator. -/
def laurentShift : M →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] M where
  toFun := p.F.val
  map_add' := map_add p.F.val
  map_smul' a x := by
    change p.F.val (a • x) = rescaleEquiv q a • p.F.val x
    rw [rescaleEquiv_apply]
    apply LinearMap.map_smul_of_map_T_one_smul
    intro y
    have hX (z : M) : (T 1 : R[T;T⁻¹]) • z = p.X.val z := DFunLike.congr_fun hx z
    rw [rescale_T, zpow_one, mul_smul, laurentPolynomialC_smul, hX, hX]
    exact DFunLike.congr_fun (congrArg Units.val p.relation) y

@[simp]
theorem laurentShift_apply (x : M) : p.laurentShift hx x = p.F.val x := by rfl

theorem laurentShift_bijective : Function.Bijective (p.laurentShift hx) := by
  exact MulAction.bijective p.F

/-- In the Noetherian case a Laurent submodule is a torus submodule precisely
when it is preserved in the forward direction by the shift. -/
theorem mapsTo_lift_restrictScalars_iff [IsNoetherian R[T;T⁻¹] M]
    (P : Submodule R[T;T⁻¹] M) :
    (∀ a, Set.MapsTo (p.lift a) (P.restrictScalars R) (P.restrictScalars R)) ↔
      Set.MapsTo (p.laurentShift hx) P P := by
  rw [mapsTo_lift_iff]
  constructor
  · intro hp x hx'
    simpa only [zpow_one, laurentShift_apply, Submodule.coe_restrictScalars] using hp.2 1 hx'
  · intro hp
    constructor
    · intro n x hx'
      rw [← AlgHom.apply_laurentPolynomial_T_of_apply_T_one hx]
      exact P.smul_mem _ hx'
    · have hfix : p.F ∈ MulAction.stabilizer (Module.End R M)ˣ (P : Set M) := by
        rw [MulAction.mem_stabilizer_iff]
        have he := Submodule.image_eq_self_of_mapsTo (p.laurentShift_bijective hx).2 hp
        exact (Set.image_congr' rfl (p.laurentShift_apply hx)).symm.trans he
      intro n x hx'
      exact (MulAction.mem_stabilizer_iff.mp
        (Subgroup.zpow_mem _ hfix n)).le (Set.smul_mem_smul_set hx')

variable [IsNoetherian R[T;T⁻¹] M]

/-- Passing between a torus submodule and its Laurent module structure
does not change the underlying set. -/
def laurentOrderIso :
    {P : Submodule R M // ∀ a, Set.MapsTo (p.lift a) P P} ≃o
      {P : Submodule R[T;T⁻¹] M // Set.MapsTo (p.laurentShift hx) P P} where
  toFun P := by
    have hX := ((p.mapsTo_lift_iff P.val).mp P.prop).1
    have hmap : P.val.map (Algebra.lsmul R R M (T 1 : R[T;T⁻¹])) = P.val := by
      rw [hx]
      apply le_antisymm
      · apply Submodule.map_le_iff_le_comap.mpr
        intro x hx'
        simpa only [zpow_one, Submodule.mem_comap, SetLike.mem_coe] using hX 1 hx'
      · intro x hx'
        refine ⟨(p.X⁻¹).val x, ?_, ?_⟩
        · simpa using hX (-1) hx'
        · exact smul_inv_smul p.X x
    let Q := Submodule.laurentOfMapEq hmap
    exact ⟨Q, (p.mapsTo_lift_restrictScalars_iff hx Q).mp (by simpa [Q] using P.prop)⟩
  invFun P := ⟨P.val.restrictScalars R, (p.mapsTo_lift_restrictScalars_iff hx P.val).mpr P.prop⟩
  left_inv _ := Subtype.ext (Submodule.restrictScalars_laurentOfMapEq _)
  right_inv _ := Subtype.ext (Submodule.laurentOfMapEq_restrictScalars _)
  map_rel_iff' := by
    intro P Q
    simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk, IsMemLE.le_iff_mem_imp_mem,
      Submodule.mem_laurentOfMapEq]
    rfl

@[simp]
theorem laurentOrderIso_apply
    (P : {P : Submodule R M // ∀ a, Set.MapsTo (p.lift a) P P}) :
    (p.laurentOrderIso hx P).val.restrictScalars R = P.val :=
  Submodule.restrictScalars_laurentOfMapEq _

@[simp]
theorem mem_laurentOrderIso
    (P : {P : Submodule R M // ∀ a, Set.MapsTo (p.lift a) P P}) {x : M} :
    x ∈ (p.laurentOrderIso hx P).val ↔ x ∈ P.val := by
  rw [← Submodule.restrictScalars_mem R, laurentOrderIso_apply]

@[simp]
theorem laurentOrderIso_symm_apply
    (P : {P : Submodule R[T;T⁻¹] M // Set.MapsTo (p.laurentShift hx) P P}) :
    ((p.laurentOrderIso hx).symm P).val = P.val.restrictScalars R := by rfl

end QPainleve.IntegralTorus.Operators
