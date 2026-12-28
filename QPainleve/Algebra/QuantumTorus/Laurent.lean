/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import QPainleve.RingTheory.Noetherian.Semilinear

/-! # Integral torus submodules in Laurent coordinates -/

public noncomputable section

open scoped LaurentPolynomial Pointwise
open LaurentPolynomial TauCeti

namespace QPainleve.IntegralTorus.Operators

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {q : Rˣ}
    (p : Operators q (Module.End R M))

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

include hx in
/-- In a torus-invariant subspace, all Laurent scalars preserve membership. -/
theorem smul_mem_of_mapsTo_lift {P : Submodule R M} (hp : ∀ a, Set.MapsTo (p.lift a) P P)
    (a : R[T;T⁻¹]) {x : M} (hx' : x ∈ P) : a • x ∈ P := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [add_smul]; exact P.add_mem ha hb
  | C_mul_T n a =>
    rw [mul_smul, laurentPolynomialC_smul]
    apply P.smul_mem
    change Algebra.lsmul R R M (T n : R[T;T⁻¹]) x ∈ P
    rw [AlgHom.apply_laurentPolynomial_T_of_apply_T_one hx]
    exact ((p.mapsTo_lift_iff P).mp hp).1 n hx'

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
    let Q : Submodule R[T;T⁻¹] M :=
      { P.val.toAddSubmonoid with
        smul_mem' := fun a _ h ↦ p.smul_mem_of_mapsTo_lift hx P.prop a h }
    exact ⟨Q, (p.mapsTo_lift_restrictScalars_iff hx Q).mp P.prop⟩
  invFun P := ⟨P.val.restrictScalars R, (p.mapsTo_lift_restrictScalars_iff hx P.val).mpr P.prop⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem laurentOrderIso_apply
    (P : {P : Submodule R M // ∀ a, Set.MapsTo (p.lift a) P P}) :
    (p.laurentOrderIso hx P).val.restrictScalars R = P.val := by rfl

@[simp]
theorem laurentOrderIso_symm_apply
    (P : {P : Submodule R[T;T⁻¹] M // Set.MapsTo (p.laurentShift hx) P P}) :
    ((p.laurentOrderIso hx).symm P).val = P.val.restrictScalars R := by rfl

end QPainleve.IntegralTorus.Operators
