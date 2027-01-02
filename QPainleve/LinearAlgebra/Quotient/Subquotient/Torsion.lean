/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.Algebra.Module.Submodule.Saturation
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Image
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Basic

/-! # Torsion in a subquotient and containment after saturation -/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

namespace Subquotient

variable (P Q : Submodule R M) (S : Submonoid R)

@[simp] theorem intermediate_torsion' :
    intermediate P Q (torsion' R (P.Subquotient Q) S) = P ⊓ saturation S Q := by
  rw [intermediate_def, ← saturation_eq_comap_torsion', ← comap_saturation, map_comap_subtype]

/-- Every class in the subquotient of P by Q is torsion for a monoid
precisely when the saturation of Q contains P. No nesting is required. -/
theorem _root_.Submodule.torsion'_subquotient_eq_top_iff :
    torsion' R (P.Subquotient Q) S = ⊤ ↔ P ≤ saturation S Q := by
  rw [← intermediate_inj, intermediate_torsion', intermediate_top, inf_eq_left]

local notation "U" => P ⊓ saturation S Q
local notation "T" => torsion' R (P.Subquotient Q) S
local notation "i" => Subquotient.map (LinearMap.id : M →ₗ[R] M)
  (inf_le_left : (U) ≤ Submodule.comap LinearMap.id P)
  (le_rfl : Q ≤ Submodule.comap LinearMap.id Q)

/-- The torsion in P modulo Q consists exactly of the classes coming from
the intersection of P with the saturation of Q. -/
noncomputable def infSaturationEquivTorsion :
    (U).Subquotient Q ≃ₗ[R] (T) := by
  have hi : Function.Injective (i) := by
    rw [map_injective_iff]
    exact inf_le_right
  refine LinearEquiv.ofInjective (i) hi ≪≫ₗ LinearEquiv.ofEq _ _ ?_
  rw [← intermediate_inj, intermediate_range_map, intermediate_torsion',
    Submodule.map_id, sup_eq_left.mpr (inf_le_inf_left P ((saturation S).le_closure Q))]

@[simp] theorem coe_infSaturationEquivTorsion_apply (x : (U).Subquotient Q) :
    (infSaturationEquivTorsion P Q S x).val = i x := by
  rw [infSaturationEquivTorsion, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

theorem coe_infSaturationEquivTorsion_mk (x : ↥(U)) :
    (infSaturationEquivTorsion P Q S (Quotient.mk x)).val =
      Quotient.mk (⟨x, x.prop.1⟩ : P) := by
  rw [coe_infSaturationEquivTorsion_apply, map_mk]
  rfl

@[simp] theorem infSaturationEquivTorsion_symm_apply (x : ↥(T)) :
    i ((infSaturationEquivTorsion P Q S).symm x) = x.val := by
  rw [← coe_infSaturationEquivTorsion_apply, LinearEquiv.apply_symm_apply]

@[simp] theorem infSaturationEquivTorsion_symm_mk (x : ↥(U))
    (hx : Quotient.mk (⟨x, x.prop.1⟩ : P) ∈ (T)) :
    (infSaturationEquivTorsion P Q S).symm ⟨_, hx⟩ = Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (coe_infSaturationEquivTorsion_mk P Q S x).symm

end Subquotient

section

open Module

variable {K : Type*} [Ring K] [Module K M] [SMul K R] [IsScalarTower K R M]
    (P Q : Submodule R M) (S : Submonoid R)

local notation "U" => Submodule.restrictScalars K (P ⊓ saturation S Q)

/-- The dimension lost by replacing the saturated intersection inside P
by the actual intersection is the dimension of the torsion in P modulo Q. -/
theorem finrank_subquotient_inf_saturation :
    finrank K ((U).Subquotient (Q.restrictScalars K)) =
      finrank K ↥(torsion' R (P.Subquotient Q) S) :=
  ((Subquotient.infSaturationEquivTorsion P Q S).restrictScalars K).finrank_eq

/-- When the loss is finite, it vanishes precisely when Q cuts out a
saturated submodule of P, even if Q itself is not saturated. -/
theorem finrank_subquotient_inf_saturation_eq_zero_iff
    [StrongRankCondition K] [IsDomain K]
    [Module.Finite K ((U).Subquotient (Q.restrictScalars K))]
    [IsTorsionFree K ((U).Subquotient (Q.restrictScalars K))] :
    finrank K ((U).Subquotient (Q.restrictScalars K)) = 0 ↔
      (saturation S).IsClosed (Q.comap P.subtype) := by
  rw [finrank_zero_iff, Subquotient.subsingleton_iff, ClosureOperator.isClosed_iff_closure_le,
    ← comap_saturation, ← map_le_iff_le_comap, map_comap_subtype]
  rfl

end

/-- Any subquotient modulo a submodule spanning the localized module is
torsion with respect to the denominators. -/
theorem isTorsion'_subquotient_of_span_eq_top {B K V : Type*}
    [CommRing B] [CommRing K] [Algebra B K]
    [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
    (T : Submonoid B) [IsLocalization T K] {P Q : Submodule B V}
    (hQ : Submodule.span K (Q : Set V) = ⊤) :
    Module.IsTorsion' (P.Subquotient Q) T :=
  (Submodule.isTorsion'_quotient_iff _ _).mpr fun x ↦
    (Submodule.span_eq_top_iff_forall_exists_smul_mem (F := K) T).mp hQ x.val

end Submodule
