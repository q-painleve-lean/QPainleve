/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Flag
public import QPainleve.Algebra.QuantumTorus.Laurent.Expansion
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Ray.Basic
import QPainleve.Algebra.QuantumTorus.PrincipalParts.Basic
import QPainleve.ToricQConnection.Cyclic.Step.Bound

/-!
# Cyclic end flags of an ordered ray

At zero the specified bound is the unshifted projective lattice. At
infinity it is the lattice multiplied by the local coordinate. Given
a spanning intertwiner with that one preimage, the full ordered row
and the projective cyclic flag determine one another.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule
open QPainleve.IntegralTorus Module Module.Basis

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

open Operators

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {b : Basis (Fin 2) ℤ N} {hb : b.orientation = o} {w : N}
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {q : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    {W : Type*} [AddCommGroup W] [Module R W]
    {B : Operators q (Module.End R W)} {f : W →ₗ[R] M} {P : ℤ → Submodule R W}
    (hw : IsPrimitive w) (hm : 0 < m) (hy : b.repr w 1 = a)
    (hP : IsRayEquivariant (B.lift.comp (coordinateEquiv o h q hb).toAlgHom) w P)
    (ha : P 1 ≤ P 0) (hsp : span R⸨X⸩ (Set.range f) = ⊤)

local notation "α" => AlgHom.comp (Operators.lift B) (AlgEquiv.toAlgHom (coordinateEquiv o h q hb))

section Zero

variable (hx : b.repr w 0 = m)
    (hF : ∀ b : R⸨X⸩, ∀ x, F (b • x) = rescale q b • F x)
    (hf : f ∈ B.intertwiners (ofRescale hF (zpow_one q)))
    (he : (L.toSubmodule.restrictScalars R).comap f = P 0)
    (t : Fin r → R) (d : Fin r → ℕ)

/-- At zero, an ordered refinement of the given integral row amounts
to a cyclic flag on the specified lattice. -/
def zeroRayEquiv :
    CyclicEndFlag q F m a t d L ≃ {C // IsRayScalarFlag α w P t d C} := by
  have huv : (m : ℤ) * Int.gcdA m a + a * Int.gcdB m a = 1 := by
    have hc := b.isPrimitive_iff_isCoprime_repr.mp hw
    rwa [← Int.gcd_eq_gcd_ab, Nat.cast_eq_one, ← Int.isCoprime_iff_gcd_eq_one, ← hx, ← hy]
  have hx' := (one_mul _).trans hx
  have c := hP.hasCyclicStep_of_comap_eq hx' hy huv (one_mul 1) hf
    (L.span_eq_top.trans hsp.symm) he (by simpa using ha)
  obtain ⟨hX, hY⟩ := (mem_intertwiners_ofRescale_iff hF (zpow_one q) B f).mp hf
  rw [zpow_one] at hX
  let e := zeroEquiv t d hm hF c hX hY
    (le_top.trans_eq (smul_restrictScalars_sup_range_eq_top_ofRescale hf (by decide) hsp
      L.span_eq_top (Int.gcdA m a) (Int.gcdB m a)).symm) 0
  refine e.trans ((Equiv.subtypeEquivRight ?_).trans
    (IsRayScalarFlag.evalEquiv hw hP t d 0).symm)
  intro C
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, coordinateEquiv_of,
    characterCoordinates_boundary hb, hx, hy,
    hP.comap_parameter_zpow_smul hx' hy huv (one_mul 1) hf he,
    hP.comap_parameter_zpow_smul hx' hy huv (one_mul 1) hf he, add_zero, zero_add]

@[simp] theorem zeroRayEquiv_apply (D : CyclicEndFlag q F m a t d L) :
    (zeroRayEquiv hw hm hy hP ha hsp hx hF hf he t d D).val = D.expansionStep f := by
  let e := zeroRayEquiv hw hm hy hP ha hsp hx hF hf he t d
  refine (e D).property.eq_of_apply_eq (n := 0) ?_ hw ?_
  · obtain ⟨hX, hY⟩ := (mem_intertwiners_ofRescale_iff hF (zpow_one q) B f).mp hf
    intro j
    simpa only [add_zero] using D.isRayEquivariant_expansionStep h hb
      (hx.trans (mul_one _).symm) hy
      hX hY 0 j
  · rw [← IsRayScalarFlag.evalEquiv_apply hw hP t d 0]
    simp only [e, zeroRayEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.subtypeEquivRight_apply, zeroEquiv_apply]

/-- Every lattice of the inverse construction is the span at its own degree. -/
@[simp↓] theorem lattice_zeroRayEquiv_symm (C : {C // IsRayScalarFlag α w P t d C})
    (n : ℤ) (j : Fin (r + 1)) :
    (((zeroRayEquiv hw hm hy hP ha hsp hx hF hf he t d).symm C).lattice n j).toSubmodule =
      span R⟦X⟧ (f '' (C.val n j : Set W)) :=
  lattice_symm_of_expansionStep (unitX_smul_range_of_mem_intertwiners hf (by decide)) hsp n
    (zeroRayEquiv hw hm hy hP ha hsp hx hF hf he t d) (fun C ↦ C.val n)
    (fun D ↦ congrFun (zeroRayEquiv_apply hw hm hy hP ha hsp hx hF hf he t d D) n) C j

end Zero

section Infinity

variable (hx : b.repr w 0 = -(m : ℤ))
    (hF : ∀ b : R⸨X⸩, ∀ x, F (b • x) = rescale q⁻¹ b • F x)
    (hf : f ∈ B.intertwiners (ofRescale hF (Eq.trans (zpow_neg_one q⁻¹) (inv_inv q))))
    (he : (coordinate R M • L.toSubmodule.restrictScalars R).comap f = P 0)
    (t : Fin r → Rˣ) (d : Fin r → ℕ)

/-- At infinity the global bound at zero uses the coordinate multiple
of the lattice. Inverting the labels and shifting by one period recovers
the same ordered refinement, without changing its multiplicities. -/
def inftyRayEquiv :
    CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L ≃
      {C // IsRayScalarFlag α w P (fun i ↦ ↑(t i)) d C} := by
  have huv : (m : ℤ) * Int.gcdA m a + a * Int.gcdB m a = 1 := by
    have hc := b.isPrimitive_iff_isCoprime_repr.mp hw
    rw [hx, hy, IsCoprime.neg_left_iff] at hc
    rwa [← Int.gcd_eq_gcd_ab, Nat.cast_eq_one, ← Int.isCoprime_iff_gcd_eq_one]
  have hx' : -1 * b.repr w 0 = m := by rw [hx, neg_mul_neg, one_mul]
  have hs : (-1 : ℤ) * -1 = 1 := by decide
  have hl : (L.toSubmodule.restrictScalars R).comap f = P (-(m : ℤ)) := by
    simpa only [toLinearEquiv_ofRescale_X, zpow_neg_one, zpow_one, zpow_zero,
      mul_one, inv_smul_smul, one_mul, zero_mul, add_zero, zero_add, hx] using
      hP.comap_ordered_zpow_smul hf he 1 0 1
  have c := hP.hasCyclicStep_of_comap_eq hx' hy huv hs hf
    (L.span_eq_top.trans hsp.symm) hl (by
      rw [add_comm]
      simpa only [zero_add] using
        (hP.le_iff_add_of_equivariant hw hP 1 0 (-(m : ℤ))).mp ha)
  obtain ⟨hX, hY⟩ :=
    (mem_intertwiners_ofRescale_iff hF (Eq.trans (zpow_neg_one q⁻¹) (inv_inv q)) B f).mp hf
  rw [zpow_neg_one] at hX
  let e := inftyEquiv t d hm hF c hX hY
    (le_top.trans_eq (smul_restrictScalars_sup_range_eq_top_ofRescale hf hs hsp
      L.span_eq_top (Int.gcdA m a) (Int.gcdB m a)).symm) 0
  refine e.trans ((Equiv.subtypeEquivRight ?_).trans
    (IsRayScalarFlag.evalEquiv hw hP (fun i ↦ ↑(t i)) d 0).symm)
  intro C
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, coordinateEquiv_of,
    characterCoordinates_boundary hb, hx, hy,
    hP.comap_parameter_zpow_smul hx' hy huv hs hf hl,
    hP.comap_parameter_zpow_smul hx' hy huv hs hf hl,
    zero_add, ← add_assoc, neg_add_cancel]

@[simp] theorem inftyRayEquiv_apply (D : CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L) :
    (inftyRayEquiv hw hm hy hP ha hsp hx hF hf he t d D).val =
      fun n ↦ D.expansionStep f (n + m) := by
  let e := inftyRayEquiv hw hm hy hP ha hsp hx hF hf he t d
  refine (e D).property.eq_of_apply_eq (n := 0) ?_ hw ?_
  · obtain ⟨hX, hY⟩ :=
      (mem_intertwiners_ofRescale_iff hF (Eq.trans (zpow_neg_one q⁻¹) (inv_inv q)) B f).mp hf
    intro j
    exact D.isRayEquivariant_expansionStep h hb
      (hx.trans (mul_neg_one _).symm) hy
      hX hY m j
  · rw [← IsRayScalarFlag.evalEquiv_apply hw hP (fun i ↦ ↑(t i)) d 0]
    simp only [e, inftyRayEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.subtypeEquivRight_apply, inftyEquiv_apply]

/-- At infinity the power series span at global degree `n` recovers the
lattice at local degree `n + m`. -/
@[simp↓] theorem lattice_inftyRayEquiv_symm
    (C : {C // IsRayScalarFlag α w P (fun i ↦ ↑(t i)) d C})
    (n : ℤ) (j : Fin (r + 1)) :
    (((inftyRayEquiv hw hm hy hP ha hsp hx hF hf he t d).symm C).lattice (n + m) j).toSubmodule =
      span R⟦X⟧ (f '' (C.val n j : Set W)) :=
  lattice_symm_of_expansionStep (unitX_smul_range_of_mem_intertwiners hf (by decide)) hsp (n + m)
    (inftyRayEquiv hw hm hy hP ha hsp hx hF hf he t d) (fun C ↦ C.val n)
    (fun D ↦ congrFun (inftyRayEquiv_apply hw hm hy hP ha hsp hx hF hf he t d D) n) C j

end Infinity

end QPainleve.ToricQConnection.CyclicEndFlag
