/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Character
public import QPainleve.Algebra.QuantumTorus.Intertwiner
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Comap

/-!
# Recovering an ordered ray flag along an expansion

An expansion into one punctured factor can have a kernel. It suffices that
the expansion hit the first quotient. Equivariance then gives the same
approximation at every integer degree. The inverse operation adds the lower
lattice to the images of the ordered steps.
-/

public noncomputable section

open scoped Pointwise
open LinearMap.GeneralLinearGroup Submodule LinearEquiv

namespace QPainleve.IntegralTorus.Operators

open ToricQConnection

variable {R W M : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup M] [Module R M] {q : Rˣ} {r m : ℕ} {a u v : ℤ}
    {B : Operators q (Module.End R W)} {A : Operators q (Module.End R M)}
    {L : Submodule R M} {f : W →ₗ[R] M}

local notation "X" => (toLinearEquiv A.X)
local notation "F" => (toLinearEquiv A.F)
local notation "U" => (X ^ u * F ^ v)
local notation "V" => ((X⁻¹) ^ u * F ^ v)

section

variable (f : W →ₗ[R] M) {T : M ≃ₗ[R] M}

/-- First-quotient approximation propagates to every degree whose
translating operator preserves the expansion image. -/
private theorem le_sup_range_of_le_smul_sup_range (k : ℤ) (hr : T ^ k • f.range = f.range)
    (hd : L ≤ T • L ⊔ f.range) :
    T ^ k • L ≤ T ^ (k + 1) • L ⊔ f.range := by
  have h := smul_mono_right (T ^ k) hd
  rwa [smul_sup', hr, ← mul_smul, ← zpow_add_one] at h

private def expansionEquiv {D : Module.End R W} {E : Module.End R M}
    (he : Function.Semiconj f D E) (hd : L ≤ T • L ⊔ f.range)
    (hs : T • L ≤ L) (k : ℤ) (hr : T ^ k • f.range = f.range)
    (hq : T ^ (k + 1) • L ≤ (T ^ (k + 1) • L).comap E)
    (t : Fin r → R) (d : Fin r → ℕ) :
    {C // IsScalarFlag E t d (T ^ (k + 1) • L) (T ^ k • L) C} ≃
      {C // IsScalarFlag D t d ((T ^ (k + 1) • L).comap f) ((T ^ k • L).comap f) C} := by
  have h : T ^ (k + 1) • L ≤ T ^ k • L := by
    rw [zpow_add_one, mul_smul]
    exact smul_mono_right _ hs
  have heq : T ^ (k + 1) • L ⊔ ((T ^ k • L).comap f).map f = T ^ k • L := by
    rw [map_comap_eq, ← sup_inf_assoc_of_le _ h,
      inf_eq_right.mpr (le_sup_range_of_le_smul_sup_range f k hr hd)]
  exact (LinearMap.scalarFlagSupMapEquiv (T := D) f (comap_mono h) rfl heq hq
    (fun x _ ↦ by rw [he x, sub_self]; exact zero_mem _) t d).symm

end

section Zero

variable (t : Fin r → R) (d : Fin r → ℕ) (hf : f ∈ B.intertwiners A)

variable (c : HasCyclicStep (toLinearEquiv A.X) (toLinearEquiv A.F) m a u v L)
    (hd : L ≤ (toLinearEquiv A.X ^ u * toLinearEquiv A.F ^ v) • L ⊔ f.range)

/-- Recover the flag on any graded piece of the ray filtration by expansion
into the zero chart. Only the degree-zero approximation is required. -/
def zeroExpansionEquiv (hf : f ∈ B.intertwiners A) (c : HasCyclicStep X F m a u v L)
    (hd : L ≤ U • L ⊔ f.range) (n : ℤ) :
    {C // HasCyclicFlag q X F m a u v t d L C} ≃
      {C // IsScalarFlag (B.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
        ((U ^ (n + 1) • L).comap f) ((U ^ n • L).comap f) C} := by
  refine (A.zeroCharacterEquiv t d c n).trans
    (expansionEquiv f ((B.mem_intertwiners_iff_semiconj_lift A f).mp hf _) hd c.step n
      (ordered_zpow_smul_range hf u v n) ?_ _ _)
  have cs := c.shift (smulOfUnit_commute q X) (smulOfUnit_commute q F)
    A.F_mul_X (smulOfUnit_smul q _) (n + 1)
  apply map_le_iff_le_comap.mp
  rw [← character_toLinearMap]
  change A.character (-a, m) • (U ^ (n + 1) • L) ≤ _
  rw [character_smul, cs.turn]

@[simp] theorem zeroExpansionEquiv_apply (n : ℤ)
    (C : {C // HasCyclicFlag q X F m a u v t d L C}) (j) :
    (zeroExpansionEquiv t d hf c hd n C).val j = (U ^ n • C.val j).comap f := by
  simp only [zeroExpansionEquiv, Equiv.trans_apply, expansionEquiv,
    LinearMap.scalarFlagSupMapEquiv_symm_apply, zeroCharacterEquiv_apply]

@[simp] theorem zeroExpansionEquiv_symm_apply (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
      ((U ^ (n + 1) • L).comap f) ((U ^ n • L).comap f) C}) (j) :
    ((zeroExpansionEquiv t d hf c hd n).symm C).val j =
      U ^ (-n) • (U ^ (n + 1) • L ⊔ (C.val j).map f) := by
  simp only [zeroExpansionEquiv, Equiv.symm_trans_apply, expansionEquiv,
    LinearMap.scalarFlagSupMapEquiv_apply, Equiv.symm_symm, zeroCharacterEquiv_symm_apply]

end Zero

section Infinity

variable (t : Fin r → Rˣ) (d : Fin r → ℕ) (hf : f ∈ B.intertwiners A)

variable (c : HasCyclicStep (toLinearEquiv A.X)⁻¹ (toLinearEquiv A.F) m a u v L)
    (hd : L ≤ ((toLinearEquiv A.X)⁻¹ ^ u * toLinearEquiv A.F ^ v) • L ⊔ f.range)

/-- Expansion at infinity reconstructs the ray flag on the shifted
preimages. Hitting the first quotient of the original lattice suffices
even though the ray starts one local period later. -/
def inftyExpansionEquiv (hf : f ∈ B.intertwiners A) (c : HasCyclicStep X⁻¹ F m a u v L)
    (hd : L ≤ V • L ⊔ f.range) (n : ℤ) :
    {C // HasCyclicFlag q⁻¹ X⁻¹ F m a u v (fun i ↦ ↑(t i)⁻¹) d L C} ≃
      {C // IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ ↑(q ^ n * t i)) d
        ((V ^ (n + m + 1) • L).comap f) ((V ^ (n + m) • L).comap f) C} := by
  refine (A.inftyCharacterEquiv t d c n).trans
    (expansionEquiv f ((B.mem_intertwiners_iff_semiconj_lift A f).mp hf _) hd c.step (n + m)
      ?_ ?_ _ _)
  · rw [inv_zpow, ← zpow_neg]
    exact ordered_zpow_smul_range hf (-u) v _
  · have cs := c.shift (smulOfUnit_commute q⁻¹ X⁻¹) (smulOfUnit_commute q⁻¹ F)
      A.F_mul_inv_X (smulOfUnit_smul q⁻¹ _) (n + m + 1)
    apply map_le_iff_le_comap.mp
    rw [← character_toLinearMap]
    change A.character (-a, -(m : ℤ)) • (V ^ (n + m + 1) • L) ≤ _
    exact ((A.character_neg_neg_smul_eq_iff _ _ _).mpr cs.turn).le

@[simp] theorem inftyExpansionEquiv_apply (n : ℤ)
    (C : {C // HasCyclicFlag q⁻¹ X⁻¹ F m a u v (fun i ↦ ↑(t i)⁻¹) d L C}) (j) :
    (inftyExpansionEquiv t d hf c hd n C).val j = (V ^ (n + m) • C.val j).comap f := by
  simp only [inftyExpansionEquiv, Equiv.trans_apply, expansionEquiv,
    LinearMap.scalarFlagSupMapEquiv_symm_apply, inftyCharacterEquiv_apply]

@[simp] theorem inftyExpansionEquiv_symm_apply (n : ℤ)
    (C : {C // IsScalarFlag (B.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ ↑(q ^ n * t i)) d
      ((V ^ (n + m + 1) • L).comap f) ((V ^ (n + m) • L).comap f) C}) (j) :
    ((inftyExpansionEquiv t d hf c hd n).symm C).val j =
      V ^ (-(n + m)) • (V ^ (n + m + 1) • L ⊔ (C.val j).map f) := by
  simp only [inftyExpansionEquiv, Equiv.symm_trans_apply, expansionEquiv,
    LinearMap.scalarFlagSupMapEquiv_apply, Equiv.symm_symm, inftyCharacterEquiv_symm_apply]

end Infinity

end QPainleve.IntegralTorus.Operators
