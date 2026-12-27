/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LocalRing.Cyclic
import QPainleve.Algebra.Module.Cyclic
public import TauCeti.LinearAlgebra.TensorProduct.Dual
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A single coordinate on the kernel of a family of linear equations

The annihilator of the dual cokernel gives intrinsic equations. A functional
detecting all solutions in the closed fiber is a coordinate for solutions
with values in any module, even when tensoring does not preserve kernels.
-/

public section

open LinearMap Module Submodule TauCeti

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]
  [AddCommGroup N] [Module R N] [Module.Projective R N]
  (d : M →ₗ[R] N) (c : Dual R M)

local notation "Q" => Dual R M ⧸ range d.dualMap

/-- A generator of the dual cokernel separates solutions with values in
every module. -/
theorem injective_ker_rTensor_coordinate {T : Type*} [AddCommGroup T] [Module R T]
    (hc : span R {(range d.dualMap).mkQ c} = ⊤) :
    Function.Injective (fun x : ker (d.rTensor T) ↦ tensorEquivDualHom R M T x.val c) := by
  intro x y he
  apply (kerRTensorEquivHomDualCokernel T d).injective
  have hs : Function.Surjective (toSpanSingleton R _ ((range d.dualMap).mkQ c)) := by
    rw [← range_eq_top, range_toSpanSingleton, hc]
  apply (LinearMap.cancel_right hs).mp
  simp only [comp_toSpanSingleton, mkQ_apply, kerRTensorEquivHomDualCokernel_apply_mk]
  rw [show tensorEquivDualHom R M T x.val c = tensorEquivDualHom R M T y.val c from he]

/-- A coordinate detects all closed-fiber solutions exactly when its class
generates the dual cokernel over the local base. -/
theorem span_dualCokernel_eq_top_iff [IsLocalRing R] :
    span R {(range d.dualMap).mkQ c} = ⊤ ↔
      Function.Injective (fun x : ker (d.rTensor (IsLocalRing.ResidueField R)) ↦
      tensorEquivDualHom R M (IsLocalRing.ResidueField R) x.val c) := by
  let k := IsLocalRing.ResidueField R
  let E := kerRTensorEquivHomDualCokernel k d
  constructor
  · exact d.injective_ker_rTensor_coordinate c
  · intro hi
    rw [IsLocalRing.span_eq_top_iff_residueField_ext]
    intro f hf
    apply E.symm.injective
    apply hi
    simpa [E, k] using hf _ (Set.mem_singleton _)

/-- Over any coefficient module, the prescribed coordinate has a unique
solution precisely when it is killed by the annihilator of the dual cokernel. -/
theorem existsUnique_ker_rTensor_iff {T : Type*} [AddCommGroup T] [Module R T]
    (hc : span R {(range d.dualMap).mkQ c} = ⊤) (y : T) :
    (∃! x : ker (d.rTensor T), tensorEquivDualHom R M T x.val c = y) ↔
      Module.annihilator R Q ≤ ker (toSpanSingleton R T y) := by
  rw [← existsUnique_apply_eq_iff_annihilator_le hc]
  apply (kerRTensorEquivHomDualCokernel T d).toEquiv.existsUnique_congr
  intro x
  simp

/-- If the closed-fiber solution space has dimension at most one, one
coordinate detects every solution. The zero space is allowed. -/
theorem exists_generator_dualCokernel [IsLocalRing R]
    (hd : finrank (IsLocalRing.ResidueField R)
      (ker (d.baseChange (IsLocalRing.ResidueField R))) ≤ 1) :
    ∃ c : Dual R M, span R {(range d.dualMap).mkQ c} = ⊤ := by
  let k := IsLocalRing.ResidueField R
  let E := TensorProduct.comm R M k
  let e : ker (d.rTensor k) ≃ₗ[R] (ker (d.baseChange k)).restrictScalars R :=
    E.ofSubmodules _ _ (by
      ext x
      rw [map_equiv_eq_comap_symm, mem_comap, mem_ker]
      change d.rTensor k (TensorProduct.comm R k M x) = 0 ↔ d.lTensor k x = 0
      rw [rTensor_comm, EmbeddingLike.map_eq_zero_iff])
  have : Module.Free k (ker (d.baseChange k)) :=
    Module.Free.of_divisionRing k (ker (d.baseChange k))
  obtain ⟨x, hx⟩ := (finrank_le_one_iff (K := k) (V := ker (d.baseChange k))).mp hd
  let v := e.symm x
  have hv (y : ker (d.rTensor k)) : ∃ r : R, r • v = y := by
    obtain ⟨u, hu⟩ := hx (e y)
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective u
    refine ⟨r, e.injective ?_⟩
    unfold v
    erw [map_smul, e.apply_symm_apply x]
    change r • x = (show ker (d.baseChange k) from e y)
    rw [← IsScalarTower.algebraMap_smul k r x]
    exact hu
  by_cases h : v = 0
  · refine ⟨0, (d.span_dualCokernel_eq_top_iff _).mpr ?_⟩
    intro y z _
    obtain ⟨r, rfl⟩ := hv y
    obtain ⟨s, rfl⟩ := hv z
    simp [h]
  let L := tensorEquivDualHom R M k
  obtain ⟨c, hc⟩ : ∃ c, L v.val c ≠ 0 := by
    by_contra! hzero
    exact h (Subtype.ext (L.injective (by ext t; simpa using hzero t)))
  refine ⟨c, (d.span_dualCokernel_eq_top_iff _).mpr ?_⟩
  intro y z he
  obtain ⟨r, rfl⟩ := hv y
  obtain ⟨s, rfl⟩ := hv z
  change L (r • v.val) c = L (s • v.val) c at he
  rw [map_smul, map_smul] at he
  change r • L v.val c = s • L v.val c at he
  rw [Algebra.smul_def, Algebra.smul_def s] at he
  have hrs := mul_right_cancel₀ hc he
  apply e.injective
  unfold v
  erw [map_smul, map_smul, e.apply_symm_apply x]
  change r • x = s • x
  rw [← IsScalarTower.algebraMap_smul k r, ← IsScalarTower.algebraMap_smul k s, hrs]

end LinearMap
