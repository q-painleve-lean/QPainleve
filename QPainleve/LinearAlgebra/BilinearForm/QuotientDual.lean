/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation

import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import QPainleve.LinearAlgebra.Dual.Cokernel
import TauCeti.LinearAlgebra.Dual.Basis

/-!
# Duals of quotients of perfectly paired modules

The right orthogonal complement of an arbitrary submodule is identified with
the dual of the quotient. The comparison uses Mathlib's
`Submodule.dualQuotEquivDualAnnihilator`.

Over the integers, restriction of functionals has finite-index image, so
the submodule and its orthogonal complement have complementary ranks.
-/

public section

namespace LinearMap.BilinForm

open Module

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (B : LinearMap.BilinForm R L) [LinearMap.IsPerfPair B] (S : Submodule R L)

/-- In a perfect pairing, a vector in the right orthogonal complement of `S` defines a
functional on the quotient by `S` by pairing in the second argument. -/
noncomputable def orthogonalEquivDualQuotient : B.orthogonal S ≃ₗ[R] Dual R (L ⧸ S) :=
  (((LinearMap.flip B).toPerfPair.symm.ofSubmodules S.dualAnnihilator (B.orthogonal S) (by
    rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]
    exact Submodule.comap_dualAnnihilator_eq_orthogonalBilin B S)).symm).trans
      S.dualQuotEquivDualAnnihilator.symm

/-- The quotient functional evaluates on representatives by the original pairing. -/
@[simp]
theorem orthogonalEquivDualQuotient_apply_mk (x : B.orthogonal S) (y : L) :
    B.orthogonalEquivDualQuotient S x (Submodule.Quotient.mk y) = B y x := by
  simp only [orthogonalEquivDualQuotient, LinearEquiv.trans_apply,
    Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
  -- Expose the ambient functional behind the annihilator subtype's function coercion.
  change (↑_ : Dual R L) y = _
  rw [LinearEquiv.ofSubmodules_symm_apply, LinearEquiv.symm_symm, toPerfPair_apply,
    LinearMap.flip_apply]

variable {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]

/-- In a perfectly paired finite free integer module, a submodule and its right
orthogonal complement have complementary ranks, including for degenerate restrictions. -/
theorem finrank_add_finrank_orthogonal_int (A : LinearMap.BilinForm ℤ M)
    [A.IsPerfPair] (P : Submodule ℤ M) :
    finrank ℤ P + finrank ℤ (A.orthogonal P) = finrank ℤ M := by
  let : Module.IsTorsionFree ℤ M :=
    (LinearMap.IsPerfPair.bijective_left A).injective.moduleIsTorsionFree A (map_smul A)
  let f := P.subtype.dualMap.comp (LinearMap.flip A).toPerfPair.toLinearMap
  have hker : f.ker = A.orthogonal P := by
    ext x
    simp [f, LinearMap.mem_ker, LinearMap.ext_iff, mem_orthogonal_iff, Subtype.forall]
  have hrange : f.range = P.subtype.dualMap.range := by
    simp [f, LinearMap.range_comp]
  have : Finite (Submodule.torsion ℤ (M ⧸ P)) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have : Finite (AddCommGroup.torsion (M ⧸ P)) := by
    rwa [← Submodule.torsion_int]
  have hfinite : Finite (Dual ℤ P ⧸ P.subtype.dualMap.range) :=
    AddSubgroup.index_ne_zero_iff_finite.mp
      (by rw [P.index_range_subtype_dualMap]; exact Nat.card_pos.ne')
  have hrank := P.subtype.dualMap.range.finiteQuotient_iff.mp hfinite
  have h := f.finrank_range_add_finrank_ker
  rwa [hker, hrange, hrank, TauCeti.Module.dual_finrank_eq] at h

open scoped TensorProduct

omit [B.IsPerfPair] in
/-- Over a domain, the flipped double orthogonal of a submodule is its saturation.
Only left separation is needed, since linear functionals on the localized quotient
can be represented by the pairing after clearing denominators. -/
theorem flip_orthogonal_orthogonal_eq_saturation
    [IsDomain R] [Module.Finite R L] (hB : B.SeparatingLeft) :
    B.flip.orthogonal (B.orthogonal S) = Submodule.saturation (nonZeroDivisors R) S := by
  let K := FractionRing R
  let i := TensorProduct.mk R K L 1
  let C := B.baseChange K
  have he (x y : L) : C (i x) (i y) = algebraMap R K (B x y) := by
    exact B.baseChange_one_tmul_one_tmul x y
  have hC : C.SeparatingLeft := hB.baseChange_of_isLocalization K (nonZeroDivisors R)
  apply le_antisymm
  · intro x hx
    let j := TensorProduct.mk R K (L ⧸ S) 1
    have hz : j (S.mkQ x) = j 0 := by
      rw [map_zero, ← Module.forall_dual_apply_eq_zero_iff K]
      intro φ
      obtain ⟨v, hv⟩ := LinearMap.flip_surjective_iff₁.mpr hC.injective
        (φ.comp (S.mkQ.baseChange K))
      obtain ⟨⟨y, a⟩, ha⟩ := IsLocalizedModule.surj (nonZeroDivisors R) i v
      change (a : R) • v = i y at ha
      have hy (z : L) : algebraMap R K (B z y) = algebraMap R K a • φ (j (S.mkQ z)) := by
        rw [← he, ← ha, ← IsScalarTower.algebraMap_smul K, map_smul, ← LinearMap.flip_apply, hv]
        change algebraMap R K a • φ (S.mkQ.baseChange K (1 ⊗ₜ[R] z)) = _
        rw [LinearMap.baseChange_tmul]
        rfl
      have hyS : y ∈ B.orthogonal S := by
        intro z hz
        apply IsFractionRing.injective R K
        rw [hy, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hz]
        simp
      have hh := hy x
      rw [show B x y = 0 from hx y hyS, map_zero] at hh
      exact (smul_eq_zero.mp hh.symm).resolve_left (IsLocalization.map_units K a).ne_zero
    obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors R) j).mp hz
    rw [smul_zero, Submonoid.smul_def, ← map_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at ha
    exact Submodule.mem_saturation_iff.mpr ⟨a, a.property, ha⟩
  · intro x hx
    obtain ⟨a, ha, hm⟩ := Submodule.mem_saturation_iff.mp hx
    exact Submodule.isClosed_saturation_iff.mp
      (Submodule.isClosed_saturation_nonZeroDivisors_iff.mpr inferInstance) a ha x
      (fun y hy ↦ hy _ hm)

omit [B.IsPerfPair] in
/-- Over a domain, the left orthogonal of the right orthogonal consists
of the vectors whose classes in the quotient are torsion. -/
theorem mem_flip_orthogonal_orthogonal_iff_quotient_mem_torsion
    [IsDomain R] [Module.Finite R L] (hB : B.SeparatingLeft) {x : L} :
    x ∈ B.flip.orthogonal (B.orthogonal S) ↔
      Submodule.Quotient.mk x ∈ Submodule.torsion R (L ⧸ S) := by
  rw [flip_orthogonal_orthogonal_eq_saturation B S hB,
    Submodule.saturation_eq_comap_torsion', Submodule.mem_comap, Submodule.mkQ_apply]

omit [B.IsPerfPair] in
/-- Passing to the orthogonal complement saturates the original radical. -/
theorem orthogonal_inf_flip_orthogonal_eq_saturation
    [IsDomain R] [Module.Finite R L] (hB : B.SeparatingLeft) :
    B.orthogonal S ⊓ B.flip.orthogonal (B.orthogonal S) =
      Submodule.saturation (nonZeroDivisors R) (S ⊓ B.orthogonal S) := by
  rw [B.flip_orthogonal_orthogonal_eq_saturation S hB]
  ext x
  rw [Submodule.mem_inf, Submodule.mem_saturation_iff, Submodule.mem_saturation_iff]
  constructor
  · rintro ⟨hx, a, ha, haS⟩
    exact ⟨a, ha, haS, Submodule.smul_mem _ _ hx⟩
  · rintro ⟨a, ha, haS, haP⟩
    exact ⟨Submodule.isClosed_saturation_iff.mp
      (Submodule.isClosed_saturation_nonZeroDivisors_iff.mpr inferInstance) a ha x haP,
      a, ha, haS⟩

omit [B.IsPerfPair] in
/-- Over a linearly ordered domain, a class belongs to the double orthogonal of a
family precisely when a positive multiple is a linear combination of the family. -/
theorem mem_flip_orthogonal_orthogonal_range_iff {Q : Type*}
    [LinearOrder R] [IsStrictOrderedRing R] [Module.Finite R L] (hB : B.SeparatingLeft)
    [AddCommGroup Q] [Module R Q] (f : Q →ₗ[R] L) {y : L} :
    y ∈ B.flip.orthogonal (B.orthogonal f.range) ↔
      ∃ (m : R) (x : Q), 0 < m ∧ f x = m • y := by
  rw [flip_orthogonal_orthogonal_eq_saturation B _ hB, Submodule.mem_saturation_iff]
  constructor
  · rintro ⟨m, hm, x, hx⟩
    rcases lt_or_gt_of_ne (nonZeroDivisors.ne_zero hm) with h | h
    · exact ⟨-m, -x, neg_pos.mpr h, by rw [map_neg, hx, neg_smul]⟩
    exact ⟨m, x, h, hx⟩
  · rintro ⟨m, x, hm, hx⟩
    exact ⟨m, mem_nonZeroDivisors_of_ne_zero hm.ne', x, hx⟩

end LinearMap.BilinForm
