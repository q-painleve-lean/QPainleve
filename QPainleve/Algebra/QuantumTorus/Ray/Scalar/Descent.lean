/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Descent
public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.BaseChange
public import QPainleve.RingTheory.Flat.ModuleDescent.Canonical.Submodule
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Descent
import QPainleve.RingTheory.Flat.ModuleDescent.Canonical.Hom
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Faithfully flat descent of an ordered ray refinement

Work relative to a fixed row. Stability refers to the canonical
coaction on the extended module. For a primitive ray, the descent
test only involves one degree per intermediate position. The
descended stages are the actual preimages along `x ↦ 1 ⊗ x`.
-/

public noncomputable section

open scoped Pointwise TensorProduct
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R W : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup W] [Module R W] {r : ℕ}
    {α : OrientedTorus o h q →ₐ[R] Module.End R W} {w : N}
    {P : ℤ → Submodule R W} {t : Fin r → R} {d : Fin r → ℕ}
    {C : ℤ → Fin (r + 1) → Submodule R W}
    (S : Type*) [CommRing S] [Algebra R S]

local notation "Pₛ" => fun n ↦ Submodule.baseChange S (P n)
local notation "tₛ" => fun i ↦ algebraMap R S (t i)

local notation "Fₛ(" B ")" => IsRayScalarFlag (baseChangeAction α S) w Pₛ tₛ d B
local notation "δ" => ModuleDescent.baseChange R S W

variable [Module.FaithfullyFlat R S]

/-- Equivariance, the ordered flag equations and all successive ranks
can be tested together over a faithfully flat cover. -/
@[simp] theorem isRayScalarFlag_baseChange_iff :
    Fₛ(fun n j ↦ Submodule.baseChange S (C n j)) ↔ IsRayScalarFlag α w P t d C := by
  refine ⟨fun H ↦ ⟨fun j ↦ (isRayEquivariant_baseChange_iff S
      (fun _ _ ↦ Submodule.baseChange_injective)).mp (H.equivariant j),
    fun n ↦ ?_⟩, fun H ↦ H.baseChange S (fun _ n ↦
      Module.Flat.lTensor_preserves_injective_linearMap _ (P n).subtype_injective)⟩
  apply (isScalarFlag_baseChange_iff S).mp
  have Hn := H.flag n
  rw [baseChangeAction_of, ← map_zpow] at Hn
  simpa only [map_mul] using! Hn

namespace IsRayScalarFlag

/-- Once some degree of a primitive row is stable, it suffices to check a single
degree per intermediate stage, for an arbitrary ambient coaction. -/
theorem stable_of_exists_of_stable_row {A : Type*} [CommSemiring A] [Algebra A R]
    [Module A W] [IsScalarTower A R W] {D : ModuleDescent A R W}
    (H : IsRayScalarFlag α w P t d C) (hw : IsPrimitive w)
    (ha : ∀ χ : Dual ℤ N, D.CompatibleHom D (α (of (ofAdd χ))))
    (hp : ∃ m, D.Stable (P m))
    (hs : ∀ j, j ≠ 0 → j ≠ Fin.last r → ∃ n, D.Stable (C n j))
    (k : ℤ) (j : Fin (r + 1)) : D.Stable (C k j) := by
  obtain ⟨m, hm⟩ := hp
  have hP := H.row_equivariant.stable_of_apply hw ha hm
  by_cases h₀ : j = 0
  · rw [h₀, (H.flag k).first]
    exact hP _
  by_cases hl : j = Fin.last r
  · rw [hl, (H.flag k).last]
    exact hP _
  obtain ⟨n, hn⟩ := hs j h₀ hl
  exact (H.equivariant j).stable_of_apply hw ha hn k

local notation "ι" => TensorProduct.mk R S W 1

variable {S} {B : ℤ → Fin (r + 1) → Submodule S (S ⊗[R] W)}
    (H : IsRayScalarFlag (baseChangeAction α S) w (fun n ↦ (P n).baseChange S)
      (fun i ↦ algebraMap R S (t i)) d B)

include H in
/-- Contract a compatible refinement. This works for arbitrary rays
when every stage is stable. -/
theorem comap_mk_one (hs : ∀ n j, ModuleDescent.Stable δ (B n j)) :
    IsRayScalarFlag α w P t d (fun n j ↦ ((B n j).restrictScalars R).comap ι) := by
  apply (isRayScalarFlag_baseChange_iff S).mp
  simpa only [fun n j ↦ (hs n j).baseChange_comap_mk_one] using H

omit [Module.FaithfullyFlat R S] in
include H in
/-- For a primitive ray, stability at just one degree per intermediate
position propagates to all degrees. Both endpoints already descend. -/
theorem stable_of_exists (hw : IsPrimitive w)
    (hs : ∀ j, j ≠ 0 → j ≠ Fin.last r → ∃ n, ModuleDescent.Stable δ (B n j))
    (k : ℤ) (j : Fin (r + 1)) :
    ModuleDescent.Stable δ (B k j) := by
  exact H.stable_of_exists_of_stable_row hw
    (fun χ ↦ by simp only [baseChangeAction_of, ModuleDescent.compatibleHom_baseChange])
    ⟨0, ModuleDescent.stable_baseChange S _⟩ hs k j

variable (S) (hw : IsPrimitive w) (α P t d)

local notation "Flags" => {C // IsRayScalarFlag α w P t d C}

/-- Extension and contraction are inverse for the refinements of a
primitive ray satisfying the one-degree descent test. -/
def descentEquiv : Flags ≃
    {B // Fₛ(B) ∧ ∀ j, j ≠ 0 → j ≠ Fin.last r → ∃ n, ModuleDescent.Stable δ (B n j)} where
  toFun C := ⟨_, (isRayScalarFlag_baseChange_iff S).mpr C.property,
    fun j _ _ ↦ ⟨0, ModuleDescent.stable_baseChange S _⟩⟩
  invFun B := ⟨_, B.property.1.comap_mk_one (B.property.1.stable_of_exists hw B.property.2)⟩
  left_inv C := by
    apply Subtype.ext
    funext n j
    ext x
    exact one_tmul_mem_baseChange_iff _ _
  right_inv B := by
    apply Subtype.ext
    funext n j
    exact (B.property.1.stable_of_exists hw B.property.2 n j).baseChange_comap_mk_one

@[simp] theorem descentEquiv_apply (C : Flags) (n : ℤ) (j : Fin (r + 1)) :
    (descentEquiv α P t d S hw C).val n j = (C.val n j).baseChange S := by rfl

@[simp] theorem descentEquiv_symm_apply
    (B : {B // Fₛ(B) ∧ ∀ j, j ≠ 0 → j ≠ Fin.last r → ∃ n, ModuleDescent.Stable δ (B n j)})
    (n : ℤ) (j : Fin (r + 1)) :
    ((descentEquiv α P t d S hw).symm B).val n j =
      ((B.val n j).restrictScalars R).comap ι := by rfl

variable {S α P t d}

include H in
/-- A proposed refinement upstairs comes from a unique flag downstairs
exactly when the chosen representatives of its intermediate stages are
stable. Matching only these representatives already forces agreement in
all degrees by equivariance. -/
theorem existsUnique_baseChange_iff (hw : IsPrimitive w) (n : Fin (r + 1) → ℤ) :
    (∃! C : {C // IsRayScalarFlag α w P t d C}, ∀ j, j ≠ 0 → j ≠ Fin.last r →
      (C.val (n j) j).baseChange S = B (n j) j) ↔
      ∀ j, j ≠ 0 → j ≠ Fin.last r → ModuleDescent.Stable δ (B (n j) j) := by
  constructor
  · rintro ⟨C, hC, _⟩ j h₀ hl
    rw [← hC j h₀ hl]
    exact ModuleDescent.stable_baseChange S _
  · intro hs
    let E := descentEquiv α P t d S hw
    let U : {B // Fₛ(B) ∧ ∀ j, j ≠ 0 → j ≠ Fin.last r → ∃ k, ModuleDescent.Stable δ (B k j)} :=
      ⟨B, H, fun j h₀ hl ↦ ⟨n j, hs j h₀ hl⟩⟩
    refine ⟨E.symm U, fun j _ _ ↦ ?_, ?_⟩
    · rw [← descentEquiv_apply α P t d S hw (E.symm U)]
      exact congrFun (congrFun (congrArg Subtype.val (E.apply_symm_apply U)) (n j)) j
    intro C hC
    apply E.eq_symm_apply.mpr
    apply Subtype.ext
    have hc := (E C).property.1
    funext k j
    by_cases h₀ : j = 0
    · rw [h₀, (hc.flag k).first, (U.property.1.flag k).first]
    by_cases hl : j = Fin.last r
    · rw [hl, (hc.flag k).last, (U.property.1.flag k).last]
    exact congrFun ((hc.equivariant j).eq_of_apply_eq hw (U.property.1.equivariant j)
      (k := n j) (by simpa only [E, descentEquiv_apply] using hC j h₀ hl)) k

/-- Effective descent when the underlying row is not given downstairs.
It suffices to add a single test of the upper endpoint to the tests for
the intermediate positions. The lower endpoint is already the upper
endpoint in the next degree. This includes the empty flag. -/
theorem existsUnique_of_stable {U : ℤ → Submodule S (S ⊗[R] W)}
    (H : IsRayScalarFlag (baseChangeAction α S) w U (fun i ↦ algebraMap R S (t i)) d B)
    (hw : IsPrimitive w) (hU : ∃ n, ModuleDescent.Stable δ (U n))
    (hs : ∀ j, j ≠ 0 → j ≠ Fin.last r → ∃ n, ModuleDescent.Stable δ (B n j)) :
    ∃! X : (ℤ → Submodule R W) × (ℤ → Fin (r + 1) → Submodule R W),
      IsRayScalarFlag α w X.1 t d X.2 ∧
        (∀ k, (X.1 k).baseChange S = U k) ∧ ∀ k j, (X.2 k j).baseChange S = B k j := by
  obtain ⟨n, hn⟩ := hU
  let P := fun k ↦ ((U k).restrictScalars R).comap ι
  have he : (fun k ↦ (P k).baseChange S) = U := by
    funext k
    exact (H.row_equivariant.stable_of_apply hw
      (fun χ ↦ by simp only [baseChangeAction_of, ModuleDescent.compatibleHom_baseChange])
      hn k).baseChange_comap_mk_one
  rw [← he] at H
  let E := descentEquiv α P t d S hw
  let C := E.symm ⟨B, H, hs⟩
  have hc : ∀ k j, (C.val k j).baseChange S = B k j := by
    intro k j
    rw [← descentEquiv_apply α P t d S hw C k j]
    exact congrFun (congrFun (congrArg Subtype.val (E.apply_symm_apply ⟨B, H, hs⟩)) k) j
  refine ⟨(P, C.val), ⟨C.property, congrFun he, hc⟩, ?_⟩
  rintro ⟨P', C'⟩ ⟨_, hP', hC'⟩
  exact Prod.ext (funext fun k ↦ Submodule.baseChange_injective
    ((hP' k).trans (congrFun he k).symm)) (funext fun k ↦ funext fun j ↦
      Submodule.baseChange_injective ((hC' k j).trans (hc k j).symm))

end IsRayScalarFlag

end QPainleve.IntegralTorus
