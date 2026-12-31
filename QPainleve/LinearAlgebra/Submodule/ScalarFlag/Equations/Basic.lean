/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Inclusion
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange
import QPainleve.LinearAlgebra.Quotient.Subquotient.Flag
import QPainleve.Algebra.Module.Submodule.Pointwise

/-!
# Equations for scalar action on a flag

Test the successive scalar conditions on a fixed chain, even over
nonreduced algebras. The individual ideals make sense before the
endomorphism preserves the chain. For a flag of subbundles, their sum
is a finitely generated ideal representing the scalar conditions.
-/

public noncomputable section

open Submodule

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (T : Module.End R M) (c : Fin n → R) (F : Fin (n + 1) → Submodule R M)

/-- The entries of all maps from a stage into the quotient by its predecessor,
obtained by subtracting the prescribed scalar from the operator. -/
def scalarFlagIdeal : Ideal R :=
  ⨆ i : Fin n, ((F i.succ).map (T - c i • LinearMap.id)).inclusionIdeal (F i.castSucc)

/-- Compute the equations one pair of consecutive stages at a time. -/
theorem scalarFlagIdeal_def :
    scalarFlagIdeal T c F =
      ⨆ i : Fin n, ((F i.succ).map (T - c i • LinearMap.id)).inclusionIdeal (F i.castSucc) := by
  rfl

/-- A chain with no successive pairs imposes no scalar equations. -/
@[simp] theorem scalarFlagIdeal_empty (c : Fin 0 → R) (F : Fin 1 → Submodule R M) :
    scalarFlagIdeal T c F = ⊥ := by
  rw [scalarFlagIdeal_def, iSup_of_empty]

/-- The zero operator with all scalars zero satisfies the equations on any chain. -/
@[simp] theorem scalarFlagIdeal_zero_zero : scalarFlagIdeal 0 0 F = ⊥ := by
  simp [scalarFlagIdeal_def]

/-- Test the ideal against an arbitrary ideal of coefficients by applying
linear functionals that vanish on the preceding stage. -/
theorem scalarFlagIdeal_le_iff_forall {I : Ideal R} :
    scalarFlagIdeal T c F ≤ I ↔
      ∀ (i : Fin n) (φ : M →ₗ[R] R), F i.castSucc ≤ LinearMap.ker φ →
        ∀ x ∈ F i.succ, φ (T x - c i • x) ∈ I := by
  simp only [scalarFlagIdeal, iSup_le_iff, inclusionIdeal_le_iff_forall, mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- Membership in the scalar flag ideal means being a finite linear combination of
entries of the scalar equations across all consecutive stages. -/
theorem mem_scalarFlagIdeal_iff {r : R} :
    r ∈ scalarFlagIdeal T c F ↔
      ∃ l : {a : R | ∃ (i : Fin n) (φ : M →ₗ[R] R),
        F i.castSucc ≤ LinearMap.ker φ ∧ ∃ x ∈ F i.succ, φ (T x - c i • x) = a} →₀ R,
        Finsupp.linearCombination R (↑) l = r := by
  rw [← Finsupp.mem_span_iff_linearCombination]
  refine SetLike.ext_iff.mp ?_ r
  apply eq_of_forall_ge_iff
  intro I
  rw [scalarFlagIdeal_le_iff_forall, Submodule.span_le]
  constructor
  · rintro h _ ⟨i, φ, hφ, x, hx, rfl⟩
    exact h i φ hφ x hx
  · intro h i φ hφ x hx
    exact h ⟨i, φ, hφ, x, hx, rfl⟩

/-- Simultaneous unit rescaling of the operator and its specified values
preserves the ideal, without assumptions on the chain. -/
@[simp] theorem scalarFlagIdeal_smul (q : Rˣ) :
    scalarFlagIdeal ((q : R) • T) (fun i ↦ (q : R) * c i) F = scalarFlagIdeal T c F := by
  rw [scalarFlagIdeal, scalarFlagIdeal]
  refine iSup_congr fun i ↦ ?_
  congr 1
  apply map_eq_of_apply_eq_smul _ q.isUnit
  intro x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_smul, smul_sub]

/-- Finite generation only uses the noninitial stages as sources and the
nonfinal stages as denominators. -/
theorem scalarFlagIdeal_fg (hf : ∀ i : Fin n, (F i.succ).FG)
    (hd : ∀ i : Fin n, Module.Finite R (Module.Dual R (M ⧸ F i.castSucc))) :
    (scalarFlagIdeal T c F).FG := by
  rw [scalarFlagIdeal]
  refine fg_iSup _ fun i ↦ ?_
  have := hd i
  exact inclusionIdeal_fg _ _ ((hf i).map _)

/-- Transporting the chain by a linear equivalence leaves the ideal unchanged
provided the two operators intertwine on the tested stages. -/
theorem scalarFlagIdeal_map_equiv {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (U : Module.End R N)
    (he : ∀ (i : Fin n) x, x ∈ F i.succ → e (T x) = U (e x)) :
    scalarFlagIdeal U c (fun j ↦ (F j).map e.toLinearMap) = scalarFlagIdeal T c F := by
  rw [scalarFlagIdeal, scalarFlagIdeal]
  refine iSup_congr fun i ↦ ?_
  have h : ((F i.succ).map e.toLinearMap).map (U - c i • LinearMap.id) =
      ((F i.succ).map (T - c i • LinearMap.id)).map e.toLinearMap := by
    apply SetLike.coe_injective
    simp only [map_coe, Set.image_image]
    apply Set.EqOn.image_eq
    intro x hx
    simp only [LinearEquiv.coe_toLinearMap, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, _root_.map_smul, he i x hx]
  rw [h, inclusionIdeal_map_equiv]

variable (S : Type*) [Ring S] [Algebra R S]

/-- Every solution over a test algebra kills the equations, even if the
given stages are not subbundles. -/
theorem scalarFlagIdeal_le_ker_of_forall
    (h : ∀ (i : Fin n) x, x ∈ (F i.succ).baseChange S →
      T.baseChange S x - algebraMap R S (c i) • x ∈ (F i.castSucc).baseChange S) :
    scalarFlagIdeal T c F ≤ RingHom.ker (algebraMap R S) := by
  refine iSup_le fun i ↦ inclusionIdeal_le_ker_of_baseChange_le _ _ ?_
  rw [baseChange_map, LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_id,
    map_le_iff_le_comap]
  intro x hx
  simpa only [algebraMap_smul, mem_comap, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply] using h i x hx

/-- Over the original ring, the ideal detects the scalar conditions
even on chains whose ranks have not been specified. -/
theorem scalarFlagIdeal_eq_bot_iff
    (hi : ∀ i : Fin n, Function.Injective (Module.Dual.eval R (M ⧸ F i.castSucc))) :
    scalarFlagIdeal T c F = ⊥ ↔
      ∀ (i : Fin n) x, x ∈ F i.succ → T x - c i • x ∈ F i.castSucc := by
  rw [scalarFlagIdeal, iSup_eq_bot]
  apply forall_congr'
  intro i
  rw [inclusionIdeal_eq_bot_iff _ _ (hi i), map_le_iff_le_comap]
  rfl

variable (hp : ∀ i : Fin n, Module.Projective R (M ⧸ F i.castSucc))

include hp

/-- With projective target quotients, the equations are equivalent to
the prescribed scalar actions after arbitrary change of base. -/
theorem scalarFlagIdeal_le_ker_iff :
    scalarFlagIdeal T c F ≤ RingHom.ker (algebraMap R S) ↔
      ∀ (i : Fin n) x, x ∈ (F i.succ).baseChange S →
        T.baseChange S x - algebraMap R S (c i) • x ∈ (F i.castSucc).baseChange S := by
  rw [scalarFlagIdeal, iSup_le_iff]
  apply forall_congr'
  intro i
  have := hp i
  rw [inclusionIdeal_le_ker_iff, baseChange_map, LinearMap.baseChange_sub,
    LinearMap.baseChange_smul, LinearMap.baseChange_id, map_le_iff_le_comap]
  simp only [algebraMap_smul]
  rfl

/-- The entry ideal commutes with arbitrary scalar extension. -/
@[simp] theorem scalarFlagIdeal_baseChange (S : Type*) [CommRing S] [Algebra R S] :
    scalarFlagIdeal (T.baseChange S) (fun i ↦ algebraMap R S (c i))
      (fun j ↦ (F j).baseChange S) = Ideal.map (algebraMap R S) (scalarFlagIdeal T c F) := by
  rw [scalarFlagIdeal, scalarFlagIdeal, Ideal.map_iSup]
  refine iSup_congr fun i ↦ ?_
  have := hp i
  rw [← inclusionIdeal_baseChange, baseChange_map, LinearMap.baseChange_sub,
    LinearMap.baseChange_smul, LinearMap.baseChange_id, algebraMap_smul]

end Module.End

open Module.End

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {B : Module.End R M} {b : Fin n → R} {d : Fin n → ℕ} {P Q : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag B b d Q P F)
    (T : Module.End R M) (c : Fin n → R)

include H

/-- Finiteness of the initial stage and finite projectivity of the
quotient by the last stage suffice for finite generation of the equations. -/
theorem fg_scalarFlagIdeal [Module.Finite R Q] [Module.Finite R (M ⧸ P)]
    [Module.Projective R (M ⧸ P)] : (scalarFlagIdeal T c F).FG := by
  have hf := H.monotone.finite_of_flag (by rw [H.first]; infer_instance) H.finite
  have : Module.Finite R P := H.last ▸ hf (Fin.last n)
  have := Module.Finite.of_submodule_quotient P
  refine scalarFlagIdeal_fg T c F (fun i ↦ Module.Finite.iff_fg.mp (hf i.succ)) fun i ↦ ?_
  have := H.projective_quotient i.castSucc
  infer_instance

/-- Test the full scalar flag condition on the original chain. -/
theorem scalarFlagIdeal_eq_bot_iff_isScalarFlag [Module.Projective R (M ⧸ P)] :
    scalarFlagIdeal T c F = ⊥ ↔ IsScalarFlag T c d Q P F := by
  rw [scalarFlagIdeal_eq_bot_iff T c F (fun i ↦ by
    have := H.projective_quotient i.castSucc
    exact Module.eval_apply_injective R)]
  exact ⟨fun h ↦ { H with scalar := h }, fun h ↦ h.scalar⟩

/-- An existing flag supplies all the rank and bundle conditions. Its
operator and scalars are arbitrary, so the zero operator and zero
scalars can be used to specify only the underlying flag. -/
theorem scalarFlagIdeal_le_ker_iff_isScalarFlag [Module.Projective R (M ⧸ P)]
    (S : Type*) [CommRing S] [Algebra R S] :
    scalarFlagIdeal T c F ≤ RingHom.ker (algebraMap R S) ↔
      IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i)) d
        (Q.baseChange S) (P.baseChange S) (fun j ↦ (F j).baseChange S) := by
  rw [scalarFlagIdeal_le_ker_iff T c F S (fun i ↦ H.projective_quotient i.castSucc)]
  have hs := H.baseChange S (fun _ ↦ LinearMap.lTensor_injective_of_exact_of_flat P.mkQ
    P.mkQ_surjective P.subtype P.subtype_injective (LinearMap.exact_subtype_mkQ P) S)
  exact ⟨fun h ↦ { hs with scalar := h }, fun h ↦ h.scalar⟩

end Submodule.IsScalarFlag
