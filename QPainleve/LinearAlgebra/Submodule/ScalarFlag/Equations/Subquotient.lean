/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Equations.Basic
import QPainleve.LinearAlgebra.TensorProduct.Subquotient.Naturality
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Transport

/-!
# Testing scalar flags between two invariant bounds

The equations live on the finite subquotient. The two ambient bounds
may be infinite. After any scalar extension preserving the embedding
of the upper bound, the equations test the actual intermediate stages.
-/

public section

open Submodule Submodule.Subquotient

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {P Q : Submodule R M} (T : Module.End R M) (hp : P ≤ P.comap T) (hq : Q ≤ Q.comap T)
    (c : Fin n → R) {F : Fin (n + 1) → Submodule R (P.Subquotient Q)}
    {S : Type*} [CommRing S] [Algebra R S] (hi : Function.Injective (P.subtype.lTensor S))

/-- The equations recomputed on the quotient of the extended bounds
form exactly the image ideal. -/
theorem scalarFlagIdeal_baseChange_subquotient (h : Q ≤ P ∨ P ≤ Q)
    (hf : ∀ i : Fin n, Module.Projective R ((P.Subquotient Q) ⧸ F i.castSucc)) :
    scalarFlagIdeal (Subquotient.map (T.baseChange S) (p := P.baseChange S) (q := Q.baseChange S)
      (p' := P.baseChange S) (q' := Q.baseChange S)
      (fun _ hx ↦ baseChange_apply_mem_baseChange (f := T) (Q := P) (fun _ hz ↦ hp hz) hx)
      (fun _ hx ↦ baseChange_apply_mem_baseChange (f := T) (Q := Q) (fun _ hz ↦ hq hz) hx))
      (fun i ↦ algebraMap R S (c i))
      (fun j ↦ ((F j).baseChange S).map (baseChangeSubquotientEquiv hi h).toLinearMap) =
        Ideal.map (algebraMap R S) (scalarFlagIdeal (Subquotient.map T hp hq) c F) := by
  rw [← scalarFlagIdeal_baseChange _ _ _ hf S]
  apply scalarFlagIdeal_map_equiv
  intro _ x _
  exact LinearMap.congr_fun (baseChangeSubquotientEquiv_comp_map S T hp hq hi h hi h) x

/-- The equations on the finite quotient detect the scalar action and
the full flag conditions on its lifted stages, including on nonreduced
test algebras. A flag for the zero operator can supply the ranks. -/
theorem scalarFlagIdeal_le_ker_iff_isScalarFlag_intermediate
    {d : Fin n → ℕ} (hi : (∃ i, d i ≠ 0) → Function.Injective (P.subtype.lTensor S)) (h : Q ≤ P)
    {B : Module.End R (P.Subquotient Q)} {b : Fin n → R}
    (H : IsScalarFlag B b d ⊥ ⊤ F) :
    scalarFlagIdeal (Subquotient.map T hp hq) c F ≤ RingHom.ker (algebraMap R S) ↔
      IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i)) d
        (Q.baseChange S) (P.baseChange S)
        (fun j ↦ (intermediate P Q (F j)).baseChange S) := by
  by_cases hd : ∃ i, d i ≠ 0
  case neg =>
    have hbot (j : Fin (n + 1)) : F j = ⊥ := by
      induction j using Fin.induction with
      | zero => exact H.first
      | succ i ih => exact (H.eq_of_rank_eq_zero (not_exists.mp hd i |> not_not.mp)).trans ih
    have H' : IsScalarFlag (Subquotient.map T hp hq) c d ⊥ ⊤ F :=
      { H with scalar := by simp [hbot] }
    refine iff_of_true ?_ (((isScalarFlag_intermediate_iff h _ _ _ _ _ _).mpr H').baseChange S hi)
    rw [(H.scalarFlagIdeal_eq_bot_iff_isScalarFlag _ _).mpr H']
    exact bot_le
  specialize hi hd
  have H₀ : IsScalarFlag (Subquotient.map (0 : Module.End R M) (p := P) (q := Q)
      (p' := P) (q' := Q) (by simp) (by simp)) 0 d ⊥ ⊤ F := by
    rw [Subquotient.map_zero]
    exact { H with scalar := by simp }
  have he := H₀.baseChange_subquotient S h _ _ hi
  rw [← Ideal.map_eq_bot_iff_le_ker, ← scalarFlagIdeal_baseChange_subquotient T hp hq c hi
    (Or.inl h) (fun i ↦ H.projective_quotient i.castSucc),
    he.scalarFlagIdeal_eq_bot_iff_isScalarFlag]
  simp only [baseChange_intermediate hi (Or.inl h)]
  exact (isScalarFlag_intermediate_iff (baseChange_mono S h) _ _ _ _ _ _).symm

/-- The equations can be written on another module presenting the
quotient. A unit twist in the comparison multiplies the required
scalars on the presenting module by the same unit. -/
theorem scalarFlagIdeal_le_ker_iff_isScalarFlag_intermediate_map
    {d : Fin n → ℕ} (hi : (∃ i, d i ≠ 0) → Function.Injective (P.subtype.lTensor S)) (h : Q ≤ P)
    {V : Type*} [AddCommGroup V] [Module R V] {U : Module.End R V}
    (e : V ≃ₗ[R] P.Subquotient Q) {q : Rˣ}
    {A : Fin (n + 1) → Submodule R V}
    (he : ∀ (i : Fin n) x, x ∈ A i.succ → e (U x) = (q : R) • Subquotient.map T hp hq (e x))
    {B : Module.End R V} {b : Fin n → R}
    (H : IsScalarFlag B b d ⊥ ⊤ A) :
    scalarFlagIdeal U (fun i ↦ (q : R) * c i) A ≤ RingHom.ker (algebraMap R S) ↔
      IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i)) d
        (Q.baseChange S) (P.baseChange S)
        (fun j ↦ (intermediate P Q ((A j).map e.toLinearMap)).baseChange S) := by
  have H' := H.map (T' := 0) e (u := 0) (by simp)
  rw [Submodule.map_bot, Submodule.map_top, LinearEquiv.range] at H'
  rw [← scalarFlagIdeal_map_equiv U _ A e ((q : R) • Subquotient.map T hp hq) he,
    scalarFlagIdeal_smul]
  exact scalarFlagIdeal_le_ker_iff_isScalarFlag_intermediate T hp hq c hi h H'

end Module.End
