/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Polynomial.Laurent.Submodule
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
public import TauCeti.Algebra.Module.Submodule.Modification.Chain
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Surjectivity
import QPainleve.RingTheory.Flat.Polynomial.Modification
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Submodule.Filtration

/-!
# Scalar flags on a Laurent bundle

Surjectivity of the variable at the top ensures that all stages carry
Laurent module structures.
The successive quotients give finite projective modifications on the torus.
Scalars may coincide. At each positive-rank step the scalar is necessarily
a unit, since it acts invertibly on a nonzero vector space over every
residue field. A rank-zero step is stationary and allows any scalar.
-/

public noncomputable section

open scoped Pointwise
open LaurentPolynomial Module

namespace Submodule.IsScalarFlag

private theorem invariant_of_last {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} {D : End R M}
    (H : IsScalarFlag D c d Q P F) (hP : P ≤ P.comap D) (j : Fin (n + 1)) :
    F j ≤ (F j).comap D := by
  induction j using Fin.lastCases with
  | last => rwa [H.last]
  | cast i =>
    exact D.le_comap_of_scalar le_rfl (c i) fun x hx ↦
      H.scalar i x (H.monotone (Fin.castSucc_le_succ i) hx)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] {n : ℕ}
    {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag (Algebra.lsmul R R M (T 1 : R[T;T⁻¹])) c d Q P F)
    (hP : P.map (Algebra.lsmul R R M (T 1 : R[T;T⁻¹])) = P)

/-- Each step, including the bottom one, as a Laurent submodule. -/
def laurent (j : Fin (n + 1)) : Submodule R[T;T⁻¹] M :=
  laurentOfMapEq (H.map_eq_self_of_map_last
    (by simpa only [H.first] using invariant_of_last H (map_le_iff_le_comap.mp hP.le) 0) hP j)

local notation "L" => laurent H hP

@[simp] theorem restrictScalars_laurent (j : Fin (n + 1)) :
    (L j).restrictScalars R = F j :=
  restrictScalars_laurentOfMapEq _

@[simp] theorem mem_laurent (j : Fin (n + 1)) {x : M} :
    x ∈ L j ↔ x ∈ F j :=
  mem_laurentOfMapEq _

@[simp↓] theorem restrictScalars_laurent_zero : (L 0).restrictScalars R = Q :=
  (H.restrictScalars_laurent hP 0).trans H.first

@[simp] theorem laurent_last :
    L (Fin.last n) = laurentOfMapEq hP := by
  apply restrictScalars_injective R
  rw [restrictScalars_laurent, restrictScalars_laurentOfMapEq, H.last]

theorem monotone_laurent : Monotone L :=
  fun i j hij _ hx ↦ (H.mem_laurent hP j).mpr (H.monotone hij ((H.mem_laurent hP i).mp hx))

/-- If the top is a finite projective Laurent module, the same holds
for every intermediate stage, including the bottom. -/
theorem finite_projective_laurent
    [Module.Finite R[T;T⁻¹] (laurentOfMapEq hP)] [Projective R[T;T⁻¹] (laurentOfMapEq hP)]
    (j : Fin (n + 1)) : Module.Finite R[T;T⁻¹] (L j) ∧ Projective R[T;T⁻¹] (L j) := by
  induction j using Fin.reverseInduction with
  | last => rw [laurent_last]; exact ⟨inferInstance, inferInstance⟩
  | cast i ih =>
    obtain ⟨hfin, hp⟩ := ih
    let e := (subquotientEquivOfEq _ _ _ _ (H.restrictScalars_laurent hP i.castSucc).symm
      (H.restrictScalars_laurent hP i.succ).symm).trans
      (Quotient.restrictScalarsEquiv R ((L i.castSucc).comap (L i.succ).subtype))
    have := H.finite i
    have := H.projective i
    have := Module.Finite.equiv e
    have := Projective.of_equiv e
    exact finite_projective_of_le_localization_polynomial
      (Submonoid.powers (Polynomial.X : Polynomial R))
      (H.monotone_laurent hP (Fin.castSucc_le_succ i))

/-- The Laurent flag is a chain of modifications along the prescribed sections.
A zero rank step is stationary, so its support can be omitted. -/
theorem isModificationChain_laurent :
    IsModificationChain (fun i ↦ if d i = 0 then ⊤ else Ideal.span {T 1 - C (c i)}) L := by
  rw [isModificationChain_def]
  intro i
  split
  · rw [isModificationAlong_top]
    apply restrictScalars_injective R
    rw [restrictScalars_laurent, restrictScalars_laurent, H.eq_of_rank_eq_zero ‹_›]
  apply IsModificationAlong.symm
  refine isModificationAlong_span_singleton_iff.mpr ⟨1, ?_, ?_⟩
  · intro x hx
    rw [pow_one, sub_smul, TauCeti.laurentPolynomialC_smul, H.mem_laurent]
    exact H.scalar i x ((H.mem_laurent hP i.succ).mp hx)
  · exact fun x hx ↦ (L i.succ).smul_mem _ (H.monotone_laurent hP
      (Fin.castSucc_le_succ i) hx)

/-- Each stage is a modification of the upper endpoint along any ideal
contained in the section ideals of the intervening nonzero steps. -/
theorem isModificationAlong_laurent (j : Fin (n + 1)) {I : Ideal R[T;T⁻¹]}
    (hi : ∀ i : Fin n, j ≤ i.castSucc → d i ≠ 0 →
      I ≤ Ideal.span {T 1 - C (c i)}) :
    IsModificationAlong I (laurentOfMapEq hP) (L j) := by
  rw [← H.laurent_last hP]
  refine ((H.isModificationChain_laurent hP).isModificationAlong_last ?_).symm
  intro i hj
  split
  · exact le_top
  · exact hi i hj ‹_›

/-- Inverting the section factors makes the image of the stage span
the same submodule as the image of the top. -/
theorem span_image_laurent_eq {A W : Type*} [CommSemiring A] [Algebra R[T;T⁻¹] A]
    [AddCommMonoid W] [Module R[T;T⁻¹] W] [Module A W] [IsScalarTower R[T;T⁻¹] A W]
    (j : Fin (n + 1)) (h : ∀ i : Fin n, j ≤ i.castSucc → d i ≠ 0 →
      IsUnit (algebraMap R[T;T⁻¹] A (T 1 - C (c i)))) (f : M →ₗ[R[T;T⁻¹]] W) :
    span A (f '' (L j : Set M)) = span A (f '' (P : Set M)) := by
  have hc := (H.isModificationChain_laurent hP).span_image (A := A) f
  have he := hc.isModificationAlong_last (j := j) (K := ⊤) <| by
    intro i hi
    split
    · rw [Ideal.map_top]
    · rw [Ideal.map_span, Set.image_singleton, top_le_iff, Ideal.span_singleton_eq_top]
      exact h i hi ‹_›
  rw [isModificationAlong_top, laurent_last] at he
  exact he.trans (congrArg (fun U : Submodule R M ↦ span A (f '' (U : Set M)))
    (restrictScalars_laurentOfMapEq hP))

end Submodule.IsScalarFlag
