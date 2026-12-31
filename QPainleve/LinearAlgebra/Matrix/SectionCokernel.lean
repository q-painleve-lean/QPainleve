/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Presentation
public import QPainleve.LinearAlgebra.Submodule.ElementaryModification.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic

/-!
# Presenting a matrix cokernel along a section

When the local equation kills the cokernel, the matrix evaluated on the
section presents the same module over the base ring.
-/

public noncomputable section

open LinearMap Module

namespace Submodule

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (ε : S →ₐ[R] R) (N : Submodule S (ι → S))

/-- Present the ambient cokernel by constant columns. -/
def sectionProjection :
    (ι → R) →ₗ[R] ((ι → S) ⧸ N) :=
  (N.mkQ.restrictScalars R).comp ((Algebra.linearMap R S).compLeft ι)

@[simp] theorem sectionProjection_apply (y : ι → R) :
    sectionProjection (R := R) N y =
      N.mkQ (algebraMap R S ∘ y) := by rfl

variable (h : ∀ z : ι → S, ε ∘ z = 0 → z ∈ N)
include h

/-- If vectors vanishing on the section lie in the submodule, evaluation
on the section preserves the cokernel class. -/
theorem sectionProjection_comp (z : ι → S) :
    sectionProjection N (ε ∘ z) = N.mkQ z := by
  rw [sectionProjection_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact h _ (by ext i; simp)

theorem surjective_sectionProjection : Function.Surjective (sectionProjection (R := R) N) := by
  intro t
  obtain ⟨z, rfl⟩ := N.mkQ_surjective t
  exact ⟨ε ∘ z, sectionProjection_comp ε N h z⟩

end Submodule

open Submodule

namespace Matrix

variable {R S ι κ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ]
  (ε : S →ₐ[R] R) (A : Matrix ι κ S)

variable (h : ∀ z : ι → S, ε ∘ z = 0 → z ∈ range A.mulVecLin)
include h

/-- An exact presentation of the original cokernel by the evaluated matrix. -/
theorem exact_sectionProjection :
    Function.Exact (A.map ε).mulVecLin (sectionProjection (R := R) (range A.mulVecLin)) := by
  have he (z : κ → S) : (A.map ε).mulVecLin (ε ∘ z) = ε ∘ A.mulVecLin z :=
    funext fun i ↦ (ε.toRingHom.map_mulVec A z i).symm
  intro y
  constructor
  · intro hy
    rw [sectionProjection_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    obtain ⟨z, hz⟩ := hy
    refine ⟨ε ∘ z, ?_⟩
    rw [he, hz]
    exact funext fun i ↦ ε.commutes (y i)
  · rintro ⟨z, rfl⟩
    have hz : ε ∘ algebraMap R S ∘ z = z := funext fun i ↦ ε.commutes (z i)
    rw [← hz, he, sectionProjection_comp ε _ h, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact mem_range_self _ _

/-- The order conditions on the evaluated minors detect freeness of the
original cokernel over a local base. -/
theorem nonempty_basis_cokernel_iff_minorsIdeal [IsLocalRing R] [Fintype ι] (w : ℕ) :
    Nonempty (Basis (Fin w) R ((ι → S) ⧸ range A.mulVecLin)) ↔ w ≤ Fintype.card ι ∧
      (range (A.map ε).mulVecLin).minorsIdeal (Fintype.card ι - w) = ⊤ ∧
      (range (A.map ε).mulVecLin).minorsIdeal (Fintype.card ι - w + 1) = ⊥ :=
  (exact_sectionProjection ε A h).nonempty_basis_iff_minorsIdeal
    (surjective_sectionProjection ε _ h) w

omit h in
/-- If the inverse has at most a simple pole, the Smith type with w simple
factors is equivalent to exact rank r − w after evaluation on the section. -/
theorem elementary_iff_minorsIdeal [IsLocalRing R] [Fintype ι] [DecidableEq ι] (x : S)
    (hx : ∀ s, x ∣ s ↔ ε s = 0) (hr : IsRegular x) {A B : Matrix ι ι S}
    (hAB : A * B = x • (1 : Matrix ι ι S)) (w : ℕ) :
    (w ≤ Fintype.card ι ∧ ∃ (e f : Basis (Fin w ⊕ Fin (Fintype.card ι - w)) S (ι → S)),
      (∀ j, A *ᵥ f (.inl j) = x • e (.inl j)) ∧ ∀ i, A *ᵥ f (.inr i) = e (.inr i)) ↔
      w ≤ Fintype.card ι ∧ (range (A.map ε).mulVecLin).minorsIdeal (Fintype.card ι - w) = ⊤ ∧
        (range (A.map ε).mulVecLin).minorsIdeal (Fintype.card ι - w + 1) = ⊥ := by
  have hi : Function.Injective A.mulVecLin := mulVec_injective_of_mul_eq_smul_one hr.left hAB
  have ht (y : ι → S) : x • y ∈ range A.mulVecLin := by
    refine ⟨B *ᵥ y, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, hAB, smul_mulVec, one_mulVec]
  have eq := LinearMap.elementary_iff_diagonal ε x hx hr.right
    ((Pi.basisFun S ι).reindex (Fintype.equivFin ι))
    A.mulVecLin hi w
  have hv (z : ι → S) (hz : ε ∘ z = 0) : z ∈ range A.mulVecLin := by
    choose y hy using fun i ↦ (hx (z i)).mpr (congrFun hz i)
    rw [show z = x • y from funext hy]
    exact ht y
  rw [and_iff_right ht, nonempty_basis_cokernel_iff_minorsIdeal ε A hv] at eq
  exact eq.symm

end Matrix
