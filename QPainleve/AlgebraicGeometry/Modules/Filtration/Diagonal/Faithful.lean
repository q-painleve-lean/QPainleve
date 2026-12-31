/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
import QPainleve.AlgebraicGeometry.Modules.Faithful

/-! # Faithfulness from a positive local diagonal index

The cut witnessing the index on an affine test may depend on the test.
We only use the positive rank of its kernel and its inclusion in the
ambient module, so no compatibility of the witnessing cuts is needed.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {I : Type*} [Fintype I] {d : I → ℕ} {e : ℤ}

/-- On a spectrum a positive index supplies a vector bundle of positive rank
inside the ambient module at a sufficiently low cut. -/
theorem HasDiagonalIndex.faithfulSMul_moduleSpecΓ {R : CommRingCat.{u}} {M : (Spec R).Modules}
    {P : I → ℤ → Subobject M} (h : HasDiagonalIndex P d e) (he : 0 < e) :
    FaithfulSMul R (moduleSpecΓFunctor.obj M) := by
  obtain ⟨n, r, hr, hnr⟩ := hasDiagonalIndex_iff.mp h
  have hp : 0 < (r : ℤ) := by rw [hnr]; positivity
  exact faithfulSMul_moduleSpecΓ_of_mono hr.rank (by exact_mod_cast hp)
    (⨅ i, P i (-(n : ℤ))).arrow

variable {X : Scheme.{u}} {M : X.Modules} {P : I → ℤ → Subobject M}

/-- A positive local index detects scalars on every affine test. -/
theorem HasLocalDiagonalIndex.faithfulSMul_moduleSpecΓ (h : HasLocalDiagonalIndex P d e)
    (he : 0 < e) {R : CommRingCat.{u}} (f : Spec R ⟶ X) :
    FaithfulSMul R (moduleSpecΓFunctor.obj ((pullback f).obj M)) := by
  cases subsingleton_or_nontrivial R with
  | inl hs => exact ⟨fun _ ↦ Subsingleton.elim _ _⟩
  | inr hs => exact (hasLocalDiagonalIndex_iff.mp h f).faithfulSMul_moduleSpecΓ he

/-- Scalars act faithfully on each affine open, without quasi-coherence. -/
theorem HasLocalDiagonalIndex.faithfulSMul_sections
    (h : HasLocalDiagonalIndex P d e) (he : 0 < e) {U : X.Opens} (hU : IsAffineOpen U) :
    FaithfulSMul Γ(X, U) Γ(M, U) :=
  faithfulSMul_sections_of_fromSpec hU (h.faithfulSMul_moduleSpecΓ he hU.fromSpec)

/-- A positive local index makes the action on affine sections faithful
after any base change, including to a nonreduced ring. -/
theorem HasLocalDiagonalIndex.faithfulSMul_baseChange_sections [M.IsQuasicoherent]
    (h : HasLocalDiagonalIndex P d e) (he : 0 < e) {U : X.Opens} (hU : IsAffineOpen U)
    (S : Type u) [CommRing S] [Algebra Γ(X, U) S] :
    FaithfulSMul S (S ⊗[Γ(X, U)] Γ(M, U)) := by
  let φ : Γ(X, U) ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap Γ(X, U) S)
  have hφ := (h.baseChange hU.fromSpec).faithfulSMul_moduleSpecΓ he (Spec.map φ)
  have H := faithfulSMul_baseChange_sections_of_fromSpec hU φ hφ
  have ha : φ.hom.toAlgebra = ‹Algebra Γ(X, U) S› :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  rwa [ha] at H

end AlgebraicGeometry.Scheme.Modules.Filtration
