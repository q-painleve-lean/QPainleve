/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Affine
import TauCeti.RingTheory.LocalProperties.Fiber
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-! # Faithful scalar actions on affine sections -/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A module containing a vector bundle of positive rank has faithful
scalar action on the sections of a spectrum. -/
theorem faithfulSMul_moduleSpecΓ_of_mono {R : CommRingCat.{u}} {E M : (Spec R).Modules}
    {r : ℕ} (h : isVectorBundleOfRank (Spec R) r E) (hr : 0 < r) (i : E ⟶ M) [Mono i] :
    FaithfulSMul R (moduleSpecΓFunctor.obj M) := by
  have := isQuasicoherent_of_isFiniteLocallyFree _ (isVectorBundleOfRank_iff.mp h).1
  obtain ⟨_, _, he⟩ := (isVectorBundleOfRank_iff_of_moduleSpecΓEquiv
    (LinearEquiv.refl R (moduleSpecΓFunctor.obj E)) r).mp h
  have : FaithfulSMul R (moduleSpecΓFunctor.obj E) := by
    apply Module.faithfulSMul_of_forall_finrank_residueField_pos
    intro p
    have hp := he p
    rw [Module.rankAtStalk_eq] at hp
    exact hr.trans_eq hp.symm
  exact FaithfulSMul.of_injective (moduleSpecΓFunctor.map i).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

private noncomputable def sectionsEquiv (M : X.Modules) (hU : IsAffineOpen U) :
    Γ(M, U) ≃ₗ[Γ(X, U)] moduleSpecΓFunctor.obj ((pullback hU.fromSpec).obj M) :=
  (M.fromSpecSectionsEquiv hU).trans
    (moduleSpecΓFunctor.mapIso ((restrictFunctorIsoPullback hU.fromSpec).app M)).toLinearEquiv

/-- Faithfulness on the canonical spectrum of an affine open detects
faithfulness on the open itself, even without quasi-coherence. -/
theorem faithfulSMul_sections_of_fromSpec (hU : IsAffineOpen U)
    (h : FaithfulSMul Γ(X, U) (moduleSpecΓFunctor.obj ((pullback hU.fromSpec).obj M))) :
    FaithfulSMul Γ(X, U) Γ(M, U) :=
  FaithfulSMul.of_injective (sectionsEquiv M hU).symm (sectionsEquiv M hU).symm.injective

/-- After any scalar extension, faithfulness on the corresponding affine
pullback implies faithfulness on the tensor product of sections. -/
theorem faithfulSMul_baseChange_sections_of_fromSpec [M.IsQuasicoherent]
    (hU : IsAffineOpen U) {S : CommRingCat.{u}} (φ : Γ(X, U) ⟶ S)
    (h : FaithfulSMul S (moduleSpecΓFunctor.obj ((pullback (Spec.map φ)).obj
      ((pullback hU.fromSpec).obj M)))) :
    let := φ.hom.toAlgebra
    FaithfulSMul S (S ⊗[Γ(X, U)] Γ(M, U)) := by
  let := φ.hom.toAlgebra
  let g : S ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[S] moduleSpecΓFunctor.obj
      ((pullback (Spec.map φ)).obj ((pullback hU.fromSpec).obj M)) :=
    (LinearEquiv.baseChange _ S _ _ (sectionsEquiv M hU)).trans
      (φ.moduleSpecΓPullbackIso ((pullback hU.fromSpec).obj M)).toLinearEquiv
  exact FaithfulSMul.of_injective g.symm g.symm.injective

end AlgebraicGeometry.Scheme.Modules
