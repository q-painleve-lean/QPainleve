/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-! # Bundle ranks in coordinates on an affine scheme -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

namespace Scheme.Modules

variable {R : CommRingCat.{u}} {M : (Spec R).Modules}

/-- A rank test in any linear coordinates for global sections. -/
theorem isVectorBundleOfRank_iff_of_moduleSpecΓEquiv [M.IsQuasicoherent]
    {N : Type*} [AddCommGroup N] [Module R N] (e : moduleSpecΓFunctor.obj M ≃ₗ[R] N)
    (r : ℕ) :
    isVectorBundleOfRank (Spec R) r M ↔
      Module.Finite R N ∧ Module.Projective R N ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk N p = r := by
  rw [isVectorBundleOfRank_iff]
  constructor
  · rintro ⟨h, hr⟩
    let E : FiniteLocallyFreeSheaf (Spec R) := ⟨M, h⟩
    obtain ⟨_, _⟩ := E.finite_projective_moduleSpecΓ
    refine ⟨Module.Finite.equiv e, Module.Projective.of_equiv e, fun p ↦ ?_⟩
    rw [← Module.rankAtStalk_eq_of_equiv e]
    exact (E.rank_apply_eq_rankAtStalk p).symm.trans
      ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp hr p)
  · rintro ⟨hf, hp, hr⟩
    have hl := (isFiniteLocallyFree (Spec R)).prop_of_iso (asIso M.fromTildeΓ)
      ((isFiniteLocallyFree_tilde_iff _).mpr
        ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩)
    refine ⟨hl, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr fun p ↦ ?_⟩
    refine (FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk _ p).trans ?_
    have := Module.Finite.equiv e.symm
    rw [← Module.rankAtStalk_eq_of_equiv e] at hr
    exact hr p

/-- The fixed-rank condition for the associated sheaf reads off the
finite projective module, without assuming that it is already finite. -/
theorem isVectorBundleOfRank_tilde_iff (M : ModuleCat.{u} R) (r : ℕ) :
    isVectorBundleOfRank (Spec R) r (tilde M) ↔
      Module.Finite R M ∧ Module.Projective R M ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r :=
  isVectorBundleOfRank_iff_of_moduleSpecΓEquiv
    ((tilde.toTildeΓNatIso.app M).symm.toLinearEquiv) r

variable {X : Scheme.{u}} (A : Type u) [CommRing A] [X.Over (Spec (.of A))]

local notation "π" => X ↘ Spec (CommRingCat.of A)

/-- An affine base detects the rank of the direct image from global sections.
It suffices for the direct image itself to be quasi-coherent. -/
theorem isVectorBundleOfRank_pushforward_iff_globalSections (Q : X.Modules)
    [((pushforward π).obj Q).IsQuasicoherent] (k : ℕ) :
    isVectorBundleOfRank (Spec (.of A)) k ((pushforward π).obj Q) ↔
      Module.Finite A Γ(Q, ⊤) ∧ Module.Projective A Γ(Q, ⊤) ∧
        ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) Γ(Q, ⊤) p = k := by
  let N := (pushforward π).obj Q
  let e : (moduleSpecΓFunctor (R := .of A)).obj N ≃ₗ[A] Γ(Q, ⊤) :=
    N.globalSectionsModuleSpecΓLinearEquiv.symm ≪≫ₗ
      pushforwardGlobalSectionsBaseLinearEquiv A π Q
  exact isVectorBundleOfRank_iff_of_moduleSpecΓEquiv e k

end Scheme.Modules

end AlgebraicGeometry
