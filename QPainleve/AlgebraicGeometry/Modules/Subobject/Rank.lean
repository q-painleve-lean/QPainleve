/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import QPainleve.AlgebraicGeometry.VectorBundle.Zero
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import QPainleve.AlgebraicGeometry.Modules.Subobject.Subquotient
import QPainleve.AlgebraicGeometry.VectorBundle.Affine
import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.AffineCokernel
import QPainleve.Algebra.Category.ModuleCat.Functor.Subobject
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

/-! # Bundle ranks of pulled subquotients -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {U V : Subobject M} {r : ℕ}

/-- A rank-zero subobject is the bottom subobject. -/
theorem _root_.CategoryTheory.Subobject.eq_bot_iff_isVectorBundleOfRank_zero (V : Subobject M) :
    V = ⊥ ↔ isVectorBundleOfRank Y 0 V := by
  rw [isVectorBundleOfRank_zero]
  constructor
  · rintro rfl
    exact IsZero.of_iso (isZero_zero _) botCoeIsoZero
  · intro h
    exact (mk_arrow V).symm.trans (mk_eq_bot_iff_zero.mpr (h.eq_of_src _ _))

/-- The quotient of two pulled subobjects has the original bundle rank
provided the larger inclusion stays monic. -/
theorem isVectorBundleOfRank_pulledCokernel (g : T ⟶ Y) (h : U ≤ V)
    (hm : Mono ((pullback g).map V.arrow))
    (hr : isVectorBundleOfRank Y r (cokernel (ofLE U V h))) :
    isVectorBundleOfRank T r (cokernel (ofLE _ _ (pulled_mono g h))) :=
  (isVectorBundleOfRank T r).prop_of_iso (pulledCokernelIso g h hm)
    (isVectorBundleOfRank_pullback g hr)

section Affine

variable {R : CommRingCat.{u}} {M : (Spec R).Modules}

local notation "Γ₀" => moduleSpecΓFunctor (R := R)
local notation "S" W:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map Γ₀ (Subobject.arrow W)))

/-- On an affine base, an interval of quasi-coherent subobjects is a bundle
of rank `r` if and only if the corresponding linear subquotient of sections
is finite projective of rank `r` at every prime. -/
theorem isVectorBundleOfRank_interval_iff_moduleSpecΓ {U V : Subobject M}
    [(U : (Spec R).Modules).IsQuasicoherent] [(V : (Spec R).Modules).IsQuasicoherent]
    (h : U ≤ V) (r : ℕ) :
    isVectorBundleOfRank (Spec R) r (cokernel (ofLE _ _ h)) ↔
      Module.Finite R ((S V).Subquotient (S U)) ∧ Module.Projective R ((S V).Subquotient (S U)) ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk ((S V).Subquotient (S U)) p = r := by
  have := preservesCokernel_moduleSpecΓFunctor (ofLE _ _ h)
  exact isVectorBundleOfRank_iff_of_moduleSpecΓEquiv
    ((moduleSpecΓFunctor (R := R)).intervalLinearEquiv h) r

end Affine

end AlgebraicGeometry.Scheme.Modules
