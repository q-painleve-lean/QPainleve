/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! # Equivalences between morphisms of spectra and algebra structures -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Quantifying over morphisms `Spec A ⟶ Spec R` is equivalent to quantifying over
`Algebra R A` structures whenever two predicates agree along `Spec.map φ` and `φ.hom.toAlgebra`. -/
theorem forall_specHom_iff_forall_algebra {R A : CommRingCat.{u}}
    {P : (Spec A ⟶ Spec R) → Prop} {Q : Algebra R A → Prop}
    (h : ∀ φ : R ⟶ A, P (Spec.map φ) ↔ Q φ.hom.toAlgebra) :
    (∀ g : Spec A ⟶ Spec R, P g) ↔ ∀ [Algebra R A], Q ‹_› := by
  constructor
  · intro hp _
    let φ : R ⟶ A := CommRingCat.ofHom (algebraMap R A)
    have ha : φ.hom.toAlgebra = ‹Algebra R A› := toAlgebra_algebraMap
    rw [← ha, ← h φ]
    exact hp (Spec.map φ)
  · intro hq g
    rw [← Spec.map_preimage g, h]
    exact @hq (Spec.preimage g).hom.toAlgebra

end AlgebraicGeometry
