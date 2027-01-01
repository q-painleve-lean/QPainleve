/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Laurent.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import QPainleve.Algebra.Module.LocalizedModule.Semilinear

/-! # The shift on the rationalization of a Laurent representation -/

public noncomputable section

open scoped nonZeroDivisors
open LaurentPolynomial TauCeti

namespace QPainleve.IntegralTorus.Operators

variable {K M : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M] {q : Kˣ}
    (p : Operators q (Module.End K M))
    [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = p.X.val)
    (L : Type*) [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsFractionRing K[T;T⁻¹] L]
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W] [Module L W]
    [IsScalarTower K[T;T⁻¹] L W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]

variable {τ : L →+* L}
    (ht : ∀ z, τ (algebraMap K[T;T⁻¹] L z) = algebraMap K[T;T⁻¹] L (rescale K q z))

include hx ht in
/-- A bijective shift extends uniquely along any localization at the regular
Laurent polynomials, over any compatible endomorphism of the total quotient ring. -/
theorem existsUnique_rationalShift :
    ∃! G : W →ₛₗ[τ] W, Function.Bijective G ∧ ∀ z, f (p.F.val z) = G (f z) := by
  simpa only [laurentShift_apply] using
    IsLocalizedModule.existsUnique_bijective_semilinear_of_map_eq L L f f (p.laurentShift hx)
      (MulEquivClass.map_nonZeroDivisors (rescaleEquiv q)) (p.laurentShift_bijective hx)
      (τ := τ) (fun z ↦ by
        change _ = algebraMap K[T;T⁻¹] L (rescaleEquiv q z)
        rw [ht, rescaleEquiv_apply])

private theorem denominator_le (q : Kˣ) :
    K[T;T⁻¹]⁰ ≤ K[T;T⁻¹]⁰.comap (rescaleEquiv q).toRingEquiv.toRingHom :=
  Submonoid.map_le_iff_le_comap.mp (MulEquivClass.map_nonZeroDivisors (rescaleEquiv q)).le

include ht in
private theorem scalarMap_eq :
    IsLocalization.map L (rescaleEquiv q).toRingEquiv.toRingHom (denominator_le q)
      = (τ : L →+* L) := by
  apply IsLocalization.map_unique
  intro z
  change _ = algebraMap K[T;T⁻¹] L (rescaleEquiv q z)
  rw [ht, rescaleEquiv_apply]

/-- The invertible shift on any realization of the rationalized module. -/
def rationalShift : W →ₛₗ[τ] W :=
  scalarMap_eq L ht ▸ IsLocalizedModule.mapSemilinear L L f f (denominator_le q)
    (p.laurentShift hx)

theorem eq_rationalShift_iff (G : W →ₛₗ[τ] W) :
    G = p.rationalShift hx L f ht ↔ Function.Semiconj f p.F.val G := by
  have he := scalarMap_eq L ht
  subst τ
  rw [rationalShift]
  exact (IsLocalizedModule.eq_mapSemilinear_iff L L f f (denominator_le q)
    (p.laurentShift hx) G).trans (forall_congr' fun z ↦ by
      rw [laurentShift_apply, eq_comm])

@[simp] theorem rationalShift_apply (z : M) :
    p.rationalShift hx L f ht (f z) = f (p.F.val z) :=
  ((p.eq_rationalShift_iff hx L f ht _).mp rfl z).symm

theorem bijective_rationalShift : Function.Bijective (p.rationalShift hx L f ht) := by
  obtain ⟨G, ⟨hg, hs⟩, -⟩ := p.existsUnique_rationalShift hx L f ht
  rwa [← (p.eq_rationalShift_iff hx L f ht G).mpr hs]

end QPainleve.IntegralTorus.Operators
