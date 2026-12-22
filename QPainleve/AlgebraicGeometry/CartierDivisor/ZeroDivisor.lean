/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Zero divisors of sections

On an integral scheme a nonzero section cuts out an effective Cartier divisor with the
class of its line bundle. Two nonzero sections define the same divisor exactly when
they differ by a global unit. The underlying ideal is Tau Ceti's
`InvertibleSheaf.zeroIdealSheaf`.

## References

* The Stacks Project, [Lemma 31.15.10](https://stacks.math.columbia.edu/tag/01X0).
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

noncomputable section

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

/-- Repeating or reindexing the sections of a family does not change its base ideal. -/
theorem baseIdeal_comp_of_surjective {ι κ : Type*} (s : ι → Γ(L.obj, ⊤)) {e : κ → ι}
    (he : Function.Surjective e) : L.baseIdeal (s ∘ e) = L.baseIdeal s :=
  eq_of_forall_ge_iff fun J ↦ by simp only [L.baseIdeal_le_iff, Function.comp_apply, he.forall]

variable [IsIntegral X]

/-- The effective Cartier divisor cut out by a nonzero section. -/
def zeroDivisor {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) : Scheme.CartierDivisor X :=
  (L.isEffectiveCartier_zeroIdealSheaf hs).toCartierDivisor

/-- The zero divisor of a nonzero section is effective. -/
theorem isEffective_zeroDivisor {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    (L.zeroDivisor hs).IsEffective :=
  (L.isEffectiveCartier_zeroIdealSheaf hs).isEffective_toCartierDivisor

/-- The divisor recovers the scheme-theoretic zero ideal. -/
@[simp]
lemma idealSheaf_zeroDivisor {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    (L.isEffective_zeroDivisor hs).idealSheaf = L.zeroIdealSheaf s :=
  (L.isEffectiveCartier_zeroIdealSheaf hs).idealSheaf_toCartierDivisor

/-- The zero divisor has the class of the original bundle. -/
@[simp]
lemma toLineBundleClass_zeroDivisor {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    (L.zeroDivisor hs).toLineBundleClass = LineBundleClass.mk L := by
  rw [zeroDivisor, Scheme.IdealSheafData.IsEffectiveCartier.toLineBundleClass_toCartierDivisor,
    L.mk_toInvertibleSheaf_zeroIdealSheaf hs, inv_inv]

/-- Sections cutting out the same divisor differ by multiplication by a global unit. -/
theorem zeroDivisor_eq_iff_exists_smul {s t : Γ(L.obj, ⊤)} (hs : s ≠ 0) (ht : t ≠ 0) :
    L.zeroDivisor hs = L.zeroDivisor ht ↔ ∃ a : Γ(X, ⊤)ˣ, (a : Γ(X, ⊤)) • t = s := by
  rw [zeroDivisor, zeroDivisor, Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_eq_iff,
    L.zeroIdealSheaf_eq_zeroIdealSheaf_iff]

/-- Every effective Cartier divisor with the class of the bundle is the zero divisor of a
nonzero section of that bundle. -/
theorem exists_zeroDivisor_eq {D : Scheme.CartierDivisor X} (hD : D.IsEffective)
    (hL : D.toLineBundleClass = LineBundleClass.mk L) :
    ∃ (s : Γ(L.obj, ⊤)) (hs : s ≠ 0), L.zeroDivisor hs = D := by
  obtain ⟨s, hs, h⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff hD.idealSheaf).mpr
    ⟨hD.isEffectiveCartier_idealSheaf, by rw [hD.mk_idealSheaf_eq_inv, hL]⟩
  refine ⟨s, hs, ?_⟩
  rw [← hD.toCartierDivisor_idealSheaf, zeroDivisor,
    Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_eq_iff]
  exact h

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
