/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Trivial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Colon
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# Comparing exceptional divisors under a morphism

A Cartier pullback that induces an isomorphism of the curves preserves the conormal
class and the exceptional-curve condition. The proof extends Tau Ceti's
`IsExceptionalCurveOfFirstKind.comap_of_isIso`. An isomorphism between exceptional
curves of the first kind also identifies their conormal classes. If the Cartier pullback
of the target curve agrees with the source curve at one stalk, the residual divisor is
disjoint from the source curve.
The pulled-back ideal then agrees with the source ideal on a neighborhood of the source curve.
Consequently a locally finite type morphism is quasi-finite at every point on the source
curve. This comparison is used in the factorization of proper birational morphisms of
regular surfaces. See the Stacks Project,
[Lemma 54.17.1](https://stacks.math.columbia.edu/tag/0C5R).
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

/-- An exceptional curve of the first kind has more than one point in its support. -/
theorem not_subsingleton_support {X : Scheme.{u}} {E : X.IdealSheafData}
    (hE : E.IsExceptionalCurveOfFirstKind) : ¬ (E.support : Set X).Subsingleton := by
  have := hE.isIntegral_subscheme
  intro h
  have hsub : Subsingleton E.subscheme := ⟨fun x y ↦ E.subschemeι.injective
    (h (E.range_subschemeι ▸ Set.mem_range_self x) (E.range_subschemeι ▸ Set.mem_range_self y))⟩
  exact zero_ne_one ((TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr hsub).symm.trans
    hE.topologicalKrullDim_subscheme)

variable {X Y : Scheme.{u}} {E : X.IdealSheafData} {F : Y.IdealSheafData}

/-- An isomorphism of exceptional curves of the first kind identifies their conormal classes. -/
theorem pullback_mk_toInvertibleSheaf_subschemeι
    (hE : E.IsExceptionalCurveOfFirstKind) (hF : F.IsExceptionalCurveOfFirstKind)
    (e : E.subscheme ≅ F.subscheme) :
    LineBundleClass.pullback (e.hom ≫ F.subschemeι)
        (LineBundleClass.mk hF.isEffectiveCartier.toInvertibleSheaf) =
      LineBundleClass.pullback E.subschemeι
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf) := by
  obtain ⟨k, _, p, -⟩ := hE.exists_iso
  apply (LineBundleClass.pullbackEquiv p).injective
  refine Additive.ofMul.injective ((projectiveLine.picardDegreeEquiv k).injective ?_)
  simp only [projectiveLine.picardDegreeEquiv_apply, toMul_ofMul,
    LineBundleClass.pullbackEquiv_apply, LineBundleClass.pullback_comp]
  simpa only [LineBundleClass.intersectionNumber_def, Iso.trans_hom, Category.assoc] using
    (hF.intersectionNumber_comp_mk_toInvertibleSheaf (p ≪≫ e)).trans
      (hE.intersectionNumber_comp_mk_toInvertibleSheaf p).symm

/-- Suppose a morphism identifies two exceptional curves of the first kind and its total pullback
of the target divisor is Cartier. If the pulled-back ideal agrees with the source exceptional
ideal at one point of the curve, the residual divisor after subtraction is disjoint from
the entire source exceptional curve. -/
theorem disjoint_support_colon_comap_of_exceptional_curve_isomorphism
    (hE : E.IsExceptionalCurveOfFirstKind) (hF : F.IsExceptionalCurveOfFirstKind)
    (f : X ⟶ Y) (hT : (F.comap f).IsEffectiveCartier)
    (e : E.subscheme ≅ F.subscheme) (he : E.subschemeι ≫ f = e.hom ≫ F.subschemeι)
    (z : E.subscheme)
    (hz : (F.comap f).stalkIdeal (E.subschemeι z) = E.stalkIdeal (E.subschemeι z)) :
    Disjoint (((F.comap f).colon E).support : Set X) (E.support : Set X) := by
  have hl := hE.isEffectiveCartier.locallyPrincipal
  have hle : F.comap f ≤ E := le_map_iff_comap_le.mp (by
    rw [map, he, Scheme.Hom.ker_comp_of_isIso, F.ker_subschemeι])
  have hR := hT.colon hl hle
  have hRz : E.subschemeι z ∉ ((F.comap f).colon E).support := by
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (E.subschemeι z))
    obtain ⟨a, ha, hspan⟩ := hE.isEffectiveCartier.exists_map_germ_eq_span_singleton
      ⟨U, hU⟩ hxU
    have hmul := congrArg (·.stalkIdeal (E.subschemeι z)) ((F.comap f).eq_colon_mul E hl hle)
    simp only [stalkIdeal_mul, hz, E.stalkIdeal_eq_map ⟨U, hU⟩ _ hxU, hspan] at hmul
    rw [mem_support_iff_stalkIdeal_ne_top, not_not]
    exact ha.span_singleton_mul_right_inj.mp (by rw [mul_comm, ← hmul, Ideal.mul_top])
  have := hE.isIntegral_subscheme
  have hRC := hR.comap_of_isIntegral E.subschemeι
    fun h ↦ hRz (((genericPoint_specializes z).map E.subschemeι.continuous).mem_closed
      (Closeds.isClosed _) h)
  have htop := hRC.eq_top_of_isField_of_mk_toInvertibleSheaf_eq_one hE.isField_globalSections (by
    rw [← hR.pullback_mk_toInvertibleSheaf hRC,
      LineBundleClass.mk_toInvertibleSheaf_colon hT hE.isEffectiveCartier hle,
      LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
      ← hF.isEffectiveCartier.pullback_mk_toInvertibleSheaf hT, LineBundleClass.pullback_comp, he,
      hE.pullback_mk_toInvertibleSheaf_subschemeι hF e, mul_inv_cancel])
  refine Set.disjoint_left.mpr fun x hxR hxE ↦ ?_
  obtain ⟨w, rfl⟩ := E.range_subschemeι.ge hxE
  exact ((comap_eq_top_iff _ _).mp htop).ge (Set.mem_univ w) hxR

/-- If a locally finite type morphism identifies two exceptional curves of the first kind
and the Cartier pullback agrees with the source exceptional ideal at one stalk on the
curve, the morphism is quasi-finite at every point of that curve. -/
theorem quasiFiniteAt_of_exceptional_curve_isomorphism
    (hE : E.IsExceptionalCurveOfFirstKind) (hF : F.IsExceptionalCurveOfFirstKind)
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hT : (F.comap f).IsEffectiveCartier)
    (e : E.subscheme ≅ F.subscheme) (he : E.subschemeι ≫ f = e.hom ≫ F.subschemeι)
    (z₀ : E.subscheme)
    (hz₀ : (F.comap f).stalkIdeal (E.subschemeι z₀) = E.stalkIdeal (E.subschemeι z₀))
    (z : E.subscheme) :
    f.QuasiFiniteAt (E.subschemeι z) := by
  let T := F.comap f
  let R := T.colon E
  have hd : Disjoint (R.support : Set X) (E.support : Set X) :=
    hE.disjoint_support_colon_comap_of_exceptional_curve_isomorphism hF f hT e he z₀ hz₀
  have hle : T ≤ E := by
    apply le_map_iff_comap_le.mp
    rw [map, he, Scheme.Hom.ker_comp_of_isIso, F.ker_subschemeι]
  have hprod : T.support = R.support ⊔ E.support :=
    (congrArg support (T.eq_colon_mul E hE.isEffectiveCartier.locallyPrincipal hle)).trans
      (support_mul R E)
  let x := E.subschemeι z
  let y := f x
  have hx : x ∈ (E.support : Set X) := E.range_subschemeι ▸ Set.mem_range_self z
  apply Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr
  have hfiber : (f.fiberι y) ⁻¹' (R.support.compl : Set X) = {f.asFiber x} := by
    ext w
    rw [Set.mem_singleton_iff, Set.mem_preimage, Closeds.coe_compl, Set.mem_compl_iff]
    constructor
    · intro hw
      have hy : f (f.fiberι y w) = y := (f.fiberHomeo y w).property
      have hyF : y ∈ (F.support : Set Y) := by
        rw [← F.range_subschemeι]
        exact ⟨e.hom z, (congrArg (fun a : E.subscheme ⟶ Y ↦ a z) he).symm⟩
      have hTw : f.fiberι y w ∈ (T.support : Set X) := by
        simp only [T, support_comap, Closeds.coe_preimage, Set.mem_preimage, hy]
        exact hyF
      rw [hprod, Closeds.coe_sup, Set.mem_union] at hTw
      have hEw : f.fiberι y w ∈ (E.support : Set X) := hTw.resolve_left hw
      obtain ⟨v, hv⟩ := E.range_subschemeι.symm ▸ hEw
      have hEq : f (E.subschemeι v) = f (E.subschemeι z) := (congrArg f hv).trans hy
      have hvz : v = z := (e.hom ≫ F.subschemeι).injective
        ((congrArg (fun a : E.subscheme ⟶ Y ↦ a v) he).symm.trans
          (hEq.trans (congrArg (fun a : E.subscheme ⟶ Y ↦ a z) he)))
      exact (f.fiberι y).injective
        (hv.symm.trans ((congrArg E.subschemeι hvz).trans (f.fiberι_asFiber x).symm))
    · rintro rfl
      rw [f.fiberι_asFiber]
      exact fun hr ↦ Set.disjoint_left.mp hd hr hx
  rw [← hfiber]
  exact R.support.compl.isOpen.preimage (f.fiberι y).continuous

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

variable {X Y : Scheme.{u}} {I : X.IdealSheafData} {J : Y.IdealSheafData}

end AlgebraicGeometry.Scheme.Hom
