/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Annihilator
public import TauCeti.AlgebraicGeometry.Modules.Skyscraper
public import TauCeti.RingTheory.Depth.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-!
# Absence of point torsion on a hypersurface

At a point of ambient depth at least two, a hypersurface cut out by a nonzerodivisor
has no nonzero elements killed by a power of the ambient maximal ideal. This also holds
for a module on the hypersurface whose stalk there is projective, by testing against
linear functionals. We use the comparison of stalks under a closed immersion to exclude
maps to the direct image from modules killed by a thickening of the point.
-/

public section

open CategoryTheory IsLocalRing
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i] (M : Y.Modules)

/-- A projective stalk on a hypersurface has no nonzero elements killed by the ambient
maximal ideal if the ambient depth is at least two. The equation may have repeated factors. -/
theorem eq_zero_of_maximalIdeal_smul_stalk_pushforward (y : Y)
    [Module.Projective (Y.presheaf.stalk y) (M.presheaf.stalk y)]
    (hd : 2 ≤ depth (ModuleCat.of (X.presheaf.stalk (i y)) (X.presheaf.stalk (i y))))
    {a : X.presheaf.stalk (i y)} (ha : IsSMulRegular (X.presheaf.stalk (i y)) a)
    (hi : i.ker.stalkIdeal (i y) = Ideal.span {a})
    (s : ((pushforward i).obj M).presheaf.stalk (i y))
    (hs : ∀ r ∈ maximalIdeal (X.presheaf.stalk (i y)), r • s = 0) : s = 0 := by
  let e := stalkPushforwardₛₗ i M y
  have he := (stalkPushforwardₛₗ_bijective i M y i.isClosedEmbedding.isInducing).1
  apply he
  rw [map_zero, ← Module.forall_dual_apply_eq_zero_iff (Y.presheaf.stalk y)]
  intro φ
  let f := (i.stalkMap y).hom
  have hf : Function.Surjective f := i.stalkMap_surjective y
  have hk : RingHom.ker f = Ideal.span {a} :=
    (i.ker_stalkMap_of_isClosedImmersion y).trans hi
  obtain ⟨c, hc⟩ := hf (φ (e s))
  change φ (e s) = 0
  rw [← hc, ← RingHom.mem_ker, hk]
  apply mem_span_singleton_of_forall_mul_mem_of_two_le_depth hd ha
  intro r hr
  rw [← hk, RingHom.mem_ker, map_mul, hc]
  change f r • φ (e s) = 0
  rw [← φ.map_smul, ← e.map_smulₛₗ, hs r hr, map_zero, map_zero]

/-- The direct image of a module with projective stalk on a hypersurface of ambient depth ≥ 2
receives no nonzero maps from a module annihilated by a thickening of the point. Only the
local equation and the stalk of the target at the point enter the hypotheses. -/
theorem subsingleton_hom_pushforward_of_two_le_depth (y : Y)
    [Module.Projective (Y.presheaf.stalk y) (M.presheaf.stalk y)]
    (hd : 2 ≤ depth (ModuleCat.of (X.presheaf.stalk (i y)) (X.presheaf.stalk (i y))))
    {a : X.presheaf.stalk (i y)} (ha : IsSMulRegular (X.presheaf.stalk (i y)) a)
    (hi : i.ker.stalkIdeal (i y) = Ideal.span {a})
    {J : X.IdealSheafData} (hJ : (J.support : Set X) ⊆ {i y}) {n : ℕ}
    (hn : maximalIdeal (X.presheaf.stalk (i y)) ^ n ≤ J.stalkIdeal (i y))
    {N : X.Modules} (hN : J.tensorSheafι N = 0) :
    Subsingleton (N ⟶ (pushforward i).obj M) := by
  have hkill := stalkIdeal_le_annihilator_stalk ((J.tensorSheafι_eq_zero_iff N).mp hN)
  suffices ∀ f : N ⟶ (pushforward i).obj M, f = 0 from
    ⟨fun f g ↦ (this f).trans (this g).symm⟩
  intro f
  refine hom_ext_of_stalkₗ fun x ↦ ?_
  rw [Hom.stalkₗ_zero]
  refine LinearMap.ext fun t ↦ ?_
  rw [LinearMap.zero_apply]
  by_cases hx : x ∈ J.support
  · obtain rfl : x = i y := hJ hx
    suffices ∀ m : ℕ, ∀ s : ((pushforward i).obj M).presheaf.stalk (i y),
        (∀ r ∈ maximalIdeal (X.presheaf.stalk (i y)) ^ m, r • s = 0) → s = 0 by
      exact this n _ fun r hr ↦ by
        rw [← LinearMap.map_smul, Module.mem_annihilator.mp (hkill _ (hn hr)) t, map_zero]
    intro m
    induction m with
    | zero =>
      intro s hs
      simpa only [one_smul] using hs 1 (by simp)
    | succ m ih =>
      intro s hs
      apply i.eq_zero_of_maximalIdeal_smul_stalk_pushforward M y hd ha hi
      intro r hr
      apply ih
      intro b hb
      rw [smul_smul]
      exact hs _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hb hr)
  · have hj : J.stalkIdeal x = ⊤ := by
      simpa only [J.mem_support_iff_stalkIdeal_ne_top, ne_eq, not_not] using hx
    have ht := Module.mem_annihilator.mp
      (hkill x (show (1 : X.presheaf.stalk x) ∈ J.stalkIdeal x by rw [hj]; trivial)) t
    rw [one_smul] at ht
    rw [ht, map_zero]

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {p : X}

/-- Every section of the ideal of a point kills the corresponding residue field sheaf.
This uses the reduced closure of the point, even when the point is not closed. -/
theorem tensorSheafι_skyscraperResidueField_eq_zero (p : X) :
    (X.fromSpecResidueField p).ker.tensorSheafι (skyscraperResidueField p) = 0 := by
  apply ((X.fromSpecResidueField p).ker.tensorSheafι_eq_zero_iff _).mpr
  intro U r hr
  refine Module.mem_annihilator.mpr fun s ↦ ?_
  by_cases hp : p ∈ U.val
  · have he : X.evaluation U.val p hp r = 0 := by
      rw [← fromSpecResidueField_app_residueFieldSectionsIso_hom,
        ConcreteCategory.comp_apply]
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hr
      exact (congrArg (residueFieldSectionsIso p hp).hom hr).trans (map_zero _)
    apply (skyscraperResidueFieldEquiv p hp).injective
    rw [skyscraperResidueFieldEquiv_smul, he, zero_mul, map_zero]
  · exact (subsingleton_skyscraperResidueField p hp).elim _ _

namespace IdealSheafData.IsEffectiveCartier

variable {I : X.IdealSheafData}

/-- At a closed point of ambient depth at least two on a Cartier divisor, the residue
field has no maps to a sheaf on the divisor whose stalk there is projective. -/
theorem subsingleton_hom_skyscraperResidueField (hI : I.IsEffectiveCartier)
    (M : I.subscheme.Modules) (y : I.subscheme)
    [Module.Projective (I.subscheme.presheaf.stalk y) (M.presheaf.stalk y)]
    (hp : IsClosed ({I.subschemeι y} : Set X))
    (hd : 2 ≤ depth (ModuleCat.of (X.presheaf.stalk (I.subschemeι y))
      (X.presheaf.stalk (I.subschemeι y)))) :
    Subsingleton (skyscraperResidueField (I.subschemeι y) ⟶ (pushforward I.subschemeι).obj M) := by
  obtain ⟨a, ha, hi⟩ := hI.exists_stalkIdeal_eq_span_singleton (I.subschemeι y)
  exact I.subschemeι.subsingleton_hom_pushforward_of_two_le_depth M y hd ha
    (by rw [I.ker_subschemeι, hi]) (support_ker_fromSpecResidueField_of_isClosed hp).le
    (n := 1) (by rw [pow_one, stalkIdeal_ker_fromSpecResidueField])
    (tensorSheafι_skyscraperResidueField_eq_zero _)

end IdealSheafData.IsEffectiveCartier

end AlgebraicGeometry.Scheme
