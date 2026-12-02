/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Vanishing ideals of closed subsets

The reduced subscheme on a closed subset of a closed subscheme is also reduced
when viewed as a closed subscheme of the ambient scheme.
The reduced closure of a point is preserved by an automorphism precisely when
the point is fixed. On an affine spectrum the closure is cut out by its prime ideal.
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- A scheme automorphism preserves the vanishing ideal of a point closure exactly when
it fixes the point. -/
@[simp]
theorem comap_vanishingIdeal_closure_singleton_eq_iff {X : Scheme.{u}} (e : X ≅ X)
    (x : X) :
    (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).comap e.hom =
      vanishingIdeal ⟨closure {x}, isClosed_closure⟩ ↔ e.hom x = x := by
  constructor
  · intro h
    have hs := congrArg (fun I : X.IdealSheafData ↦ Set.image e.hom (I.support : Set X)) h
    rw [support_comap, Closeds.coe_preimage, coe_support_vanishingIdeal,
      Set.image_preimage_eq _ e.hom.surjective] at hs
    change closure {x} = e.hom '' closure {x} at hs
    have hg := (isGenericPoint_closure (x := x)).image e.hom.continuous
    rw [← hs, closure_closure] at hg
    exact hg.eq isGenericPoint_closure
  · intro h
    simpa only [h] using comap_vanishingIdeal_closure_singleton_apply e.hom x

/-- On an affine spectrum, the reduced closure of a point is cut out by its prime ideal. -/
@[simp]
theorem vanishingIdeal_closure_singleton_Spec {A : CommRingCat.{u}} (p : PrimeSpectrum A) :
    vanishingIdeal (X := Spec A) ⟨closure {p}, isClosed_closure⟩ =
      ofIdealTop (p.asIdeal.map (Scheme.ΓSpecIso A).inv.hom) := by
  let x : Spec A := p
  change vanishingIdeal ⟨closure {x}, isClosed_closure⟩ = _
  rw [← equivOfIsAffine_symm_apply]
  refine equivOfIsAffine.injective (Eq.trans ?_ (OrderRingIso.apply_symm_apply _ _).symm)
  change equivOfIsAffine (vanishingIdeal ⟨closure {x}, isClosed_closure⟩) = _
  rw [equivOfIsAffine_apply, vanishingIdeal_ideal, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv]
  let f := (Scheme.ΓSpecIso A).inv.hom
  change PrimeSpectrum.vanishingIdeal (PrimeSpectrum.comap f ⁻¹' closure {p}) = p.asIdeal.map f
  rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.preimage_comap_zeroLocus,
    ← PrimeSpectrum.zeroLocus_span, ← Ideal.map, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  exact (Ideal.map_isPrime_of_equiv (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv).radical

/-- The reduced inverse image of a closed set is cut out by the vanishing ideal of its preimage. -/
theorem radical_comap_vanishingIdeal {X Y : Scheme.{u}} (f : X ⟶ Y) (Z : Closeds Y) :
    ((vanishingIdeal Z).comap f).radical = vanishingIdeal (Z.preimage f.continuous) := by
  rw [← vanishingIdeal_support, support_comap]
  exact congrArg (fun T : Closeds Y ↦ vanishingIdeal (T.preimage f.continuous))
    (SetLike.coe_injective (coe_support_vanishingIdeal Z))

/-- Ideals with the same support have the same reduced inverse image along any morphism. -/
theorem radical_comap_eq_of_support_eq {X Y : Scheme.{u}} {I J : X.IdealSheafData}
    (f : Y ⟶ X) (h : I.support = J.support) : (I.comap f).radical = (J.comap f).radical := by
  rw [← vanishingIdeal_support (I := I.comap f), ← vanishingIdeal_support (I := J.comap f),
    support_comap, support_comap, h]

/-- The reduced inverse image depends only on the reduced closed subscheme. -/
@[simp]
theorem radical_comap_radical {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) :
    (I.radical.comap f).radical = (I.comap f).radical :=
  radical_comap_eq_of_support_eq f (support_radical I)

/-- Along a surjective morphism, a reduced closed subscheme supported on the inverse image of
a reduced closed subscheme is its reduced inverse image and has it as its schematic image. -/
theorem radical_comap_eq_and_map_eq_of_support_eq {X Y : Scheme.{u}} (I : X.IdealSheafData)
    (f : Y ⟶ X) [Surjective f] {J : Y.IdealSheafData} (h : (I.comap f).support = J.support)
    (hJ : IsReduced J.subscheme) (hI : IsReduced I.subscheme) :
    (I.comap f).radical = J ∧ J.map f = I := by
  have heq : vanishingIdeal (I.comap f).support = J := by
    rw [h, vanishingIdeal_support, J.isReduced_subscheme_iff_radical_eq.mp hJ]
  refine ⟨(vanishingIdeal_support (I := I.comap f)).symm.trans heq, ?_⟩
  have hs : Closeds.closure (f '' ↑(I.support.preimage f.continuous)) = I.support := by
    apply SetLike.coe_injective
    rw [Closeds.coe_closure, Closeds.coe_preimage, Set.image_preimage_eq _ f.surjective,
      I.support.isClosed.closure_eq]
  rw [← heq, map_vanishingIdeal, support_comap, hs, vanishingIdeal_support,
    I.isReduced_subscheme_iff_radical_eq.mp hI]

/-- The ideal of a reduced point closure at a specialization is the prime of the ambient
local ring corresponding to the given generization. -/
theorem stalkIdeal_vanishingIdeal_closure_singleton_of_specializes {X : Scheme.{u}}
    {η x : X} (h : η ⤳ x) :
    (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).stalkIdeal x =
      (IsLocalRing.maximalIdeal (X.presheaf.stalk η)).comap
        (X.presheaf.stalkSpecializes h).hom := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  rw [stalkIdeal_eq_map _ ⟨U, hU⟩ x hxU]
  exact map_ideal_vanishingIdeal_closure_singleton_of_specializes hxU h

/-- The ambient vanishing ideal of the image of a closed subset pulls back to the
vanishing ideal of that subset along a closed immersion. -/
theorem comap_vanishingIdeal_image_of_isClosedImmersion {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] (Z : Closeds Y) :
    (vanishingIdeal ⟨i '' (Z : Set Y), i.isClosedEmbedding.isClosedMap _ Z.isClosed⟩).comap i =
      vanishingIdeal Z := by
  let I := vanishingIdeal Z
  let g := I.subschemeι ≫ i
  have : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (I.subschemeι ≫ i))
  have : IsReduced g.ker.subscheme := isReduced_of_isOpenImmersion (asIso g.toImage).inv
  have hs : (g.ker.support : Set X) = i '' (Z : Set Y) := by
    rw [g.support_ker, g.isClosedEmbedding.isClosed_range.closure_eq]
    have hg : ⇑g = i ∘ I.subschemeι :=
      funext (Scheme.Hom.comp_apply I.subschemeι i)
    have hr : Set.range g = i '' Set.range I.subschemeι := hg ▸ Set.range_comp _ _
    rw [hr, range_subschemeι, coe_support_vanishingIdeal]
  have hrad : g.ker.radical = g.ker := (isReduced_subscheme_iff_radical_eq _).mp ‹_›
  have hI : vanishingIdeal ⟨i '' (Z : Set Y), i.isClosedEmbedding.isClosedMap _ Z.isClosed⟩ =
      g.ker := by
    exact (congrArg vanishingIdeal (Closeds.ext hs.symm)).trans
      (vanishingIdeal_support.trans hrad)
  rw [hI, Scheme.Hom.comap_ker_comp_of_isClosedImmersion, ker_subschemeι]

/-- Along a closed immersion, the reduced ideal of an image point restricts to the
reduced ideal of the corresponding point, including for nonclosed points. -/
@[simp]
theorem comap_vanishingIdeal_closure_singleton_of_isClosedImmersion
    {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i] (x : Y) :
    (vanishingIdeal ⟨closure {i x}, isClosed_closure⟩).comap i =
      vanishingIdeal ⟨closure {x}, isClosed_closure⟩ := by
  let Z : Closeds Y := ⟨closure {x}, isClosed_closure⟩
  have hZ : (⟨i '' (Z : Set Y), i.isClosedEmbedding.isClosedMap _ Z.isClosed⟩ : Closeds X) =
      ⟨closure {i x}, isClosed_closure⟩ :=
    Closeds.ext ((i.isClosedEmbedding.closure_image_eq {x}).symm.trans
      (congrArg closure (Set.image_singleton (f := i) (a := x))))
  simpa only [hZ] using comap_vanishingIdeal_image_of_isClosedImmersion i Z

end AlgebraicGeometry.Scheme.IdealSheafData
