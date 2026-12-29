/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.Pullback.SectionRange
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.SupportFiber

/-!
# Testing the supported fiber after extension of the residue field

One can count points upstairs on any test scheme. The supported set on the
test scheme is the inverse image of the original closed set. We do not
assume a base change theorem for the complex.
-/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} S.Modules]
    (f : X ⟶ S) (n : ℤ) {K : DerivedCategory X.Modules}

variable {Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)

include H

omit [HasDerivedCategory.{v'} S.Modules] in
/-- The projection is injective on the entire inverse image of the
support over the graph locus, even after an arbitrary change of base. -/
theorem injOn_preimage_of_le_derivedGraphLineLocus {U : S.Opens}
    (hU : U ≤ f.derivedGraphLineLocus n (Core.mk K)) :
    Set.InjOn q (p ⁻¹' (f ⁻¹' (U : Set S) ∩ closure (cohomologySupport K))) := by
  obtain ⟨i, hi, -, -, he⟩ := f.exists_section_range_of_le_derivedGraphLineLocus n K hU
  have : UniversallyInjective (i ≫ f) := by rw [hi]; infer_instance
  rw [he]
  exact H.injOn_preimage_range_of_universallyInjective i

/-- It suffices to test the size of the supported fiber over any one
lift of the base point, including a geometric point. -/
theorem mem_derivedGraphLineLocus_iff_subsingleton_preimage_and_mem_singleVectorBundleLocus
    (hK : DQCoh X K) (hf : IsClosedMap ((closure (cohomologySupport K)).domRestrict f))
    (t : T) :
    g t ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      (q ⁻¹' {t} ∩ p ⁻¹' closure (cohomologySupport K)).Subsingleton ∧
        g t ∈ singleVectorBundleLocus (f.totalDirectImage.obj K) n 1 := by
  have h := f.mem_derivedGraphLineLocus_iff_subsingleton_and_mem_singleVectorBundleLocus n
    hK hf (s := g t)
  constructor
  · intro ht
    refine ⟨?_, (h.mp ht).2⟩
    have hu := f.injOn_preimage_of_le_derivedGraphLineLocus n H
      (U := f.derivedGraphLineLocus n (Core.mk K)) le_rfl
    have he (y : Y) (hy : q y = t) : f (p y) = g t := by
      rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply, hy]
    intro x hx y hy
    exact hu ⟨show f (p x) ∈ _ by rwa [he x hx.1], hx.2⟩
      ⟨show f (p y) ∈ _ by rwa [he y hy.1], hy.2⟩
      ((show q x = t from hx.1).trans (Eq.symm hy.1))
  · rintro ⟨hi, hL⟩
    have he := hi.image p
    rw [Set.image_inter_preimage, Scheme.image_preimage_eq_of_isPullback H.flip,
      Set.image_singleton] at he
    exact h.mpr ⟨he, hL⟩

end AlgebraicGeometry.Scheme.Hom
