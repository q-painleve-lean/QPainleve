/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Invertible
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

/-!
# Graph neighbourhoods can grow after nonflat base change

For a monomorphism which is not an open immersion, base change along
itself makes the entire source a graph neighbourhood. This includes
nontrivial thickenings and closed immersions with nonempty boundary.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w'

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    (f : X ⟶ S) (n : ℤ) (L : InvertibleSheaf X)

/-- The graph neighbourhood of a line on the source is exactly the
isomorphism locus, including for nonreduced schemes. -/
theorem derivedGraphLineLocus_singleFunctor_invertible :
    f.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ⟨L.obj⟩) = f.isoLocus := by
  apply eq_of_forall_le_iff
  intro U
  rw [le_derivedGraphLineLocus_singleFunctor_iff, le_isoLocus_iff]
  exact (f ∣_ U).graphLineProperty_iff_isIso_of_invertible
    ((InvertibleSheaf.pullback (f ⁻¹ᵁ U).ι).obj L)

/-- A monomorphism which is not an open immersion gives strict enlargement
of the graph neighbourhood under ordinary pullback along itself. -/
theorem preimage_derivedGraphLineLocus_lt_of_mono_of_not_isOpenImmersion [Mono f]
    [HasDerivedCategory.{w'} Y.Modules] {p q : Y ⟶ X}
    (H : IsPullback p q f f) (hf : ¬ IsOpenImmersion f) :
    f ⁻¹ᵁ f.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ⟨L.obj⟩) <
      q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj
        ((pullback p).core.obj ⟨L.obj⟩)) := by
  have := H.isIso_snd_iso_of_mono
  rw [derivedGraphLineLocus_singleFunctor_invertible,
    (show q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj
        ((pullback p).core.obj ⟨L.obj⟩)) = ⊤ from
      (q.derivedGraphLineLocus_singleFunctor_invertible n
        ((InvertibleSheaf.pullback p).obj L)).trans
        (q.isoLocus_eq_top_iff.mpr inferInstance)), lt_top_iff_ne_top]
  intro h
  have : IsIso (f ⁻¹ᵁ f.isoLocus).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (Scheme.Opens.opensRange_ι _ |>.trans h)
  apply hf
  apply (MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion (f ⁻¹ᵁ f.isoLocus).ι f).mp
  rw [← morphismRestrict_ι]
  infer_instance

end AlgebraicGeometry.Scheme.Hom
