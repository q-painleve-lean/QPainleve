/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import QPainleve.AlgebraicGeometry.Modules.Perfect.ClosedImmersion
public import QPainleve.AlgebraicGeometry.Morphisms.Smooth.Section
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Perfect direct images along smooth sections

Let `f : X ⟶ S` be smooth. Pushing forward a finite locally free sheaf
along a closed section of `f` gives a perfect complex on `X`. In particular
this applies to all graph lines if `f` is separated. No finiteness or
regularity assumption on `S` is needed, nor a fixed relative dimension.
-/

public section

open CategoryTheory DerivedCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe w w' u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {f : X ⟶ S} [Smooth f]

/-- Every vector bundle pushed forward along a closed section of a
smooth morphism is perfect in any degree. -/
theorem isPerfect_pushforward_of_smooth_section {s : S ⟶ X}
    [IsClosedImmersion s] (hs : s ≫ f = 𝟙 S)
    {M : S.Modules} (hM : isFiniteLocallyFree S M) (n : ℤ) :
    isPerfect X ((singleFunctor X.Modules n).obj ((pushforward s).obj M)) := by
  apply isPerfect_pushforward_of_locally_regular s _ hM n
  intro y
  obtain ⟨d, hchart⟩ := f.exists_isStandardSmoothOfRelativeDimension_of_smooth (s y)
  obtain ⟨V, hx, rs, -, hreg, he⟩ := exists_isRegular_and_ker_ideal_eq_ofList hs hchart
  exact ⟨V, hx, rs, hreg.toIsWeaklyRegular, he⟩

/-- Along a closed section of a smooth morphism the total direct image
takes arbitrary perfect complexes to perfect complexes. -/
theorem isPerfect_totalDirectImage_of_smooth_section [HasDerivedCategory.{w'} S.Modules]
    {s : S ⟶ X} [IsClosedImmersion s] (hs : s ≫ f = 𝟙 S)
    {E : DerivedCategory S.Modules} (hE : isPerfect S E) :
    isPerfect X (s.totalDirectImage.obj E) :=
  (isPerfect_totalDirectImage_iff s).mpr
    (isPerfect_pushforward_of_smooth_section hs (isFiniteLocallyFree S).prop_unit 0) E hE

omit [HasDerivedCategory X.Modules] in
/-- If `X` is smooth and separated over `S`, the graph of any `T`-valued
point takes perfect complexes on `T` to perfect complexes on `T ×[S] X`. -/
theorem isPerfect_totalDirectImage_graphSection [IsSeparated f] {T : Over S}
    [HasDerivedCategory.{w} (Limits.pullback T.hom f).Modules]
    [HasDerivedCategory.{w'} T.left.Modules]
    (x : T ⟶ Over.mk f) {E : DerivedCategory T.left.Modules} (hE : isPerfect T.left E) :
    isPerfect (Limits.pullback T.hom f) ((graphSection x).totalDirectImage.obj E) := by
  have := (graphSection x).isClosedImmersion_of_comp_eq_id (graphSection_fst x)
  exact isPerfect_totalDirectImage_of_smooth_section (graphSection_fst x) hE

end AlgebraicGeometry.Scheme.Hom
