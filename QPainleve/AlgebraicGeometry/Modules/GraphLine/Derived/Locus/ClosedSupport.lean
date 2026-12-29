/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Flat
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.RankLocus
import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.Concentration

/-!
# Base change without openness of the base map

For a complex the single-degree condition and the graph condition can
be studied independently. The former sees the closure of a union of
images, the latter only the chosen cohomology sheaf.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory
open TauCeti.AlgebraicGeometry

universe u w w'

namespace AlgebraicGeometry.Scheme.Hom

/-- On an affine-support chart with bundle direct image, a point has a
graph-line neighbourhood precisely when the bundle has rank one there and
the fibre misses the supports in all other degrees. The closed-image
hypothesis gives a common neighbourhood for these vanishings. -/
theorem mem_derivedGraphLineLocus_iff_of_isFiniteLocallyFree
    {X S : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] (f : X ⟶ S)
    (n : ℤ) (K : Core (DerivedCategory X.Modules))
    [((homologyFunctor X.Modules n).obj K.of).IsQuasicoherent]
    (hM : ∀ U : X.affineOpens,
      Module.Finite Γ(X, U) Γ((homologyFunctor X.Modules n).obj K.of, U))
    [IsAffineHom ((((homologyFunctor X.Modules n).obj K.of).annihilator hM).subschemeι ≫ f)]
    (hF : isFiniteLocallyFree S ((pushforward f).obj ((homologyFunctor X.Modules n).obj K.of)))
    (hc : IsClosed (⋃ j : ℤ, ⋃ _ : j ≠ n,
      f '' ((homologyFunctor X.Modules j).obj K.of).stalkSupport)) (s : S) :
    s ∈ f.derivedGraphLineLocus n K ↔
      s ∈ (FiniteLocallyFreeSheaf.rankLocus ⟨_, hF⟩ 1).toOpens ∧
        ∀ j : ℤ, j ≠ n → s ∉ f '' ((homologyFunctor X.Modules j).obj K.of).stalkSupport := by
  erw [derivedGraphLineLocus_eq_inf_interior,
    f.derivedGraphLineLocus_singleFunctor_eq_rankLocus n _ hM hF, TopologicalSpace.Opens.mem_inf]
  apply and_congr_right'
  rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_interior, hc.isOpen_compl.interior_eq]
  simp

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [Flat p] (H : IsPullback p q f g) (n : ℤ) (K : Core (DerivedCategory X.Modules))

include H in
/-- Over any test scheme with flat projection of total spaces one
can compute the graph open by pulling back a single sheaf and taking
the interior of the inverse image of the simultaneous vanishing set. -/
theorem derivedGraphLineLocus_pullback_eq_inf_interior :
    q.derivedGraphLineLocus n ((pullback p).mapDerivedCategory.core.obj K) =
      q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj
        ((pullback p).core.obj ((homologyFunctor X.Modules n).core.obj K))) ⊓
      TopologicalSpace.Opens.interior (g ⁻¹'
        (⋃ j : ℤ, ⋃ _ : j ≠ n, f '' ((homologyFunctor X.Modules j).obj K.of).stalkSupport)ᶜ) := by
  rw [Scheme.Hom.derivedGraphLineLocus_eq_inf_interior, Set.preimage_compl]
  congr 1
  · exact q.derivedGraphLineLocus_congr n _ ((singleFunctor _ n).mapIso
      (((pullback p).mapDerivedCategoryCompHomologyFunctorIso n).app K.of))
  · exact congrArg (fun s : Set T ↦ TopologicalSpace.Opens.interior sᶜ)
      (p.image_stalkSupport_homologyFunctor_of_isPullback K.of H {j | j ≠ n})

include H in
/-- If the joint image of all other cohomology supports is closed,
base change for the chosen sheaf suffices for base change of the whole locus. -/
theorem derivedGraphLineLocus_pullback_of_isClosed
    (hc : IsClosed (⋃ j : ℤ, ⋃ _ : j ≠ n,
      f '' ((homologyFunctor X.Modules j).obj K.of).stalkSupport))
    (h : q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj
          ((pullback p).core.obj ((homologyFunctor X.Modules n).core.obj K))) =
        g ⁻¹ᵁ f.derivedGraphLineLocus n ((singleFunctor _ n).core.obj
          ((homologyFunctor X.Modules n).core.obj K))) :
    q.derivedGraphLineLocus n ((pullback p).mapDerivedCategory.core.obj K) =
      g ⁻¹ᵁ f.derivedGraphLineLocus n K := by
  rw [H.derivedGraphLineLocus_pullback_eq_inf_interior, h,
    f.derivedGraphLineLocus_eq_inf_interior n K, Scheme.Hom.preimage_inf]
  congr 1
  rw [← SetLike.coe_set_eq, Scheme.Hom.coe_preimage, TopologicalSpace.Opens.coe_interior,
    TopologicalSpace.Opens.coe_interior, hc.isOpen_compl.interior_eq,
    (hc.isOpen_compl.preimage g.continuous).interior_eq]

include H in
/-- The clopen rank test and closedness of the joint image give a base
change theorem even when the map on bases is neither open nor flat. -/
theorem derivedGraphLineLocus_pullback_of_isFiniteLocallyFree
    [((homologyFunctor X.Modules n).obj K.of).IsQuasicoherent]
    (hM : ∀ U : X.affineOpens,
      Module.Finite Γ(X, U) Γ((homologyFunctor X.Modules n).obj K.of, U))
    [IsAffineHom ((((homologyFunctor X.Modules n).obj K.of).annihilator hM).subschemeι ≫ f)]
    (hF : isFiniteLocallyFree S ((pushforward f).obj ((homologyFunctor X.Modules n).obj K.of)))
    (hc : IsClosed (⋃ j : ℤ, ⋃ _ : j ≠ n,
      f '' ((homologyFunctor X.Modules j).obj K.of).stalkSupport)) :
    q.derivedGraphLineLocus n ((pullback p).mapDerivedCategory.core.obj K) =
      g ⁻¹ᵁ f.derivedGraphLineLocus n K :=
  H.derivedGraphLineLocus_pullback_of_isClosed n K hc
    (f.derivedGraphLineLocus_singleFunctor_pullback_of_isFiniteLocallyFree n _ hM hF H)

end CategoryTheory.IsPullback
