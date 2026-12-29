/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus
public import QPainleve.AlgebraicGeometry.Morphisms.Pullback.Restrict

/-!
# Graph neighbourhoods after ordinary pullback

Here the sheaf is placed in one degree *after* ordinary pullback.
No derived pullback along a nonflat map is involved.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w'

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    (H : IsPullback p q f g) (n : ℤ) (M : Core X.Modules)

include H in
/-- Each graph neighbourhood for a sheaf pulls back along an arbitrary test map. -/
theorem preimage_derivedGraphLineLocus_singleFunctor_le :
    g ⁻¹ᵁ f.derivedGraphLineLocus n ((singleFunctor _ n).core.obj M) ≤
      q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ((pullback p).core.obj M)) := by
  let U := f.derivedGraphLineLocus n ((singleFunctor _ n).core.obj M)
  let V := g ⁻¹ᵁ U
  have E := H.morphismRestrict_resLE (U := U) (V := V) le_rfl
  have h := E.graphLineProperty_pullback
    ((f.le_derivedGraphLineLocus_singleFunctor_iff n M U).mp le_rfl)
  let C : CommSq (q ⁻¹ᵁ V).ι (p.resLE _ _
      (H.toCommSq.preimage_le_preimage_of_le (U := U) (V := V) le_rfl))
      p (f ⁻¹ᵁ U).ι := ⟨(Scheme.Hom.resLE_comp_ι ..).symm⟩
  rw [Scheme.Hom.le_derivedGraphLineLocus_singleFunctor_iff]
  exact ((q ∣_ V).graphLineProperty).prop_of_iso
    (Core.isoMk ((pullbackCompIsoOfCommSq C).symm.app M.of)) h

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y T : Scheme.{u}} [HasDerivedCategory.{w} Y.Modules] (q : Y ⟶ T)

/-- A chart on the new base can be tested using the composite map
from the restricted total space to the original space. -/
theorem le_derivedGraphLineLocus_singleFunctor_pullback_iff (p : Y ⟶ X)
    (n : ℤ) (M : Core X.Modules) (V : T.Opens) :
    V ≤ q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ((pullback p).core.obj M)) ↔
      (q ∣_ V).graphLineProperty ((pullback ((q ⁻¹ᵁ V).ι ≫ p)).core.obj M) := by
  rw [Scheme.Hom.le_derivedGraphLineLocus_singleFunctor_iff]
  exact ((q ∣_ V).graphLineProperty).prop_iff_of_iso
    (Core.isoMk ((pullbackComp (q ⁻¹ᵁ V).ι p).app M.of))

/-- If an open represents the graph-line condition on test schemes, the largest
graph neighbourhood of the pulled-back sheaf is its inverse image. -/
theorem derivedGraphLineLocus_singleFunctor_pullback_eq_preimage_of_range
    {S : Scheme.{u}} (f : X ⟶ S) (n : ℤ) (M : Core X.Modules) (U : S.Opens)
    (h : ∀ {Z W : Scheme.{u}} {a : Z ⟶ X} {b : Z ⟶ W} {i : W ⟶ S},
      IsPullback a b f i → (b.graphLineProperty ((pullback a).core.obj M) ↔ Set.range i ⊆ U))
    {p : Y ⟶ X} {g : T ⟶ S} (H : IsPullback p q f g) :
    q.derivedGraphLineLocus n ((singleFunctor _ n).core.obj ((pullback p).core.obj M)) =
      g ⁻¹ᵁ U := by
  apply eq_of_forall_le_iff
  intro V
  rw [le_derivedGraphLineLocus_singleFunctor_pullback_iff,
    h ((isPullback_morphismRestrict q V).flip.paste_horiz H),
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
    Set.image_subset_iff]
  rfl

end AlgebraicGeometry.Scheme.Hom
