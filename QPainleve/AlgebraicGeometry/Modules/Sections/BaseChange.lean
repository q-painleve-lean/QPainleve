/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical

/-! # Base change for ranges of sections over the base ring -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.CommSq

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    {g : Y ⟶ X}
    (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {M N : X.Modules} (f : M ⟶ N)

/-- The range after pullback is spanned by the pullbacks of the original range.
Surjectivity of the degree-zero comparison for the source suffices. -/
theorem range_globalSectionsMap_pullback
    (hM : Function.Surjective (cohomologyBaseChange H M 0)) :
    LinearMap.range (((pullback g).map f).globalSectionsMap S) =
      Submodule.span S (M := Γ((pullback g).obj N, ⊤))
        (g.pullbackSections N ⊤ '' (LinearMap.range (f.globalSectionsMap R) : Set _)) := by
  rw [← Submodule.map_top, ← (H.surjective_cohomologyBaseChange_zero_iff_span M).mp hM,
    Submodule.map_span, LinearMap.coe_range]
  erw [← Set.range_comp, ← Set.range_comp]
  congr 2
  funext s
  erw [Function.comp_apply, Function.comp_apply, Hom.globalSectionsMap_apply,
    Hom.globalSectionsMap_apply]
  exact g.pullbackSections_naturality M ⊤ f s

/-- Under the comparison on the ambient module, base change carries the original
range to the actual range of the pulled back map. -/
theorem map_baseChange_range_globalSectionsMap
    (hM : Function.Surjective (cohomologyBaseChange H M 0))
    (hN : Function.Bijective (cohomologyBaseChange H N 0)) :
    ((LinearMap.range (f.globalSectionsMap R)).baseChange S).map
      (globalSectionsBaseChangeLinearEquiv H N hN).toLinearMap =
        LinearMap.range (((pullback g).map f).globalSectionsMap S) := by
  rw [H.range_globalSectionsMap_pullback f hM, Submodule.baseChange_eq_span,
    Submodule.map_span, Submodule.map_coe, Set.image_image]
  congr 1
  apply Set.image_congr
  intro s _
  exact globalSectionsBaseChangeLinearEquiv_one_tmul H N hN s

end CategoryTheory.CommSq
