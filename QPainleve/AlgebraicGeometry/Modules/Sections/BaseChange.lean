/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.BaseChange.Sections
public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear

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
theorem map_globalSectionsBaseChangeLinearMap_range
    (hM : Function.Surjective (cohomologyBaseChange H M 0)) :
    ((LinearMap.range (f.globalSectionsMap R)).baseChange S).map
      (H.globalSectionsBaseChangeLinearMap N) =
        LinearMap.range (((pullback g).map f).globalSectionsMap S) := by
  rw [H.range_globalSectionsMap_pullback f hM, Submodule.baseChange_eq_span,
    Submodule.map_span, Submodule.map_coe, Set.image_image]
  congr 1
  apply Set.image_congr
  intro s _
  exact (H.globalSectionsBaseChangeLinearMap_tmul N 1 s).trans (one_smul _ _)

/-- The same range formula in the coordinates of the base change equivalence. -/
theorem map_baseChange_range_globalSectionsMap
    (hM : Function.Surjective (cohomologyBaseChange H M 0))
    (hN : Function.Bijective (cohomologyBaseChange H N 0)) :
    ((LinearMap.range (f.globalSectionsMap R)).baseChange S).map
      (globalSectionsBaseChangeLinearEquiv H N hN).toLinearMap =
        LinearMap.range (((pullback g).map f).globalSectionsMap S) := by
  rw [show (globalSectionsBaseChangeLinearEquiv H N hN).toLinearMap =
    H.globalSectionsBaseChangeLinearMap N from
      LinearMap.ext (H.globalSectionsBaseChangeLinearEquiv_apply N hN)]
  exact H.map_globalSectionsBaseChangeLinearMap_range f hM

/-- A morphism over the new base transports the two ranges exactly when the same
containment holds on their scalar extensions. No comparison hypothesis on the
ambient source is needed. -/
theorem map_tensorSectionsMap_le_iff {A B : X.Modules} (u : A ⟶ M) (v : B ⟶ N)
    (hA : Function.Surjective (cohomologyBaseChange H A 0))
    (hB : Function.Surjective (cohomologyBaseChange H B 0))
    (hN : Function.Bijective (cohomologyBaseChange H N 0))
    (a : (pullback g).obj M ⟶ (pullback g).obj N) :
    ((LinearMap.range (u.globalSectionsMap R)).baseChange S).map (H.tensorSectionsMap hN a) ≤
        (LinearMap.range (v.globalSectionsMap R)).baseChange S ↔
      LinearMap.range (((pullback g).map u ≫ a).globalSectionsMap S) ≤
        LinearMap.range (((pullback g).map v).globalSectionsMap S) := by
  let e := globalSectionsBaseChangeLinearEquiv H N hN
  have he : e.toLinearMap.comp (H.tensorSectionsMap hN a) =
      (a.globalSectionsMap S).comp (H.globalSectionsBaseChangeLinearMap M) :=
    LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Hom.globalSectionsMap_apply]
      exact H.globalSectionsBaseChangeLinearEquiv_tensorSectionsMap_eq_app hN a x
  rw [← Submodule.map_le_map_iff_of_injective (f := e.toLinearMap) e.injective,
    H.map_baseChange_range_globalSectionsMap v hB hN, ← Submodule.map_comp, he,
    Submodule.map_comp, H.map_globalSectionsBaseChangeLinearMap_range u hA,
    ← LinearMap.range_comp, ← Hom.globalSectionsMap_comp]

end CategoryTheory.CommSq
