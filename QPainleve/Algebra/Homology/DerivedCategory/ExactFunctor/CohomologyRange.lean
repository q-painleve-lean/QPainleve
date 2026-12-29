/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Ext.FullyFaithful
public import QPainleve.Algebra.Homology.DerivedCategory.Homology.Generation
import QPainleve.CategoryTheory.Triangulated.MapBijective
import QPainleve.CategoryTheory.Triangulated.TStructure.MapBijective
import QPainleve.Algebra.Homology.DerivedCategory.Ext.Map
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Comparing derived morphisms by comparing Ext in the common cohomological range -/

public section

namespace CategoryTheory.Functor

open Limits _root_.DerivedCategory

universe w w' t t' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [HasExt.{w} C] [HasExt.{w'} D]

/-- For maps from a bounded-above complex to a bounded-below complex only the
common cohomological range matters. The Ext comparison need only hold between
the cohomology objects in that range, in the indicated direction. -/
theorem mapDerivedCategory_map_bijective_of_mapExt_homologyFunctor
    {X Y : DerivedCategory C} (a b : ℤ) [X.IsLE b] [Y.IsGE a]
    (h : ∀ i ∈ Set.Icc a b, ∀ j ∈ Set.Icc a b, ∀ n : ℕ,
      Function.Bijective (F.mapExtAddHom ((homologyFunctor C i).obj X)
        ((homologyFunctor C j).obj Y) n)) :
    Function.Bijective (F.mapDerivedCategory.map : (X ⟶ Y) → _) := by
  rcases le_or_gt a b with hab | hab
  · apply (F.mapDerivedCategory.map_bijective_iff_truncGE_truncLT
      TStructure.t TStructure.t X Y b a).mpr
    have := TStructure.t.isLE_truncGE_obj X a b
    have := TStructure.t.isGE_truncLT_obj Y a (b + 1)
    have := TStructure.t.isLE_of_le ((TStructure.t.truncLT (b + 1)).obj Y) (b + 1 - 1) b
    refine F.mapDerivedCategory.map_bijective_of_triangEnvelope_of_triangEnvelope ?_
      (mem_triangEnvelope_homologyFunctor_obj ((TStructure.t.truncGE a).obj X) a b hab)
      (mem_triangEnvelope_homologyFunctor_obj ((TStructure.t.truncLT (b + 1)).obj Y) a b hab)
    rintro _ _ ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩
    apply F.mapDerivedCategory_map_bijective_singleFunctor_shift
    intro n
    have := isIso_homologyFunctor_map_truncGEπ_app X hi.1
    have := isIso_homologyFunctor_map_truncLTι_app Y (show j < b + 1 by have := hj.2; lia)
    exact (F.mapExt_bijective_iff_of_iso
      (asIso ((homologyFunctor C i).map ((TStructure.t.truncGEπ a).app X)))
      (asIso ((homologyFunctor C j).map ((TStructure.t.truncLTι (b + 1)).app Y))).symm n).mp
      (h i hi j hj n)
  · have := F.mapDerivedCategory.isLE_obj TStructure.t TStructure.t X b
    have := F.mapDerivedCategory.isGE_obj TStructure.t TStructure.t Y a
    have : Subsingleton (X ⟶ Y) := subsingleton_of_forall_eq 0 fun f ↦
      TStructure.t.zero_of_isLE_of_isGE f b a hab inferInstance inferInstance
    have : Subsingleton (F.mapDerivedCategory.obj X ⟶ F.mapDerivedCategory.obj Y) :=
      subsingleton_of_forall_eq 0 fun f ↦
        TStructure.t.zero_of_isLE_of_isGE f b a hab inferInstance inferInstance
    exact Function.bijective_of_subsingleton' _

end CategoryTheory.Functor
