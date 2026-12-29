/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Heart

/-! # Testing a lower bound against the image of a heart object -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace CategoryTheory.Functor

open _root_.DerivedCategory

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Abelian D] [HasDerivedCategory D]

/-- If an object in degree zero lifts to the nonpositive part of the source,
its maps in degrees below a lower bound vanish after applying a full functor
commuting with shifts. Only fullness is needed to descend this orthogonality. -/
theorem subsingleton_hom_singleFunctor_obj_of_isGE (F : C ⥤ DerivedCategory D)
    [F.CommShift ℤ] [F.Full] (v : TStructure C)
    {M : D} (hM : ∃ Z, v.IsLE Z 0 ∧ Nonempty (F.obj Z ≅ (singleFunctor D 0).obj M))
    (Y : C) (a b : ℤ) (hab : a < b) [v.IsGE Y b] :
    Subsingleton ((singleFunctor D a).obj M ⟶ F.obj Y) := by
  obtain ⟨Z, hZ, ⟨e⟩⟩ := hM
  let i := (F.commShiftIso (-a)).app Z ≪≫ (shiftFunctor _ (-a)).mapIso e ≪≫
    ((singleFunctors D).shiftIso (-a) a 0 (by lia)).app M
  have : Subsingleton (Z⟦-a⟧ ⟶ Y) := subsingleton_of_forall_eq 0 fun f ↦
    v.zero_of_isLE_of_isGE f a b hab (v.isLE_shift Z 0 (-a) a) inferInstance
  exact i.homFromEquiv.subsingleton_congr.mp (Function.Surjective.subsingleton F.map_surjective)

end CategoryTheory.Functor
