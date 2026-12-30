/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Testing a derived transformation after an exact functor -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe w₁ w₂ w₃

namespace CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasDerivedCategory.{w₃} E]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- An exact functor inverts a derived morphism exactly when it inverts each
of its homology maps. -/
theorem Functor.isIso_mapDerivedCategory_map_iff {K L : DerivedCategory D} (f : K ⟶ L) :
    IsIso (H.mapDerivedCategory.map f) ↔
      ∀ n : ℤ, IsIso (H.map ((homologyFunctor D n).map f)) := by
  rw [DerivedCategory.isIso_iff]
  exact forall_congr' fun n ↦ NatIso.isIso_map_iff
    (H.mapDerivedCategoryCompHomologyFunctorIso n) f

/-- After applying a further exact functor, invertibility of a derived natural
transformation can still be checked on the homology objects. -/
theorem NatTrans.isIso_map_mapDerivedCategory_app_iff
    {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (K : DerivedCategory C) :
    IsIso (H.mapDerivedCategory.map ((NatTrans.mapDerivedCategory τ).app K)) ↔
      ∀ n : ℤ, IsIso (H.map (τ.app ((homologyFunctor C n).obj K))) := by
  rw [H.isIso_mapDerivedCategory_map_iff]
  refine forall_congr' fun n ↦ ?_
  rw [← isIso_comp_right_iff _ (H.map ((G.mapDerivedCategoryCompHomologyFunctorIso n).hom.app K)),
    ← H.map_comp, NatTrans.homologyFunctor_map_mapDerivedCategory_app, H.map_comp,
    isIso_comp_left_iff]

end CategoryTheory
