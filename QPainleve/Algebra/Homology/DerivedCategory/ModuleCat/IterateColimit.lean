/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Away
public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Preserves
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Detecting derived localization on the cohomology modules

Test the parameter on the target and the comparison of iterate colimits
in the derived category. Each cohomology object may carry its own
parameter algebra, independent of the actions in other degrees.
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v v'

namespace CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [Abelian C] [Ring R]
    [HasDerivedCategory.{v} C] [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    {F G : C ⥤ ModuleCat.{u} R}
    [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G]
    (τ : F ⟶ F) (σ : G ⟶ G) (f : F ⟶ G) (hf : f ≫ σ = τ ≫ f)
    (X : DerivedCategory C)

local notation "H" n:arg => Functor.obj (homologyFunctor C n) X

theorem isIso_mapDerivedCategory_mapIterateColimit_app_iff :
    IsIso ((τ.mapIterateColimit σ f hf).mapDerivedCategory.app X) ↔
      ∀ n : ℤ, (∀ x, (f.app (H n)).hom x = 0 →
          ∃ k : ℕ, ((τ.app (H n)).hom ^ k) x = 0) ∧
        ∀ y, ∃ k : ℕ, ((σ.app (H n)).hom ^ k) y ∈ LinearMap.range (f.app (H n)).hom := by
  rw [isIso_mapDerivedCategory_app_iff]
  exact forall_congr' fun n ↦ τ.isIso_mapIterateColimit_app_iff σ f hf (H n)

theorem isIso_mapDerivedCategory_and_mapIterateColimit_iff_forall_isLocalizedModule
    {A : ℤ → Type*} [∀ n, CommSemiring (A n)]
    [∀ n, Module (A n) (F.obj (H n))] [∀ n, Module (A n) (G.obj (H n))]
    (s : ∀ n, A n) (g : ∀ n, F.obj (H n) →ₗ[A n] G.obj (H n))
    (hτ : ∀ n x, (τ.app (H n)).hom x = s n • x)
    (hσ : ∀ n y, (σ.app (H n)).hom y = s n • y)
    (he : ∀ n x, (f.app (H n)).hom x = g n x) :
    IsIso (σ.mapDerivedCategory.app X) ∧
      IsIso ((τ.mapIterateColimit σ f hf).mapDerivedCategory.app X) ↔
      ∀ n, IsLocalizedModule.Away (s n) (g n) := by
  rw [isIso_mapDerivedCategory_app_iff, isIso_mapDerivedCategory_app_iff, ← forall_and]
  exact forall_congr' fun n ↦
    (τ.isLocalizedModule_away_iff_isIso_and_isIso_mapIterateColimit_app σ f hf (H n)
      (s n) (g n) (hτ n) (hσ n) (he n)).symm

@[simp] theorem isIso_iterateColimitι_zero_mapDerivedCategory_app_iff :
    IsIso ((τ.iterateColimitι 0).mapDerivedCategory.app X) ↔
      IsIso (τ.mapDerivedCategory.app X) := by
  simp only [isIso_mapDerivedCategory_app_iff, isIso_iterateColimitι_zero_app_iff]

/-- At a localized target the restriction has the same arrow properties
as the initial leg of the iterate system. -/
theorem mapDerivedCategory_app_iff_iterateColimitι
    (hσ : IsIso (σ.mapDerivedCategory.app X))
    (hf' : IsIso ((τ.mapIterateColimit σ f hf).mapDerivedCategory.app X))
    (P : MorphismProperty (DerivedCategory (ModuleCat.{u} R))) [P.RespectsIso] :
    P (f.mapDerivedCategory.app X) ↔ P ((τ.iterateColimitι 0).mapDerivedCategory.app X) := by
  have := (σ.isIso_iterateColimitι_zero_mapDerivedCategory_app_iff X).mpr hσ
  rw [← P.cancel_right_of_respectsIso _ ((σ.iterateColimitι 0).mapDerivedCategory.app X),
    ← NatTrans.comp_app, ← mapDerivedCategory_comp, ← iterateColimitι_mapIterateColimit τ σ f hf,
    mapDerivedCategory_comp, NatTrans.comp_app, P.cancel_right_of_respectsIso]

end CategoryTheory.NatTrans
