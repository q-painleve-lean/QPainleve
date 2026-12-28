/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Discrete

/-!
# Additive indexing of monoidal families

A family indexed by multiplicatively written weights can also be viewed as an
additively graded family. Reindexing preserves the tensor structure and the
components of monoidal natural transformations.
-/

public section

open Multiplicative

namespace CategoryTheory.Functor

section Reindex

variable {M C : Type*} [Category C] (F : Discrete (Multiplicative M) ⥤ C)

/-- Read multiplicatively written weights as additive degrees. -/
@[expose] def onAdditiveWeights : Discrete M ⥤ C := F

@[simp] theorem onAdditiveWeights_obj (i : Discrete M) :
    F.onAdditiveWeights.obj i = F.obj (.mk (ofAdd i.as)) := rfl

variable {F} {G : Discrete (Multiplicative M) ⥤ C} (τ : F ⟶ G)

/-- A transformation of weight families with the degrees written additively. -/
@[expose] def onAdditiveWeightsMap : F.onAdditiveWeights ⟶ G.onAdditiveWeights := τ

@[simp] theorem onAdditiveWeightsMap_app (i : Discrete M) :
    (onAdditiveWeightsMap τ).app i = τ.app (.mk (ofAdd i.as)) := rfl

variable [MonoidalCategory C]

instance [AddMonoid M] [F.LaxMonoidal] : F.onAdditiveWeights.LaxMonoidal :=
  inferInstanceAs F.LaxMonoidal

open LaxMonoidal

/-- Additive reindexing keeps the unit comparison. -/
@[reassoc (attr := simp)] theorem onAdditiveWeights_ε [AddMonoid M] [F.LaxMonoidal] :
    ε F.onAdditiveWeights = ε F := rfl

/-- The tensor comparison uses the same pair of weights written multiplicatively. -/
@[reassoc (attr := simp)] theorem onAdditiveWeights_μ [AddMonoid M] [F.LaxMonoidal]
    (i j : Discrete M) :
    μ F.onAdditiveWeights i j = μ F ⟨ofAdd i.as⟩ ⟨ofAdd j.as⟩ := rfl

instance [AddMonoid M] [F.Monoidal] : F.onAdditiveWeights.Monoidal :=
  inferInstanceAs F.Monoidal

instance [AddCommMonoid M] [BraidedCategory C] [F.LaxBraided] :
    F.onAdditiveWeights.LaxBraided :=
  inferInstanceAs F.LaxBraided

instance [AddCommMonoid M] [BraidedCategory C] [F.Braided] : F.onAdditiveWeights.Braided :=
  inferInstanceAs F.Braided

instance [AddMonoid M] [F.LaxMonoidal] [G.LaxMonoidal] [NatTrans.IsMonoidal τ] :
    NatTrans.IsMonoidal (onAdditiveWeightsMap τ) where
  unit := NatTrans.IsMonoidal.unit (τ := τ)
  tensor i j := NatTrans.IsMonoidal.tensor (τ := τ) ⟨ofAdd i.as⟩ ⟨ofAdd j.as⟩

end Reindex

section Comparison

variable {M C D : Type*} [Category* C] [Category* D]
    {K : Discrete (Multiplicative M) ⥤ C} {L : Discrete (Multiplicative M) ⥤ D}
    {F : D ⥤ C} (e : K ≅ L ⋙ F)

/-- Read a comparison over a functor as an isomorphism of additive families. -/
def onAdditiveWeightsIso : K.onAdditiveWeights ≅ L.onAdditiveWeights ⋙ F where
  hom := onAdditiveWeightsMap e.hom
  inv := onAdditiveWeightsMap e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

instance [AddMonoid M] [MonoidalCategory C] [MonoidalCategory D]
    [K.LaxMonoidal] [L.LaxMonoidal] [F.LaxMonoidal] [NatTrans.IsMonoidal e.hom] :
    NatTrans.IsMonoidal (onAdditiveWeightsIso e).hom := by
  unfold onAdditiveWeightsIso
  exact inferInstanceAs (NatTrans.IsMonoidal (onAdditiveWeightsMap e.hom))

@[simp] theorem onAdditiveWeightsIso_hom_app (m : Discrete M) :
    (onAdditiveWeightsIso e).hom.app m = e.hom.app ⟨ofAdd m.as⟩ := by rfl

@[simp] theorem onAdditiveWeightsIso_inv_app (m : Discrete M) :
    (onAdditiveWeightsIso e).inv.app m = e.inv.app ⟨ofAdd m.as⟩ := by rfl

end Comparison

end CategoryTheory.Functor
