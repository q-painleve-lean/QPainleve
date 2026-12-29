/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.Tower.Cleavage
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor

/-!
# Projection to the intermediate fibred category

The composite cleavage lifts the chosen arrow in the middle category,
so forgetting the last level commutes strictly with the chosen pullbacks.
-/

public noncomputable section

namespace CategoryTheory.Functor

open BasedCategory Fiber

variable {C D S : Type*} [Category* C] [Category* D] [Category* S]
    (p : C ⥤ D) (q : D ⥤ S)

/-- Projection over the common base. -/
abbrev towerProjection : ofFunctor (p ⋙ q) ⥤ᵇ ofFunctor q where
  toFunctor := p
  w := rfl

instance isCartesian_towerProjection [p.IsPreFibered] :
    (towerProjection p q).IsCartesian where
  isCartesian_map f φ h := @IsCartesian.map_of_tower _ _ _ _ _ _ p q _ _ _ _ f φ _ h

/-- On each base fibre the based projection forgets the top object. -/
theorem towerProjection_fiberFunctor (U : S) :
    (towerProjection p q).fiberFunctor U = projection p q U := by rfl

namespace Cleavage

variable {p q} [p.IsFibered] (L : p.Cleavage) (K : q.Cleavage)
    {U V : S} (f : U ⟶ V)

/-- With the composite cleavage the projection commutes strictly with pullback,
even if the chosen identity lifts are nontrivial. -/
theorem tower_pullback_projection :
    (L.tower K).pullback f ⋙ projection p q U = projection p q V ⋙ K.pullback f := by
  refine Functor.ext_of_iso
    ((towerProjection p q).fiberFunctorPullbackIso (L.tower K) K f).symm
    (fun Y ↦ projection_tower_obj L K f Y) ?_
  intro X
  apply Fiber.hom_ext_of_isCartesian f (K.hom f ((projection p q V).obj X))
  refine ((towerProjection p q).fiberFunctorPullbackIso_inv_app_fac (L.tower K) K f X).trans ?_
  have h := IsHomLift.fac' p (K.hom f ((projection p q V).obj X)) ((L.tower K).hom f X)
  erw [eqToHom_refl, Category.comp_id] at h
  erw [BasedFunctor.mapCleavageHom_eq, eqToHom_map]
  exact h

section Strong

open Pseudofunctor.StrongTrans

universe u v
variable {E T : Type u} [Category.{v} E] [Category.{v} T]
    {r : E ⥤ T} {s : T ⥤ S} [r.IsFibered] [s.IsFibered]
    (M : r.Cleavage) (N : s.Cleavage)

attribute [local instance] IsFibered.tower

/-- The projections on the base fibres form a strong transformation. -/
def towerStrongTrans : (M.tower N).pseudofunctor ⟶ N.pseudofunctor := by
  letI : (ofFunctor (r ⋙ s)).p.IsFibered := IsFibered.tower r s
  letI : (ofFunctor s).p.IsFibered := inferInstanceAs s.IsFibered
  exact (towerProjection r s).pseudofunctorStrongTrans (M.tower N) N

/-- The transformation is induced by the based projection of the tower. -/
theorem towerStrongTrans_eq :
    M.towerStrongTrans N = (by
      letI : (ofFunctor (r ⋙ s)).p.IsFibered := IsFibered.tower r s
      letI : (ofFunctor s).p.IsFibered := inferInstanceAs s.IsFibered
      exact (towerProjection r s).pseudofunctorStrongTrans (M.tower N) N) := by rfl

@[simp] theorem towerStrongTrans_app (U : LocallyDiscrete Sᵒᵖ) :
    (M.towerStrongTrans N).app U = (projection r s U.as.unop).toCatHom := by rfl

@[simp] theorem towerStrongTrans_naturality {X Y : LocallyDiscrete Sᵒᵖ} (f : X ⟶ Y) :
    (M.towerStrongTrans N).naturality f =
      eqToIso (by rw [towerStrongTrans_app]; rfl) ≪≫
        Cat.Hom.isoMk ((towerProjection r s).fiberFunctorPullbackIso
          (M.tower N) N f.as.unop).symm ≪≫
        eqToIso (by rw [towerStrongTrans_app]; rfl) := by
  let : (ofFunctor (r ⋙ s)).p.IsFibered := IsFibered.tower r s
  let : (ofFunctor s).p.IsFibered := inferInstanceAs s.IsFibered
  unfold towerStrongTrans
  erw [BasedFunctor.pseudofunctorStrongTrans_naturality]
  apply Iso.ext
  erw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]

end Strong

end Cleavage

end CategoryTheory.Functor
