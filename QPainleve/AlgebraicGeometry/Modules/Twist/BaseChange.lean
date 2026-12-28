/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Total
public import QPainleve.CategoryTheory.Monoidal.Mod.BaseChange

/-!
# Changing the base and the weight spaces of a twisted algebra

A monoidal map from a new family of weight spaces to the pulled-back
family induces the unique algebra map with those components. The map
is invertible whenever the maps on weight spaces are invertible.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Multiplicative TauCeti
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {M : Type} [AddMonoid M] [DecidableEq M] {X Y : Scheme.{u}}
    {L : Discrete M ⥤ Y.Modules} [L.LaxMonoidal]
    {K : Discrete M ⥤ X.Modules} [K.LaxMonoidal]
    (a : Multiplicative M → Multiplicative M → Γ(Y, ⊤)ˣ) [IsFactorSet a]
    (b : Multiplicative M → Multiplicative M → Γ(X, ⊤)ˣ) [IsFactorSet b]
    {f : X ⟶ Y} (h : ∀ i j, f.appTop (a i j) = (b i j : Γ(X, ⊤)))
    (τ : K ⟶ L ⋙ pullback f) [NatTrans.IsMonoidal τ]

/-- The algebra map to the pulled-back algebra induced by a change of weights. -/
def twistedTotalBaseChange :
    twistedTotal K b ⟶ (pullback f).mapMon.obj (twistedTotal L a) :=
  twistedTotalMap b τ ≫ (pullbackTwistedTotalIso L a f b h).inv

theorem twistedTotalBaseChange_eq :
    twistedTotalBaseChange a b h τ =
      twistedTotalMap b τ ≫ (pullbackTwistedTotalIso L a f b h).inv := by rfl

instance [IsIso τ] : IsIso (twistedTotalBaseChange a b h τ) := by
  unfold twistedTotalBaseChange
  infer_instance

/-- Each new summand maps to the pullback of the corresponding old summand. -/
@[simp] theorem ιTwistedTotal_baseChange (m : M) :
    ιTwistedTotal K b m ≫ (twistedTotalBaseChange a b h τ).hom =
      τ.app ⟨m⟩ ≫ (pullback f).map (ιTwistedTotal L a m) :=
  (ιTwistedTotal_twistedTotalMap_hom_assoc b τ m
    (pullbackTwistedTotalIso L a f b h).inv.hom).trans
      (congrArg (τ.app ⟨m⟩ ≫ ·) (ιTwistedTotal_pullbackTwistedTotalIso_inv L a f b h m))

@[simp] theorem ιTwistedTotal_baseChange_assoc (m : M) {Z : X.Modules}
    (k : (pullback f).obj (twistedTotal L a).X ⟶ Z) :
    ιTwistedTotal K b m ≫ (twistedTotalBaseChange a b h τ).hom ≫ k =
      τ.app ⟨m⟩ ≫ (pullback f).map (ιTwistedTotal L a m) ≫ k := by
  erw [← Category.assoc, ιTwistedTotal_baseChange, Category.assoc]

/-- The component formula characterizes this map even among ungraded algebra maps. -/
theorem eq_twistedTotalBaseChange_iff
    (p : twistedTotal K b ⟶ (pullback f).mapMon.obj (twistedTotal L a)) :
    p = twistedTotalBaseChange a b h τ ↔ ∀ m, ιTwistedTotal K b m ≫ p.hom =
      τ.app ⟨m⟩ ≫ (pullback f).map (ιTwistedTotal L a m) := by
  refine ⟨fun hp m ↦ hp.symm ▸ ιTwistedTotal_baseChange a b h τ m, fun hp ↦ ?_⟩
  ext1
  exact GradedObject.total_hom_ext (X := (twist K b).gradedMon.X) fun m ↦
    (hp m).trans (ιTwistedTotal_baseChange a b h τ m).symm

/-- The inverse on a pulled-back weight is the inverse weight map. -/
@[simp] theorem map_ιTwistedTotal_baseChange_inv [IsIso τ] (m : M) :
    (pullback f).map (ιTwistedTotal L a m) ≫ (inv (twistedTotalBaseChange a b h τ)).hom =
      inv (τ.app ⟨m⟩) ≫ ιTwistedTotal K b m := by
  erw [← cancel_epi (τ.app ⟨m⟩), ← Category.assoc, ← ιTwistedTotal_baseChange a b h τ,
    Category.assoc, IsIso.hom_inv_id_assoc]
  have e := congrArg Mon.Hom.hom (IsIso.hom_inv_id (twistedTotalBaseChange a b h τ))
  erw [Mon.comp_hom, Mon.id_hom] at e
  erw [e, Category.comp_id]

@[simp] theorem map_ιTwistedTotal_baseChange_inv_assoc [IsIso τ] (m : M) {Z : X.Modules}
    (k : (twistedTotal K b).X ⟶ Z) :
    (pullback f).map (ιTwistedTotal L a m) ≫ (inv (twistedTotalBaseChange a b h τ)).hom ≫ k =
      inv (τ.app ⟨m⟩) ≫ ιTwistedTotal K b m ≫ k := by
  erw [← Category.assoc, map_ιTwistedTotal_baseChange_inv, Category.assoc]

/-- The action of a new weight is the old homogeneous action pulled back
and precomposed with the map on that weight. -/
@[reassoc (attr := simp↓)]
theorem ιTwistedTotal_baseChange_smul (m : M) (W : Mod Y.Modules (twistedTotal L a).X) :
    letI : IsMonHom (N := (pullback f).obj (twistedTotal L a).X)
      (twistedTotalBaseChange a b h τ).hom := (twistedTotalBaseChange a b h τ).isMonHom_hom
    let V := (Mod.baseChange (pullback f) (twistedTotalBaseChange a b h τ).hom).obj W
    ιTwistedTotal K b m ▷ V.X ≫ ModObj.smul (M := (twistedTotal K b).X) (X := V.X) =
      τ.app ⟨m⟩ ▷ (pullback f).obj W.X ≫ μ (pullback f) (L.obj ⟨m⟩) W.X ≫
        (pullback f).map (ιTwistedTotal L a m ▷ W.X ≫
          ModObj.smul (M := (twistedTotal L a).X) (X := W.X)) := by
  dsimp only
  erw [Mod.baseChange_smul, ← comp_whiskerRight_assoc, ιTwistedTotal_baseChange,
    comp_whiskerRight, Category.assoc, μ_natural_left_assoc, Functor.map_comp]
  rfl

end AlgebraicGeometry.Scheme.Modules
