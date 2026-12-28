/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Frame.Coherence

/-! # Comparing frames along iterated pullbacks -/

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {L M : X.Modules} (e : (pullback (g ≫ f)).obj (𝟙_ X.Modules) ⟶ (pullback (g ≫ f)).obj L)

/-- Compare a frame on the composite pullback with one on the iterated pullback. -/
def compareFrame :
    (pullback g).obj (𝟙_ Y.Modules) ⟶ (pullback g).obj ((pullback f).obj L) :=
  (η (pullback g) ≫ ε (pullback (g ≫ f))) ≫ e ≫ (pullbackComp g f).inv.app L

/-- The comparison uses the monoidal units and the inverse composition comparison. -/
theorem compareFrame_def :
    compareFrame f g e =
      (η (pullback g) ≫ ε (pullback (g ≫ f))) ≫ e ≫ (pullbackComp g f).inv.app L :=
  (rfl)

instance [IsIso e] : IsIso (compareFrame f g e) := by
  rw [compareFrame_def]
  infer_instance

/-- The identity frame corresponds to the pullback of the unit map. -/
@[simp] theorem compareFrame_id :
    compareFrame f g (𝟙 ((pullback (g ≫ f)).obj (𝟙_ X.Modules))) =
      (pullback g).map (ε (pullback f)) := by
  rw [compareFrame_def, Category.id_comp, Category.assoc, NatTrans.IsMonoidal.unit, comp_ε,
    Functor.Monoidal.η_ε_assoc]

/-- Postcomposition commutes with the frame comparison. -/
theorem compareFrame_comp (h : L ⟶ M) :
    compareFrame f g (e ≫ (pullback (g ≫ f)).map h) =
      compareFrame f g e ≫ (pullback g).map ((pullback f).map h) := by
  simp only [compareFrame_def, Category.assoc, NatTrans.naturality, Functor.comp_map]

/-- Changing frames by a scalar commutes with the comparison. -/
theorem compareFrame_smul (r : Γ(Z, ⊤)) :
    compareFrame f g (globalSectionsSmul _ r ≫ e) =
      globalSectionsSmul _ r ≫ compareFrame f g e := by
  rw [compareFrame_def, compareFrame_def, globalSectionsSmul_naturality_assoc, Category.assoc _ e]

/-- The comparison preserves tensor products via the monoidal pullback map. -/
theorem compareFrame_tensor
    (e' : (pullback (g ≫ f)).obj (𝟙_ X.Modules) ⟶ (pullback (g ≫ f)).obj M) :
    compareFrame f g (frameTensor (g ≫ f) e e') =
      frameTensor g (compareFrame f g e) (compareFrame f g e') ≫
        (pullback g).map (μ (pullback f) L M) := by
  simp only [compareFrame_def, frameTensor_eq, Category.assoc, Functor.Monoidal.ε_η_assoc]
  rw [NatTrans.IsMonoidal.tensor, comp_μ, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.assoc]

/-- Tensoring compared frames and applying a pairing compares their product. -/
theorem compareFrame_tensor_comp {N : X.Modules}
    (e' : (pullback (g ≫ f)).obj (𝟙_ X.Modules) ⟶ (pullback (g ≫ f)).obj M)
    (h : L ⊗ M ⟶ N) :
    frameTensor g (compareFrame f g e) (compareFrame f g e') ≫
      (pullback g).map (μ (pullback f) L M) ≫ (pullback g).map ((pullback f).map h) =
      compareFrame f g (frameTensor (g ≫ f) e e' ≫ (pullback (g ≫ f)).map h) := by
  rw [← Category.assoc, ← compareFrame_tensor, compareFrame_comp]

variable {Z' : Scheme.{u}} (b : Z' ⟶ Z) (g' : Z' ⟶ Y) (w : b ≫ g = g')

/-- Restriction to a further test scheme commutes with the frame comparison. -/
theorem pullHom_compareFrame :
    pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ Y.Modules) (M₂ := (pullback f).obj L)
        (f₁ := g) (f₂ := g) (compareFrame f g e) b g' g' w w =
      compareFrame f g' (pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ X.Modules) (M₂ := L)
        (f₁ := g ≫ f) (f₂ := g ≫ f) e b (g' ≫ f) (g' ≫ f) (by rw [← w, Category.assoc])
        (by rw [← w, Category.assoc])) := by
  have v : b ≫ g ≫ f = g' ≫ f := by rw [← w, Category.assoc]
  refine (Pseudofunctor.pullHom_comp (F := modulesPseudofunctor)
    (M₁ := 𝟙_ Y.Modules) (M₂ := 𝟙_ X.Modules) (M₃ := (pullback f).obj L)
    (f₁ := g) (f₂ := g ≫ f) (f₃ := g) _ _ b g' (g' ≫ f) g' w v w).trans ?_
  unfold compareFrame
  simp only [pullback_η, pullback_ε]
  refine congrArg₂ (· ≫ ·) (pullHom_pullbackObjUnitIso g (g ≫ f) b g' (g' ≫ f) w v) ?_
  refine (Pseudofunctor.pullHom_comp (F := modulesPseudofunctor)
    (M₁ := 𝟙_ X.Modules) (M₂ := L) (M₃ := (pullback f).obj L)
    (f₁ := g ≫ f) (f₂ := g ≫ f) (f₃ := g) e _ b (g' ≫ f) (g' ≫ f) g' v v w).trans ?_
  refine congrArg (_ ≫ ·) ?_
  have h := Pseudofunctor.pullHom_mapComp'_hom (F := modulesPseudofunctor)
    f L g (g ≫ f) rfl b g' (g' ≫ f) w v
  simpa only [modulesPseudofunctor_mapComp'_hom_toNatTrans_app f g _ rfl,
    modulesPseudofunctor_mapComp'_hom_toNatTrans_app f g' _ rfl,
    pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app, Category.id_comp] using! h

end AlgebraicGeometry.Scheme.Modules
