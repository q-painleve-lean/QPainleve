/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.TotalMap
public import QPainleve.CategoryTheory.Bicategory.Functor.FiberRel.HomRel

/-! # Quotient maps of total families

To descend a transformation defined on the total family, it is enough to
check the relations over each fixed parameter. An arrow changing the
parameter factors through the vertical arrow followed by the cartesian lift.
-/

public noncomputable section

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open CategoryTheory.Functor Opposite Bicategory BasedCategory StrongTrans
open Functor.Fiber

universe u v u₁ v₁ u₂ v₂

variable {S : Type u} [Category.{v} S] (F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{v₁, u₁})
    {G H : LocallyDiscrete (∫ᶜ F)ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}} (η : G ⟶ H)

variable (G) in
-- The underlying objects must compute definitionally for the map formula below.
/-- Vary the dependent datum while keeping the parameter fixed. -/
@[expose] def totalInclusion (A : ∫ᶜ F) :
    G.obj ⟨op A⟩ ⥤ Fiber (towerForget F G) A.base :=
  Fiber.inducedFunctor (F := ι G A) (by
    rw [towerForget, ← Functor.assoc, comp_const]
    rfl)

@[simp] theorem totalInclusion_obj (A : ∫ᶜ F) (X : G.obj ⟨op A⟩) :
    (totalInclusion F G A).obj X = totalPair F A.fiber G X := by rfl

@[simp] theorem fiberInclusion_map_totalInclusion_map (A : ∫ᶜ F)
    {X Y : G.obj ⟨op A⟩} (f : X ⟶ Y) :
    fiberInclusion.map ((totalInclusion F G A).map f) = (ι G A).map f := by rfl

instance [∀ i, (η.app i).toFunctor.Full] (U : LocallyDiscrete Sᵒᵖ) :
    ((totalFamilyMap F η).app U).toFunctor.Full := by
  rw [totalFamilyMap_app]
  exact Fiber.full_mapSquare (F := map η) (p := towerForget F G) (q := towerForget F H)
    (f := 𝟭 S) rfl U.as.unop

instance [∀ i, (η.app i).toFunctor.EssSurj] (U : LocallyDiscrete Sᵒᵖ) :
    ((totalFamilyMap F η).app U).toFunctor.EssSurj where
  mem_essImage Y := by
    rw [totalFamilyMap_app]
    change Fiber (towerForget F H) U.as.unop at Y
    obtain ⟨⟨A, y⟩, h⟩ := Y
    obtain ⟨⟨V⟩⟩ := U
    change A.base = V at h
    subst V
    let L := (η.app ⟨op A⟩).toFunctor
    exact ⟨(totalInclusion F G A).obj (L.objPreimage y),
      ⟨(totalInclusion F H A).mapIso (L.objObjPreimageIso y)⟩⟩

/-- Test the kernel relation on the total family over fixed parameters.
Only a functor out of the fibre over the chosen test object is needed. -/
theorem towerMap_fiberFunctor_map_eq_imp_iff
    {U : S} {C : Type*} [Category* C] (L : Fiber (towerForget F G) U ⥤ C) :
    (∀ (X Y : Fiber (towerForget F G) U) (φ ψ : X ⟶ Y),
      ((towerMap F η).fiberFunctor U).map φ = ((towerMap F η).fiberFunctor U).map ψ →
        L.map φ = L.map ψ) ↔
    ∀ (x : F.obj ⟨op U⟩) (X Y : G.obj ⟨op ⟨U, x⟩⟩) (f g : X ⟶ Y),
      (η.app ⟨op ⟨U, x⟩⟩).toFunctor.map f = (η.app ⟨op ⟨U, x⟩⟩).toFunctor.map g →
        L.map ((totalInclusion F G ⟨U, x⟩).map f) =
          L.map ((totalInclusion F G ⟨U, x⟩).map g) := by
  constructor
  · intro h x X Y f g e
    exact h _ _ _ _ (Fiber.hom_ext ((map_ι_map_eq_iff η ⟨U, x⟩ f g).mpr e))
  · rintro h ⟨⟨A, X⟩, hX⟩ ⟨⟨B, Y⟩, hY⟩ ⟨⟨a, f⟩, hf⟩ ⟨⟨b, g⟩, hg⟩ e
    change A.base = U at hX
    subst hX
    have e' := congrArg (fun z ↦ fiberInclusion.map z) e
    obtain ⟨hab, hfg⟩ := (map_map_eq_iff η
      (X := ⟨A, X⟩) (Y := ⟨B, Y⟩) ⟨a, f⟩ ⟨b, g⟩).mp e'
    change a = b at hab
    subst b
    erw [eqToHom_refl, Category.comp_id] at hfg
    let Z := (G.map a.op.toLoc).toFunctor.obj Y
    let W := (⟨⟨B, Y⟩, hY⟩ : Fiber (towerForget F G) A.base)
    -- The two arrows have the same cartesian factor in the fibre over A.base.
    let p : (totalInclusion F G A).obj Z ⟶ W := ⟨cartesianLift Y a,
      IsHomLift.of_fac _ _ _ rfl hY
        (IsHomLift.fac (towerForget F G) (𝟙 A.base)
          (show (⟨A, X⟩ : ∫ᶜ G) ⟶ ⟨B, Y⟩ from ⟨a, f⟩))⟩
    have fac (u : X ⟶ Z) (hu) :
        (⟨⟨a, u⟩, hu⟩ : (totalInclusion F G A).obj X ⟶ W) =
          (totalInclusion F G A).map u ≫ p := by
      apply Fiber.hom_ext
      exact eq_ι_map_comp_cartesianLift (F := G) (a := ⟨A, X⟩) (b := ⟨B, Y⟩) ⟨a, u⟩
    erw [fac f hf, fac g hg, Functor.map_comp, Functor.map_comp, h A.fiber X Z f g hfg]
    rfl

variable {D : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{max v v₁ v₂, max u u₁ u₂}}

/-- Descent along a fibrewise quotient after returning to the original base.
It suffices to check parallel arrows of the dependent data at each parameter. -/
theorem mem_essImage_precomp_totalFamilyMap_iff [∀ i, (η.app i).toFunctor.Full]
    [∀ i, (η.app i).toFunctor.EssSurj] (θ : totalFamily F G ⟶ D) :
    (precomp D (totalFamilyMap F η)).essImage θ ↔
      ∀ (A : ∫ᶜ F) (X Y : G.obj ⟨op A⟩) (f g : X ⟶ Y),
        (η.app ⟨op A⟩).toFunctor.map f = (η.app ⟨op A⟩).toFunctor.map g →
          (θ.app ⟨op A.base⟩).toFunctor.map ((totalInclusion F G A).map f) =
            (θ.app ⟨op A.base⟩).toFunctor.map ((totalInclusion F G A).map g) := by
  rw [StrongTrans.mem_essImage_precomp_iff, FiberRel.respects_iff]
  simp only [StrongTrans.homRel_rel, Functor.homRel_iff, totalFamilyMap_app]
  have h (U : S) := towerMap_fiberFunctor_map_eq_imp_iff F η (U := U)
    (θ.app ⟨op U⟩).toFunctor
  exact ⟨fun e A ↦ (h A.base).mp (e ⟨op A.base⟩) A.fiber,
    fun e i ↦ (h i.as.unop).mpr fun x ↦ e ⟨i.as.unop, x⟩⟩

end CategoryTheory.Pseudofunctor.CoGrothendieck
