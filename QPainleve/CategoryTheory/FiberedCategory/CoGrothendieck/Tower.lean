/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.Tower.Projection
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Cleavage
public import QPainleve.CategoryTheory.FiberedCategory.Grothendieck

/-!
# Iterated Grothendieck constructions

For data parametrised by objects of a pseudofunctor, projection to
the original base is fibred. The canonical inverse image pulls back the
parameter and then pulls back the data along its cartesian lift.
-/

public noncomputable section

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open CategoryTheory.Functor Fiber Opposite Bicategory

universe u v u₁ v₁ u₂ v₂

variable {S : Type u} [Category.{v} S] (F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{v₁, u₁})

variable {U V : S} (f : U ⟶ V) (x : F.obj ⟨op V⟩)

local notation "atBase " x:arg => Fiber.mk (p := forget F) (a := ⟨_, x⟩) rfl

variable (G : LocallyDiscrete (∫ᶜ F)ᵒᵖ ⥤ᵖ Cat.{v₂, u₂})

/-- Projection from the iterated total category to the original base. -/
abbrev towerForget : ∫ᶜ G ⥤ S := forget G ⋙ forget F

instance : (towerForget F G).IsFibered := IsFibered.tower _ _

instance [∀ X : S, IsGroupoid (F.obj ⟨op X⟩)] [∀ Y : ∫ᶜ F, IsGroupoid (G.obj ⟨op Y⟩)] :
    (towerForget F G).IsFiberedInGroupoids := IsFiberedInGroupoids.tower _ _

/-- Cartesianness over the original base means invertibility of both fibre components. -/
theorem isStronglyCartesian_towerForget_iff {X Y : ∫ᶜ G} (φ : X ⟶ Y) :
    (towerForget F G).IsStronglyCartesian φ.base.base φ ↔ IsIso φ.fiber ∧ IsIso φ.base.fiber :=
  (isStronglyCartesian_tower_iff (forget G) (forget F) φ.base.base φ).trans
    (and_congr (isStronglyCartesian_iff_isIso_fiber φ)
      (isStronglyCartesian_iff_isIso_fiber φ.base))

/-- The fibre at a fixed parameter inside the base fibre recovers the original data. -/
def towerFiberEquivalence (A : Fiber (forget F) U) :
    Fiber (projection (forget G) (forget F) U) A ≌ G.obj ⟨op (fiberInclusion.obj A)⟩ :=
  (projectionIso (forget G) (forget F) A).toEquivalence.trans
    (Fiber.inducedFunctor (comp_const G (fiberInclusion.obj A))).asEquivalence.symm

/-- In the direction from the original category of data to the iterated
fibre the equivalence simply supplies the parameter. -/
theorem towerFiberEquivalence_inverse (A : Fiber (forget F) U) :
    (towerFiberEquivalence F G A).inverse ⋙ fiberInclusion ⋙ fiberInclusion =
      ι G (fiberInclusion.obj A) := by
  change ((Fiber.inducedFunctor (comp_const G (fiberInclusion.obj A))).asEquivalence.symm.inverse ⋙
    (projectionIso (forget G) (forget F) A).inverse) ⋙ fiberInclusion ⋙ fiberInclusion = _
  rw [Functor.assoc, projectionIso_inverse_comp_fiberInclusion]
  rfl

@[simp] theorem towerFiberEquivalence_inverse_obj (A : Fiber (forget F) U)
    (X : G.obj ⟨op (fiberInclusion.obj A)⟩) :
    fiberInclusion.obj (fiberInclusion.obj ((towerFiberEquivalence F G A).inverse.obj X)) =
      (ι G (fiberInclusion.obj A)).obj X := by
  exact congrArg (fun H ↦ H.obj X) (towerFiberEquivalence_inverse F G A)

@[simp] theorem towerFiberEquivalence_inverse_map (A : Fiber (forget F) U)
    {X Y : G.obj ⟨op (fiberInclusion.obj A)⟩} (g : X ⟶ Y) :
    fiberInclusion.map (fiberInclusion.map ((towerFiberEquivalence F G A).inverse.map g)) =
      eqToHom (towerFiberEquivalence_inverse_obj F G A X) ≫
        (ι G (fiberInclusion.obj A)).map g ≫
          eqToHom (towerFiberEquivalence_inverse_obj F G A Y).symm :=
  Functor.congr_hom (towerFiberEquivalence_inverse F G A) g

/-- Canonical pullback over the original base, with no arbitrary cleavage choices.
The formula for the lifted arrow uses definitional reduction of the chosen source. -/
@[expose] def towerCleavage : (towerForget F G).Cleavage := (cleavage G).tower (cleavage F)

variable (y : G.obj ⟨op (⟨V, x⟩ : ∫ᶜ F)⟩)

/-- Put a parameter and its dependent datum together over the original base. -/
abbrev totalPair : Fiber (towerForget F G) V :=
  Fiber.mk (p := towerForget F G) (a := ⟨⟨V, x⟩, y⟩) rfl

-- The underlying objects must compute definitionally for the map formula below.
/-- Vary the dependent datum while keeping the parameter fixed. -/
@[expose] def totalInclusion (A : ∫ᶜ F) :
    G.obj ⟨op A⟩ ⥤ Fiber (towerForget F G) A.base :=
  Fiber.inducedFunctor (F := ι G A) (by
    rw [towerForget, ← Functor.assoc, comp_const]
    rfl)

variable {G} in
@[simp] theorem totalInclusion_obj (A : ∫ᶜ F) (X : G.obj ⟨op A⟩) :
    (totalInclusion F G A).obj X = totalPair F A.fiber G X := by rfl

variable {G} in
@[simp] theorem fiberInclusion_map_totalInclusion_map (A : ∫ᶜ F)
    {X Y : G.obj ⟨op A⟩} (f : X ⟶ Y) :
    fiberInclusion.map ((totalInclusion F G A).map f) = (ι G A).map f := by rfl

/-- The projection of a pair recovers its parameter. -/
@[simp] theorem totalPair_configuration :
    fiberInclusion.obj ((Fiber.projection (forget G) (forget F) V).obj (totalPair F x G y)) =
      (⟨V, x⟩ : ∫ᶜ F) := by rfl

/-- The fibre projection retains the base component of a vertical arrow. -/
@[simp] theorem fiberInclusion_map_projection_map
    {X Y : Fiber (towerForget F G) U} (g : X ⟶ Y) :
    fiberInclusion.map ((Fiber.projection (forget G) (forget F) U).map g) =
      (fiberInclusion.map g).base := by rfl

/-- The pullback of a pair is computed by the two original pseudofunctors. -/
@[simp] theorem towerCleavage_obj :
    fiberInclusion.obj ((towerCleavage F G).obj f (totalPair F x G y)) =
      domainCartesianLift y (cartesianLift x f) := by rfl

/-- The lift of a pair is the iterated canonical lift. -/
@[simp] theorem towerCleavage_hom :
    (towerCleavage F G).hom f (totalPair F x G y) = cartesianLift y (cartesianLift x f) := by rfl

/-- The resulting family over the original base. Arrows over the identity may
move the parameter by any vertical arrow. -/
abbrev totalFamily := (towerCleavage F G).pseudofunctor

/-- Computation of reindexing all the way from the pseudofunctor to the total category. -/
@[simp↓] theorem totalFamily_map_obj :
    fiberInclusion.obj (((totalFamily F G).map f.op.toLoc).toFunctor.obj (totalPair F x G y)) =
      ⟨⟨U, (F.map f.op.toLoc).toFunctor.obj x⟩,
        (G.map (cartesianLift x f).op.toLoc).toFunctor.obj y⟩ := by rfl

/-- Reindexing a pair pulls back its parameter along the base arrow. -/
theorem totalPair_pullback_base :
    (fiberInclusion.obj (((totalFamily F G).map f.op.toLoc).toFunctor.obj
      (totalPair F x G y))).base = (⟨U, (F.map f.op.toLoc).toFunctor.obj x⟩ : ∫ᶜ F) :=
  congrArg (fun Z ↦ Z.base) (totalFamily_map_obj F f x G y)

instance totalFamily_isGroupoid [∀ X : S, IsGroupoid (F.obj ⟨op X⟩)]
    [∀ Y : ∫ᶜ F, IsGroupoid (G.obj ⟨op Y⟩)] (U : LocallyDiscrete Sᵒᵖ) :
    IsGroupoid ((totalFamily F G).obj U) :=
  inferInstanceAs (IsGroupoid (Fiber (towerForget F G) U.as.unop))

/-- If every parameter supports some data, the total family is groupoid-valued
precisely when both original families are groupoid-valued. Without nonemptiness,
the implication back to the parameter family would miss unsupported parameters. -/
theorem isGroupoid_totalFamily_iff (h : ∀ X : ∫ᶜ F, Nonempty (G.obj ⟨op X⟩)) :
    (∀ U : S, IsGroupoid ((totalFamily F G).obj ⟨op U⟩)) ↔
      (∀ U : S, IsGroupoid (F.obj ⟨op U⟩)) ∧ ∀ X : ∫ᶜ F, IsGroupoid (G.obj ⟨op X⟩) := by
  have : (forget G).EssSurj := essSurj_of_surj fun X ↦
    ⟨⟨X, (h X).some⟩, rfl⟩
  rw [← isFiberedInGroupoids_forget_iff F, ← isFiberedInGroupoids_forget_iff G,
    and_comm, ← isFiberedInGroupoids_tower_iff, isFiberedInGroupoids_iff]
  exact (and_iff_right (IsFibered.tower (forget G) (forget F))).symm

section Projection

open Pseudofunctor.StrongTrans

variable (A : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{max v v₁ v₂, max u u₁ u₂})
    (B : LocallyDiscrete (∫ᶜ A)ᵒᵖ ⥤ᵖ Cat.{v₂, u₂})

/-- Forget the additional data, landing in the original parameter pseudofunctor. -/
def totalProjection : totalFamily A B ⟶ A :=
  (cleavage B).towerStrongTrans (cleavage A) ≫
    (toPseudofunctorEquivalence.{v, max v₁ v₂, u, max u₁ u₂} (cleavage A)).inv

/-- The transformation is the composite of the fibre projection with the
inverse comparison for the original parameter pseudofunctor. -/
theorem totalProjection_eq :
    totalProjection.{u, v, u₁, v₁, u₂, v₂} A B =
      (cleavage B).towerStrongTrans (cleavage A) ≫
        (toPseudofunctorEquivalence.{v, max v₁ v₂, u, max u₁ u₂} (cleavage A)).inv := by rfl

/-- The source of the comparison is the source of the whiskered counit. -/
theorem totalProjection_comp_inducedFunctor (U : S) :
    ((totalProjection.{u, v, u₁, v₁, u₂, v₂} A B).app ⟨op U⟩).toFunctor ⋙
        Fiber.inducedFunctor (comp_const A U) =
      projection (forget B) (forget A) U ⋙
        (((toPseudofunctorEquivalence.{v, max v₁ v₂, u, max u₁ u₂} (cleavage A)).inv ≫
          (toPseudofunctorEquivalence.{v, max v₁ v₂, u, max u₁ u₂} (cleavage A)).hom).app
            ⟨op U⟩).toFunctor := by
    erw [totalProjection_eq, Pseudofunctor.StrongTrans.comp_app,
      Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor,
      Cleavage.towerStrongTrans_app, toPseudofunctorEquivalence_hom, toPseudofunctorStrongTrans_app]
    rfl

/-- After identifying parameters with objects of the base fibre, this
transformation is the projection to the intermediate object. -/
def totalProjectionToFiberIso (U : S) :
    ((totalProjection.{u, v, u₁, v₁, u₂, v₂} A B).app ⟨op U⟩).toFunctor ⋙
      Fiber.inducedFunctor (comp_const A U) ≅ projection (forget B) (forget A) U := by
  exact eqToIso (totalProjection_comp_inducedFunctor.{u, v, u₁, v₁, u₂, v₂} A B U) ≪≫
    isoWhiskerLeft (projection (forget B) (forget A) U)
      (Cat.Hom.toNatIso (isoApp
        (toPseudofunctorEquivalence.{v, max v₁ v₂, u, max u₁ u₂} (cleavage A)).counit ⟨op U⟩))

/-- The hom component is the counit evaluated at the projected object. -/
@[simp] theorem totalProjectionToFiberIso_hom_app (U : S)
    (X : Fiber (towerForget A B) U) :
    (totalProjectionToFiberIso.{u, v, u₁, v₁, u₂, v₂} A B U).hom.app X =
      eqToHom (congrArg (fun F ↦ F.obj X)
        (totalProjection_comp_inducedFunctor.{u, v, u₁, v₁, u₂, v₂} A B U)) ≫
      (Cat.Hom.toNatIso (isoApp
        (toPseudofunctorEquivalence.{v, max v₁ v₂, u, max u₁ u₂} (cleavage A)).counit
        ⟨op U⟩)).hom.app ((projection (forget B) (forget A) U).obj X) := by
  unfold totalProjectionToFiberIso
  erw [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  rfl

/-- The inv component is the counit evaluated at the projected object. -/
@[simp] theorem totalProjectionToFiberIso_inv_app (U : S)
    (X : Fiber (towerForget A B) U) :
    (totalProjectionToFiberIso.{u, v, u₁, v₁, u₂, v₂} A B U).inv.app X =
      (Cat.Hom.toNatIso (isoApp
        (toPseudofunctorEquivalence.{v, max v₁ v₂, u, max u₁ u₂} (cleavage A)).counit
        ⟨op U⟩)).inv.app ((projection (forget B) (forget A) U).obj X) ≫
      eqToHom (congrArg (fun F ↦ F.obj X)
        (totalProjection_comp_inducedFunctor.{u, v, u₁, v₁, u₂, v₂} A B U)).symm := by
  unfold totalProjectionToFiberIso
  erw [Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app]
  rfl

end Projection

end CategoryTheory.Pseudofunctor.CoGrothendieck
