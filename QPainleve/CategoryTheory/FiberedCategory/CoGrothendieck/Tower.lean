/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.Tower.Projection
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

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

/-- The projection is fibred in groupoids precisely when every original
value is a groupoid. -/
theorem isFiberedInGroupoids_forget_iff :
    (forget F).IsFiberedInGroupoids ↔ ∀ U : S, IsGroupoid (F.obj ⟨op U⟩) := by
  refine ⟨fun h U ↦ ?_, fun _ ↦ inferInstance⟩
  exact isGroupoid_of_reflects_iso (Fiber.inducedFunctor (comp_const F U))

/-- The cleavage choosing the given pseudofunctor action for each pullback.
Its source objects reduce on pairs, as needed for the lift formula. -/
@[expose] def cleavage : (forget F).Cleavage where
  obj {U V} f X := by
    obtain ⟨⟨V', x⟩, h⟩ := X
    change V' = V at h
    subst V'
    exact Fiber.mk (p := forget F) (a := domainCartesianLift x f) rfl
  hom {U V} f X := by
    obtain ⟨⟨V', x⟩, h⟩ := X
    change V' = V at h
    subst V'
    exact cartesianLift x f
  isCartesian {U V} f X := by
    obtain ⟨⟨V', x⟩, h⟩ := X
    change V' = V at h
    subst V'
    have := isStronglyCartesian_homCartesianLift x f
    exact inferInstanceAs (IsCartesian (forget F) f (cartesianLift x f))

variable {U V : S} (f : U ⟶ V) (x : F.obj ⟨op V⟩)

local notation "atBase " x:arg => Fiber.mk (p := forget F) (a := ⟨_, x⟩) rfl

/-- On a displayed object the chosen source uses exactly the pullback in the pseudofunctor. -/
@[simp] theorem cleavage_obj :
    fiberInclusion.obj ((cleavage F).obj f (atBase x)) = domainCartesianLift x f := by rfl

/-- The chosen lift has identity fibre component. -/
@[simp] theorem cleavage_hom :
    (cleavage F).hom f (atBase x) = cartesianLift x f := by rfl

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
      ι G (fiberInclusion.obj A) := by rfl

/-- Canonical pullback over the original base, with no arbitrary cleavage choices.
The formula for the lifted arrow uses definitional reduction of the chosen source. -/
@[expose] def towerCleavage : (towerForget F G).Cleavage := (cleavage G).tower (cleavage F)

variable (y : G.obj ⟨op (⟨V, x⟩ : ∫ᶜ F)⟩)

local notation "pair " x:arg y:arg =>
  Fiber.mk (p := towerForget F G) (a := ⟨⟨_, x⟩, y⟩) rfl

/-- The pullback of a pair is computed by the two original pseudofunctors. -/
@[simp] theorem towerCleavage_obj :
    fiberInclusion.obj ((towerCleavage F G).obj f (pair x y)) =
      domainCartesianLift y (cartesianLift x f) := by rfl

/-- The lift of a pair is the iterated canonical lift. -/
@[simp] theorem towerCleavage_hom :
    (towerCleavage F G).hom f (pair x y) = cartesianLift y (cartesianLift x f) := by rfl

/-- The resulting family over the original base. Arrows over the identity may
move the parameter by any vertical arrow. -/
abbrev totalFamily := (towerCleavage F G).pseudofunctor

/-- Computation of reindexing all the way from the pseudofunctor to the total category. -/
theorem totalFamily_map_obj :
    fiberInclusion.obj (((totalFamily F G).map f.op.toLoc).toFunctor.obj (pair x y)) =
      ⟨⟨U, (F.map f.op.toLoc).toFunctor.obj x⟩,
        (G.map (cartesianLift x f).op.toLoc).toFunctor.obj y⟩ := by rfl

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

/-- After identifying parameters with objects of the base fibre, this
transformation is the projection to the intermediate object. -/
def totalProjectionToFiberIso (U : S) :
    ((totalProjection.{u, v, u₁, v₁, u₂, v₂} A B).app ⟨op U⟩).toFunctor ⋙
      Fiber.inducedFunctor (comp_const A U) ≅ projection (forget B) (forget A) U := by
  let P := projection (forget B) (forget A) U
  let e := toPseudofunctorEquivalence.{v, max v₁ v₂, u, max u₁ u₂} (cleavage A)
  let c := Cat.Hom.toNatIso (isoApp e.counit ⟨op U⟩)
  have hc : (e.inv.app ⟨op U⟩).toFunctor ⋙ Fiber.inducedFunctor (comp_const A U) ≅
      𝟭 (Fiber (forget A) U) := by
    have h : (e.inv.app ⟨op U⟩).toFunctor ⋙ (e.hom.app ⟨op U⟩).toFunctor ≅
        𝟭 (Fiber (forget A) U) := c
    dsimp only [e] at h
    rw [toPseudofunctorEquivalence_hom, toPseudofunctorStrongTrans_app] at h
    exact h
  unfold totalProjection
  erw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Cleavage.towerStrongTrans_app]
  exact isoWhiskerLeft P hc

end Projection

end CategoryTheory.Pseudofunctor.CoGrothendieck
