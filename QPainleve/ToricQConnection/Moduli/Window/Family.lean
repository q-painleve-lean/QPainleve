/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Window.Diagram
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Tower

/-! # The groupoids of configurations equipped with window data -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf.MulActionSheaf
open scoped CategoryTheory.Obj CategoryTheory.Pseudofunctor.CoGrothendieck
open QPainleve.IntegralTorus Module

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

open Bicategory CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Functor CategoryTheory.Pseudofunctor.StrongTrans

local notation "Ω" => configurationStack k o v d roots
local notation "S" => Over (Spec (CommRingCat.of k))
local notation "E" => windowDiagram k o v d roots
local notation "wt" => fun (m : Dual ℤ N) i ↦ m (v i)

variable (e : ℤ)

/-- The labelled window problem over varying configurations. -/
abbrev windowsOver := (E).filtered (wt) d.val e

local notation "P" => windowsOver k o v d roots e

/-- An object over a test scheme consists of a configuration and a filtered
module for its integral algebra. Isomorphisms may move the configuration. -/
abbrev windowFamily : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2} :=
  totalFamily.{1, 0, 2, 1, 1, 0} Ω P

local notation "W" => windowFamily k o v d roots e

instance (U : LocallyDiscrete Sᵒᵖ) : IsGroupoid ((W).obj U) := by
  let _ : ∀ X : ∫ᶜ Ω, IsGroupoid ((P).obj ⟨op X⟩) := fun X ↦
    inferInstanceAs (IsGroupoid ((E).Fibre (wt) d.val e X))
  exact inferInstanceAs (IsGroupoid (Fiber (towerForget Ω P) U.as.unop))

/-- Forget the filtered module, retaining the full configuration. -/
def windowProjection : W ⟶ Ω :=
  totalProjection.{1, 0, 2, 1, 1, 0} Ω P

variable {U V : Over (Spec (CommRingCat.of k))}

/-- The fixed-configuration fibre of the projection to the intermediate
category is the original groupoid defined by the labelled conditions. -/
def windowFibreEquivalence (A : Fiber (forget Ω) U) :
    Fiber (Fiber.projection (forget P) (forget Ω) U) A ≌
      (E).Fibre (wt) d.val e (Fiber.fiberInclusion.obj A) :=
  towerFiberEquivalence Ω P A

/-- After identifying a configuration with its object over the given base,
the strong projection is naturally isomorphic to the intermediate projection. -/
def windowProjectionIso (U : Over (Spec (CommRingCat.of k))) :
    ((windowProjection k o v d roots e).app ⟨op U⟩).toFunctor ⋙
      Fiber.inducedFunctor (comp_const Ω U) ≅ Fiber.projection (forget P) (forget Ω) U :=
  totalProjectionToFiberIso.{1, 0, 2, 1, 1, 0} Ω P U

variable (f : U ⟶ V) (x : TorsorWithMap (configurationAction k o v d roots) V)
    (M : Filtration.Diagram.Fibre (windowDiagram k o v d roots)
      (fun m i ↦ m (v i)) d.val e ⟨V, x⟩)

/-- Form a pair over the original test scheme. -/
abbrev windowPair : (W).obj ⟨op V⟩ :=
  Fiber.mk (p := towerForget Ω P) (a := ⟨⟨V, x⟩, M⟩) rfl

local notation "pair" => windowPair k o v d roots e x M

/-- The pullback retains the pullback of the entire configuration. -/
theorem windowPair_pullback_base :
    (Fiber.fiberInclusion.obj (((W).map f.op.toLoc).toFunctor.obj pair)).base =
      (⟨U, (TorsorWithMap.overMapPullback f).obj x⟩ : ∫ᶜ Ω) := by rfl

/-- Every step of the new filtration is the image of the corresponding
pulled-back step. No flatness assumption is imposed on the base map. -/
theorem windowPair_pullback_step (i : I) (n : ℤ) :
    (Fiber.fiberInclusion.obj (((W).map f.op.toLoc).toFunctor.obj pair)).fiber.obj.step i n =
      pulled f.left (M.obj.step i n) :=
  (pulled_eq_imageSubobject f.left _).symm

end QPainleve.ToricQConnection.configurationStack
