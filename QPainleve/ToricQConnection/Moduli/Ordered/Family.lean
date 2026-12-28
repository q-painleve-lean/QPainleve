/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Normalization
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Transitions
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Tower

/-! # Configurations equipped with one filtration per marked ray -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder fiberSize)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "Ω" => configurationStack k o v d roots
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val

variable (s : FiberOrder v) (r : I → ℕ)

local notation "D" => rayDiagram k o v d roots s
local notation "rk" => fun (ρ : Set.range v) (l : Fin (fiberSize v ρ)) ↦ r (Subtype.val (s ρ l))

open Bicategory CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Functor CategoryTheory.Pseudofunctor.StrongTrans
open CategoryTheory.Sheaf.MulActionSheaf

local notation "S" => Over (Spec (CommRingCat.of k))
local notation "P" => orderedOver k o v d roots s r
local notation "D₀" => D (fun _ ↦ s.first)

/-- Configurations and ordered modules over the original test site.
A morphism can change the torsor as well as the module. -/
abbrev orderedFamily : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2} :=
  totalFamily.{1, 0, 2, 1, 1, 0} Ω P

local notation "W" => orderedFamily k o v d roots s r

instance orderedFamily_isGroupoid (U : LocallyDiscrete Sᵒᵖ) : IsGroupoid ((W).obj U) := by
  let _ : ∀ X : ∫ᶜ Ω, IsGroupoid ((P).obj ⟨op X⟩) := fun X ↦
    inferInstanceAs (IsGroupoid ((D₀).Fibre (wt) (rk) X))
  exact inferInstanceAs (IsGroupoid (Fiber (towerForget Ω P) U.as.unop))

/-- The projection remembers the configuration, including its torsor. -/
abbrev orderedProjection : W ⟶ Ω :=
  totalProjection.{1, 0, 2, 1, 1, 0} Ω P

variable {U V : Over (Spec (CommRingCat.of k))}
    (f : U ⟶ V) (x : TorsorWithMap (configurationAction k o v d roots) V)
    (M : OrderedDiagram.Fibre (rayDiagram k o v d roots s (fun _ ↦ s.first))
      (fun m (ρ : Set.range v) ↦ m ρ.val) (fun ρ l ↦ r (s ρ l).val) ⟨V, x⟩)

/-- Form a configuration together with an ordered module. -/
abbrev orderedPair : (W).obj ⟨op V⟩ :=
  Fiber.mk (p := towerForget Ω P) (a := ⟨⟨V, x⟩, M⟩) rfl

local notation "pair" => orderedPair k o v d roots s r x M

theorem orderedPair_configuration :
    Fiber.fiberInclusion.obj ((Fiber.projection (forget P) (forget Ω) V).obj pair) =
      (⟨V, x⟩ : ∫ᶜ Ω) := by rfl

/-- Reindexing recovers pullback of the complete configuration. -/
theorem orderedPair_pullback_base :
    (Fiber.fiberInclusion.obj (((W).map f.op.toLoc).toFunctor.obj pair)).base =
      (⟨U, (TorsorWithMap.overMapPullback f).obj x⟩ : ∫ᶜ Ω) := by
  exact congrArg (fun Z ↦ Z.base) (totalFamily_map_obj Ω f x P M)

/-- Reindexing carries every step, both the integer filtration and
the intermediate flag steps, to the image of its pullback. -/
theorem orderedPair_pullback_step (i : RayIndex (fiberSize v)) :
    (Fiber.fiberInclusion.obj (((W).map f.op.toLoc).toFunctor.obj pair)).fiber.obj.step i () =
      pulled f.left (M.obj.step i ()) := by
  have hl := totalFamily_map_obj Ω f x P M
  have hm := (D₀).ordered_map_toFunctor (wt) (rk) (cartesianLift (F := Ω) x f)
  refine eq_of_heq ((congr_arg_heq (fun Z ↦ Z.fiber.obj.step i ()) hl).trans ?_)
  refine (congr_arg_heq (fun K ↦ (K.obj M).obj.step i ()) hm).trans ?_
  exact heq_of_eq (pulled_eq_imageSubobject f.left (M.obj.step i ())).symm

end QPainleve.ToricQConnection.configurationStack
