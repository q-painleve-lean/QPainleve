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

/-- Forget the filtered module, retaining the full configuration. -/
abbrev windowProjection : W ⟶ Ω :=
  totalProjection.{1, 0, 2, 1, 1, 0} Ω P

variable {U V : Over (Spec (CommRingCat.of k))}

variable (f : U ⟶ V) (x : TorsorWithMap (configurationAction k o v d roots) V)
    (M : Filtration.Diagram.Fibre (windowDiagram k o v d roots)
      (fun m i ↦ m (v i)) d.val e ⟨V, x⟩)

local notation "pair" => totalPair Ω x P M

/-- Every step of the new filtration is the image of the corresponding
pulled-back step. No flatness assumption is imposed on the base map. -/
@[simp↓] theorem windowPair_pullback_step (i : I) (n : ℤ) :
    (Fiber.fiberInclusion.obj (((W).map f.op.toLoc).toFunctor.obj pair)).fiber.obj.step i n =
      pulled f.left (M.obj.step i n) := by
  have hl := totalFamily_map_obj Ω f x P M
  have hm := (E).filtered_map_toFunctor (wt) d.val e (cartesianLift (F := Ω) x f)
  refine eq_of_heq ((congr_arg_heq (fun Z ↦ Z.fiber.obj.step i n) hl).trans ?_)
  refine (congr_arg_heq (fun K ↦ (K.obj M).obj.step i n) hm).trans ?_
  exact heq_of_eq ((E).baseChange_step (wt) d.val e (cartesianLift (F := Ω) x f) M i n)

end QPainleve.ToricQConnection.configurationStack
