/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Normalization
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Tower

/-! # Configurations equipped with one filtration per marked ray -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "Ω" => configurationStack k o v d roots

variable (s : FiberOrder v) (r : I → ℕ)

open Bicategory CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Functor CategoryTheory.Pseudofunctor.StrongTrans
open CategoryTheory.Sheaf.MulActionSheaf

local notation "S" => Over (Spec (CommRingCat.of k))
local notation "P" => orderedOver k o v d roots s r

/-- Configurations and ordered modules over the original test site.
A morphism can change the torsor as well as the module. -/
abbrev orderedFamily : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2} :=
  totalFamily.{1, 0, 2, 1, 1, 0} Ω P

local notation "W" => orderedFamily k o v d roots s r

/-- The projection remembers the configuration, including its torsor. -/
abbrev orderedProjection : W ⟶ Ω :=
  totalProjection.{1, 0, 2, 1, 1, 0} Ω P

variable {U V : Over (Spec (CommRingCat.of k))}
    (f : U ⟶ V) (x : TorsorWithMap (configurationAction k o v d roots) V)
    (M : OrderedDiagram.Fibre (rayDiagram k o v d roots s (fun _ ↦ s.first))
      (fun m (ρ : Set.range v) ↦ m ρ.val) (fun ρ l ↦ r (s ρ l).val) ⟨V, x⟩)

local notation "pair" => totalPair Ω x P M

/-- Reindexing carries every step, both the integer filtration and
the intermediate flag steps, to the image of its pullback. -/
@[simp↓] theorem orderedPair_pullback_step (i : RayIndex (fun ρ : Set.range v ↦ occCount v ρ.val)) :
    (Fiber.fiberInclusion.obj (((W).map f.op.toLoc).toFunctor.obj pair)).fiber.obj.step i () =
      pulled f.left (M.obj.step i ()) :=
  (pulled_eq_imageSubobject f.left (M.obj.step i ())).symm

end QPainleve.ToricQConnection.configurationStack
