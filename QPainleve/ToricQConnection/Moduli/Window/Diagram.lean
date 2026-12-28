/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Total.Marked
public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Transitions

/-! # The diagram defining the labelled window problem over configurations

Each label has its own filtration, even for coincident rays. The base is the
chosen configuration stack. No comparison with stability on the root walls
is implicit in this construction.
-/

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

local notation "A" => integralAlgebra k o v d roots
local notation "j" => inclusion k o v d roots
local notation "C" => boundarySection k o v d roots
local notation "L" => weight k o v d roots
local notation "q" => normalPeriod k o v d roots
local notation "D" => weights k o v d roots

/-- The generating lines and normalized boundary operators of the integral algebra
on the total category of the configuration stack. -/
def windowDiagram : Filtration.Diagram A I (Dual ℤ N) where
  «L» X m := ((L ⟨ofAdd m⟩).obj X).fiber
  «j» := j
  «q» X := q X.fiber
  sectionMap := C
  exists_transition f m := by
    refine ⟨((L ⟨ofAdd m⟩).map f).fiber, ?_, inclusion_map k o v d roots f m⟩
    have h := weights_map_app k o v d roots f ⟨m⟩
    exact h ▸ (inferInstance : Epi (((D).map f).app ⟨m⟩))
  map_q f := normalPeriod_map k o v d roots f
  map_section f := boundarySection_map k o v d roots f

local notation "E" => windowDiagram k o v d roots

@[simp] theorem windowDiagram_L (X : ∫ᶜ (configurationStack k o v d roots)) (m : Dual ℤ N) :
    (E).L X m = ((L ⟨ofAdd m⟩).obj X).fiber := by rfl

@[simp] theorem windowDiagram_j (X : ∫ᶜ (configurationStack k o v d roots)) (m : Dual ℤ N) :
    (E).j X m = eqToHom (windowDiagram_L k o v d roots X m) ≫ j X m := by
  simp [windowDiagram]
  rfl

@[simp] theorem windowDiagram_q (X : ∫ᶜ (configurationStack k o v d roots)) :
    (E).q X = q X.fiber := by rfl

@[simp] theorem windowDiagram_sectionMap (X : ∫ᶜ (configurationStack k o v d roots)) (i : I) :
    (E).sectionMap X i = C X i := by rfl

end QPainleve.ToricQConnection.configurationStack
