/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Stack
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Section

/-! # The framed chart as a functor to the total category -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open QPainleve.CharacterTorus.Period
open CategoryTheory.Sheaf.MulActionSheaf
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "Ω" => configurationStack k o v d roots
local notation "B" => centerScheme k v d roots
local notation "c" => chart k o v d roots
local notation "e" => chartOverMapPullbackIso k o v d roots
local notation "α" => configurationAction k o v d roots

/-- The framed chart over the entire parameter scheme. Its arrows
retain the given framing under change of test scheme. -/
abbrev chartFunctor : Over B ⥤ ∫ᶜ Ω :=
  sectionOver Ω (fun x ↦ c x) (fun f x ↦ (e f x).hom)
    (fun x ↦ chartOverMapPullbackIso_id k o v d roots x)
    (fun g f x ↦ chartOverMapPullbackIso_comp k o v d roots g f x)

end QPainleve.ToricQConnection.configurationStack
