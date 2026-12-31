/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Total.Map
public import QPainleve.ToricQConnection.Moduli.Ordered.Stable
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Quotient.Diagram

/-! # The relative scalar quotient of stable ordered diagrams

For §3.6 we first divide morphisms over a fixed configuration by scalars.
The base is still the category of configurations, so this construction never
divides out an automorphism of the configuration. This is the input to
stackification.
-/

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

local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val

variable (s : FiberOrder v) (r : I → ℕ)

local notation "D" => rayDiagram k o v d roots s
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

open Bicategory CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Pseudofunctor.StrongTrans

local notation "D₀" => D (fun _ ↦ s.first)

variable [Fintype (Set.range v)]

local notation "Ω" => configurationStack k o v d roots
local notation "P" => OrderedDiagram.stableProperty (D₀) (wt) (rk)
local notation "A" => stableOver k o v d roots s r

/-- Stable ordered modules and scalar classes of arrows over configurations. -/
abbrev stableScalarOver := scalarDiagram (P)

local notation "R" => stableScalarOver k o v d roots s r

/-- Divide only the vertical arrows by global units. -/
abbrev stableScalarProjection : A ⟶ R := scalarDiagramProjection (P)

/-- Scalar classes also vary over the test site, retaining the configuration. -/
abbrev stableScalarFamily := totalFamily.{1, 0, 2, 1, 1, 0} Ω R

/-- Record the configuration of a stable object modulo relative scalars. -/
abbrev stableScalarFamilyProjection : stableScalarFamily k o v d roots s r ⟶ Ω :=
  totalProjection.{1, 0, 2, 1, 1, 0} Ω R

local notation "π" => stableScalarProjection k o v d roots s r

-- The source is stated as stableOver. Instance search does not unfold its stable diagram
-- to the full subcategory used by scalarDiagramProjection.
instance (i : LocallyDiscrete (∫ᶜ Ω)ᵒᵖ) : ((π).app i).toFunctor.Full :=
  inferInstanceAs ((scalarDiagramProjection (P)).app i).toFunctor.Full

instance (i : LocallyDiscrete (∫ᶜ Ω)ᵒᵖ) : ((π).app i).toFunctor.EssSurj :=
  inferInstanceAs ((scalarDiagramProjection (P)).app i).toFunctor.EssSurj

instance (i : LocallyDiscrete (∫ᶜ Ω)ᵒᵖ) : ((π).app i).toFunctor.ReflectsIsomorphisms :=
  inferInstanceAs ((scalarDiagramProjection (P)).app i).toFunctor.ReflectsIsomorphisms

/-- Take the scalar class of the vertical arrow over each test scheme. -/
abbrev stableFamilyScalarProjection :
    stableFamily k o v d roots s r ⟶ stableScalarFamily k o v d roots s r :=
  totalFamilyMap Ω π

/-- The quotient over the test site leaves the underlying configuration unchanged. -/
abbrev stableFamilyScalarProjectionCompIso :
    stableFamilyScalarProjection k o v d roots s r ≫
      stableScalarFamilyProjection k o v d roots s r ≅ stableProjection k o v d roots s r :=
  eqToIso (totalFamilyMap_comp_totalProjection.{1, 0, 2, 1, 1, 0} Ω π)

end QPainleve.ToricQConnection.configurationStack
