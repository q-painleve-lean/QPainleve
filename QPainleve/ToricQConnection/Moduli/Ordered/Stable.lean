/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Normalization
public import QPainleve.ToricQConnection.Moduli.Ordered.Normalization
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Tower

/-! # The stable moduli problem on the configuration stack -/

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
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val

variable (s : FiberOrder v) (r : I → ℕ)

local notation "D" => rayDiagram k o v d roots s
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

open Bicategory CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Functor CategoryTheory.Pseudofunctor.StrongTrans
open CategoryTheory.Sheaf.MulActionSheaf

local notation "D₀" => D (fun _ ↦ s.first)

variable [Fintype (Set.range v)]

/-- Stable ordered modules on each configuration, with the given
label ranks, local index one, and stability on every geometric fibre. -/
abbrev stableOver := (D₀).stable (wt) (rk)

local notation "S" => Over (Spec (CommRingCat.of k))
local notation "P" => stableOver k o v d roots s r

/-- The stable pseudofunctor is unchanged by independent changes of
reference on each ray at every vertex of the configuration diagram. -/
theorem stable_eq_stableOver (a : (∫ᶜ Ω) → ∀ ρ : Set.range v, {i // v i = ρ.val}) :
    (D a).stable (wt) (rk) = stableOver k o v d roots s r :=
  OrderedDiagram.stable_eq_of_property_eq _ _ _ _
    (rayDiagram_property_eq k o v d roots s r a)

/-- The stable groupoids over the test site, retaining the line bundle
automorphisms and allowing arbitrary changes of configuration. -/
abbrev stableFamily : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2} :=
  totalFamily.{1, 0, 2, 1, 1, 0} Ω P

local notation "W" => stableFamily k o v d roots s r

/-- The projection of the stable problem to the configuration stack. -/
abbrev stableProjection : W ⟶ Ω :=
  totalProjection.{1, 0, 2, 1, 1, 0} Ω P

/-- Stable ordered modules with the given parameters and an identification
of the underlying configuration. -/
abbrev stableFamilyOver {T : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (α : T ⟶ Ω) : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2} :=
  TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1} α (stableProjection k o v d roots s r)

variable {U V : Over (Spec (CommRingCat.of k))}
    (f : U ⟶ V) (x : TorsorWithMap (configurationAction k o v d roots) V)
    (M : OrderedDiagram.StableFibre (rayDiagram k o v d roots s (fun _ ↦ s.first))
      (fun m (ρ : Set.range v) ↦ m ρ.val) (fun ρ l ↦ r (s ρ l).val) ⟨V, x⟩)

local notation "pair" => totalPair Ω x P M

/-- Pullback of a stable pair pulls back every integer and flag step. -/
@[simp↓] theorem stablePair_pullback_step (i : RayIndex (fun ρ : Set.range v ↦ occCount v ρ.val)) :
    (Fiber.fiberInclusion.obj (((W).map f.op.toLoc).toFunctor.obj pair)).fiber.obj.step i () =
      pulled f.left (M.obj.step i ()) :=
  (pulled_eq_imageSubobject f.left (M.obj.step i ())).symm

end QPainleve.ToricQConnection.configurationStack
