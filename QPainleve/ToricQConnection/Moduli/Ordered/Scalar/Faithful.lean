/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Rigidification
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Quotient.Thin
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Total.Thin
public import QPainleve.CategoryTheory.Sites.Descent.Stackification.Faithful
public import QPainleve.CategoryTheory.Sites.Descent.Moduli

/-! # The sheaf of rigidified stable objects over a configuration

For §3.6 we isolate the geometric input: over a fixed configuration, every
automorphism of a stable ordered object must be scalar. We do not assume
that the configuration itself has trivial automorphisms.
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

open TauCeti.Stack

local notation "S" => Over (Spec (CommRingCat.of k))
local notation "J" => fppfTopology.over (Spec (CommRingCat.of k))
local notation "π" => stableScalarFamilyProjection k o v d roots s r

/-- Before stackification the projection from scalar classes to configurations
is faithful exactly when every vertical automorphism is a global unit. -/
theorem faithful_stableScalarFamilyProjection_iff :
    (∀ i, ((π).app i).toFunctor.Faithful) ↔
      ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
        Function.Surjective (labelledScalars _ V) := by
  refine (faithful_totalProjection_iff.{1, 0, 2, 1, 1, 0} Ω
    (stableScalarOver k o v d roots s r)).trans ?_
  exact forall_congr' (isThin_scalarDiagram_obj_iff (P))

-- Fix the universe of the local bijectivity criterion on slices of the big site.
local instance (U : S) : ((J).over U).WEqualsLocallyBijective (Type 1) :=
  GrothendieckTopology.wEqualsLocallyBijective_type_max.{1} _

/-- If the vertical automorphisms are scalar, arrows of the rigidification
are determined by their underlying arrows of configurations. -/
theorem faithful_stableRigidificationProjection
    (h : ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
      Function.Surjective (labelledScalars _ V)) (i : LocallyDiscrete Sᵒᵖ) :
    ((stableRigidificationProjection k o v d roots s r).app i).toFunctor.Faithful := by
  let : (J).HasCofinalSmallCovers.{1} :=
    GrothendieckTopology.hasCofinalSmallCovers_of_small.{1} J
  have := (faithful_stableScalarFamilyProjection_iff k o v d roots s r).mpr h
  exact faithful_stackificationOfPseudofunctorLift_app.{1, 1, 2} J (π) i

/-- For a configuration parametrized by any thin fppf stack, isomorphism
classes in the relative rigidification form a sheaf provided all vertical
automorphisms of stable objects are scalar. -/
theorem isSheaf_moduliFunctor_twoFiberProduct_stableRigidificationProjection
    (h : ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
      Function.Surjective (labelledScalars _ V))
    {T : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2}} [T.IsStack J] [∀ a, Quiver.IsThin (T.obj a)]
    (α : T ⟶ Ω) : Presieve.IsSheaf J (twoFiberProduct.{2, 1, 0, 1} α
      (stableRigidificationProjection k o v d roots s r)).moduliFunctor := by
  have := faithful_stableRigidificationProjection k o v d roots s r h
  exact Pseudofunctor.isSheaf_moduliFunctor_of_isThin _ J

end QPainleve.ToricQConnection.configurationStack
