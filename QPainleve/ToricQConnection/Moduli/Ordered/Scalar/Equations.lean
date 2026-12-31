/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Scalar.Faithful
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Equations
import QPainleve.ToricQConnection.Moduli.Ordered.Conditions

/-! # Relative scalarity from affine equations for stable ordered objects

For §3.6 the positive diagonal index detects scalars even on nonreduced
bases. Consequently a geometric bound on the affine equations for vertical
automorphisms gives the relative sheaf criterion for rigidification.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    (s : FiberOrder v) (r : I → ℕ) [Fintype (Set.range v)]

local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val
local notation "D" => rayDiagram k o v d roots s (fun _ ↦ s.first)
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

open Bicategory CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Pseudofunctor.StrongTrans

local notation "Ω" => configurationStack k o v d roots
local notation "P" => OrderedDiagram.stableProperty (D) (wt) (rk)

/-- At a stable object over a fixed configuration, a geometric kernel
bound for local equations makes the global unit action bijective. -/
theorem bijective_labelledScalars_of_geometric (X : ∫ᶜ Ω)
    (V : (labelledPropertyAt (P) X).FullSubcategory)
    (h : HasGeometricAutomorphismBound _ V) :
    Function.Bijective (labelledScalars _ V) := by
  obtain ⟨⟨hqc, _⟩, hi, _⟩ := (rayDiagram_stableProperty_iff k o v d roots s r
    (fun _ ↦ s.first) X V.obj).mp V.property
  have : V.obj.W.X.IsQuasicoherent := hqc
  exact h.bijective_labelledScalars_of_localIndex hi zero_lt_one

open TauCeti.Stack

local notation "S" => Over (Spec (CommRingCat.of k))
local notation "J" => fppfTopology.over (Spec (CommRingCat.of k))

/-- For configurations parametrized by a thin fppf stack, local equations
with the geometric bound suffice for the sheaf of relative isomorphism
classes after rigidification. -/
theorem isSheaf_moduliFunctor_twoFiberProduct_stableRigidificationProjection_of_geometric
    (h : ∀ (X : ∫ᶜ Ω) (V : (labelledPropertyAt (P) X).FullSubcategory),
      HasGeometricAutomorphismBound _ V)
    {T : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{1, 2}} [T.IsStack J] [∀ a, Quiver.IsThin (T.obj a)]
    (α : T ⟶ Ω) : Presieve.IsSheaf J (twoFiberProduct.{2, 1, 0, 1} α
      (stableRigidificationProjection k o v d roots s r)).moduliFunctor :=
  isSheaf_moduliFunctor_twoFiberProduct_stableRigidificationProjection k o v d roots s r
    (fun X V ↦ (bijective_labelledScalars_of_geometric k o v d roots s r X V (h X V)).2) α

end QPainleve.ToricQConnection.configurationStack
