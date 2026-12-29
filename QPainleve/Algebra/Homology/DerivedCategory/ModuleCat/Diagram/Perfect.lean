/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Conditions
public import QPainleve.Algebra.Homology.DerivedCategory.Vertex
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.PerfectArrow
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor

/-! # The perfect gluing and edge cone conditions on bounded diagrams -/

public section

open CategoryTheory DerivedCategory DerivedCategory.TStructure TauCeti.DerivedDeRham

universe u w w' w''

variable {R : Type*} [Ring R] [IsSemisimpleRing R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

namespace CategoryTheory.Functor

variable {J : Type*} [Category* J] [HasDerivedCategory.{w} (J ⥤ ModuleCat.{u} R)]
    {ι : Type u} {w₀ : J} {j : ι → J} (p : ∀ i, j i ⟶ w₀)
    {I : Type*} {a b : I → J} (e : ∀ i, a i ⟶ b i)

local notation "ev" => evaluation J (ModuleCat R)
local notation "Γ" => NatTrans.gluingDifference (fun i ↦ Functor.map (ev) (p i))
local notation "E" => fun i ↦ Functor.map (ev) (e i)

/-- The gluing and edge cones of a bounded diagram over a semisimple ring
are perfect precisely when every cohomology diagram has finite defects. -/
theorem homologyIn_finiteDiagramDefects_iff_isPerfect
    (X : DerivedCategory (J ⥤ ModuleCat.{u} R)) (hX : t.bounded X) :
    homologyIn (finiteDiagramDefects p e) X ↔
      ObjectProperty.trW (IsPerfect R) ((Γ).mapDerivedCategory.app X) ∧
        ∀ i, ObjectProperty.trW (IsPerfect R) (((E) i).mapDerivedCategory.app X) := by
  rw [homologyIn_finiteDiagramDefects_iff p e X]
  refine and_congr ?_ (forall_congr' fun i ↦ ?_) <;>
    exact (trW_isPerfect_iff_trW_homologyIn_isFG_of_bounded _
      (bounded_mapDerivedCategory _ X hX) (bounded_mapDerivedCategory _ X hX)).symm

section Localization

open CategoryTheory.Limits

variable {K : Type*} {D : K → Type*} [∀ l, Category* (D l)] [∀ l, Abelian (D l)]
    [∀ l, HasDerivedCategory.{w''} (D l)]
    {F G : ∀ l, (J ⥤ ModuleCat.{u} R) ⥤ D l} (τ : ∀ l, F l ⟶ G l)
    [∀ l, (F l).Additive] [∀ l, PreservesFiniteLimits (F l)]
    [∀ l, PreservesFiniteColimits (F l)] [∀ l, (G l).Additive]
    [∀ l, PreservesFiniteLimits (G l)] [∀ l, PreservesFiniteColimits (G l)]

/-- For finitely many vertices, the derived diagram category defined by
vertex bounds, exact comparisons and perfect cones is cut out by conditions
on the individual cohomology diagrams. Its induced heart is the full
subcategory appearing under `homologyIn`, by
`DerivedCategory.instHeartVertexBoundedInfHomologyIn`. -/
theorem vertexBounded_inf_homologyIn_finiteDiagramDefects_iff [Finite J]
    (X : DerivedCategory (J ⥤ ModuleCat.{u} R)) :
    (vertexBounded J (ModuleCat R) ⊓ homologyIn
      (NatTrans.commonIsoLocus τ ⊓ finiteDiagramDefects p e)) X ↔
      t.bounded X ∧ (∀ l, IsIso ((τ l).mapDerivedCategory.app X)) ∧
        ObjectProperty.trW (IsPerfect R) ((Γ).mapDerivedCategory.app X) ∧
        ∀ i, ObjectProperty.trW (IsPerfect R) (((E) i).mapDerivedCategory.app X) := by
  rw [vertexBounded_eq_bounded, homologyIn_inf, ObjectProperty.prop_inf_iff,
    ObjectProperty.prop_inf_iff]
  apply and_congr_right
  intro hX
  rw [homologyIn_finiteDiagramDefects_iff_isPerfect p e X hX,
    NatTrans.homologyIn_commonIsoLocus_eq τ]
  simp only [iInf_apply, iInf_Prop_eq, NatTrans.isoLocus_iff]

end Localization

end CategoryTheory.Functor
