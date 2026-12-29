/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.EpiAtZero
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.CommonLine

/-! # The common line over the configuration category -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)
open TauCeti (IsPrimitive)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    (s : FiberOrder v) (r : I → ℕ) [Fintype (Set.range v)]

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

local notation "Ω" => configurationStack k o v d roots
local notation "D" => rayDiagram k o v d roots s (fun _ ↦ s.first)
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))
local notation "P" => OrderedDiagram.stableEpiAtZeroProperty (D) (wt) (rk)
local notation "Alg" => integralAlgebra k o v d roots

local notation "S" => baseScheme k o v d roots
local notation "E" => stableEpiAtZeroOver k o v d roots s r
local notation "O" X:arg => LocallyDiscrete.mk (op X)

variable (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val)

local notation "H" => stableEpiAtZeroOver_window k o v d roots s r hv

/-- The second coordinate of the classification on the locus of simultaneous
lifting, as a strong transformation into the groupoids of lines. -/
abbrev stableCommonLine : E ⟶ (linesOn S).fullsubcategory.core :=
  commonLine.{0, 0} (P) (H)

local notation "L" => stableCommonLine k o v d roots s r hv

/-- The line in each fibre is the actual intersection of the degree-zero steps. -/
theorem stableCommonLine_obj (X : ∫ᶜ Ω) (M : (E).obj (O X)) :
    (((L).app (O X)).toFunctor.obj M).of.obj =
      Subobject.underlying.obj (⨅ i, filtration (A := (algebraAt (Alg) X).X) M.obj i 0) :=
  (commonLine_obj.{0, 0} (P) (H) M).trans (intersectionLine_obj.{0, 0} (P) (H) M)

/-- The common line as a submodule in each fibre. -/
abbrev stableCommonLineInclusion (X : ∫ᶜ Ω) (M : (E).obj (O X)) :
    (((L).app (O X)).toFunctor.obj M).of.obj ⟶ M.obj.W.X :=
  eqToHom (commonLine_obj.{0, 0} (P) (H) M) ≫ intersectionInclusion.{0, 0} (P) (H) M

local notation "ι" => stableCommonLineInclusion k o v d roots s r hv

/-- The embedding is the subobject arrow of the intersection. -/
theorem stableCommonLineInclusion_eq (X : ∫ᶜ Ω) (M : (E).obj (O X)) :
    ι X M = eqToHom (stableCommonLine_obj k o v d roots s r hv X M) ≫
      (⨅ i, filtration (A := (algebraAt (Alg) X).X) M.obj i 0).arrow := by
  unfold stableCommonLineInclusion
  erw [intersectionInclusion_eq.{0, 0} (P) (H) M, eqToHom_trans_assoc]

/-- An isomorphism of stable families acts on the line by restriction. -/
@[reassoc (attr := simp)]
theorem stableCommonLine_map_inclusion {X : ∫ᶜ Ω} {M N : (E).obj (O X)} (a : M ⟶ N) :
    (((L).app (O X)).toFunctor.map a).iso.hom.hom ≫ ι X N =
      ι X M ≫ a.hom.iso.hom.hom := by
  unfold stableCommonLineInclusion stableCommonLine
  erw [commonLine_map.{0, 0} (P) (H) a, Category.assoc, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, intersectionLine_map_inclusion.{0, 0} (P) (H) a,
    Category.assoc]

private theorem transport_inclusion {C : Type*} [Category* C] {A A' B B' T : C}
    (p : A' = A) (q : B' = B) {a : A' ⟶ B'} {b : A ⟶ B} {i : B ⟶ T} {j : A ⟶ T}
    (ha : a = eqToHom p ≫ b ≫ eqToHom q.symm) (hb : b ≫ i = j) :
    a ≫ eqToHom q ≫ i = eqToHom p ≫ j := by
  subst A B
  simp [ha, hb]

/-- Pullback of the common line followed by the ambient inclusion is the inclusion
at the new configuration. -/
@[simp]
theorem stableCommonLine_naturality_hom_inclusion {X Y : ∫ᶜ Ω} (f : X ⟶ Y)
    (M : (E).obj (O Y)) :
    (((L).naturality f.op.toLoc).hom.toNatTrans.app M).iso.hom.hom ≫
      (pullback f.base.left).map (ι Y M) = ι X (((E).map f.op.toLoc).toFunctor.obj M) := by
  unfold stableCommonLineInclusion
  erw [Functor.map_comp, eqToHom_map]
  exact transport_inclusion
    (commonLine_obj.{0, 0} (P) (H) ((windowTransition (P) f).obj M))
    (congrArg (pullback ((S).map f)).obj (commonLine_obj.{0, 0} (P) (H) M))
    (commonLine_naturality_hom_app.{0, 0} (P) (H) f M)
    (intersectionLine_naturality_hom_inclusion.{0, 0} (P) (H) f M)

/-- The inverse comparison is the unique restriction of the pulled-back inclusion. -/
@[reassoc (attr := simp)]
theorem stableCommonLine_naturality_inv_inclusion {X Y : ∫ᶜ Ω} (f : X ⟶ Y)
    (M : (E).obj (O Y)) :
    (((L).naturality f.op.toLoc).inv.toNatTrans.app M).iso.hom.hom ≫
      ι X (((E).map f.op.toLoc).toFunctor.obj M) = (pullback f.base.left).map (ι Y M) := by
  unfold stableCommonLineInclusion
  erw [Functor.map_comp, eqToHom_map]
  exact transport_inclusion
    (congrArg (pullback ((S).map f)).obj (commonLine_obj.{0, 0} (P) (H) M))
    (commonLine_obj.{0, 0} (P) (H) ((windowTransition (P) f).obj M))
    (commonLine_naturality_inv_app.{0, 0} (P) (H) f M)
    (intersectionLine_naturality_inv_inclusion.{0, 0} (P) (H) f M)

end QPainleve.ToricQConnection.configurationStack
