/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.CommonLine
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.ChangeApp

/-! # Coherent second projections of the inverse frame equivalences -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Obj
open Function (FiberOrder occCount)
open TauCeti (IsPrimitive)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)
    (s : FiberOrder v) [Fintype (Set.range v)]

open QPainleve.CharacterTorus.Period

local notation "B" => centerScheme k v d ∅
local notation "F" => chartFunctor k o v d ∅
local notation "O" U:arg => LocallyDiscrete.mk (op U)

open Bicategory
open scoped Pseudofunctor.StrongTrans

local notation "S" => baseScheme k o v d ∅

local notation "Z" => framedStableEpiAtZeroFamily k o v d s

variable (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val)

local notation "L" => framedStableCommonLine k o v d s hv
local notation "eqv" => framedStableEpiAtZeroFrameEquivalence k o v d s hv
local notation "cmp" => framedStableCommonLineInverseIso k o v d s hv

local notation "φ" => fun (i : LocallyDiscrete (Over B)ᵒᵖ) ↦
  CategoryTheory.Functor.toCatHom
    (CategoryTheory.Equivalence.inverse (eqv (unop (LocallyDiscrete.as i))) ⋙
      CategoryTheory.Prod.snd _ _)
local notation "e" => fun (i : LocallyDiscrete (Over B)ᵒᵖ) ↦
  Cat.Hom.isoMk (cmp (unop (LocallyDiscrete.as i)))

/-- The second projections of the inverse frame equivalences, with their coherent
pullback isomorphisms induced by the common line. -/
@[expose, implicit_reducible]
def framedStableInverseLine :
    Z ⟶ (F).op.toPseudofunctor.comp (linesOn S).fullsubcategory.core :=
  (L).changeApp (φ) (e)

local notation "T" => framedStableInverseLine k o v d s hv

@[simp]
theorem framedStableInverseLine_app_toFunctor (U : Over B) :
    ((T).app (O U)).toFunctor = (eqv U).inverse ⋙ CategoryTheory.Prod.snd _ _ := by
  rfl

/-- Compatibility of the fibrewise comparison with all pullbacks. -/
def framedStableInverseLineIso : T ≅ L :=
  (L).changeAppIso (φ) (e)

local notation "ι" => framedStableInverseLineIso k o v d s hv

@[simp]
theorem framedStableInverseLineIso_hom_app (U : Over B) :
    ((ι).hom.as.app (O U)).toNatTrans = (cmp U).hom := by
  rfl

@[simp]
theorem framedStableInverseLineIso_inv_app (U : Over B) :
    ((ι).inv.as.app (O U)).toNatTrans = (cmp U).inv := by
  rfl

@[reassoc]
theorem framedStableInverseLine_naturality {U V : Over B} (f : U ⟶ V)
    (M : (Z).obj (O V)) :
    ((T).naturality f.op.toLoc).hom.toNatTrans.app M ≫
        (((F).op.toPseudofunctor.comp (linesOn S).fullsubcategory.core).map
          f.op.toLoc).toFunctor.map
          ((cmp V).hom.app M) =
      (cmp U).hom.app (((Z).map f.op.toLoc).toFunctor.obj M) ≫
        ((L).naturality f.op.toLoc).hom.toNatTrans.app M := by
  exact congrArg (fun t ↦ (Cat.Hom₂.toNatTrans t).app M)
    ((ι).hom.as.naturality f.op.toLoc).symm

end QPainleve.ToricQConnection.configurationStack
