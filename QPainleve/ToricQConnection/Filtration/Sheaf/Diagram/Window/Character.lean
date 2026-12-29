/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.CharacterBaseChange
import TauCeti.CategoryTheory.Endomorphism
public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Window.Comparison

/-! # Base change of scalar automorphisms on filtered diagrams

For character comparisons at an index of nonzero Euler characteristic, apply
`PreservesWindow.windowCharacter_map` or `PreservesWindow.windowCharacter_transport`
to `E.preservesWindow w d e t ht`.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Diagram

open Filtered

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type*} {D : Type*} [Fintype I]
    (E : Diagram A I D) (w : D → I → ℤ) (d : I → ℤ) (e : ℤ)
    {X Y : C}

local notation "B" => E.baseChange w d e

/-- Scalar automorphisms pull back along the map on global units. -/
@[simp] theorem mapAut_labelledScalars (f : X ⟶ Y) (V : E.Fibre w d e Y)
    (u : Γ(S.obj Y, ⊤)ˣ) :
    (B f).mapAut V (labelledScalars _ V u) =
      labelledScalars _ ((B f).obj V) (Units.map (S.map f).appTop.hom.toMonoidHom u) := by
  apply Functor.mapAut_injective (Filtered.underlying : E.Fibre w d e X ⥤ (S.obj X).Modules) _
  apply Aut.ext
  apply Iso.ext
  rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom]
  exact (mapLabelled_scalar (S.map f) (algebraAtMap A f).hom V u).trans
    (labelledScalars_hom _ ((B f).obj V) (Units.map (S.map f).appTop.hom.toMonoidHom u)).symm

end AlgebraicGeometry.Scheme.Modules.Filtration.Diagram
