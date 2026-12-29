/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Projection

/-! # Underlying quasi-coherent descent datum of a labelled module -/

public noncomputable section

open CategoryTheory Bicategory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {B : Scheme.{max u v w}} {J : Type*} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y)
    {A : Pseudofunctor.MonoidFamily (overDiagram (Over.forget B))}
    {I : Type v} {G : Type w} (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

local notation "O" X:arg => LocallyDiscrete.mk (op X)

variable (D : P.fullsubcategory.DescentData f)
    (hq : ∀ i, (D.obj i).obj.W.X.IsQuasicoherent)

open Pseudofunctor.DescentData

/-- Underlying quasi-coherent descent datum of a labelled descent datum.
Only the components of this particular datum must be quasi-coherent. -/
@[expose] def underlyingDatum :
    qcohPseudofunctor.DescentData (fun i ↦ (f i).left) :=
  isQuasicoherent.ι.liftDescentData _
    (fun X ↦ (isQuasicoherent.prop (O X)).fullyFaithfulι)
    ((overFunctor modulesPseudofunctor f).obj
      (((underlyingSheaves.{u,v,w} P).mapDescentData f).obj D))
    (M := fun i ↦ ⟨(D.obj i).obj.W.X, hq i⟩)
    (fun i ↦ eqToIso (underlyingSheaves_obj.{u,v,w} P (D.obj i)).symm)

@[simp] theorem underlyingDatum_obj (i : J) :
    ((underlyingDatum.{u,v,w} f P D hq).obj i).obj = (D.obj i).obj.W.X := by rfl

/-- The actions and all labelled subobjects on the given components. -/
abbrev localStructures :
    LocalStructures I G (fun i ↦ (algebraAt A (T i)).X) (underlyingDatum.{u,v,w} f P D hq) :=
  fun i ↦ ⟨(D.obj i).obj.W.mod, (D.obj i).obj.step⟩

end AlgebraicGeometry.Scheme.Modules.Filtration
