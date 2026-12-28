/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.BaseChange.Diagram.Underlying

/-! # The projection of the affine pseudofunctor to underlying modules -/

public noncomputable section

open CategoryTheory Module

universe w

namespace QPainleve.ToricQConnection.affineParameters

open FilteredModule

variable {ι : Type w}
    {N : Type w} [AddCommGroup N] [Free ℤ N] [Fintype ι]
    (o : Orientation ℤ N (Fin 2)) (hN : finrank ℤ N = 2)
    (v : ι → N) (d : ι → ℤ)

open scoped Pseudofunctor.StrongTrans CategoryTheory.Bicategory

/-- Scalar extension of modules over the rings of the affine parameter space. -/
abbrev underlyingModules (ι : Type w) :=
  (Functor.Elements.π (affineParameters.{w} ι)).toPseudofunctor.comp
    CommRingCat.moduleCatExtendScalarsPseudofunctor

/-- Forgetting the action and all the steps defines a strong transformation to
the usual module pseudofunctor, pulled back along the parameter projection. -/
def forgetModules :
    pseudofunctor.{w, w} o hN v d ⟶ underlyingModules ι :=
  Pseudofunctor.StrongTrans.ofComponents (F := pseudofunctor.{w, w} o hN v d)
    (H := underlyingModules ι)
    (fun A ↦ FilteredModule.forget (q := A.as.val.1) (t := A.as.val.2)
      (o := o) (hN := hN) (v := v) (d := d))
    (fun f ↦ extendForget o hN v d f.as)
    (fun A X ↦ by
      unfold underlyingModules
      erw [Pseudofunctor.comp_mapId_eq_mapId', Pseudofunctor.mapId'_eq_mapId]
      exact extendForget_id o hN v d X)
    (fun f g X ↦ by
      unfold underlyingModules
      erw [Pseudofunctor.comp_mapComp_eq_mapComp', Pseudofunctor.mapComp'_eq_mapComp]
      exact extendForget_comp o hN v d f.as g.as X)

/-- The component and arrow computations reduce to the strong transformation constructor. -/
@[simp] theorem forgetModules_def :
    forgetModules o hN v d =
      Pseudofunctor.StrongTrans.ofComponents (F := pseudofunctor.{w, w} o hN v d)
        (H := underlyingModules ι)
        (fun A ↦ FilteredModule.forget (q := A.as.val.1) (t := A.as.val.2)
          (o := o) (hN := hN) (v := v) (d := d))
        (fun f ↦ extendForget o hN v d f.as)
        (fun A X ↦ by
          unfold underlyingModules
          erw [Pseudofunctor.comp_mapId_eq_mapId', Pseudofunctor.mapId'_eq_mapId]
          exact extendForget_id o hN v d X)
        (fun f g X ↦ by
          unfold underlyingModules
          erw [Pseudofunctor.comp_mapComp_eq_mapComp', Pseudofunctor.mapComp'_eq_mapComp]
          exact extendForget_comp o hN v d f.as g.as X) := by rfl

end QPainleve.ToricQConnection.affineParameters
