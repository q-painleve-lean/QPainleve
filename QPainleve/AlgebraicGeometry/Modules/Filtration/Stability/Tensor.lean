/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Geometric
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Trivialization

/-! # Geometric index stability is invariant under tensoring by a line -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} (L : InvertibleSheaf Y) {A : Y.Modules} [MonObj A] {I : Type*}
    (W : Mod Y.Modules A) (P : I → Subobject W.X)

/-- On each geometric fibre a trivialization of the pulled line identifies
the modules with their distinguished steps. No trivialization is fixed in
the statement. -/
theorem geometricallyIndexStable_tensor_line_iff :
    GeometricallyIndexStable (W.tensorLeft.obj L.obj)
      (fun i ↦ imageSubobject ((tensorRight L.obj).map (P i).arrow)) ↔
        GeometricallyIndexStable W P := by
  simp only [geometricallyIndexStable_iff]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_
  let B := (InvertibleSheaf.pullback x).obj L
  obtain ⟨a⟩ := (InvertibleSheaf.nonempty_iso_trivial_iff_free B).mpr (by infer_instance)
  let e : (pullback x).obj L.obj ≅ 𝟙_ (Spec (.of K)).Modules :=
    eqToIso (InvertibleSheaf.pullback_obj_obj x L).symm ≪≫
      (SheafOfModules.isInvertible _).ι.mapIso a ≪≫ InvertibleSheaf.trivialObjIsoUnit _
  apply IsStableOn.mapIso_iff ((pullback x).mapModUntwist e W)
  intro i
  rw [pulled_eq_imageSubobject, pulled_eq_imageSubobject]
  exact (pullback x).mapModUntwist_step e W (P i)

end AlgebraicGeometry.Scheme.Modules.Filtration
