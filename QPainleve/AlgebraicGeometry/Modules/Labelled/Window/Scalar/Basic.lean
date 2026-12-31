/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Window.Functor
public import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSections

/-! # Restriction of scalar maps to labelled windows -/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.Mod.Labelled

/-- If the underlying module map is scalar, its restriction to every window
is multiplication by the same global section. -/
theorem windowIso_hom_eq_globalSectionsSmul {Y : Scheme.{u}} {A : Y.Modules} [MonObj A]
    {I G : Type*} {V : Mod.Labelled I G A} (t : I → G) (f : V ⟶ V) {g : Γ(Y, ⊤)}
    (hf : f.iso.hom.hom = V.W.X.globalSectionsSmul g) :
    (windowIso t f).hom = globalSectionsSmul (window V t : Y.Modules) g := by
  apply (cancel_mono (window V t).arrow).mp
  rw [windowIso_hom_arrow, hf, globalSectionsSmul_naturality]

end CategoryTheory.Mod.Labelled
