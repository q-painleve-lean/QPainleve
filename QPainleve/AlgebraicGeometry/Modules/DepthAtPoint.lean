/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.DepthAtPoint
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk

/-! # Stalk depth of a line bundle -/

public section

open IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A line bundle has the depth of the local ring at every point. -/
@[simp] theorem stalkDepth_eq_depth_of_isInvertible (L : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L] (x : X) :
    L.stalkDepth x = depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) := by
  rw [stalkDepth_def]
  exact depth_eq_of_iso (nonempty_linearEquiv_stalk_of_isInvertible L x).some.symm.toModuleIso

end AlgebraicGeometry.Scheme.Modules
