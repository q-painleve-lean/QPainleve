/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Stalk

/-! # Stalk support of an associated sheaf -/

public section

universe u

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}}

/-- The stalk support of an associated sheaf is the module support. -/
@[simp]
theorem tilde.stalkSupport (M : ModuleCat.{u} R) :
    (tilde M).stalkSupport = Module.support R M := by
  ext p
  rw [Scheme.Modules.mem_stalkSupport, ← not_iff_not,
    not_nontrivial_iff_subsingleton]
  erw [Module.notMem_support_iff' (p := (p : PrimeSpectrum R))]
  exact tilde.subsingleton_stalk_iff M p

end AlgebraicGeometry
