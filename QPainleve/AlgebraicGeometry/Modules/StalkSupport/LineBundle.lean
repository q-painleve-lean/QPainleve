/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Tensor.Stalk.Basic
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk

/-! # Stalk lengths and support are unchanged by twisting by a line bundle -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) (L : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

/-- The stalk length is invariant under tensoring with a line bundle,
including infinite lengths. -/
@[simp] theorem length_stalk_tensor_of_isInvertible (p : X) :
    Module.length (X.presheaf.stalk p) ((L ⊗ M).presheaf.stalk p) =
      Module.length (X.presheaf.stalk p) (M.presheaf.stalk p) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible L p
  exact (tensorStalkEquivOfLeft p L M e.symm).length_eq

@[simp] theorem stalkSupport_tensor_of_isInvertible :
    (L ⊗ M).stalkSupport = M.stalkSupport := by
  ext p
  simp only [mem_stalkSupport, ← not_subsingleton_iff_nontrivial,
    ← Module.length_eq_zero_iff (R := X.presheaf.stalk p), length_stalk_tensor_of_isInvertible]

end AlgebraicGeometry.Scheme.Modules
