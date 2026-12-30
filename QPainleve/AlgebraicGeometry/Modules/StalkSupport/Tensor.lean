/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-! # Stalk support of a tensor product -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A nonzero stalk of the tensor product requires both stalks to be nonzero.
No finiteness or quasi-coherence assumption is needed. -/
theorem stalkSupport_tensor_subset {X : Scheme.{u}} (M N : X.Modules) :
    (M ⊗ N).stalkSupport ⊆ M.stalkSupport ∩ N.stalkSupport := by
  have h (A B : X.Modules) : (A ⊗ B).stalkSupport ⊆ B.stalkSupport := by
    intro p hp
    have : Nontrivial (TopCat.Presheaf.stalk (A ⊗ B).val.presheaf p : Ab) :=
      mem_stalkSupport.mp hp
    have := (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf A B p).injective.nontrivial
    have hB := @TensorProduct.nontrivial_right _ _ _ _ _ _ _ _ this
    exact mem_stalkSupport.mpr hB
  refine Set.subset_inter ?_ (h M N)
  rw [stalkSupport_eq_of_iso (β_ M N)]
  exact h N M

end AlgebraicGeometry.Scheme.Modules
