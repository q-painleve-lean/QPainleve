/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.Independent
import QPainleve.Order.SupIndep

/-! # Images of primary components under intertwining maps -/

public section

open Module.End

namespace Submodule

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {T : Module.End R M} {U : Module.End R N}
    {P : Submodule R M} {a : ι → R} {f : M →ₗ[R] N}

/-- The primary parts of a decomposed submodule map onto the primary
parts of its image. The intertwiner need not be injective. -/
theorem map_inf_maxGenEigenspace
    (he : (⨆ i, P ⊓ T.maxGenEigenspace (a i)) = P) (hf : U.comp f = f.comp T)
    (j : ι) (hu : ∀ i, i ≠ j → IsUnit (a i - a j)) :
    (P ⊓ T.maxGenEigenspace (a j)).map f = P.map f ⊓ U.maxGenEigenspace (a j) :=
  (gc_map_comap f).l_inf_of_disjoint he
    (B := fun i ↦ U.maxGenEigenspace (a i))
    (fun i ↦ (map_mono inf_le_right).trans (map_genEigenspace_le f hf (a i) ⊤)) j
    (U.disjoint_maxGenEigenspace_iSup_of_isUnit_sub j hu)

/-- Containment of the image of a decomposed submodule is tested
component by component. Only the source has to split. -/
theorem map_le_iff_forall_maxGenEigenspace
    (he : (⨆ i, P ⊓ T.maxGenEigenspace (a i)) = P) (hf : U.comp f = f.comp T)
    {Q : Submodule R N} :
    P.map f ≤ Q ↔ ∀ i, (P ⊓ T.maxGenEigenspace (a i)).map f ≤ Q ⊓ U.maxGenEigenspace (a i) :=
  (gc_map_comap f).l_le_iff_of_iSup_eq he fun i ↦
    (map_mono inf_le_right).trans (map_genEigenspace_le f hf (a i) ⊤)

end Submodule
