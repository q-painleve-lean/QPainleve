/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # Torsion-free homology after a zero differential -/

public section

open CategoryTheory CategoryTheory.Limits

variable {R : Type*} [Ring R]

namespace HomologicalComplex

/-- If the incoming differential vanishes, homology embeds in the term of the complex,
so it inherits torsion-freeness from that term. -/
theorem isTorsionFree_homology_of_d_eq_zero {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat R) c) (i j : ι) (hi : c.prev j = i)
    (hd : K.d i j = 0) [Module.IsTorsionFree R (K.X j)] :
    Module.IsTorsionFree R (K.homology j) := by
  have := K.isIso_homologyπ i j hi hd
  let f := inv (K.homologyπ j) ≫ K.iCycles j
  exact ((ModuleCat.mono_iff_injective f).mp inferInstance).moduleIsTorsionFree _ (map_smul f.hom)

end HomologicalComplex
