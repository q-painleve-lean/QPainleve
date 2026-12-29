/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.ResidueDegree

/-! # Residue degree for the canonical base algebra on a stalk -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme

universe u

/-- With the canonical base action, the dimension of the local residue field
is the residue degree of the structure morphism. -/
theorem finrank_residueField_stalk_eq_residueDegree (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (x : X) :
    Module.finrank k (ResidueField (X.presheaf.stalk x)) =
      (X ↘ Spec (.of k)).residueDegree x := by
  apply Hom.finrank_residueField_stalk
  ext c
  simp only [algebraMap_stalk_eq_baseRingToStalk, baseRingToStalk_apply, RingHom.comp_apply,
    Modules.baseRingToGlobalSections_apply, CommRingCat.hom_comp]

end AlgebraicGeometry.Scheme
