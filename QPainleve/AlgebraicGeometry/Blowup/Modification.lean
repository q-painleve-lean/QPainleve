/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Composition
public import TauCeti.AlgebraicGeometry.Blowup.Modification
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField

/-!
# Blowups that are modifications

The blowup at a closed point of a nontrivial irreducible locally Noetherian scheme
is a modification because the reduced center has dense complement.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

/-- Blowing up the reduced ideal of a closed point of a nontrivial irreducible
locally Noetherian scheme is a modification. -/
theorem isModification_blowupToBase_of_closedPoint [IsLocallyNoetherian X]
    [IrreducibleSpace X] [Nontrivial X] (I : X.IdealSheafData) {p : X}
    (hp : IsClosed ({p} : Set X)) (hI : I = (X.fromSpecResidueField p).ker) :
    IsModification I.blowupToBase := by
  apply I.isModification_blowupToBase_of_irreducibleSpace
  rw [hI]
  intro h
  have hn := X.nonempty_compl_support_ker_fromSpecResidueField hp
  simp only [Closeds.coe_compl, h, Closeds.coe_top, Set.compl_univ, Set.not_nonempty_empty] at hn

/-- Blowing up the reduced ideal of a closed point of a nontrivial irreducible
locally Noetherian scheme preserves birationality over the target of a morphism. -/
theorem birationalOver_blowupToBase_comp [IsLocallyNoetherian X] [IrreducibleSpace X]
    [Nontrivial X] (I : X.IdealSheafData) {p : X}
    (hp : IsClosed ({p} : Set X)) (hI : I = (X.fromSpecResidueField p).ker)
    {Z : Scheme.{u}} {g : X ⟶ Z} (hg : Scheme.BirationalOver g (𝟙 Z)) :
    Scheme.BirationalOver (I.blowupToBase ≫ g) (𝟙 Z) := by
  have := I.isModification_blowupToBase_of_closedPoint hp hI
  obtain ⟨e, he⟩ := IsModification.birationalOver I.blowupToBase
  have hπ : Scheme.BirationalOver (I.blowupToBase ≫ g) g :=
    ⟨e, by simpa only [Category.assoc, Category.comp_id] using congrArg (· ≫ g) he⟩
  exact hπ.trans hg

end AlgebraicGeometry.Scheme.IdealSheafData
