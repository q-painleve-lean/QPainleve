/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.DegreeZero
public import QPainleve.CategoryTheory.Triangulated.HasHomInDegreeZero
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Linear
import QPainleve.AlgebraicGeometry.Modules.Ext.Cohomology
import QPainleve.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Stalk
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-! # Derived maps from a line bundle to its tensor product with a sheaf -/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory CategoryTheory.Abelian DerivedCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [HasDerivedCategory.{v} X.Modules] {M : X.Modules} {d : ℕ}
    (h : HasCohomologyInDegreeZero k M d) (D : InvertibleSheaf X)

local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "B" => (Functor.obj F D.obj)
local notation "Q" => (Functor.obj F (D.obj ⊗ M))

include h

/-- Tensor both arguments by the same line bundle to calculate morphisms
from the line by taking cohomology. -/
theorem hasHomInDegreeZero : HasHomInDegreeZero k B Q d := by
  let e := (tensorWithSectionEquiv k D.obj M).trans
    ((F).homLinearEquiv k D.obj (D.obj ⊗ M))
  have := h.finite
  let f := (cohomologyZeroBaseLinearEquiv k X M).trans e
  refine ⟨Module.Finite.equiv f, f.finrank_eq.symm.trans h.finrank, ?_⟩
  apply (subsingleton_singleFunctor_shift_iff.{_, _, u, v} _ _).mpr
  intro i
  have := h.vanishing i
  obtain ⟨e⟩ := nonempty_extTensorLeftAddEquivCohomology D M (i + 1)
  exact e.injective.subsingleton

/-- Compute derived maps from the structure sheaf. -/
theorem hasHomInDegreeZero_unit :
    HasHomInDegreeZero k ((F).obj (𝟙_ X.Modules)) ((F).obj M) d :=
  (h.hasHomInDegreeZero (InvertibleSheaf.trivial X)).of_iso
    ((F).mapIso (InvertibleSheaf.trivialObjIsoUnit X))
    ((F).mapIso ((InvertibleSheaf.trivialObjIsoUnit X ▷ᵢ M) ≪≫ λ_ M))

end AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero
