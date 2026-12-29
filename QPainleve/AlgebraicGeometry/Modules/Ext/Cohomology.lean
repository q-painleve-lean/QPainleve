/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Ext
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.Algebra.Homology.Ext.Equivalence

/-! # Ext into a twist by an invertible sheaf -/

public section

open CategoryTheory Abelian MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Ext from the structure sheaf computes sheaf cohomology. In degrees at least two,
shift both groups along the same short exact sequence with injective middle term. -/
theorem nonempty_extUnitAddEquivCohomology (M : X.Modules) (i : ℕ) :
    Nonempty (Ext.{u} (𝟙_ X.Modules) M i ≃+ Cohomology M i) := by
  induction i generalizing M with
  | zero =>
    exact ⟨Ext.addEquiv₀.trans (M.unitHomAddEquivTop.trans (cohomologyZeroEquiv M).symm)⟩
  | succ i ih =>
    cases i with
    | zero =>
      exact ⟨(extOneAddEquivCohomologyIhom (𝟙_ X.Modules) M).trans
        (cohomologyAddEquivOfIso (unitNatIso.symm.app M) 1)⟩
    | succ i =>
      have h := TauCeti.injectiveCokernelSequence_shortExact M
      obtain ⟨e⟩ := ih (TauCeti.injectiveCokernelSequence M).X₃
      exact ⟨(AddEquiv.ofBijective _ (h.extClass_postcomp_bijective_of_injective
        (𝟙_ X.Modules) (n := i) rfl)).symm.trans (e.trans
          (AddEquiv.ofBijective _ (cohomologyδ_bijective h (i + 1) (i + 2) rfl
            inferInstance inferInstance)))⟩

/-- Tensoring both arguments by the same line bundle preserves Ext from the unit. -/
theorem nonempty_extTensorLeftAddEquivCohomology (D : InvertibleSheaf X) (M : X.Modules) (i : ℕ) :
    Nonempty (Ext.{u} D.obj (D.obj ⊗ M) i ≃+ Cohomology M i) := by
  have : (tensorLeft D.obj).asEquivalence.functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  obtain ⟨e⟩ := nonempty_extUnitAddEquivCohomology M i
  exact ⟨(TauCeti.extAddEquivOfIso (ρ_ D.obj).symm (Iso.refl _) i).trans
    (((tensorLeft D.obj).asEquivalence.extAddEquiv (𝟙_ X.Modules) M i).symm.trans e)⟩

end AlgebraicGeometry.Scheme.Modules
