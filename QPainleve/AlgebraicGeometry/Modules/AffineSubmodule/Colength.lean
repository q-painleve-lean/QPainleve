/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.GlobalSections
public import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.Support
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport

/-! # Colength of a modification on an affine chart

The quotient of the modules of sections computes the loss on the whole
scheme. Over a nonclosed field the contribution at each closed point is
weighted by its residue degree.
-/

public section

open CategoryTheory Module

universe u

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {M : X.Modules} [M.IsQuasicoherent] (D : M.AffineSubmoduleData) (U : X.affineOpens)
    (h : D.quotient.stalkSupport ⊆ U.val)
    (hf : IsFiniteLength Γ(X, U) (Γ(M, U) ⧸ D.submodule U))

attribute [local instance 50] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

include h hf

/-- The Euler characteristic of the quotient at every positive truncation
is the colength on the affine chart. -/
theorem eulerCharBelow_quotient_eq_finrank [JacobsonSpace X] (n : ℕ) :
    eulerCharBelow k X D.quotient (n + 1) = finrank k (Γ(M, U) ⧸ D.submodule U) := by
  have := D.isFiniteType_quotient U h hf
  have hc : closure D.quotient.stalkSupport ⊆ U.val := by
    rwa [D.quotient.isClosed_stalkSupport.closure_eq]
  rw [eulerCharBelow_eq_finrank_globalSections_of_finite_support k D.quotient
    ((D.finite_stalkSupport_quotient U h hf).subset fun _ hx ↦ mem_stalkSupport.mpr hx) n]
  exact congrArg Nat.cast (D.globalSectionsQuotientEquiv k U hc).finrank_eq

/-- The vector-space colength on one chart is the sum of the lengths
of all quotient stalks on the scheme, weighted by the residue degrees. -/
theorem finrank_quotient_eq_finsum_length [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    finrank k (Γ(M, U) ⧸ D.submodule U) =
      ∑ᶠ x : X, (X ↘ Spec (.of k)).residueDegree x *
        (Module.length (X.presheaf.stalk x) (D.quotient.presheaf.stalk x)).toNat := by
  have := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have := D.isFiniteType_quotient U h hf
  have hc : closure D.quotient.stalkSupport ⊆ U.val := by
    rwa [D.quotient.isClosed_stalkSupport.closure_eq]
  exact (D.globalSectionsQuotientEquiv k U hc).finrank_eq.symm.trans
    (finrank_globalSections_eq_finsum_of_finite_support k D.quotient
      ((D.finite_stalkSupport_quotient U h hf).subset fun _ hx ↦ mem_stalkSupport.mpr hx))

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
