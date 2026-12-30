/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Support
import TauCeti.AlgebraicGeometry.Fibers.Composition

/-! # Support of exceptional quotients on the center fiber -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

open CategoryTheory.MonoidalCategory TopologicalSpace

open AlgebraicGeometry.Scheme.IdealSheafData

namespace QPainleve

variable {X : Scheme.{u}} {p : X}

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)
local notation "Y" => blowup Iₚ
local notation "π" => blowupToBase Iₚ
local notation "E" => comap Iₚ π

/-- The restriction quotient lies over the blowup center. -/
theorem closure_stalkSupport_tensor_exceptional_subset_fiber (hp : IsClosed ({p} : Set X))
    (M : (Y).Modules) :
    closure (M ⊗ (E).pushforwardSubscheme).stalkSupport ⊆ (π) ⁻¹' {p} := by
  exact (closure_minimal ((E).stalkSupport_tensor_pushforwardSubscheme_subset M)
    (E).support.isClosed).trans ((π).coe_support_comap_ker_fromSpecResidueField hp).le

end QPainleve
