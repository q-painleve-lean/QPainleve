/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Higher.Fiber
public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Cohomology
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Support
public import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField

/-! # Higher direct images of exceptional quotients -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

open CategoryTheory.MonoidalCategory TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {p : X}

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)
local notation "Y" => blowup Iₚ
local notation "π" => blowupToBase Iₚ
local notation "E" => comap Iₚ π

/-- The restriction quotient lies over the blowup center. -/
theorem closure_stalkSupport_tensor_exceptional_subset_fiber (hp : IsClosed ({p} : Set X))
    (M : InvertibleSheaf Y) :
    closure (M.obj ⊗ (E).pushforwardSubscheme).stalkSupport ⊆ (π) ⁻¹' {p} := by
  rw [stalkSupport_tensor_pushforwardSubscheme, (E).support.isClosed.closure_eq, support_comap]
  have hs : ((Iₚ).support : Set X) = {p} := by
    rw [ker_fromSpecResidueField_eq_vanishingIdeal, coe_support_vanishingIdeal,
      Closeds.coe_mk, hp.closure_eq]
  exact Set.preimage_mono hs.le

/-- For a closed point of local dimension two with regular local ring,
vanishing in degree `q` of the corresponding projective-line cohomology
gives vanishing in degree `q` of the direct image of the Cartier quotient. -/
theorem isZero_higherDirectImage_pointBlowup_exceptional_quotient_of_subsingleton
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a : LineBundleClass X) (m : ℤ) (M : InvertibleSheaf Y)
    (hM : LineBundleClass.mk M = LineBundleClass.pullback π a * (Iₚ).blowupExceptionalClass ^ m)
    (q : ℕ) (hq : Subsingleton (Cohomology (Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule (X.residueField p)
        (Fin 2 → X.residueField p)) (-m)) q)) :
    IsZero (((π).higherDirectImage q).obj (M.obj ⊗ (E).pushforwardSubscheme)) := by
  obtain ⟨e⟩ := nonempty_cohomologyAddEquiv_pointBlowup_exceptional_quotient hp hdim a m M hM q
  exact (π).isZero_higherDirectImage_of_closure_stalkSupport_subset_fiber _
    (closure_stalkSupport_tensor_exceptional_subset_fiber hp M) q
    (Function.Injective.subsingleton e.injective)

end AlgebraicGeometry.Scheme.IdealSheafData
