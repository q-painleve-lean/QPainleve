/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Cohomology
public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Support
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Fiber
public import QPainleve.AlgebraicGeometry.Cohomology.ProjectiveSpace.Acyclic

/-! # Derived direct image of the exceptional filtration -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

open DerivedCategory CategoryTheory.Pretriangulated

universe u v w

open CategoryTheory.MonoidalCategory TopologicalSpace

open AlgebraicGeometry.Scheme.IdealSheafData

namespace QPainleve

variable {X : Scheme.{u}} {p : X}

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)
local notation "Y" => blowup Iₚ
local notation "π" => blowupToBase Iₚ
local notation "E" => comap Iₚ π
variable [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} (X.fromSpecResidueField p).ker.blowup.Modules]

local notation "Rπ" => (Scheme.Hom.totalDirectImage π)
local notation "S" => (singleFunctor (Scheme.Modules Y) 0)

/-- The restriction quotient for an integral exceptional twist has zero derived
direct image exactly at the first positive twist. -/
theorem isZero_totalDirectImage_pointBlowup_exceptional_quotient_iff
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a : LineBundleClass X) (m : ℤ) (M : InvertibleSheaf Y)
    (hM : LineBundleClass.mk M = LineBundleClass.pullback π a * (Iₚ).blowupExceptionalClass ^ m) :
    IsZero ((Rπ).obj ((S).obj (M.obj ⊗ (E).pushforwardSubscheme))) ↔ m = 1 := by
  rw [(π).isZero_totalDirectImage_iff_of_closure_stalkSupport_subset_fiber _
    (closure_stalkSupport_tensor_exceptional_subset_fiber hp M.obj)]
  let b := Pi.basisFun (X.residueField p) (Fin 2)
  refine Iff.trans ?_ ((b.forall_subsingleton_cohomology_twistingSheaf_iff (-m)).trans ?_)
  · refine forall_congr' fun q ↦ ?_
    obtain ⟨e⟩ := nonempty_cohomologyAddEquiv_pointBlowup_exceptional_quotient hp hdim a m M hM q
    exact e.toEquiv.subsingleton_congr
  · rw [Fintype.card_fin]
    omega

/-- After derived direct image the inclusion from the previous exceptional
twist is invertible exactly at the step from zero to one. -/
theorem isIso_totalDirectImage_map_tensor_exceptional_ideal_iff
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a : LineBundleClass X) (m : ℤ) (M : InvertibleSheaf Y)
    (hM : LineBundleClass.mk M = LineBundleClass.pullback π a * (Iₚ).blowupExceptionalClass ^ m) :
    IsIso ((Rπ).map ((S).map (M.obj ◁ (E).sheafι))) ↔ m = 1 := by
  have h := (E).shortExact_tensor_toPushforwardSubscheme M.obj
  have hd := (Rπ).map_distinguished _ h.singleTriangle_distinguished
  exact (Triangle.isZero₃_iff_isIso₁ _ hd).symm.trans
    (isZero_totalDirectImage_pointBlowup_exceptional_quotient_iff hp hdim a m M hM)

end QPainleve
