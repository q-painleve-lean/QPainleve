/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

/-! # Coordinate sections as local frames of the hyperplane bundle -/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u v

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type (max u v)) (I : Type v) [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R

private theorem variable_cover :
    ⨆ i : I, basicOpen 𝒜 (MvPolynomial.X i) = ⊤ :=
  iSup_basicOpen_eq_top 𝒜 MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X I R).le

/-- Multiplication identifies the tensor product of two twists with the twist by the sum. -/
def polynomialTwistingSheafTensorIso (m n : ℤ) :
    twistingSheaf 𝒜 m ⊗ twistingSheaf 𝒜 n ≅ twistingSheaf 𝒜 (m + n) :=
  twistingSheaf.tensorObjIso MvPolynomial.X (MvPolynomial.X_mem_homogeneousSubmodule (R := R))
    (variable_cover R I) m n

@[simp]
theorem polynomialTwistingSheafTensorIso_hom_app_tmulRight (m n : ℤ)
    (U : (Proj 𝒜).Opens) (s : Γ(twistingSheaf 𝒜 m, U)) (t : Γ(twistingSheaf 𝒜 n, U)) :
    (polynomialTwistingSheafTensorIso R I m n).hom.app U
      (Scheme.Modules.tmulRight (twistingSheaf 𝒜 m) t s) = twistingSheaf.mul 𝒜 U m n s t :=
  twistingSheaf.tensorObjIso_hom_app_tmulRight _ _ _ m n U s t

@[simp]
theorem polynomialTwistingSheafTensorIso_inv_app_mul (m n : ℤ)
    (U : (Proj 𝒜).Opens) (s : Γ(twistingSheaf 𝒜 m, U)) (t : Γ(twistingSheaf 𝒜 n, U)) :
    (polynomialTwistingSheafTensorIso R I m n).inv.app U (twistingSheaf.mul 𝒜 U m n s t) =
      Scheme.Modules.tmulRight (twistingSheaf 𝒜 m) t s := by
  rw [← polynomialTwistingSheafTensorIso_hom_app_tmulRight R I m n U s t]
  exact Iso.modules_hom_inv_id_app_apply _ _ _

-- The general invertibility and nonvanishing theorems use an index type
-- in the same universe as the graded ring.
local notation "coord" => fun i : ULift I ↦ (MvPolynomial.X i.down : MvPolynomial I R)

private theorem lifted_variable_cover :
    ⨆ i : ULift.{u} I, basicOpen 𝒜 (MvPolynomial.X i.down) = ⊤ := by
  simpa only [iSup_ulift] using variable_cover R I

/-- All polynomial twists are invertible, including when the variables are
indexed in a smaller universe than the coefficient ring. -/
theorem isInvertible_polynomialTwistingSheaf (n : ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) (twistingSheaf 𝒜 n) :=
  isInvertible_twistingSheaf_of_iSup_eq_top coord
    (fun i ↦ MvPolynomial.X_mem_homogeneousSubmodule (R := R) i.down)
    (lifted_variable_cover R I) n

open Scheme.Modules

/-- The section of the hyperplane bundle given by the i-th homogeneous coordinate. -/
def polynomialCoordinate (i : I) : 𝟙_ (Proj 𝒜).Modules ⟶ twistingSheaf 𝒜 1 :=
  (twistingSheaf 𝒜 1).unitHomEquivTop.symm
    (toTwistingSheaf 𝒜 (j := 1) rfl ⊤
      ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule (R := R) i⟩)

@[simp]
theorem unitHomEquivTop_polynomialCoordinate (i : I) :
    (twistingSheaf 𝒜 1).unitHomEquivTop (polynomialCoordinate R I i) =
      toTwistingSheaf 𝒜 (j := 1) rfl ⊤
        ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule (R := R) i⟩ := by
  rw [polynomialCoordinate, Equiv.apply_symm_apply]

/-- A homogeneous coordinate gives a frame exactly on its standard chart. -/
theorem isIso_linearStalkFunctor_map_polynomialCoordinate_iff (i : I) (x : Proj 𝒜) :
    IsIso ((linearStalkFunctor x).map (polynomialCoordinate R I i)) ↔
      x ∈ basicOpen 𝒜 (MvPolynomial.X i) := by
  let := isInvertible_polynomialTwistingSheaf R I 1
  rw [isIso_linearStalkFunctor_map_iff_mem_nonvanishingLocus,
    unitHomEquivTop_polynomialCoordinate]
  exact (twistingSheaf.nonvanishingLocus_toTwistingSheaf coord
    (fun j ↦ MvPolynomial.X_mem_homogeneousSubmodule (R := R) j.down) (lifted_variable_cover R I) 1
    ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule (R := R) i⟩).symm ▸ Iff.rfl

/-- The hyperplane bundle has a generating family indexed by the set of coordinates. -/
theorem exists_generatingSections_polynomialTwistingSheaf_one :
    ∃ s : I → (𝟙_ (Proj 𝒜).Modules ⟶ twistingSheaf 𝒜 1),
      ∀ x : Proj 𝒜, ∃ i, IsIso ((linearStalkFunctor x).map (s i)) := by
  refine ⟨polynomialCoordinate R I, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((variable_cover R I).ge (show x ∈ ⊤ from trivial))
  exact ⟨i, (isIso_linearStalkFunctor_map_polynomialCoordinate_iff R I i x).mpr hi⟩

end AlgebraicGeometry.Proj
