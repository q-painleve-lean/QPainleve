/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Basic
import QPainleve.AlgebraicGeometry.Cohomology.Free
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalGeneration

/-! # Vanishing for high twists on the relative projective line

The degree bound comes from one quotient of a finite sum of equal twists.
On a two-affine cover only the map on the overlap needs to be surjective,
so the bound survives modifications at the two ends of the projective line.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)

/-- A morphism surjective on sections over the common torus induces a
surjection on first cohomology. The target need only be quasi-coherent. -/
theorem cohomologyMapLinear_one_surjective_of_surjective_app_inf
    {M N : (P).Modules} [N.IsQuasicoherent] (f : M ⟶ N)
    (hf : Function.Surjective (f.app (D(0) ⊓ D(1)))) :
    Function.Surjective (cohomologyMapLinear f 1) :=
  AlgebraicGeometry.Scheme.Modules.cohomologyMapLinear_one_surjective_of_surjective_app_inf
    f (basicOpen_coord_sup_eq_top R)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen N (isAffineOpen_basicOpen_coord R 0) 0)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen N (isAffineOpen_basicOpen_coord R 1) 0) hf

/-- The cohomology of a twisted sum of twists in terms of the
cohomology of a single line of the combined degree. -/
theorem nonempty_linearEquiv_cohomology_free_tensor_twistingSheaf_tensor
    (I : Type u) [Finite I] (a n : ℤ) (q : ℕ) :
    Nonempty (Cohomology (((SheafOfModules.free I : (P).Modules) ⊗ 𝒪(a)) ⊗ 𝒪(n)) q ≃ₗ[R]
      (I → Cohomology (𝒪(a + n)) q)) := by
  let L : (P).Modules := SheafOfModules.free I
  let e : Iso (C := (P).Modules) ((L ⊗ 𝒪(a)) ⊗ 𝒪(n)) (𝒪(a + n) ⊗ L) :=
    α_ _ _ _ ≪≫ whiskerLeftIso L
      (Proj.twistingSheaf.tensorObjIso (coord R) (coord_mem R)
        (iSup_basicOpen_coord_eq_top R) a n) ≪≫ β_ _ _
  obtain ⟨t⟩ := nonempty_linearEquiv_cohomology_tensor_free R (𝒪(a + n)) I q
  exact ⟨(cohomologyBaseLinearEquivOfIso R e q).trans t⟩

/-- A quotient of a finite sum of copies of `𝒪(a)` has no first
cohomology after twisting by `n` whenever `a + n ≥ -1`. -/
theorem subsingleton_cohomology_one_tensor_twistingSheaf_of_epi
    {M : (P).Modules} [M.IsQuasicoherent] {I : Type u} [Finite I]
    {a n : ℤ} (p : ((SheafOfModules.free I : (P).Modules) ⊗ 𝒪(a) : (P).Modules) ⟶ M)
    [Epi p] (h : -1 ≤ a + n) : Subsingleton (Cohomology (M ⊗ 𝒪(n)) 1) := by
  have hL : Subsingleton (Cohomology (𝒪(a + n)) 1) :=
    (Pi.basisFun R (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by rw [Fintype.card_fin]; omega) zero_lt_one
  obtain ⟨t⟩ := nonempty_linearEquiv_cohomology_free_tensor_twistingSheaf_tensor R I a n 1
  have := t.injective.subsingleton
  have : Epi (p ▷ 𝒪(n)) := (tensorRight _).map_epi p
  have hD := (isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1)
  exact (cohomologyMapLinear_one_surjective_of_surjective_app_inf R (p ▷ 𝒪(n))
    ((p ▷ 𝒪(n)).app_surjective_of_epi_of_isAffineOpen _ hD)).subsingleton

/-- A single lower bound for vanishing works for all higher twists over
an arbitrary coefficient ring. -/
theorem exists_subsingleton_cohomology_one_tensor_twistingSheaf
    (M : (P).Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ n₀ : ℤ, ∀ n ≥ n₀, Subsingleton (Cohomology (M ⊗ 𝒪(n)) 1) := by
  obtain ⟨r, I, _, p, _⟩ := (Proj.eventually_exists_epi_free_tensor_twistingSheaf
    (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R) M).exists
  exact ⟨r - 1, fun _ hn ↦ subsingleton_cohomology_one_tensor_twistingSheaf_of_epi
    R p (by omega)⟩

end TauCeti.AlgebraicGeometry.projectiveLine
