/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Uniform
import QPainleve.AlgebraicGeometry.Cohomology.DegreeZero.FiniteProjective
import QPainleve.AlgebraicGeometry.Cohomology.LongExactSequence
import QPainleve.AlgebraicGeometry.Modules.Flat.Extensions
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange

/-! # Uniform cohomology bounds for modifications on the relative projective line

A degree bound chosen before changing scalars still works for a sheaf
receiving a map from the twist which is surjective on the torus. For
an extension of the twist by a bundle on a finite flat subscheme, global
sections are again finite projective.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Filter

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "π" => (P ↘ Spec (CommRingCat.of R))
local notation "𝒪'(" A "," n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) n
local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)

/-- After the twist bound for a finite type sheaf, one may both change
the coefficient ring and enlarge the twist at the two ends. Surjectivity
on sections over the torus suffices for the first cohomology to vanish. -/
theorem eventually_subsingleton_cohomology_one_of_surjective_app_inf
    (E : (P).Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    ∀ᶠ n : ℤ in atTop, ∀ (S : Type u) [CommRing S] [Algebra R S]
      (M : (projectiveLine S).Modules) [M.IsQuasicoherent]
      (f : (((Scheme.Modules.pullback (baseChangeProjection R S)).obj E ⊗ 𝒪'(S,n)) :
        (projectiveLine S).Modules) ⟶ M),
      Function.Surjective (f.app (D(S,0) ⊓ D(S,1))) → Subsingleton (Cohomology M 1) := by
  obtain ⟨n₀, hn₀⟩ := exists_subsingleton_cohomology_one_tensor_twistingSheaf R E
  filter_upwards [eventually_ge_atTop n₀] with n hn
  intro S _ _ M _ f hf
  have := (subsingleton_cohomology_congr (pullbackTensorTwistingSheafIso R S E n) 1).mp
    (subsingleton_cohomology_one_pullback_baseChangeProjection R _ (hn₀ n hn) S)
  exact (cohomologyMapLinear_one_surjective_of_surjective_app_inf S f hf).subsingleton

/-- For all sufficiently large integers `n`, every extension of `E(n)` by a bundle
on a finite flat scheme of finite presentation over the base has finite
projective sections and vanishing first cohomology. Formation of sections
commutes with every change of coefficients. -/
theorem eventually_finite_projective_cohomology_zero_and_baseChange_of_finite_flat_quotient
    (E : FiniteLocallyFreeSheaf P) :
    ∀ᶠ n : ℤ in atTop, ∀ {Z : Scheme.{u}} (j : Z ⟶ P) [IsFinite (j ≫ π)] [Flat (j ≫ π)]
      [LocallyOfFinitePresentation (j ≫ π)] (L : FiniteLocallyFreeSheaf Z)
      {M : (P).Modules}
      (i : (E.obj ⊗ 𝒪(n) : (P).Modules) ⟶ M) (p : M ⟶ (pushforward j).obj L.obj)
      (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact →
      Module.Finite R (Cohomology M 0) ∧ Module.Projective R (Cohomology M 0) ∧
        Subsingleton (Cohomology M 1) ∧ ∀ (S : Type u) [CommRing S] [Algebra R S],
          Function.Bijective (cohomologyBaseChange (isPullback_baseChangeProjection R S).toCommSq
            M 0) ∧
          Subsingleton (Cohomology
            ((Scheme.Modules.pullback (baseChangeProjection R S)).obj M) 1) := by
  filter_upwards [eventually_finite_projective_cohomology_zero_and_baseChange R E] with n hn
  intro Z j _ _ _ L M i p w hs
  obtain ⟨h₁, h₂, h₃, -⟩ := hn
  have : IsAffineHom j := IsAffineHom.of_comp j π
  obtain ⟨hf, hp⟩ := finite_projective_cohomology_zero_pushforward_of_finite_flat R j L
  have : IsAffine Z := isAffine_of_isAffineHom (j ≫ π)
  have hv := (j.subsingleton_cohomology_pushforward_iff_of_isZeroHigherDirectImage L.obj
    (j.isZero_higherDirectImage_succ_of_isAffineHom L.obj) 1).mpr
      (subsingleton_cohomology_succ_of_isAffine L.obj 0)
  have hfin := hs.finite_cohomology R 0 h₃
  have hproj := hs.projective_cohomology_zero R h₃
  have hM : Subsingleton (Cohomology M 1) := subsingleton_cohomology_X₂ hs 1 h₃ hv
  have : M.IsQuasicoherent :=
    (isQuasicoherent P).prop_X₂_of_shortExact hs inferInstance inferInstance
  have hQ : ((pushforward j).obj L.obj).IsFlatOver π :=
    IsFlatOver.pushforward (isFlatOver_of_isFiniteLocallyFree (j ≫ π) L.property)
  have hflat : M.IsFlatOver π := (hs.isFlatOver_X₂_iff_of_isFlatOver_X₃ hQ).mpr
    (isFlatOver_of_isFiniteLocallyFree π
      (isFiniteLocallyFree_tensor_twistingSheaf R E.property _))
  exact ⟨hfin, hproj, hM, fun S _ _ ↦
    ⟨(flat_and_bijective_cohomologyBaseChange_zero R M hflat hM).2 S,
      subsingleton_cohomology_one_pullback_baseChangeProjection R M hM S⟩⟩

end TauCeti.AlgebraicGeometry.projectiveLine
