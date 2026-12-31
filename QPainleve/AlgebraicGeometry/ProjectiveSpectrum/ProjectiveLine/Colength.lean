/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Index.Modification
public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Twist
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.RiemannRoch
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Regular

/-! # The loss of diagonal index on the projective line

The extension tests use the bundle before the degree-one twist. If
`B` is the saturation of the generic span and `D` its modification,
the bundles used to measure degrees are `B(1)` and `D(1)`. Thus the
index is `χ(D) = deg D(1) = deg B(1) - dim (B/D)`, including when the
generic span has rank zero or full rank.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

open FiniteLocallyFreeSheaf

universe u

attribute [local instance 50] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

variable {k : Type u} [Field k]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "N" => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf 𝒜 1) inferInstance : InvertibleSheaf (projectiveLine k))
local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine k) k)

variable {E : FiniteLocallyFreeSheaf (projectiveLine k)}
    (L : Submodule (projectiveLine k).functionField ((genericFiber (projectiveLine k)).obj E).obj)
    {U V : (projectiveLine k).Opens} [Nonempty (U ⊓ V : (projectiveLine k).Opens)]
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (T : Submodule Γ(projectiveLine k, U ⊓ V) Γ(E.obj, U ⊓ V))
    {W P Q : Type*} [AddCommGroup W] [Module k W] [AddCommGroup P] [Module k P]
    [AddCommGroup Q] [Module k Q] (e : W ≃ₗ[k] T)
    {f : W →ₗ[k] P} {g : W →ₗ[k] Q}
    (hf : ∀ w, f w = 0 ↔ (e w).val ∈ LinearMap.range
      (sectionsRestrictionLinear E.obj (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hg : ∀ w, g w = 0 ↔ (e w).val ∈ LinearMap.range
      (sectionsRestrictionLinear E.obj (homOfLE (inf_le_right : U ⊓ V ≤ V))))
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    (hT : Submodule.span (projectiveLine k).functionField
      (E.sectionsToGenericFiber (U ⊓ V) '' T) = L)

local notation "B" => E.saturatedSubbundle L hX

include hUV hU hV hf hg sf sg hT

/-- Each principal parts map is required to be onto separately. The
diagonal has finite defects, and its index is the degree of the twisted
saturation minus the colength on the overlap. -/
theorem finite_and_index_prod_eq_degree_sub_finrank :
    let S := T.comap ((E.saturatedSubbundleι L hX).hom.appₗ (U ⊓ V))
    Module.Finite k (LinearMap.ker (f.prod g)) ∧
    Module.Finite k ((P × Q) ⧸ LinearMap.range (f.prod g)) ∧
    Module.Finite k (Γ((B).obj, U ⊓ V) ⧸ S) ∧
    (f.prod g).index = degree k (((N) ⊙ₗ E).saturatedSubbundle
      (LinearMap.range ((genericFiber (projectiveLine k)).map
        ((N) ⊴ₗ E.saturatedSubbundleι L hX)).hom.hom) hX) -
      Module.finrank k (Γ((B).obj, U ⊓ V) ⧸ S) := by
  have h := finite_and_index_prod_eq_eulerCharBelow_sub_finrank
    hX L hUV hU hV T e hf hg sf sg hT
  rw [eulerCharBelow_eq_degree_twist_one, degree_actionObj k hX, rank_saturatedSubbundle] at h
  rw [degree_saturatedSubbundle_range_actionHomRight]
  exact h

/-- Equality in the degree bound holds exactly for the full inverse
image of the generic span on the overlap. -/
theorem index_prod_le_degree_and_eq_iff :
    let d := degree k (((N) ⊙ₗ E).saturatedSubbundle
      (LinearMap.range ((genericFiber (projectiveLine k)).map
        ((N) ⊴ₗ E.saturatedSubbundleι L hX)).hom.hom) hX)
    (f.prod g).index ≤ d ∧ ((f.prod g).index = d ↔
      T = LinearMap.range ((E.saturatedSubbundleι L hX).hom.appₗ (U ⊓ V))) := by
  intro d
  obtain ⟨-, -, hfin, hi⟩ :=
    finite_and_index_prod_eq_degree_sub_finrank L hUV hU hV T e hf hg sf sg hT
  have ht := (le_range_appₗ_saturatedSubbundleι_iff hX L T).mpr hT.le
  rw [hi, sub_eq_self, Nat.cast_eq_zero, Module.finrank_eq_zero_iff_of_free,
    Submodule.Quotient.subsingleton_iff, ← LinearMap.range_le_iff_comap]
  exact ⟨sub_le_self _ (Int.natCast_nonneg _), ⟨le_antisymm ht, Eq.ge⟩⟩

end TauCeti.AlgebraicGeometry.projectiveLine
