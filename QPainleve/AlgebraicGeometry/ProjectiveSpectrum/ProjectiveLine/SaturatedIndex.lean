/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Index.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Regular

/-! # Index of restricted principal parts on the projective line

For the two charts the underlying bundle is `E`, while the degree is
measured on `𝒪(1) ⊗ E`. Take the inverse image of a generic subspace on
the overlap. Its two principal parts maps have finite defects, and their
index is the degree of the saturated subbundle of the twisted bundle.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction LinearMap
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

open FiniteLocallyFreeSheaf

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {R : Type u} [Field R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "N" => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf 𝒜 1) inferInstance : InvertibleSheaf (projectiveLine R))
local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine R) R)

variable {E : FiniteLocallyFreeSheaf (projectiveLine R)}
    (L : Submodule (projectiveLine R).functionField
      ((genericFiber (projectiveLine R)).obj E).obj)
    {U V : (projectiveLine R).Opens}
    [Nonempty (U ⊓ V : (projectiveLine R).Opens)] {W P Q : Type*}
    [AddCommGroup W] [Module R W] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q]
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : W ≃ₗ[R] Γ(E.obj, U ⊓ V)) {S : Submodule R W}
    (hS : ∀ w, w ∈ S ↔ E.sectionsToGenericFiber (U ⊓ V) (e w) ∈ L)
    {f : S →ₗ[R] P} {g : S →ₗ[R] Q}
    (hf : ∀ w, f w = 0 ↔ e w.val ∈ LinearMap.range
      (sectionsRestrictionLinear E.obj (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hg : ∀ w, g w = 0 ↔ e w.val ∈ LinearMap.range
      (sectionsRestrictionLinear E.obj (homOfLE (inf_le_right : U ⊓ V ≤ V))))
    (sf : Function.Surjective f) (sg : Function.Surjective g)

include sf sg hUV hU hV hf hg hS in
/-- The diagonal index is the degree of the saturated subbundle after
the degree-one twist. No choice of basis or generator of the generic
line is involved. -/
theorem finite_and_index_prod_eq_degree :
    Module.Finite R (ker (f.prod g)) ∧ Module.Finite R ((P × Q) ⧸ LinearMap.range (f.prod g)) ∧
    (f.prod g).index =
      degree R (((N) ⊙ₗ E).saturatedSubbundle
        (LinearMap.range ((genericFiber (projectiveLine R)).map ((N) ⊴ₗ
          E.saturatedSubbundleι L hX)).hom.hom) hX) := by
  have h := finite_and_index_prod_eq_degree_add hX L hUV hU hV e hS hf hg sf sg (N)
  rw [eulerDegree_twistingSheaf,
    eulerCharBelow_trivial_eq_one_sub_genus_of_surjective R
      (bijective_baseRingToGlobalSections R).surjective, genus_eq_zero] at h
  simpa using h

end TauCeti.AlgebraicGeometry.projectiveLine
