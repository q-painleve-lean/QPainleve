/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.RiemannRoch
public import Mathlib.Algebra.Module.LinearMap.Index
import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Index
import QPainleve.Algebra.Module.LinearMap.Index
import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.Restriction

/-! # The diagonal index of a twist on the projective line -/

public section

open CategoryTheory MonoidalCategory LinearMap
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

open FiniteLocallyFreeSheaf.FixedRank

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {k : Type u} [Field k] {n : ℕ}

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "L" => projectiveLine k

variable (E : FiniteLocallyFreeSheaf.FixedRank (projectiveLine k) n) (t : ℤ)
    {U V : (projectiveLine k).Opens}
    {ι W : Type*} [AddCommGroup W] [Module k W]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)]
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)

include hUV hU hV in
/-- For two maps describing extension to the charts, the index is the
Euler characteristic corrected by the two individual cokernels. The
targets may live in different universes. -/
theorem finite_and_index_prod_eq_degree_add_sub
    {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (e : W ≃ₗ[k] Γ(E.obj.obj ⊗ Proj.twistingSheaf 𝒜 t, U ⊓ V))
    (f : W →ₗ[k] A) (g : W →ₗ[k] B)
    (hf : ∀ w, f w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear (E.obj.obj ⊗ Proj.twistingSheaf 𝒜 t)
        (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hg : ∀ w, g w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear (E.obj.obj ⊗ Proj.twistingSheaf 𝒜 t)
        (homOfLE (inf_le_right : U ⊓ V ≤ V))))
    [Module.Finite k (A ⧸ range f)] [Module.Finite k (B ⧸ range g)] :
    Module.Finite k (ker (f.prod g)) ∧ Module.Finite k ((A × B) ⧸ range (f.prod g)) ∧
    (f.prod g).index = vectorBundleDegree k E + (n : ℤ) * (t + 1) -
      Module.finrank k (A ⧸ range f) - Module.finrank k (B ⧸ range g) := by
  let N : InvertibleSheaf L := ObjectProperty.FullSubcategory.mk
    (Proj.twistingSheaf 𝒜 t) inferInstance
  have : Nonempty (U ⊓ V : (projectiveLine k).Opens) := by
    by_contra hempty
    have hd : Disjoint U V := TopologicalSpace.Opens.coe_disjoint.mp
      (Set.disjoint_left.mpr fun x hx hy ↦ hempty ⟨⟨x, hx, hy⟩⟩)
    have ha := hU.sup_of_disjoint hV hd
    rw [hUV] at ha
    have : IsAffine (⊤ : (projectiveLine k).Opens).toScheme := ha
    exact Scheme.IsCurveOver.not_isAffine k L (IsAffine.of_isIso (projectiveLine k).topIso.inv)
  have hi := (E.twist N).obj.presheaf_map_injective (U ⊓ V).leTop
  rw [twist_obj_obj] at hi
  let T := E.obj.obj ⊗ Proj.twistingSheaf 𝒜 t
  have h₀ := subsingleton_cohomologyOn_succ_of_isAffineOpen T hU 0
  have h₁ := subsingleton_cohomologyOn_succ_of_isAffineOpen T hV 0
  have hδ := mayerVietorisBoundaryLinear_surjective T U V hUV h₀ h₁
  have := finite_cohomology_of_isProper k T 0
  have := finite_cohomology_of_isProper k T 1
  have hc := (finite_cokernel_prod_iff_of_finite_cohomologyOne hUV e hf hg hδ).mpr
    ⟨inferInstance, inferInstance⟩
  refine ⟨Module.Finite.equiv (cohomologyZeroEquivKerProd hUV e hf hg hi), hc, ?_⟩
  rw [index_prod_eq_finrank_cohomology_sub_of_cokernels hUV e hf hg hi hδ,
    finrank_cohomology_tensor_sub]

variable (a : ∀ i, W →ₗ[k] P i) (p : ι → Prop)

local notation "D" => LinearMap.pi a
local notation "F" => LinearMap.pi fun i : Subtype p ↦ a (Subtype.val i)
local notation "G" => LinearMap.pi fun i : {i // ¬p i} ↦ a (Subtype.val i)

include hUV hU hV in
/-- The index for a twist with finite obstructions at each end. At twist
minus one and with approximation at both ends it equals the degree of the
original bundle. No separation of supports or splitting type is assumed. -/
theorem finite_and_index_pi_eq_degree_add_sub
    (e : W ≃ₗ[k] Γ(E.obj.obj ⊗ Proj.twistingSheaf 𝒜 t, U ⊓ V))
    (hu : ∀ w, (∀ i, p i → a i w = 0) ↔ e w ∈ range
      (sectionsRestrictionLinear (E.obj.obj ⊗ Proj.twistingSheaf 𝒜 t)
        (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hv : ∀ w, (∀ i, ¬p i → a i w = 0) ↔ e w ∈ range
      (sectionsRestrictionLinear (E.obj.obj ⊗ Proj.twistingSheaf 𝒜 t)
        (homOfLE (inf_le_right : U ⊓ V ≤ V))))
    [Module.Finite k ((∀ i : Subtype p, P i.val) ⧸ LinearMap.range F)]
    [Module.Finite k ((∀ i : {i // ¬p i}, P i.val) ⧸ LinearMap.range G)] :
    Module.Finite k (ker D) ∧ Module.Finite k ((∀ i, P i) ⧸ LinearMap.range D) ∧
    (D).index = vectorBundleDegree k E + (n : ℤ) * (t + 1) -
      Module.finrank k ((∀ i : Subtype p, P i.val) ⧸ LinearMap.range F) -
      Module.finrank k ((∀ i : {i // ¬p i}, P i.val) ⧸ LinearMap.range G) := by
  obtain ⟨hk, hc, h⟩ := finite_and_index_prod_eq_degree_add_sub E t hUV hU hV e F G
    (fun w ↦ by rw [← hu]; simp [funext_iff]) (fun w ↦ by rw [← hv]; simp [funext_iff])
  obtain ⟨hfin, hidx⟩ := LinearMap.finite_iff_and_index_pi_of_partition p a
  exact ⟨(hfin.mpr ⟨hk, hc⟩).1, (hfin.mpr ⟨hk, hc⟩).2, hidx.trans h⟩

end TauCeti.AlgebraicGeometry.projectiveLine
