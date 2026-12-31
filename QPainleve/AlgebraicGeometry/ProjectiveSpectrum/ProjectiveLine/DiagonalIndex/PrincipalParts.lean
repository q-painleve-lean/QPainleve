/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.RiemannRoch
public import Mathlib.Algebra.Module.LinearMap.Index
import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Index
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
  let N : InvertibleSheaf L := ObjectProperty.FullSubcategory.mk
    (Proj.twistingSheaf 𝒜 t) inferInstance
  have : Nonempty (U ⊓ V : (projectiveLine k).Opens) := by
    by_contra hempty
    have hd : Disjoint U V := TopologicalSpace.Opens.coe_disjoint.mp
      (Set.disjoint_left.mpr fun x hx hy ↦ hempty ⟨⟨x, hx, hy⟩⟩)
    have ha := hU.sup_of_disjoint hV hd
    rw [hUV] at ha
    have hdim := ha.topologicalKrullDim_le_zero_of_subset
      (projectiveLine k ↘ Spec (.of k)) isClosed_univ (Set.Subset.refl _)
    rw [(Homeomorph.Set.univ (projectiveLine k)).isHomeomorph.topologicalKrullDim_eq,
      Scheme.IsCurveOver.topologicalKrullDim_eq_one k] at hdim
    exact absurd hdim (by decide)
  have hi := (E.twist N).obj.presheaf_map_injective (U ⊓ V).leTop
  rw [twist_obj_obj] at hi
  let B := E.obj.obj ⊗ Proj.twistingSheaf 𝒜 t
  have h₀ := subsingleton_cohomologyOn_succ_of_isAffineOpen B hU 0
  have h₁ := subsingleton_cohomologyOn_succ_of_isAffineOpen B hV 0
  have hδ := mayerVietorisBoundaryLinear_surjective B U V hUV h₀ h₁
  have := finite_cohomology_of_isProper k B 0
  have := finite_cohomology_of_isProper k B 1
  have hc := (finite_cokernel_pi_iff_of_finite_cohomologyOne hUV e a p hu hv hδ).mpr
    ⟨inferInstance, inferInstance⟩
  refine ⟨Module.Finite.equiv (cohomologyZeroEquivKerPi hUV e a p hu hv hi), hc, ?_⟩
  rw [index_pi_eq_finrank_cohomology_sub_of_partition hUV e a p hu hv hi hδ,
    finrank_cohomology_tensor_sub]

end TauCeti.AlgebraicGeometry.projectiveLine
