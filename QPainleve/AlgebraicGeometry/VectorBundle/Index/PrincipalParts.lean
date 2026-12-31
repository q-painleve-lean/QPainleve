/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import Mathlib.Algebra.Module.LinearMap.Index
import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Index
import QPainleve.Algebra.Module.LinearMap.Index
import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.Restriction
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! # Principal parts and the index of a vector bundle on a proper integral scheme -/

public section

open CategoryTheory LinearMap
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {n : ℕ} (E : FixedRank X n) {U V : X.Opens}
    {ι W : Type*} [AddCommGroup W] [Module k W]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)]
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)

include hUV hU hV in
private theorem nonempty_inf_of_isCurveOver [X.IsCurveOver k] :
    Nonempty (U ⊓ V : X.Opens) := by
  by_contra hempty
  have hd : Disjoint U V := TopologicalSpace.Opens.coe_disjoint.mp
    (Set.disjoint_left.mpr fun x hx hy ↦ hempty ⟨⟨x, hx, hy⟩⟩)
  have ha := hU.sup_of_disjoint hV hd
  rw [hUV] at ha
  have : IsAffine (⊤ : X.Opens).toScheme := ha
  exact Scheme.IsCurveOver.not_isAffine k X (IsAffine.of_isIso X.topIso.inv)

section

variable {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (e : W ≃ₗ[k] Γ(E.obj.obj, U ⊓ V))
    (f : W →ₗ[k] A) (g : W →ₗ[k] B)
    (hf : ∀ w, f w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear E.obj.obj
        (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hg : ∀ w, g w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear E.obj.obj
        (homOfLE (inf_le_right : U ⊓ V ≤ V))))
    [Module.Finite k (A ⧸ range f)] [Module.Finite k (B ⧸ range g)]

include hUV hU hV hf hg

/-- On a proper integral scheme, two maps testing extension to affine opens
give the truncated Euler characteristic corrected by the two individual
cokernels. Their targets may live in different universes. -/
theorem finite_and_index_prod_eq_degree_add_sub_of_isProper
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [Nonempty (U ⊓ V : X.Opens)] :
    Module.Finite k (ker (f.prod g)) ∧ Module.Finite k ((A × B) ⧸ range (f.prod g)) ∧
    (f.prod g).index = vectorBundleDegree k E +
      (n : ℤ) * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 -
      Module.finrank k (A ⧸ range f) - Module.finrank k (B ⧸ range g) := by
  have hi := E.obj.presheaf_map_injective (U ⊓ V).leTop
  let T := E.obj.obj
  have h₀ := subsingleton_cohomologyOn_succ_of_isAffineOpen T hU 0
  have h₁ := subsingleton_cohomologyOn_succ_of_isAffineOpen T hV 0
  have hδ := mayerVietorisBoundaryLinear_surjective T U V hUV h₀ h₁
  have := finite_cohomology_of_isProper k T 0
  have := finite_cohomology_of_isProper k T 1
  have hc := (finite_cokernel_prod_iff_of_finite_cohomologyOne hUV e hf hg hδ).mpr
    ⟨inferInstance, inferInstance⟩
  refine ⟨Module.Finite.equiv (cohomologyZeroEquivKerProd hUV e hf hg hi), hc, ?_⟩
  rw [index_prod_eq_finrank_cohomology_sub_of_cokernels hUV e hf hg hi hδ,
    vectorBundleDegree_def, sub_add_cancel, eulerCharBelow_two]

/-- On a curve a two-affine cover automatically has nonempty overlap. -/
theorem finite_and_index_prod_eq_degree_add_sub [X.IsCurveOver k] :
    Module.Finite k (ker (f.prod g)) ∧ Module.Finite k ((A × B) ⧸ range (f.prod g)) ∧
    (f.prod g).index = vectorBundleDegree k E +
      (n : ℤ) * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 -
      Module.finrank k (A ⧸ range f) - Module.finrank k (B ⧸ range g) := by
  have := nonempty_inf_of_isCurveOver (k := k) hUV hU hV
  exact E.finite_and_index_prod_eq_degree_add_sub_of_isProper hUV hU hV e f g hf hg

end

variable (a : ∀ i, W →ₗ[k] P i) (p : ι → Prop)

local notation "D" => LinearMap.pi a
local notation "F" => LinearMap.pi fun i : Subtype p ↦ a (Subtype.val i)
local notation "G" => LinearMap.pi fun i : {i // ¬p i} ↦ a (Subtype.val i)

variable (e : W ≃ₗ[k] Γ(E.obj.obj, U ⊓ V))
    (hu : ∀ w, (∀ i, p i → a i w = 0) ↔ e w ∈ range
      (sectionsRestrictionLinear E.obj.obj
        (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hv : ∀ w, (∀ i, ¬p i → a i w = 0) ↔ e w ∈ range
      (sectionsRestrictionLinear E.obj.obj
        (homOfLE (inf_le_right : U ⊓ V ≤ V))))

include hUV hU hV hu hv

/-- Grouping principal parts by the two charts gives the same correction
by the dimensions of the two individual cokernels. -/
theorem finite_and_index_pi_eq_degree_add_sub_of_isProper
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [Nonempty (U ⊓ V : X.Opens)]
    [Module.Finite k ((∀ i : Subtype p, P i.val) ⧸ LinearMap.range F)]
    [Module.Finite k ((∀ i : {i // ¬p i}, P i.val) ⧸ LinearMap.range G)] :
    Module.Finite k (ker D) ∧ Module.Finite k ((∀ i, P i) ⧸ LinearMap.range D) ∧
    (D).index = vectorBundleDegree k E +
      (n : ℤ) * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 -
      Module.finrank k ((∀ i : Subtype p, P i.val) ⧸ LinearMap.range F) -
      Module.finrank k ((∀ i : {i // ¬p i}, P i.val) ⧸ LinearMap.range G) := by
  obtain ⟨hk, hc, h⟩ := finite_and_index_prod_eq_degree_add_sub_of_isProper E hUV hU hV
    e F G
    (fun w ↦ by rw [← hu]; simp [funext_iff]) (fun w ↦ by rw [← hv]; simp [funext_iff])
  obtain ⟨hfin, hidx⟩ := LinearMap.finite_iff_and_index_pi_of_partition p a
  exact ⟨(hfin.mpr ⟨hk, hc⟩).1, (hfin.mpr ⟨hk, hc⟩).2, hidx.trans h⟩

/-- The grouped index formula on a curve needs no overlap hypothesis. -/
theorem finite_and_index_pi_eq_degree_add_sub [X.IsCurveOver k]
    [Module.Finite k ((∀ i : Subtype p, P i.val) ⧸ LinearMap.range F)]
    [Module.Finite k ((∀ i : {i // ¬p i}, P i.val) ⧸ LinearMap.range G)] :
    Module.Finite k (ker D) ∧ Module.Finite k ((∀ i, P i) ⧸ LinearMap.range D) ∧
    (D).index = vectorBundleDegree k E +
      (n : ℤ) * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 -
      Module.finrank k ((∀ i : Subtype p, P i.val) ⧸ LinearMap.range F) -
      Module.finrank k ((∀ i : {i // ¬p i}, P i.val) ⧸ LinearMap.range G) := by
  have := nonempty_inf_of_isCurveOver (k := k) hUV hU hV
  exact E.finite_and_index_pi_eq_degree_add_sub_of_isProper hUV hU hV a p e hu hv

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
