/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.PrincipalParts.Basic
public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Zero
import TauCeti.LinearAlgebra.Submodule.Prod.Basic

/-! # The correction for failure of approximation within each open -/

public section

open CategoryTheory Function LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u v w

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {U V : X.Opens} {W P Q : Type*}
    [AddCommGroup W] [Module R W] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

variable (hUV : U ⊔ V = ⊤) (e : W ≃ₗ[R] Γ(M, U ⊓ V))
    {f : W →ₗ[R] P} {g : W →ₗ[R] Q}
    (hf : ∀ w, f w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hg : ∀ w, g w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))))

variable (hi : Function.Injective (M.presheaf.map (U ⊓ V).leTop.op))
    (hU : Subsingleton (cohomologyOn M 1 U)) (hV : Subsingleton (cohomologyOn M 1 V))
    (sf : Surjective f) (sg : Surjective g)

include hUV hf hg hi hU hV sf sg in
/-- The diagonal index is the alternating rank of cohomology in degrees
zero and one. Overlap cohomology in positive degrees is unrestricted. -/
theorem finite_iff_and_index_prod_eq_finrank_cohomology_sub :
    (Module.Finite R (ker (f.prod g)) ∧ Module.Finite R ((P × Q) ⧸ range (f.prod g)) ↔
      Module.Finite R (Cohomology M 0) ∧ Module.Finite R (Cohomology M 1)) ∧
    (f.prod g).index =
      (Module.finrank R (Cohomology M 0) : ℤ) - Module.finrank R (Cohomology M 1) := by
  refine ⟨and_congr (Module.Finite.equiv_iff (cohomologyZeroEquivKerProd hUV e hf hg hi)).symm
    (Module.Finite.equiv_iff (cokernelProdEquivCohomologyOne hUV e hf hg hU hV sf sg)), ?_⟩
  rw [index_eq_finrank_sub, ← (cohomologyZeroEquivKerProd hUV e hf hg hi).finrank_eq,
    (cokernelProdEquivCohomologyOne hUV e hf hg hU hV sf sg).finrank_eq]

end

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {U V : X.Opens} {W : Type*} [AddCommGroup W] [Module R W]
    {P Q : Type w} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

variable (hUV : U ⊔ V = ⊤) (e : W ≃ₗ[R] Γ(M, U ⊓ V))
    {f : W →ₗ[R] P} {g : W →ₗ[R] Q}
    (hf : ∀ w, f w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hg : ∀ w, g w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))))

variable (hi : Injective (M.presheaf.map (U ⊓ V).leTop.op))
    (hδ : Surjective (mayerVietorisBoundaryLinear M U V hUV))

include hUV hf hg hδ in
/-- If first cohomology is finite, the simultaneous cokernel is finite
exactly when the two individual cokernels are. -/
theorem finite_cokernel_prod_iff_of_finite_cohomologyOne
    [Module.Finite R (Cohomology M 1)] :
    Module.Finite R ((P × Q) ⧸ range (f.prod g)) ↔
      Module.Finite R (P ⧸ range f) ∧
        Module.Finite R (Q ⧸ range g) := by
  have hs := surjective_cokernelProdToProd f g
  constructor
  · intro h
    have hfg := (Module.Finite.of_surjective _ hs).fg_top
    rw [← Submodule.prod_top, Submodule.fg_prod_iff] at hfg
    exact ⟨⟨hfg.1⟩, ⟨hfg.2⟩⟩
  · rintro ⟨_, _⟩
    exact Module.Finite.of_exact
      (exact_cohomologyOneToCokernelProd_cokernelProdToProd hUV e hf hg hδ) hs

include hUV hf hg hi hδ in
/-- Each failure of approximation contributes its own negative term to
the index. No freeness of the obstruction modules is needed. -/
theorem index_prod_eq_finrank_cohomology_sub_of_cokernels
    [StrongRankCondition R] [HasRankNullity.{w, u} R]
    [Module.Finite R ((P × Q) ⧸ range (f.prod g))] :
    (f.prod g).index =
      (Module.finrank R (Cohomology M 0) : ℤ) - Module.finrank R (Cohomology M 1) -
      Module.finrank R (P ⧸ range f) -
      Module.finrank R (Q ⧸ range g) := by
  have hs := surjective_cokernelProdToProd f g
  have := Module.Finite.of_surjective _ hs
  have hab := (Function.Exact.inl_snd (R := R)
    (M := P ⧸ range f)
    (N := Q ⧸ range g)).finrank_eq_add inl_injective snd_surjective
  have h := (exact_cohomologyOneToCokernelProd_cokernelProdToProd hUV e hf hg hδ).finrank_eq_add
    (injective_cohomologyOneToCokernelProd hUV e hf hg hδ) hs
  rw [index_eq_finrank_sub, ← (cohomologyZeroEquivKerProd hUV e hf hg hi).finrank_eq, h, hab]
  omega

end

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {U V : X.Opens} {ι : Type v} {W : Type*} [AddCommGroup W] [Module R W]
    {P : ι → Type w} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (hUV : U ⊔ V = ⊤) (e : W ≃ₗ[R] Γ(M, U ⊓ V)) (a : ∀ i, W →ₗ[R] P i) (p : ι → Prop)
    (hu : ∀ w, (∀ i, p i → a i w = 0) ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hv : ∀ w, (∀ i, ¬p i → a i w = 0) ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))))

local notation "D" => LinearMap.pi a
local notation "F" => LinearMap.pi fun i : Subtype p ↦ a (Subtype.val i)
local notation "G" => LinearMap.pi fun i : {i // ¬p i} ↦ a (Subtype.val i)

variable (hi : Injective (M.presheaf.map (U ⊓ V).leTop.op))
    (hδ : Surjective (mayerVietorisBoundaryLinear M U V hUV))

include hUV hu hv hδ in
/-- If first cohomology is finite, the simultaneous cokernel is finite
exactly when the two individual cokernels are. -/
theorem finite_cokernel_pi_iff_of_finite_cohomologyOne
    [Module.Finite R (Cohomology M 1)] :
    Module.Finite R ((∀ i, P i) ⧸ range D) ↔
      Module.Finite R ((∀ i : Subtype p, P i.val) ⧸ range F) ∧
        Module.Finite R ((∀ i : {i // ¬p i}, P i.val) ⧸ range G) := by
  classical
  rw [Module.Finite.equiv_iff (quotientRangePiEquivSubtypeProd a p)]
  exact finite_cokernel_prod_iff_of_finite_cohomologyOne (f := F) (g := G) hUV e
    (fun w ↦ by rw [← hu]; simp [funext_iff]) (fun w ↦ by rw [← hv]; simp [funext_iff]) hδ

include hUV hu hv hi hδ in
/-- Each failure of approximation contributes its own negative term to
the index. No freeness of the obstruction modules is needed. -/
theorem index_pi_eq_finrank_cohomology_sub_of_partition
    [StrongRankCondition R] [HasRankNullity.{max v w, u} R]
    [Module.Finite R ((∀ i, P i) ⧸ range D)] :
    (D).index =
      (Module.finrank R (Cohomology M 0) : ℤ) - Module.finrank R (Cohomology M 1) -
      Module.finrank R ((∀ i : Subtype p, P i.val) ⧸ range F) -
      Module.finrank R ((∀ i : {i // ¬p i}, P i.val) ⧸ range G) := by
  classical
  let E := quotientRangePiEquivSubtypeProd a p
  have := (Module.Finite.equiv_iff E).mp inferInstance
  have hf : ∀ w, (F) w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))) :=
    fun w ↦ by rw [← hu]; simp [funext_iff]
  have hg : ∀ w, (G) w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))) :=
    fun w ↦ by rw [← hv]; simp [funext_iff]
  rw [← index_prod_eq_finrank_cohomology_sub_of_cokernels hUV e hf hg hi hδ,
    index_eq_finrank_sub, index_eq_finrank_sub,
    ← (cohomologyZeroEquivKerPi hUV e a p hu hv hi).finrank_eq,
    ← (cohomologyZeroEquivKerProd hUV e hf hg hi).finrank_eq, E.finrank_eq]

end TauCeti.AlgebraicGeometry
