/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Diagonal.Basic
public import Mathlib.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.Submodule.Prod.Basic

/-! # The correction for failure of approximation within each open -/

public section

open CategoryTheory Function LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u v w

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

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
  have hs := surjective_cokernelPiToProd a p
  constructor
  · intro h
    have hfg := (Module.Finite.of_surjective _ hs).fg_top
    rw [← Submodule.prod_top, Submodule.fg_prod_iff] at hfg
    exact ⟨⟨hfg.1⟩, ⟨hfg.2⟩⟩
  · rintro ⟨_, _⟩
    exact Module.Finite.of_exact
      (exact_cohomologyOneToCokernelPi_cokernelPiToProd hUV e a p hu hv hδ) hs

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
  have hs := surjective_cokernelPiToProd a p
  have := Module.Finite.of_surjective _ hs
  have hab := (Function.Exact.inl_snd (R := R)
    (M := (∀ i : Subtype p, P i.val) ⧸ range F)
    (N := (∀ i : {i // ¬p i}, P i.val) ⧸ range G)).finrank_eq_add inl_injective snd_surjective
  have h := (exact_cohomologyOneToCokernelPi_cokernelPiToProd hUV e a p hu hv hδ).finrank_eq_add
    (injective_cohomologyOneToCokernelPi hUV e a p hu hv hδ) hs
  rw [index_eq_finrank_sub, ← (cohomologyZeroEquivKerPi hUV e a p hu hv hi).finrank_eq, h, hab]
  omega

end TauCeti.AlgebraicGeometry
