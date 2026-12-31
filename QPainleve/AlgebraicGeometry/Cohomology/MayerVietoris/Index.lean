/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.One
public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Zero
public import Mathlib.Algebra.Module.LinearMap.Index

/-! # Index of the two principal parts maps -/

public section

open CategoryTheory Function LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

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

end TauCeti.AlgebraicGeometry
