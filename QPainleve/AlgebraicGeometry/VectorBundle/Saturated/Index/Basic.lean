/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Index
public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Sections
import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.Restriction

/-! # The diagonal index on the inverse image of a generic subspace -/

public section

open CategoryTheory Function LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) {E : FiniteLocallyFreeSheaf X}
    (L : Submodule X.functionField ((genericFiber X).obj E).obj)
    {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    {U V : X.Opens} [Nonempty (U ⊓ V : X.Opens)] {W P Q : Type*}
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
/-- The diagonal index on the inverse image of a generic subspace
computes the first two cohomology ranks of the saturated subbundle. -/
theorem finite_iff_and_index_prod_of_saturatedSubbundle :
    (Module.Finite R (ker (f.prod g)) ∧ Module.Finite R ((P × Q) ⧸ LinearMap.range (f.prod g)) ↔
      Module.Finite R (Scheme.Modules.Cohomology (E.saturatedSubbundle L hX).obj 0) ∧
      Module.Finite R (Scheme.Modules.Cohomology (E.saturatedSubbundle L hX).obj 1)) ∧
    (f.prod g).index =
      (Module.finrank R (Scheme.Modules.Cohomology (E.saturatedSubbundle L hX).obj 0) : ℤ) -
        Module.finrank R (Scheme.Modules.Cohomology (E.saturatedSubbundle L hX).obj 1) := by
  let B := E.saturatedSubbundle L hX
  exact finite_iff_and_index_prod_eq_finrank_cohomology_sub hUV
    (sectionsSaturatedSubbundleEquiv hX L e hS).symm
    (fun w ↦ (hf w).trans (sectionsSaturatedSubbundleEquiv_symm_mem_range_iff hX L e hS _ w).symm)
    (fun w ↦ (hg w).trans (sectionsSaturatedSubbundleEquiv_symm_mem_range_iff hX L e hS _ w).symm)
    (B.presheaf_map_injective _)
    (mayerVietorisBoundaryLinear_surjective B.obj U V hUV
      (subsingleton_cohomologyOn_succ_of_isAffineOpen B.obj hU 0)
      (subsingleton_cohomologyOn_succ_of_isAffineOpen B.obj hV 0))
    sf sg

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
