/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Index.Basic
public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Twist
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! # The correction between the diagonal index and the twisted degree -/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction LinearMap
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) {E : FiniteLocallyFreeSheaf X}
    (L : Submodule X.functionField ((genericFiber X).obj E).obj)
    {R : Type u} [Field R] [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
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
/-- The diagonal index is the degree after twisting the saturated
subbundle, up to rank times the difference between the Euler
characteristic of the structure sheaf and the degree of the twist. -/
theorem finite_and_index_prod_eq_degree_add (N : InvertibleSheaf X) :
    Module.Finite R (ker (f.prod g)) ∧ Module.Finite R ((P × Q) ⧸ LinearMap.range (f.prod g)) ∧
    (f.prod g).index =
      degree R ((N ⊙ₗ E).saturatedSubbundle
        (LinearMap.range ((genericFiber X).map (N ⊴ₗ E.saturatedSubbundleι L hX)).hom.hom) hX) +
      Module.finrank X.functionField L *
        (eulerCharBelow R X (InvertibleSheaf.trivial X).obj 2 - N.eulerDegree R) := by
  obtain ⟨hb, hi⟩ :=
    finite_iff_and_index_prod_of_saturatedSubbundle hX L hUV hU hV e hS hf hg sf sg
  rw [← and_assoc, hb, hi,
    ← eulerCharBelow_two, degree_saturatedSubbundle_range_actionHomRight,
    degree_def, rank_saturatedSubbundle]
  exact ⟨⟨finite_cohomology_of_isProper R _ 0, finite_cohomology_of_isProper R _ 1⟩, by ring⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
