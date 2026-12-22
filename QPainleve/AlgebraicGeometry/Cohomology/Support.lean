/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Cohomology above the dimension of the support

On a projective scheme over a field, a quasi-coherent sheaf of finite type
has no cohomology in degrees above the dimension of its support. The sheaf is a
pushforward from the closed subscheme defined by its annihilator. The projective affine-cover
bound after extension to a rational function field applies to its pullback, including when
the annihilator defines a nonreduced structure. The proof uses Tau Ceti's
`exists_iso_pushforward_subschemeι_annihilator`, `cohomologyPushforwardIso`, and
`subsingleton_cohomology_of_isAffineOpen_of_card_le`.

## References

* The Stacks Project, Proposition 20.20.7 (tag 02UZ), Grothendieck vanishing.
* The Stacks Project, Lemma 30.2.6 (tag 01XD), the comparison for affine covers.
-/

public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (cohomologyPushforwardIso cohomologyBaseChangeLinearEquiv
  topologicalKrullDim_pullback_Spec_map_of_field)

open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On a projective scheme over a field, the cohomology of a quasi-coherent
module of finite type vanishes in every degree strictly greater than the Krull dimension
of the set of points with nonzero stalk. -/
theorem subsingleton_cohomology_of_support_dim_lt {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] {q : ℕ}
    (hdim : topologicalKrullDim ↥{x : X | Nontrivial (F.presheaf.stalk x)} < q) :
    Subsingleton (Cohomology F q) := by
  let hfinite (U : X.affineOpens) := F.finite_sections_of_isAffineOpen U.val U.property
  let I := F.annihilator hfinite
  let i := I.subschemeι
  let : I.subscheme.Over (Spec (.of k)) := ⟨i ≫ X ↘ Spec (.of k)⟩
  let : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : I.subscheme.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k i
  have hi (x : I.subscheme) : Nontrivial (F.presheaf.stalk (i x)) := by
    have hx : I.subschemeι x ∈ (I.support : Set X) :=
      I.range_subschemeι ▸ Set.mem_range_self x
    exact (F.mem_support_annihilator_iff_nontrivial_stalk hfinite).mp hx
  have hdim' := (i.isClosedEmbedding.isEmbedding.isInducing.codRestrict hi)
    |>.topologicalKrullDim_le.trans_lt hdim
  obtain ⟨G, ⟨e⟩⟩ := F.exists_iso_pushforward_subschemeι_annihilator hfinite
  -- A sheaf in the image of pushforward is a retract of its pullback followed by pushforward.
  let adj := pullbackPushforwardAdjunction i
  let j : Retract F ((pushforward i).obj ((pullback i).obj F)) :=
    ⟨adj.unit.app F, (pushforward i).map ((adj.homEquiv _ G).symm e.hom) ≫ e.inv, by
      rw [← Category.assoc, ← adj.homEquiv_unit, Equiv.apply_symm_apply, e.hom_inv_id]⟩
  have : Subsingleton (Cohomology ((pullback i).obj F) q) :=
    subsingleton_cohomology_of_topologicalKrullDim_lt k _ hdim'
  let eH := cohomologyPushforwardIso i ((pullback i).obj F) q
  have hinj := (AddCommGrpCat.mono_iff_injective (j.map (cohomologyFunctor X q)).i).mp inferInstance
  exact (eH.addCommGroupIsoToAddEquiv.injective.comp hinj).subsingleton

end AlgebraicGeometry.Scheme.Modules
