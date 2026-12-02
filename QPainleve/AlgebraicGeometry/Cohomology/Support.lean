/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.AffineCover.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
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

/-- Quasi-coherent cohomology on a projective scheme over an infinite field vanishes
above the dimension of the scheme, regardless of the dimension of the embedding. -/
private theorem subsingleton_cohomology_of_projective_dim_lt_of_infinite
    {k : Type u} [Field k] [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ} (hdim : topologicalKrullDim X < q) :
    Subsingleton (Cohomology F q) := by
  classical
  obtain ⟨U, hU, hcover⟩ := X.exists_affineCover_of_dim_lt (k := k) hdim
  cases q with
  | zero =>
    have htop : (⊤ : X.Opens) = ⊥ := hcover.symm.trans (iSup_of_empty _)
    let A : TopCat.Sheaf AddCommGrpCat X :=
      (SheafOfModules.toSheaf X.ringCatSheaf).obj F
    have := AddCommGrpCat.subsingleton_of_isZero (Limits.isZero_zero AddCommGrpCat)
    have hsections := (A.isTerminalOfEqEmpty htop).uniqueUpToIso
      (Limits.isZero_zero AddCommGrpCat).isTerminal
    let : Subsingleton Γ(F, ⊤) := hsections.addCommGroupIsoToAddEquiv.toEquiv.subsingleton
    exact (cohomologyZeroEquiv F).toEquiv.subsingleton
  | succ q =>
    have : IsSeparated (terminal.from X) := by
      rw [← terminal.comp_from (X ↘ Spec (.of k))]
      infer_instance
    exact subsingleton_cohomology_of_isAffineOpen_of_card_le F Finset.univ_nonempty U
      (fun j _ ↦ hU j) (by simpa [Finset.sup_univ_eq_iSup] using hcover) (q + 1) (by simp)

/-- Quasi-coherent cohomology on a projective scheme over a field vanishes above the
dimension of the scheme. -/
theorem subsingleton_cohomology_of_projective_dim_lt {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ} (hdim : topologicalKrullDim X < q) :
    Subsingleton (Cohomology F q) := by
  -- The rational function field is infinite even when the coefficient field is finite.
  let K := RatFunc k
  have : Infinite K := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  let h := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let p := X ↘ Spec (.of k)
  obtain ⟨M, _, _, _, j, hj, hjS⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := X)
  let A := TauCeti.SymmetricAlgebra.homogeneousSubmodule k M
  let A' := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (K ⊗[k] M)
  let projection : Proj A' ⟶ Proj A :=
    (Proj.symmetricAlgebraScalarTensorIso k K M).hom ≫ Proj.baseChangeProjection A K
  let H := Proj.isPullback_symmetricAlgebra_baseChange k K M
  let Y := Limits.pullback j projection
  let g : Y ⟶ X := pullback.fst _ _
  let j' : Y ⟶ Proj A' := pullback.snd _ _
  let q' : Y ⟶ Spec (.of K) := j' ≫ TauCeti.SymmetricAlgebra.projToSpec K (K ⊗[k] M)
  let : Y.Over (Spec (.of K)) := ⟨q'⟩
  let hj' : j'.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : Y.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K j'
  have H' : IsPullback g q' p h := by
    have H₀ : IsPullback g j' j projection := IsPullback.of_hasPullback _ _
    have hjp : j ≫ TauCeti.SymmetricAlgebra.projToSpec k M = p := by
      rw [← TauCeti.SymmetricAlgebra.over_eq_projToSpec]
      exact CategoryTheory.comp_over j (Spec (.of k))
    simpa only [q', hjp] using H₀.paste_vert H
  have : LocallyOfFiniteType p := inferInstance
  have hd : topologicalKrullDim Y < q := by
    let e := Scheme.homeoOfIso H'.isoPullback
    rw [e.isHomeomorph.topologicalKrullDim_eq _, topologicalKrullDim_pullback_Spec_map_of_field]
    exact hdim
  have hvan := subsingleton_cohomology_of_projective_dim_lt_of_infinite (k := K)
    ((Scheme.Modules.pullback g).obj F) hd
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated p
  let e := cohomologyBaseChangeLinearEquiv H' F q
  let : Subsingleton (K ⊗[k] Cohomology F q) := @Equiv.subsingleton _ _ e.toEquiv hvan
  -- Faithful scalar extension reflects the vanishing of the original cohomology group.
  refine ⟨fun x y ↦ sub_eq_zero.mp ?_⟩
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff k (Cohomology F q) (A := K) (x - y)).mp
    (Subsingleton.elim _ _)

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
    subsingleton_cohomology_of_projective_dim_lt (k := k) _ hdim'
  let eH := cohomologyPushforwardIso i ((pullback i).obj F) q
  have hinj := (AddCommGrpCat.mono_iff_injective (j.map (cohomologyFunctor X q)).i).mp inferInstance
  exact (eH.addCommGroupIsoToAddEquiv.injective.comp hinj).subsingleton

end AlgebraicGeometry.Scheme.Modules
