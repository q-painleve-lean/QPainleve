/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.TotalDirectImage
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import QPainleve.Algebra.Module.FiniteProjectiveDimension
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Perfect direct images along regular closed immersions

On a chart cut out by a regular sequence, the projective dimension
of a module over the quotient increases by at most the length of the
sequence. We keep the bound locally, so the resulting perfection
criterion also applies when the codimension varies.
-/

public section

open CategoryTheory DerivedCategory RingTheory.Sequence

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]

/-- On an affine open where the closed immersion has regular equations,
the direct image has a finite projective resolution if the sections over
the inverse image have one. -/
theorem isFPD_sections_pushforward_of_ker_eq_ofList {M : Y.Modules} {U : X.affineOpens}
    {rs : List Γ(X, U)} (hrs : IsWeaklyRegular Γ(X, U) rs)
    (hker : i.ker.ideal U = Ideal.ofList rs) {m : ℕ}
    (hM : TauCeti.Module.IsFPD Γ(Y, i ⁻¹ᵁ U.val) Γ(M, i ⁻¹ᵁ U.val) m) :
    TauCeti.Module.IsFPD Γ(X, U) Γ((pushforward i).obj M, U) (m + rs.length) := by
  rw [Hom.ker_apply] at hker
  exact hM.restrictScalars_of_ker_eq_ofList (i.app U).hom (i.app_surjective U U.property)
    hrs hker

/-- Near a point off the image, the direct image vanishes. -/
private theorem exists_isFPD_sections_pushforward_off_range (M : Y.Modules) {x : X}
    (hx : x ∉ Set.range i) :
    ∃ U : X.affineOpens, x ∈ U.val ∧ ∃ m : ℕ,
      TauCeti.Module.IsFPD Γ(X, U) Γ((pushforward i).obj M, U) m := by
  let V : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ V from hx)
  have : IsEmpty (i ⁻¹ᵁ U) := ⟨fun y ↦ hUV y.property ⟨y.val, rfl⟩⟩
  have : Subsingleton Γ((pushforward i).obj M, U) :=
    inferInstanceAs (Subsingleton Γ(M, i ⁻¹ᵁ U))
  exact ⟨⟨U, hU⟩, hxU, 0, .of_projective⟩

variable [HasDerivedCategory.{w} X.Modules]

/-- A direct image along a closed immersion is perfect when, around every
point of the image, the ideal is cut out by a weakly regular sequence
and the module over the quotient has a finite projective resolution. -/
theorem isPerfect_pushforward_of_locally_isFPD {M : Y.Modules} [M.IsQuasicoherent]
    (h : ∀ y : Y, ∃ U : X.affineOpens, i y ∈ U.val ∧ ∃ rs : List Γ(X, U),
      IsWeaklyRegular Γ(X, U) rs ∧ i.ker.ideal U = Ideal.ofList rs ∧
        ∃ m : ℕ, TauCeti.Module.IsFPD Γ(Y, i ⁻¹ᵁ U.val) Γ(M, i ⁻¹ᵁ U.val) m)
    (n : ℤ) : isPerfect X ((singleFunctor X.Modules n).obj ((pushforward i).obj M)) := by
  apply isPerfect_single_of_locally_isFPD
  intro x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨U, hU, rs, hrs, he, m, hm⟩ := h y
    exact ⟨U, hU, _, isFPD_sections_pushforward_of_ker_eq_ofList i hrs he hm⟩
  · exact exists_isFPD_sections_pushforward_off_range i M hx

/-- Perfection of vector bundles pushed forward along a closed immersion
locally defined by regular sequences of possibly varying lengths. -/
theorem isPerfect_pushforward_of_locally_regular
    (h : ∀ y : Y, ∃ U : X.affineOpens, i y ∈ U.val ∧ ∃ rs : List Γ(X, U),
      IsWeaklyRegular Γ(X, U) rs ∧ i.ker.ideal U = Ideal.ofList rs)
    {M : Y.Modules} (hM : isFiniteLocallyFree Y M) (n : ℤ) :
    isPerfect X ((singleFunctor X.Modules n).obj ((pushforward i).obj M)) := by
  have := M.isQuasicoherent_of_isFiniteLocallyFree hM
  apply isPerfect_pushforward_of_locally_isFPD
  intro y
  obtain ⟨U, hU, rs, hrs, he⟩ := h y
  exact ⟨U, hU, rs, hrs, he, 0, TauCeti.Module.IsFPD.zero_iff.mpr
    (M.isFiniteLocallyFree_iff_forall_isAffineOpen.mp hM _ (U.property.preimage i))⟩

/-- Direct image along a regular closed immersion takes finite locally
free sheaves to perfect objects over an arbitrary base. -/
theorem isPerfect_pushforward_of_isRegularImmersion {d : ℕ} (hi : i.IsRegularImmersion d)
    {M : Y.Modules} (hM : isFiniteLocallyFree Y M) (n : ℤ) :
    isPerfect X ((singleFunctor X.Modules n).obj ((pushforward i).obj M)) := by
  apply isPerfect_pushforward_of_locally_regular i _ hM n
  intro y
  have hy : i y ∈ i.ker.support := by
    rw [← SetLike.mem_coe, Hom.support_ker]
    exact subset_closure ⟨y, rfl⟩
  obtain ⟨U, hU, rs, -, hrs, he⟩ :=
    IdealSheafData.isLocallyRegular_iff.mp
      (Hom.isRegularImmersion_iff_of_isClosedImmersion.mp hi) _ hy
  exact ⟨U, hU, rs, hrs.toIsWeaklyRegular, he⟩

/-- Regular closed immersions preserve perfection under total direct image,
without a global bound on the amplitude of the input. -/
theorem isPerfect_totalDirectImage_of_isRegularImmersion [HasDerivedCategory.{w'} Y.Modules]
    {d : ℕ} (hi : i.IsRegularImmersion d) {E : DerivedCategory Y.Modules} (hE : isPerfect Y E) :
    isPerfect X (i.totalDirectImage.obj E) :=
  (isPerfect_totalDirectImage_iff i).mpr
    (isPerfect_pushforward_of_isRegularImmersion i hi (isFiniteLocallyFree Y).prop_unit 0) E hE

end AlgebraicGeometry.Scheme.Modules
