/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FiniteProjectiveDimension
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Perfection from affine resolutions

For a quasi-coherent module, a finite projective resolution of its sections
on an affine neighbourhood of each point suffices for perfection. The
length of the resolution need not be bounded over the entire scheme.
-/

public section

open CategoryTheory DerivedCategory

universe w u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- A complex is perfect if it becomes perfect on some open neighbourhood
of each point. The neighbourhoods can be arbitrary open immersions. -/
theorem isPerfect_of_locally_derivedRestrict {E : DerivedCategory X.Modules}
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (j : Y ⟶ X) (_ : IsOpenImmersion j),
      x ∈ j.opensRange ∧
        letI := HasDerivedCategory.standard Y.Modules
        isPerfect Y (j.derivedRestrict.obj E)) :
    isPerfect X E := by
  apply (isPerfect_iff_exists_isOpenImmersion E).mpr
  intro x
  obtain ⟨Y, j, _, ⟨y, rfl⟩, hY⟩ := h x
  let := HasDerivedCategory.standard Y.Modules
  obtain ⟨U, hy, P, hP, ⟨e⟩⟩ := (isPerfect_iff _).mp hY y
  let := HasDerivedCategory.standard U.toScheme.Modules
  exact ⟨U, U.ι ≫ j, inferInstance, ⟨⟨y, hy⟩, rfl⟩, P, hP,
    ⟨e ≪≫ (Scheme.Hom.derivedRestrictComp U.ι j _ rfl).app E⟩⟩

/-- On an affine open where the sections have a finite projective
resolution, the restriction of the sheaf placed in any degree is perfect. -/
theorem isPerfect_derivedRestrict_single_of_isFPD {M : X.Modules} [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) [HasDerivedCategory (Spec Γ(X, U)).Modules]
    {m : ℕ} (hM : TauCeti.Module.IsFPD Γ(X, U) Γ(M, U) m) (n : ℤ) :
    isPerfect (Spec Γ(X, U))
      (hU.fromSpec.derivedRestrict.obj ((singleFunctor X.Modules n).obj M)) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  let N := (restrictFunctor hU.fromSpec).obj M
  have : N.IsQuasicoherent := inferInstanceAs ((restrictFunctor hU.fromSpec).obj M).IsQuasicoherent
  let e := asIso N.fromTildeΓ
  have hN : TauCeti.Module.IsFPD Γ(X, U) (moduleSpecΓFunctor.obj N) m :=
    hM.of_equiv (M.fromSpecSectionsEquiv hU)
  exact (isPerfect _).prop_of_iso
    (((tilde.functor Γ(X, U)).mapDerivedCategorySingleFunctor n).app (moduleSpecΓFunctor.obj N) ≪≫
      (singleFunctor _ n).mapIso e ≪≫
      ((restrictFunctor hU.fromSpec).mapDerivedCategorySingleFunctor n).symm.app M)
    (isPerfect_mapDerivedCategory_tilde_obj (hN.isPerfect_single n))

/-- A quasi-coherent module with local finite projective resolutions on
affine neighbourhoods is perfect in any degree. -/
theorem isPerfect_single_of_locally_isFPD {M : X.Modules} [M.IsQuasicoherent]
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ ∃ m : ℕ,
      TauCeti.Module.IsFPD Γ(X, U) Γ(M, U) m) (n : ℤ) :
    isPerfect X ((singleFunctor X.Modules n).obj M) := by
  apply isPerfect_of_locally_derivedRestrict
  intro x
  obtain ⟨U, hx, m, hM⟩ := h x
  obtain ⟨U, hU⟩ := U
  have hj := hU.isOpenImmersion_fromSpec
  let := HasDerivedCategory.standard (Spec Γ(X, U)).Modules
  exact ⟨_, hU.fromSpec, hj, by rwa [hU.opensRange_fromSpec],
    isPerfect_derivedRestrict_single_of_isFPD hU hM n⟩

end AlgebraicGeometry.Scheme.Modules
