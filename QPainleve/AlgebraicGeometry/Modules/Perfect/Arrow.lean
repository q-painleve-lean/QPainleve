/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine

/-! # Affine models for arrows of perfect complexes -/

public noncomputable section

open CategoryTheory

open DerivedCategory

universe u w w' w''

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

open TauCeti.DerivedDeRham TauCeti.AlgebraicGeometry.Coherent

variable {K L : DerivedCategory X.Modules}

/-- Every point has arbitrarily small affine neighborhoods on which a given
morphism of perfect complexes is represented by a morphism of perfect ring
complexes, with simultaneous identifications of its source and target. -/
theorem exists_isAffineOpen_isPerfect_arrow_iso (φ : K ⟶ L)
    (hK : isPerfect X K) (hL : isPerfect X L) {x : X} {U : X.Opens} (hx : x ∈ U) :
    ∃ (W : X.Opens) (hW : IsAffineOpen W), x ∈ W ∧ W ≤ U ∧
      letI := HasDerivedCategory.standard (Spec Γ(X, W)).Modules
      letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W))
      ∃ (M N : DerivedCategory (ModuleCat.{u} Γ(X, W))) (a : M ⟶ N),
        IsPerfect Γ(X, W) M ∧ IsPerfect Γ(X, W) N ∧
          Nonempty (Arrow.mk ((tilde.functor Γ(X, W)).mapDerivedCategory.map a) ≅
            Arrow.mk (hW.fromSpec.derivedRestrict.map φ)) := by
  let (V : X.Opens) := HasDerivedCategory.standard V.toScheme.Modules
  obtain ⟨V, _, hxV, A, hA, ⟨e⟩⟩ := exists_isAffineOpen_of_isPerfect hK x
  obtain ⟨V', _, hxV', B, hB, ⟨e'⟩⟩ := exists_isAffineOpen_of_isPerfect hL x
  obtain ⟨W, hW, hxW, hw⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U ⊓ (V ⊓ V') from ⟨hx, hxV, hxV'⟩)
  have hw' : W ≤ U ⊓ (V ⊓ V') := hw
  have i : W ≤ V := hw'.trans (inf_le_right.trans inf_le_left)
  have j : W ≤ V' := hw'.trans (inf_le_right.trans inf_le_right)
  refine ⟨W, hW, hxW, hw'.trans inf_le_left, ?_⟩
  let := HasDerivedCategory.standard (Spec Γ(X, W)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W))
  obtain ⟨M, hM, ⟨u⟩⟩ := hW.exists_isPerfect_iso_derivedRestrict_fromSpec
    (isStrictlyPerfect_restrict (X.homOfLE i) hA)
    (Scheme.Hom.restrictIsoDerivedRestrict V.ι _ W.ι (X.homOfLE_ι i) e)
  obtain ⟨N, hN, ⟨v⟩⟩ := hW.exists_isPerfect_iso_derivedRestrict_fromSpec
    (isStrictlyPerfect_restrict (X.homOfLE j) hB)
    (Scheme.Hom.restrictIsoDerivedRestrict V'.ι _ W.ι (X.homOfLE_ι j) e')
  obtain ⟨a, ha⟩ := (fullyFaithfulMapDerivedCategoryTildeFunctor Γ(X, W)).map_surjective
    (u.hom ≫ hW.fromSpec.derivedRestrict.map φ ≫ v.inv)
  refine ⟨M, N, a, hM, hN, ⟨Arrow.isoMk u v ?_⟩⟩
  simp [ha]

end AlgebraicGeometry.Scheme.Modules
