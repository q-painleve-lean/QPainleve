/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.LinearMap.GluingExact
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability
public import QPainleve.Algebra.Category.ModuleCat.Functor.Range
import TauCeti.LinearAlgebra.End.Invariant

/-! # Index stability and saturation of subobjects

The image under the common module functor need not determine a subobject.
If each invariant subspace admits a largest lift, it suffices to test its
gluing index on these lifts. They include every other lift of the same
subspace with the same common module, so their indices can only be larger.
-/

public section

open CategoryTheory LinearMap Function

universe u

namespace CategoryTheory.Functor

section

variable {C : Type*} [Category* C] {K : Type*} {ι : Type*}
    [Field K] (W : C ⥤ ModuleCat.{u} K) {N : ι → C ⥤ ModuleCat.{u} K} (p : ∀ i, N i ⟶ W)
    {Z U : C}

local notation "δ " X:arg => gluingDifference (fun i ↦ ModuleCat.Hom.hom (NatTrans.app (p i) X))

/-- Along a monomorphism inducing an isomorphism on the common module,
the gluing index increases, strictly unless all local maps are bijective. -/
theorem index_gluingDifference_le_and_eq_iff_of_bijective_map
    [∀ i, (N i).PreservesMonomorphisms] {f : Z ⟶ U} [Mono f]
    [Module.Finite K (ker (δ U))]
    [Module.Finite K ((ι → W.obj Z) ⧸ range (δ Z))]
    (hf : Bijective (W.map f).hom) :
    (δ Z).index ≤ (δ U).index ∧
      ((δ Z).index = (δ U).index ↔ ∀ i, Bijective ((N i).map f).hom) := by
  refine index_gluingDifference_le_and_eq_iff_of_bijective hf
    (fun i ↦ (ModuleCat.mono_iff_injective _).mp inferInstance) ?_
  intro i
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, (p i).naturality]

end

section

variable {C : Type*} [Category* C] {K : Type*} [DivisionRing K] {ι : Type*}
    (W : C ⥤ ModuleCat.{u} K) {N : ι → C ⥤ ModuleCat.{u} K} (p : ∀ i, N i ⟶ W) {Z : C}

local notation "δ " X:arg => gluingDifference (fun i ↦ ModuleCat.Hom.hom (NatTrans.app (p i) X))

/-- With zero common module, the gluing index is nonnegative and detects
vanishing at all local vertices. No finiteness of the index set is needed. -/
theorem index_gluingDifference_nonneg_and_eq_zero_iff_of_isZero
    [Module.Finite K (ker (δ Z))] (hz : Limits.IsZero (W.obj Z)) :
    0 ≤ (δ Z).index ∧ ((δ Z).index = 0 ↔ ∀ i, Limits.IsZero ((N i).obj Z)) := by
  have := ModuleCat.isZero_iff_subsingleton.mp hz
  constructor
  · rw [index_of_surjective (show Surjective (δ Z) from fun y ↦ ⟨0, Subsingleton.elim _ y⟩)]
    exact Int.natCast_nonneg _
  · simp only [ModuleCat.isZero_iff_subsingleton]
    exact index_gluingDifference_eq_zero_iff_of_subsingleton _

end

variable {C : Type*} [Category* C] {K : Type*} [DivisionRing K] {ι Λ : Type*}
    (W : C ⥤ ModuleCat.{u} K) (Y : C) (A : Λ → (W ⟶ W)) (P : ι → Submodule K (W.obj Y))

local notation "a" => fun l ↦ ModuleCat.Hom.hom (NatTrans.app (A l) Y)

/-- Every nonzero proper invariant subspace admits a largest lift as a
subobject of `Y`, with the prescribed index. Only inclusions with the given
image have to factor through this lift. -/
@[expose] def HasSaturatedLifts (χ : C → ℤ) : Prop :=
  ∀ S : Submodule K (W.obj Y), S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ Module.End.invtSubmodule ((a) l)) →
    ∃ (U : C) (g : U ⟶ Y), Mono g ∧ range (W.map g).hom = S ∧
      χ U = Submodule.diagonalIndex P S ∧
      ∀ ⦃Z : C⦄ (j : Z ⟶ Y) [Mono j], range (W.map j).hom = S → ∃ f : Z ⟶ U, f ≫ g = j

variable {W Y A P} [W.PreservesMonomorphisms]

/-- For a numerical rank detecting proper nonzero images, saturation
reduces the subobject inequality to the diagonal test. The Euler
characteristic need be monotone only along inclusions over the same
common module. -/
theorem HasSaturatedLifts.isIndexStable_iff {χ : C → ℤ}
    (lift : W.HasSaturatedLifts Y A P χ) (hfin : Submodule.HasFiniteDiagonalDefects (a) P)
    {r : C → ℤ} {d : ℤ}
    (hr : ∀ ⦃Z : C⦄ (j : Z ⟶ Y) [Mono j],
      0 < r Z ∧ r Z < d ↔ range (W.map j).hom ≠ ⊥ ∧ range (W.map j).hom ≠ ⊤)
    (hχ : ∀ ⦃Z U : C⦄ (f : Z ⟶ U) [Mono f], Bijective (W.map f).hom → χ Z ≤ χ U) :
    Submodule.IsIndexStable (a) P ↔
      ∀ ⦃Z : C⦄ (j : Z ⟶ Y) [Mono j], 0 < r Z → r Z < d → χ Z ≤ 0 := by
  constructor
  · intro h Z j _ h₁ h₂
    obtain ⟨hb, ht⟩ := (hr j).mp ⟨h₁, h₂⟩
    have hs : ∀ l, range (W.map j).hom ∈ Module.End.invtSubmodule ((a) l) := by
      intro l
      refine (range_mem_invtSubmodule_iff_exists_comp_eq_comp _
        ((ModuleCat.mono_iff_injective _).mp inferInstance)).mpr ⟨((A l).app Z).hom, ?_⟩
      dsimp only
      rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, (A l).naturality]
    obtain ⟨U, g, hg, he, hi, hfac⟩ := lift _ hb ht hs
    obtain ⟨f, hf⟩ := hfac j rfl
    have := mono_of_mono_fac hf
    exact (hχ f (W.bijective_map_of_fac_of_range_eq hf he.symm)).trans
      (hi.trans_le (h.nonpos ht hs))
  · intro h
    rw [Submodule.isIndexStable_iff]
    intro S hb ht hs
    obtain ⟨hk, hc⟩ := Submodule.hasFiniteDiagonalDefects_iff.mp hfin S hb ht hs
    obtain ⟨U, g, hg, he, hi, -⟩ := lift S hb ht hs
    obtain ⟨h₁, h₂⟩ := (hr g).mpr (he.symm ▸ And.intro hb ht)
    exact ⟨hk, hc, hi.symm.trans_le (h g h₁ h₂)⟩

end CategoryTheory.Functor
