/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.HomologyRank
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Layer
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatInDegree.Colimit

/-! # Successive cohomology quotients in a filtered colimit of complexes -/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory LinearMap TensorProduct

namespace CategoryTheory.Limits.IsColimit

universe u v w

variable {R : Type u} [CommRing R] {d : ℤ}
    [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {W : DerivedCategory (ModuleCat.{v} R)}
    {D : ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ} {c : Cocone D}
    (hc : IsColimit c) (e : Q.obj c.pt ≅ W)
    (ht : ∀ n, (flatInDegree R d).trW (Q.map (D.map (homOfLE (Nat.le_succ n)))))
    (h₀ : IsZero ((homologyFunctor _ (d + 1)).obj (Q.obj (D.obj 0))))

local notation "H" => homologyFunctor (ModuleCat R) d
local notation "p" n:arg =>
  ModuleCat.Hom.hom (CategoryTheory.Functor.map (H)
    (CategoryTheory.Functor.map Q (NatTrans.app (Cocone.ι c) n) ≫ Iso.hom e))

include hc ht h₀ in
/-- Each stage embeds purely into the common module represented by the colimit. -/
theorem isPure_stage (j : ℕ) : (p j).IsPure :=
  flatInDegree.isPure_homologyMap
    ((flatInDegree R d).trW.comp_mem _ _ (hc.trW_ι_of_succ ht j)
      ((flatInDegree R d).trW.of_isIso e.hom))
    (flatInDegree.isZero_homology_stage_of_succ ht h₀ j)

variable (n : ℕ) {Z : DerivedCategory (ModuleCat.{v} R)}
    {g : Q.obj (D.obj (n + 1)) ⟶ Z}
    {β : Z ⟶ (Q.obj (D.obj n))⟦(1 : ℤ)⟧}
    (hL : Triangle.mk (Q.map (D.map (homOfLE (Nat.le_succ n)))) g β ∈ distTriang _)
    (S : Type*) [Ring S] [Algebra R S]

local notation "P" m:arg => LinearMap.range (LinearMap.baseChange S (p m))

include ht h₀ hL in
/-- The layer map is onto in the supporting degree. -/
theorem _root_.DerivedCategory.flatInDegree.surjective_layer :
    Function.Surjective ((H).map g).hom := by
  have hz := flatInDegree.isZero_homology_stage_of_succ ht h₀ n
  exact (ModuleCat.epi_iff_surjective _).mp
      ((HomologySequence.epi_homologyMap_mor₂_iff _ hL d (d + 1)).mpr (hz.eq_of_tgt _ _))

/-- The layer and the successive quotient inside the common module
agree after every base change. Thus a rank condition on the layer
can be read directly on the flag. -/
def stageLayerEquiv :
    S ⊗[R] (H).obj Z ≃ₗ[S] (P (n + 1)).Subquotient (P n) := by
  have hp := hc.isPure_stage e ht h₀ (n + 1)
  have he : Q.map (D.map (homOfLE (Nat.le_succ n))) ≫
      (Q.map (c.ι.app (n + 1)) ≫ e.hom) = Q.map (c.ι.app n) ≫ e.hom :=
    ((Q.mapCocone c).extend e.hom).w (homOfLE (Nat.le_succ n))
  exact QPainleve.layerEquiv hL (flatInDegree.surjective_layer ht h₀ n hL) he S
    (show Function.Injective ((p (n + 1)).baseChange S) from
      hp.lTensor_injective S)

@[simp] theorem stageLayerEquiv_apply
    (x : S ⊗[R] (H).obj (Q.obj (D.obj (n + 1)))) :
    stageLayerEquiv hc e ht h₀ n hL S (((H).map g).hom.baseChange S x) =
      Submodule.Quotient.mk (((p (n + 1)).baseChange S).rangeRestrict x) := by
  unfold stageLayerEquiv
  exact QPainleve.layerEquiv_apply _ _ _ _ _ _

@[simp] theorem stageLayerEquiv_symm_mk
    (x : S ⊗[R] (H).obj (Q.obj (D.obj (n + 1)))) :
    (stageLayerEquiv hc e ht h₀ n hL S).symm
      (Submodule.Quotient.mk (((p (n + 1)).baseChange S).rangeRestrict x)) =
        ((H).map g).hom.baseChange S x := by
  rw [← stageLayerEquiv_apply hc e ht h₀ n hL S, LinearEquiv.symm_apply_apply]

section

variable (A : Type*) [CommRing A] [Algebra R A]

local notation "U" k:arg => LinearMap.range (LinearMap.baseChange A (p k))

include hc ht h₀ in
/-- A finite projective layer of constant rank yields a flag step
of that rank inside the new ambient module. -/
theorem rankAtStalk_stageSubquotient_of_layer {r : ℕ}
    (h : (homologyFiniteProjectiveOfRank R d r).trW
      (Q.map (D.map (homOfLE (Nat.le_succ n))))) :
    U n ≤ U (n + 1) ∧ Module.Finite A ((U (n + 1)).Subquotient (U n)) ∧
      Module.Projective A ((U (n + 1)).Subquotient (U n)) ∧
      ∀ x : PrimeSpectrum A, Module.rankAtStalk ((U (n + 1)).Subquotient (U n)) x = r := by
  obtain ⟨Z, g, β, hZ, hr⟩ := h
  obtain ⟨hf, hp, hrk⟩ := homologyFiniteProjectiveOfRank_iff.mp hr
  let E := stageLayerEquiv hc e ht h₀ n hZ A
  refine ⟨?_, Module.Finite.equiv E, Module.Projective.of_equiv E, fun x ↦ ?_⟩
  · have he : Q.map (D.map (homOfLE (Nat.le_succ n))) ≫
        (Q.map (c.ι.app (n + 1)) ≫ e.hom) = Q.map (c.ι.app n) ≫ e.hom :=
      ((Q.mapCocone c).extend e.hom).w (homOfLE (Nat.le_succ n))
    rw [← he, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp, baseChange_comp]
    exact range_comp_le_range _ _
  · rw [← Module.rankAtStalk_eq_of_equiv E, Module.rankAtStalk_baseChange, hrk]

end

end CategoryTheory.Limits.IsColimit
