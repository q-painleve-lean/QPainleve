/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Detection
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Twist
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction
import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Preservation
import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Adjunction
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
import TauCeti.CategoryTheory.Triangulated.Generators

/-! # Generators from a direct image test with two twists -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{v} Y.Modules] (f : X ⟶ Y)
    [CompactSpace Y] [QuasiSeparatedSpace Y] [QuasiCompact f] [QuasiSeparated f]
    {ι : Type*} [_root_.Small.{u} ι]

/-- If direct image and direct image after twisting by `L` jointly detect zero on
quasi-coherent complexes, pullbacks of perfect generators and their twists by `L.dual`
generate all perfect complexes on the source. -/
theorem triangEnvelope_derivedPullback_twist_eq_isPerfect (L : InvertibleSheaf X)
    (h : ∀ K, DQCoh X K → IsZero (f.totalDirectImage.obj K) →
      IsZero (f.totalDirectImage.obj ((derivedTensorRight L).obj K)) → IsZero K)
    (B : ι → DerivedCategory Y.Modules) (hB : (ofObj B).triangEnvelope = isPerfect Y) :
    (ofObj (Sum.elim (f.derivedPullback.obj ∘ B)
      ((derivedTensorRight L.dual).obj ∘ f.derivedPullback.obj ∘ B))).triangEnvelope =
      isPerfect X := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : Nonempty ι := by
    rcases isEmpty_or_nonempty ι with he | hn
    · have hb : ofObj B = ⊥ := bot_unique fun _ ⟨i⟩ ↦ (he.false i).elim
      have hz := (isPerfect Y).prop_of_isZero (isZero_zero _)
      rw [← hB, hb, triangEnvelope_bot] at hz
      exact False.elim hz
    · exact hn
  let A := f.derivedPullback.obj ∘ B
  let D := (derivedTensorRight L.dual).obj ∘ A
  have hA (i : ι) : isPerfect X (A i) := f.isPerfect_le_inverseImage_derivedPullback _
    (hB ▸ (ofObj B).le_triangEnvelope _ (ofObj_apply B i))
  refine triangEnvelope_eq_isPerfect_of_isZero (Sum.elim A D) ?_ ?_
  · rintro (i | i)
    · exact hA i
    · exact isPerfect_derivedTensorRight L.dual (hA i)
  intro K hK ho
  have h₀ : (ofObj A).triangEnvelope ≤ (ofObj (Sum.elim A D)).triangEnvelope :=
    monotone_triangEnvelope ((ofObj_le_iff _ _).mpr fun i ↦
      ofObj_apply (Sum.elim A D) (.inl i))
  have h₁ : (ofObj D).triangEnvelope ≤ (ofObj (Sum.elim A D)).triangEnvelope :=
    monotone_triangEnvelope ((ofObj_le_iff _ _).mpr fun i ↦
      ofObj_apply (Sum.elim A D) (.inr i))
  let adj := f.derivedPullbackTotalDirectImageAdjunction
  apply h K hK
  · exact (adj.isZero_iff_rightOrthogonal_of_triangEnvelope_eq_isPerfect B A hB
      (fun _ ↦ ⟨Iso.refl _⟩) (K := K) (f.totalDirectImage_mem_DQCoh hK)).mpr
      fun _ g hg ↦ ho g (h₀ _ hg)
  · let a₀ : tensorRight L.dual.obj ⊣ tensorRight L.obj := by
      rw [← L.tensorRightDualEquivalence_functor, ← L.tensorRightDualEquivalence_inverse]
      exact L.tensorRightDualEquivalence.toAdjunction
    let a : derivedTensorRight L.dual ⊣ derivedTensorRight L := a₀.mapDerivedCategory
    exact ((adj.comp a).isZero_iff_rightOrthogonal_of_triangEnvelope_eq_isPerfect
      B D hB
      (fun _ ↦ ⟨Iso.refl _⟩) (K := K) (f.totalDirectImage_mem_DQCoh (hK.derivedTensorRight L))).mpr
      fun _ g hg ↦ ho g (h₁ _ hg)

end AlgebraicGeometry.Scheme.Hom
