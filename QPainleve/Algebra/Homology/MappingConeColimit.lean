/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic

/-!
# Colimits of mapping cones

A map between colimiting cocones of cochain complexes induces a colimiting cocone
on the diagram of mapping cones. This only uses the degreewise biproduct formula,
so the shape need not be filtered and the ambient category need not be abelian.
-/

public section

open CategoryTheory Limits HomologicalComplex

open CochainComplex CochainComplex.mappingCone

namespace CategoryTheory.NatTrans

variable {C J : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  [Category* J] {F G : J ⥤ CochainComplex C ℤ} (τ : F ⟶ G)
  {c : Cocone F} {c' : Cocone G} (φ : c.pt ⟶ c'.pt)
  (w : ∀ j, τ.app j ≫ c'.ι.app j = c.ι.app j ≫ φ)

-- The leg formulas require the cocone point to reduce definitionally to the mapping cone.
/-- The cocone induced by commuting squares with common bottom edge `φ`. -/
@[expose, simps]
noncomputable def mappingConeCocone : Cocone τ.mappingConeFunctor where
  pt := mappingCone φ
  ι :=
    { app j := mappingCone.map _ _ (c.ι.app j) (c'.ι.app j) (w j)
      naturality j k f := by
        dsimp [NatTrans.mappingConeFunctor]
        rw [Category.comp_id, ← mappingCone.map_comp]
        congr 1 <;> simp }

private noncomputable abbrev leftCocone (i : ℤ)
    (s : Cocone (τ.mappingConeFunctor ⋙ eval C _ i)) :
    Cocone (F ⋙ eval C _ (i + 1)) where
  pt := s.pt
  ι :=
    { app j := (inl (τ.app j)).v (i + 1) i (by lia) ≫ s.ι.app j
      naturality j k f := by
        have h := s.w f
        dsimp [NatTrans.mappingConeFunctor] at h ⊢
        rw [Category.comp_id, ← inl_v_map_f_assoc _ _ _ (G.map f) (τ.naturality f).symm, h] }

private noncomputable abbrev rightCocone (i : ℤ)
    (s : Cocone (τ.mappingConeFunctor ⋙ eval C _ i)) :
    Cocone (G ⋙ eval C _ i) where
  pt := s.pt
  ι :=
    { app j := (inr (τ.app j)).f i ≫ s.ι.app j
      naturality j k f := by
        have h := s.w f
        dsimp [NatTrans.mappingConeFunctor] at h ⊢
        rw [Category.comp_id, ← inr_f_map_f_assoc _ _ (F.map f) _ (τ.naturality f).symm, h] }

/-- Taking the mapping cone of the colimit map computes the colimit of the cones. -/
noncomputable def isColimitMappingConeCocone
    [∀ i : ℤ, PreservesColimit F (eval C (ComplexShape.up ℤ) i)]
    [∀ i : ℤ, PreservesColimit G (eval C (ComplexShape.up ℤ) i)]
    (hc : IsColimit c) (hc' : IsColimit c') : IsColimit (τ.mappingConeCocone φ w) := by
  apply isColimitOfEval
  intro i
  let l := isColimitOfPreserves (eval C _ (i + 1)) hc
  let r := isColimitOfPreserves (eval C _ i) hc'
  refine
    { desc := fun s ↦ (fst φ).val.v i (i + 1) rfl ≫ l.desc (leftCocone τ i s) +
        (snd φ).v i i (add_zero i) ≫ r.desc (rightCocone τ i s)
      fac := ?_
      uniq := ?_ }
  · intro s j
    have hl := l.fac (leftCocone τ i s) j
    have hr := r.fac (rightCocone τ i s) j
    dsimp [leftCocone, rightCocone] at hl hr
    apply ext_from (τ.app j) (i + 1) i rfl
    · erw [inl_v_map_f_assoc _ _ _ _ (w j)]
      simpa [Preadditive.comp_add] using hl
    · erw [inr_f_map_f_assoc _ _ _ _ (w j)]
      simpa [Preadditive.comp_add] using hr
  · intro s m hm
    apply ext_from φ (i + 1) i rfl
    · apply l.hom_ext
      intro j
      specialize hm j
      dsimp at hm ⊢
      simp only [Preadditive.comp_add, inl_v_fst_v_assoc, inl_v_snd_v_assoc, zero_comp, add_zero]
      rw [show (c.ι.app j).f (i + 1) ≫ l.desc (leftCocone τ i s) = _ from l.fac _ j]
      erw [← inl_v_map_f_assoc _ _ _ (c'.ι.app j) (w j), hm]
    · apply r.hom_ext
      intro j
      specialize hm j
      dsimp at hm ⊢
      simp only [Preadditive.comp_add, inr_f_fst_v_assoc, inr_f_snd_v_assoc, zero_comp, zero_add]
      rw [show (c'.ι.app j).f i ≫ r.desc (rightCocone τ i s) = _ from r.fac _ j]
      erw [← inr_f_map_f_assoc _ _ (c.ι.app j) _ (w j), hm]

end CategoryTheory.NatTrans
