/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Graded.Realization

/-! # Fullness of cohomology and formality -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

instance : (gradedHomologyFunctor C).ReflectsIsomorphisms where
  reflects f _ := (DerivedCategory.isIso_iff C f).mpr fun i ↦
    GradedObject.isIso_apply_of_isIso ((gradedHomologyFunctor C).map f) i

/-- An object is formal exactly when its cohomology comparison lifts to a morphism
out of the complex of its graded pieces. -/
theorem mem_essImage_ofGradedObject_iff (K : DerivedCategory C) :
    (ofGradedObject C).essImage K ↔
      ∃ f : (ofGradedObject C).obj ((gradedHomologyFunctor C).obj K) ⟶ K,
        (gradedHomologyFunctor C).map f =
          (ofGradedObjectCompGradedHomologyFunctorIso C).hom.app
            ((gradedHomologyFunctor C).obj K) := by
  let G := gradedHomologyFunctor C
  let F := ofGradedObject C
  let e := ofGradedObjectCompGradedHomologyFunctorIso C
  constructor
  · rintro ⟨X, ⟨u⟩⟩
    let a := (F ⋙ G).preimage (e.hom.app (G.obj K) ≫ G.map u.inv)
    refine ⟨F.map a ≫ u.hom, ?_⟩
    change G.map _ = e.hom.app (G.obj K)
    rw [G.map_comp, show G.map (F.map a) = _ from (F ⋙ G).map_preimage _,
      Category.assoc, ← G.map_comp, u.inv_hom_id, G.map_id]
    exact Category.comp_id _
  · rintro ⟨f, hf⟩
    have : IsIso (G.map f) := hf.symm ▸ inferInstanceAs (IsIso (e.hom.app (G.obj K)))
    have := isIso_of_reflects_iso f G
    exact ⟨_, ⟨asIso f⟩⟩

/-- Fullness of cohomology is equivalent to formality of every object. -/
theorem full_gradedHomologyFunctor_iff :
    (gradedHomologyFunctor C).Full ↔ (ofGradedObject C).EssSurj := by
  let G := gradedHomologyFunctor C
  let F := ofGradedObject C
  constructor
  · intro h
    refine ⟨fun K ↦ (mem_essImage_ofGradedObject_iff C K).mpr ?_⟩
    exact G.map_surjective _
  · intro h
    refine ⟨fun {K L} f ↦ ?_⟩
    obtain ⟨X, ⟨u⟩⟩ := h.mem_essImage K
    obtain ⟨Y, ⟨v⟩⟩ := h.mem_essImage L
    obtain ⟨a, ha⟩ := (F ⋙ G).map_surjective (G.map u.hom ≫ f ≫ G.map v.inv)
    refine ⟨u.inv ≫ F.map a ≫ v.hom, ?_⟩
    change G.map (F.map a) = _ at ha
    change G.map _ = _
    rw [G.map_comp, G.map_comp, ha]
    simp only [Functor.comp_obj, Category.assoc, Iso.inv_hom_id_map, Iso.inv_hom_id_map_assoc]
    exact Category.comp_id _

end DerivedCategory
