/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Functor.FibreRel.Lift
public import QPainleve.CategoryTheory.Quotient.ScalarOrbit

/-! # Scalar orbits on diagrams of categories -/

public noncomputable section

open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe v u

namespace CategoryTheory.Pseudofunctor.FibreRel

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat.{v, u}}
    {D : LocallyDiscrete B ⥤ᵖ Cat.{v, u}}
    {G : LocallyDiscrete B → Type*} [∀ i, Group (G i)]
    (s : ∀ i, G i →* Aut (𝟭 (F.obj i)))
    (hs : ∀ {i j} (f : i ⟶ j) (X : F.obj i) (g : G i), ∃ k : G j,
      (F.map f).toFunctor.map ((s i g).asIso.hom.app X) =
        (s j k).asIso.hom.app ((F.map f).toFunctor.obj X))

/-- The orbits are compatible if transition functors take scalar maps to scalar maps.
The groups need not be constant, nor the actions faithful. -/
@[expose] def scalarOrbit : FibreRel F where
  rel i := HomRel.scalarOrbit (s i)
  map {i j} f {V W a b} h := by
    obtain ⟨g, rfl⟩ := h
    obtain ⟨k, hk⟩ := hs f W g
    exact ⟨k, by rw [Functor.map_comp, hk]⟩

/-- Precomposition with the quotient projection is fully faithful.
Its essential image detects precisely the transformations killing scalars. -/
theorem mem_essImage_scalarOrbit_iff (η : F ⟶ D) :
    (precomp D (scalarOrbit s hs).projection).essImage η ↔
      ∀ i (X : F.obj i) (g : G i), (η.app i).toFunctor.map ((s i g).asIso.hom.app X) = 𝟙 _ := by
  rw [mem_essImage_precomp_iff]
  constructor
  · intro h i X g
    exact (h i X X _ (𝟙 X) ⟨g⁻¹, by simp⟩).trans ((η.app i).toFunctor.map_id X)
  · rintro h i V W a b ⟨g, rfl⟩
    rw [Functor.map_comp, h]
    exact (Category.comp_id _).symm

end CategoryTheory.Pseudofunctor.FibreRel
