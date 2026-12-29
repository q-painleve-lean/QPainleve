/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Functor.FiberRel.Basic
public import QPainleve.CategoryTheory.Quotient.ScalarOrbit

/-! # Scalar orbits on diagrams of categories -/

public noncomputable section

open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe v u

namespace CategoryTheory.Pseudofunctor.FiberRel

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat.{v, u}}
    {D : LocallyDiscrete B ⥤ᵖ Cat.{v, u}}
    {G : LocallyDiscrete B → Type*} [∀ i, Group (G i)]
    (s : ∀ i, G i →* Aut (𝟭 (F.obj i)))
    (hs : ∀ {i j} (f : i ⟶ j) (X : F.obj i) (g : G i), ∃ k : G j,
      (F.map f).toFunctor.map ((s i g).asIso.hom.app X) =
        (s j k).asIso.hom.app ((F.map f).toFunctor.obj X))

/-- The orbits are compatible if transition functors take scalar maps to scalar maps.
The groups need not be constant, nor the actions faithful. -/
def scalarOrbit : FiberRel F where
  rel i := MonoidHom.scalarOrbit (s i)
  map {i j} f {V W a b} h := by
    obtain ⟨g, rfl⟩ := (MonoidHom.scalarOrbit_iff _ _ _).mp h
    obtain ⟨k, hk⟩ := hs f W g
    apply (MonoidHom.scalarOrbit_iff _ _ _).mpr
    exact ⟨k, by rw [Functor.map_comp, hk]⟩

@[simp] theorem scalarOrbit_rel (i : LocallyDiscrete B) :
    (scalarOrbit s hs).rel i = (s i).scalarOrbit := (rfl)

instance (i : LocallyDiscrete B) : Congruence ((scalarOrbit s hs).rel i) := by
  rw [scalarOrbit_rel]
  infer_instance

instance (i : LocallyDiscrete B) :
    (Quotient.functor ((scalarOrbit s hs).rel i)).ReflectsIsomorphisms := by
  rw [scalarOrbit_rel]
  infer_instance

/-- The pointwise scalar condition needed to construct a strict lift. -/
theorem respects_scalarOrbit_iff (η : F ⟶ D) :
    (scalarOrbit s hs).Respects η ↔
      ∀ i (X : F.obj i) (g : G i), (η.app i).toFunctor.map ((s i g).asIso.hom.app X) = 𝟙 _ := by
  simp only [respects_iff, scalarOrbit_rel]
  exact forall_congr' fun i ↦
    (MonoidHom.respects_scalarOrbit_iff (s i) (η.app i).toFunctor).trans forall_comm

@[simp] theorem projection_app_map_scalarOrbit (i : LocallyDiscrete B) (X : F.obj i) (g : G i) :
    ((scalarOrbit s hs).projection.app i).toFunctor.map ((s i g).asIso.hom.app X) = 𝟙 _ :=
  (respects_scalarOrbit_iff s hs _).mp (scalarOrbit s hs).respects_projection i X g

end CategoryTheory.Pseudofunctor.FiberRel
