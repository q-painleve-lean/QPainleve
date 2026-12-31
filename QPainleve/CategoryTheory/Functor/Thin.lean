/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Groupoid.Basic

/-! # Thin targets of full essentially surjective functors out of groupoids -/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

/-- When every object and arrow is represented, it suffices to check
triviality of the image of each automorphism group. -/
theorem isThin_iff_ker_mapAut_eq_top [IsGroupoid C] [F.Full] [F.EssSurj] :
    Quiver.IsThin D ↔ ∀ X, (F.mapAut X).ker = ⊤ := by
  constructor
  · intro h X
    exact top_unique fun g _ ↦ MonoidHom.mem_ker.mpr (by
      apply Aut.ext
      apply Iso.ext
      exact Subsingleton.elim _ _)
  · intro h A B
    let e := Iso.homCongr (F.objObjPreimageIso A).symm (F.objObjPreimageIso B).symm
    constructor
    intro f g
    apply e.injective
    obtain ⟨a, ha⟩ := F.map_surjective (e f)
    obtain ⟨b, hb⟩ := F.map_surjective (e g)
    rw [← ha, ← hb]
    have he : Aut.of (asIso a ≪≫ (asIso b).symm) ∈ (F.mapAut _).ker := by
      rw [h]
      exact Subgroup.mem_top _
    have h' := congrArg (fun z ↦ z.asIso.hom) (MonoidHom.mem_ker.mp he)
    change F.map (a ≫ CategoryTheory.inv b) = 𝟙 _ at h'
    rw [map_comp, map_inv, IsIso.comp_inv_eq] at h'
    simpa using h'

end CategoryTheory.Functor
