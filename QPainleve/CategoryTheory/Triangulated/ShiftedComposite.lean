/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# Extensions from a composite into a shift

Given distinguished triangles
`L[1] → A → P → L[2]` and `B → G → A → B[1]`, compare the composite
`L[1] → A → B[1]` with the shift of a map `s : L → B`. The cone of `s` is the
first term of a triangle with middle term `G` and last term `P`. Keeping track
of the connecting maps determines the resulting extension class up to the
kernel of the connecting homomorphism.
-/

public section

open CategoryTheory Limits Pretriangulated Preadditive

namespace CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {L A P B G D : C} {i : L⟦(1 : ℤ)⟧ ⟶ A} {p : A ⟶ P} {δ : P ⟶ L⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧}
  {u : B ⟶ G} {v : G ⟶ A} {a : A ⟶ B⟦(1 : ℤ)⟧}
  {s : L ⟶ B} {q : B ⟶ D} {b : D ⟶ L⟦(1 : ℤ)⟧}

/-- The octahedron for a factorization of a shifted morphism. The quotient map
`q` carries the map out of `B` to the inclusion of `D` into `G`, and the two
connecting morphisms compose to the negative of the original boundary. -/
theorem exists_distTriang_of_comp_eq_shift [IsTriangulated C]
    (hA : Triangle.mk i p δ ∈ distTriang C)
    (hG : Triangle.mk u v a ∈ distTriang C)
    (hD : Triangle.mk s q b ∈ distTriang C) (h : i ≫ a = s⟦1⟧') :
    ∃ (j : D ⟶ G) (t : P ⟶ D⟦(1 : ℤ)⟧),
      Triangle.mk j (v ≫ p) t ∈ distTriang C ∧ q ≫ j = u ∧ t ≫ b⟦1⟧' = -δ := by
  have hD' : Triangle.mk (s⟦1⟧') (q⟦1⟧') (-b⟦1⟧') ∈ distTriang C := by
    refine isomorphic_distinguished _
      (rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hD))) _ ?_
    exact Triangle.isoMk _ _ (Iso.refl _) (-(Iso.refl _)) (Iso.refl _)
      (by simp) (by simp) (by simp)
  have hG' : Triangle.mk a (-u⟦1⟧') (-v⟦1⟧') ∈ distTriang C :=
    rot_of_distTriang _ (rot_of_distTriang _ hG)
  let o := someOctahedron h hA hG' hD'
  obtain ⟨j, hj⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (-o.m₃)
  refine ⟨j, o.m₁, ?_, ?_, ?_⟩
  · apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    change Triangle.mk o.m₁ (-j⟦1⟧') (-(v ≫ p)⟦1⟧') ∈ distTriang C
    rw [hj, neg_neg, Functor.map_comp, ← neg_comp]
    exact o.mem
  · apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [Functor.map_comp, hj, comp_neg, o.comm₃, neg_neg]
  · simpa only [comp_neg, neg_eq_iff_eq_neg] using o.comm₂

end CategoryTheory.Triangulated
