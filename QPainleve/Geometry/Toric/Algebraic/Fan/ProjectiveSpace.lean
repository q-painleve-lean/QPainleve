/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Fan.Ray
public import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Basic

/-!
# Primitive rays of the projective-space fan

The primitive ray generators of the fan of projective space are the vectors of
the chosen basis and the negative of their sum. This identifies the rays in the
native `Fan.projectiveSpace` with its defining family of lattice vectors.

## Main declarations

* `TauCeti.Toric.Fan.range_primitiveGenerator_projectiveSpace`: the primitive ray generators of
  `Fan.projectiveSpace b hi` are precisely `Set.range (projectiveSpaceGenerator b)`.
-/

public section

open Module PointedCone

namespace TauCeti.Toric.Fan

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

/-- For a positive-dimensional projective-space fan the prescribed lattice vectors are
exactly the primitive generators of the actual rays of the fan. -/
theorem range_primitiveGenerator_projectiveSpace [Fintype ι] [Nonempty ι]
    (b : Basis ι ℤ N) (hi : IsIntegralLattice i) :
    Set.range (Ray.primitiveGenerator (Phi := projectiveSpace b hi)) =
      Set.range (projectiveSpaceGenerator b) := by
  classical
  have hprim (k : Option ι) : IsPrimitive (projectiveSpaceGenerator b k) := by
    cases k with
    | some j => simpa only [projectiveSpaceGenerator_some] using b.isPrimitive j
    | none =>
      obtain ⟨j⟩ := ‹Nonempty ι›
      exact isPrimitive_def.mpr ⟨-b.coord j, by simp⟩
  ext v
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨S, -, hS⟩ := (mem_projectiveSpace_cones b hi).mp r.toCone.property
    have hnonempty : S.Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦
      r.toCone_ne_bot _ (by rw [← hS, h, projectiveSpaceCone_empty])
    obtain ⟨k, hk⟩ := hnonempty
    have hm : i (projectiveSpaceGenerator b k) ∈ r.toCone.val := by
      rw [← hS, projectiveSpaceCone_def]
      exact subset_hull (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hk))
    exact ⟨k, (r.primitiveGenerator_eq_iff.mpr ⟨hm, hprim k⟩).symm⟩
  · rintro ⟨k, rfl⟩
    have hC : hull ℝ {i (projectiveSpaceGenerator b k)} ∈ (projectiveSpace b hi).cones :=
      (mem_projectiveSpace_cones b hi).mpr ⟨{k}, Set.singleton_ne_univ k,
        by rw [projectiveSpaceCone_def, Set.image_singleton, Set.image_singleton]⟩
    exact ⟨Ray.ofPrimitiveGenerator (hprim k) hC,
      Ray.primitiveGenerator_ofPrimitiveGenerator (hprim k) hC⟩

end TauCeti.Toric.Fan
