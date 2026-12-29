/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Module.Torsion.Field

/-! # Finite-dimensional derived Hom concentrated in degree zero -/

public section

open CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    (k : Type*) [Field k] [Linear k C]

/-- The nonzero shifts give no maps and the unshifted space has dimension `d`. -/
structure HasHomInDegreeZero (X Y : C) (d : ℕ) : Prop where
  /-- The unshifted Hom space is finite-dimensional, even when `d = 0`. -/
  finite : Module.Finite k (X ⟶ Y)
  /-- Dimension of the unshifted Hom space. -/
  finrank : Module.finrank k (X ⟶ Y) = d
  /-- Maps to all nonzero shifts vanish. -/
  vanishing (n : ℤ) : n ≠ 0 → Subsingleton (X ⟶ Y⟦n⟧)

namespace HasHomInDegreeZero

variable {k} {X Y X' Y' : C} {d : ℕ}

/-- Transport the calculation along isomorphisms of the two arguments. -/
theorem of_iso (h : HasHomInDegreeZero k X Y d) (e : X ≅ X') (f : Y ≅ Y') :
    HasHomInDegreeZero k X' Y' d := by
  let g := Linear.homCongr k e f
  have := h.finite
  refine ⟨Module.Finite.equiv g, g.finrank_eq.symm.trans h.finrank, fun n hn ↦ ?_⟩
  exact (e.homCongr ((shiftFunctor C n).mapIso f)).subsingleton_congr.mp (h.vanishing n hn)

/-- Zero dimension expresses orthogonality in all degrees. -/
theorem subsingleton (h : HasHomInDegreeZero k X Y 0) (n : ℤ) :
    Subsingleton (X ⟶ Y⟦n⟧) := by
  by_cases hn : n = 0
  · subst n
    have := h.finite
    let e : Y⟦(0 : ℤ)⟧ ≅ Y := (shiftFunctorZero C ℤ).app Y
    exact e.homToEquiv.subsingleton_congr.mpr
      (Module.finrank_zero_iff.mp h.finrank)
  exact h.vanishing n hn

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- Pass from the middle term to the cone when the first term is left orthogonal. -/
theorem of_distTriang {T : Triangle C} (h : HasHomInDegreeZero k T.obj₂ Y d)
    (ht : T ∈ distTriang _) (hv : ∀ n : ℤ, Subsingleton (T.obj₁ ⟶ Y⟦n⟧)) :
    HasHomInDegreeZero k T.obj₃ Y d := by
  have ho : (singleton Y).triangEnvelope.leftOrthogonal T.obj₁ := by
    rw [leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff]
    exact fun n f ↦ (hv n).elim f 0
  have hb := (leftOrthogonal_obj₁_iff_bijective_precomp ht Y).mp ho
  let e (n : ℤ) := LinearEquiv.ofBijective (Linear.leftComp k (Y⟦n⟧) T.mor₂) (hb n)
  let f : Y⟦(0 : ℤ)⟧ ≅ Y := (shiftFunctorZero C ℤ).app Y
  let g := ((Linear.homCongr k (Iso.refl T.obj₃) f).symm.trans (e 0)).trans
    (Linear.homCongr k (Iso.refl T.obj₂) f)
  have := h.finite
  refine ⟨Module.Finite.equiv g.symm, g.finrank_eq.trans h.finrank, fun n hn ↦ ?_⟩
  exact (e n).toEquiv.subsingleton_congr.mpr (h.vanishing n hn)

end HasHomInDegreeZero

/-- Vanishing of all shifted maps from a family propagates to its thick closure. -/
theorem ObjectProperty.subsingleton_hom_shift_of_mem_triangEnvelope
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Limits.HasZeroObject C] [Pretriangulated C]
    {ι : Type*} {G : ι → C} {A B : C} (ha : (ofObj G).triangEnvelope A)
    (hv : ∀ i, ∀ n : ℤ, Subsingleton (G i ⟶ B⟦n⟧)) (n : ℤ) :
    Subsingleton (A ⟶ B⟦n⟧) := by
  have hh : (ofObj G).triangEnvelope ≤ (singleton B).triangEnvelope.leftOrthogonal := by
    rw [triangEnvelope_le_iff, ofObj_le_iff]
    intro i
    rw [leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff]
    exact fun j f ↦ (hv i j).elim f 0
  have hx := hh _ ha
  rw [leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff] at hx
  exact ⟨fun f g ↦ (hx n f).trans (hx n g).symm⟩

end CategoryTheory
