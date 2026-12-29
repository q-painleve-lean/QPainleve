/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Finite derived Hom concentrated in degree zero -/

public section

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]

section

variable (k : Type*) [Semiring k] [Linear k C]

/-- The nonzero shifts give no maps and the unshifted space has finrank `d`. -/
structure HasHomInDegreeZero (X Y : C) (d : ℕ) : Prop where
  /-- The unshifted Hom space is finitely generated, even when `d = 0`. -/
  finite : Module.Finite k (X ⟶ Y)
  /-- Finrank of the unshifted Hom space. -/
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
  exact (Linear.homCongr k e ((shiftFunctor C n).mapIso f)).toEquiv.subsingleton_congr.mp
    (h.vanishing n hn)

/-- Transport the calculation along a map inducing bijections in every shift. -/
theorem of_bijective_precomp (h : HasHomInDegreeZero k X Y d) (p : X ⟶ X')
    (hb : ∀ n : ℤ, Function.Bijective (fun g : X' ⟶ Y⟦n⟧ ↦ p ≫ g)) :
    HasHomInDegreeZero k X' Y d := by
  let e (n : ℤ) := LinearEquiv.ofBijective (Linear.leftComp k (Y⟦n⟧) p) (hb n)
  let f : Y⟦(0 : ℤ)⟧ ≅ Y := (shiftFunctorZero C ℤ).app Y
  let g := ((Linear.homCongr k (Iso.refl X') f).symm.trans (e 0)).trans
    (Linear.homCongr k (Iso.refl X) f)
  have := h.finite
  refine ⟨Module.Finite.equiv g.symm, g.finrank_eq.trans h.finrank, fun n hn ↦ ?_⟩
  exact (e n).toEquiv.subsingleton_congr.mpr (h.vanishing n hn)

end HasHomInDegreeZero

end

namespace HasHomInDegreeZero

variable {k : Type*} [Ring k] [StrongRankCondition k] [IsDomain k] [Linear k C] {X Y : C}
    [Module.IsTorsionFree k (X ⟶ Y)]

/-- For torsion-free Hom, zero rank expresses orthogonality in all degrees. -/
theorem subsingleton (h : HasHomInDegreeZero k X Y 0) (n : ℤ) :
    Subsingleton (X ⟶ Y⟦n⟧) := by
  by_cases hn : n = 0
  · subst n
    have := h.finite
    let e : Y⟦(0 : ℤ)⟧ ≅ Y := (shiftFunctorZero C ℤ).app Y
    exact e.homToEquiv.subsingleton_congr.mpr
      (Module.finrank_zero_iff.mp h.finrank)
  exact h.vanishing n hn

/-- Rank zero for torsion-free Hom is equivalent to vanishing in every shift. -/
theorem zero_iff :
    HasHomInDegreeZero k X Y 0 ↔ ∀ n : ℤ, Subsingleton (X ⟶ Y⟦n⟧) := by
  refine ⟨fun h ↦ h.subsingleton, fun h ↦ ?_⟩
  have : Subsingleton (X ⟶ Y) :=
    ((shiftFunctorZero C ℤ).app Y).homToEquiv.subsingleton_congr.mp (h 0)
  exact ⟨inferInstance, Module.finrank_zero_of_subsingleton, fun n _ ↦ h n⟩

end HasHomInDegreeZero

end CategoryTheory
