/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Complex
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Flat
public import TauCeti.AlgebraicGeometry.Modules.Derived.Pullback
public import QPainleve.AlgebraicGeometry.Modules.Flat.Double

/-! # Derived pullback of a filtration diagonal

The ambient complex computes its own derived pullbacks. No choice of a
common lower bound, even locally on the source of the pullback, enters
the comparison isomorphism.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject HomologicalComplex MonoidalCategory
open CategoryTheory.Limits hiding pullback
open DerivedCategory

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules}

namespace Filtration

variable {I : Type*} [Fintype I] {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (hg : ∀ i n, IsFlatOver
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))) (𝟙 Y))

local notation "cut" c:arg => fun i ↦ P i (c i)
local notation "diag" U:arg => double (quotientDiagonal U) ComplexShape.up_rel_zero_one

include ha he hg in
/-- The diagonal at every cut is K-flat even if the grades are only flat
and have no prescribed ranks. -/
theorem HasLocalDiagonalIndex.isKFlat_double (h : HasLocalDiagonalIndex P d e) (c : I → ℤ) :
    CochainComplex.IsKFlat (diag (cut c)) := by
  refine isKFlat_double_of_isFlatOver _ _ (h.isFlatOver ha he (fun i n _ ↦ hg i n) _) ?_
  exact (flatOver _).prop_product fun i ↦
    isFlatOver_cokernel_of_int_grades (ha i) (he i) (c i) fun n _ ↦ hg i n

variable [HasDerivedCategory.{v} Y.Modules] [HasDerivedCategory.{w} T.Modules]

/-- Derived pullback is computed by the diagonal on the pullback images.
The comparison is the derived counit followed by the termwise identification. -/
def HasLocalDiagonalIndex.derivedPullbackDiagonalIso (h : HasLocalDiagonalIndex P d e)
    (c : I → ℤ) (g : T ⟶ Y) :
    g.derivedPullback.obj (Q.obj (diag (cut c))) ≅
      Q.obj (diag (fun i ↦ pulled g (P i (c i)))) := by
  have := h.isKFlat_double ha he hg c
  exact g.derivedPullbackKFlatIso (diag (cut c)) ≪≫
    Q.mapIso (pulledDiagonalComplexIso (cut c) g)

/-- The comparison first computes derived pullback on the K-flat complex
and then identifies the pulled-back diagonal term by term. -/
theorem HasLocalDiagonalIndex.derivedPullbackDiagonalIso_def (h : HasLocalDiagonalIndex P d e)
    (c : I → ℤ) (g : T ⟶ Y) :
    letI := h.isKFlat_double ha he hg c
    h.derivedPullbackDiagonalIso ha he hg c g =
      g.derivedPullbackKFlatIso (diag (cut c)) ≪≫ Q.mapIso (pulledDiagonalComplexIso (cut c) g) :=
  (rfl)

end Filtration

end AlgebraicGeometry.Scheme.Modules
