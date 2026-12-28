/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Grade
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Quotient
import QPainleve.AlgebraicGeometry.VectorBundle.Tensor

/-! # The rank of a grade in the orbit of degree zero -/

public noncomputable section

open CategoryTheory MonoidalCategory Subobject
open CategoryTheory.Limits hiding pullback
open TauCeti SubquotientPresentation TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram Action

variable {Y : Scheme.{u}} {I D : Type*} {A : Y.Modules} [MonObj A] {n : I → ℕ}
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}

namespace Ordered

variable (X : Ordered j w b t d) (i : I) (m : D)

variable [SheafOfModules.isInvertible Y (L m)] [IsIso (weightAction X.obj.W (j m))]

/-- Comparison from the degree-zero piece tensored with a homogeneous line
to the grade at its degree. -/
def gradeShiftIso (k : ℤ) (hk : w m i = k) :
    L m ⊗ grade X i ≅ cokernel (ofLE _ _
      (X.property.steps.antitone i (Int.le_add_one (le_refl k)))) :=
  actionIntervalIso X.obj.W (j m) (one_le_zero X i) _
    (by rw [X.property.homogeneous, hk, add_comm]) (by rw [X.property.homogeneous, hk, zero_add])

/-- On the quotient projections the grade shift is the homogeneous
action restricted to the degree-zero stage. -/
@[reassoc (attr := simp)] theorem whiskerLeft_π_gradeShiftIso_hom (k : ℤ) (hk : w m i = k) :
    L m ◁ cokernel.π (ofLE _ _ (one_le_zero X i)) ≫ (gradeShiftIso X i m k hk).hom =
      (filtration X.obj i k).factorThru _ (factors_weightAction X.obj.W (j m)
        (V := filtration X.obj i 0) (by rw [X.property.homogeneous, hk, zero_add])) ≫
          cokernel.π (ofLE _ _ (X.property.steps.antitone i (Int.le_add_one (le_refl k)))) := by
  rw [gradeShiftIso, whiskerLeft_π_actionIntervalIso_hom]

/-- No commutation relation with the boundary operator is needed to
control the rank. It suffices that the step lies in the orbit of zero. -/
theorem grade_rank_of_weight (k : ℤ) (hk : w m i = k) :
    isVectorBundleOfRank Y (∑ z, d i z)
      (cokernel (ofLE _ _ (X.property.steps.antitone i (Int.le_add_one (le_refl k))))) := by
  have hl : isVectorBundleOfRank Y 1 (L m) := by
    rw [isVectorBundleOfRank_one]
    infer_instance
  apply (isVectorBundleOfRank Y _).prop_of_iso (gradeShiftIso X i m k hk)
  simpa only [one_mul] using isVectorBundleOfRank_tensor hl (grade_rank X i)

end Ordered

end AlgebraicGeometry.Scheme.Modules.Filtration
