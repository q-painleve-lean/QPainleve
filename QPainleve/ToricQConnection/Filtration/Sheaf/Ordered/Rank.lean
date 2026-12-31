/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Grade
import QPainleve.AlgebraicGeometry.VectorBundle.Tensor

/-! # The rank of a grade in the orbit of degree zero -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (weightAction)
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram Action

variable {Y : Scheme.{u}} {I D : Type*} {A : Y.Modules} [MonObj A] {n : I → ℕ}
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}

namespace Ordered

variable (X : Ordered j w b t d) (i : I) (m : D)

variable [SheafOfModules.isInvertible Y (L m)] [IsIso (weightAction X.obj.W (j m))]

/-- No commutation relation with the boundary operator is needed to
control the rank. It suffices that the step lies in the orbit of zero. -/
theorem grade_rank_of_weight (k : ℤ) (hk : w m i = k) :
    isVectorBundleOfRank Y (∑ z, d i z) (grade X i k) := by
  have hl : isVectorBundleOfRank Y 1 (L m) := by
    rw [isVectorBundleOfRank_one]
    infer_instance
  apply (isVectorBundleOfRank Y _).prop_of_iso (gradeShiftIso X i m k hk)
  simpa only [one_mul] using isVectorBundleOfRank_tensor hl (grade_rank X i)

end Ordered

end AlgebraicGeometry.Scheme.Modules.Filtration
