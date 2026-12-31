/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Tensor
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Invertible
public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Action

/-! # Transport of scalar flags by an invertible weight -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Mod (weightAction)
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Subobject hiding pullback
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {L M : Y.Modules}

namespace Filtration.Action

variable {A : Y.Modules} [MonObj A] (W : Mod Y.Modules A) (j : L ⟶ A)

variable [SheafOfModules.isInvertible Y L] [IsIso (weightAction W j)]

/-- A weight carrying a scalar relation `b' j = r j b` transports
the ordered flag and multiplies each scalar by `r`. -/
theorem isScalarFlag_actionImage {n : ℕ} {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ}
    {U V : Subobject W.X} {F : Fin (n + 1) → Subobject W.X}
    {b b' : W.X ⟶ W.X} (h : IsScalarFlag b t d U V F) (r : Γ(Y, ⊤))
    (he : (L ⊗ W.X).globalSectionsSmul r ≫ L ◁ b ≫ weightAction W j =
      weightAction W j ≫ b') :
    IsScalarFlag b' (fun i ↦ t i * r) d (actionImage W j U) (actionImage W j V)
      (actionImage W j ∘ F) := by
  have hl : isVectorBundleOfRank Y 1 L := by
    rw [isVectorBundleOfRank_one]
    infer_instance
  have h' := (h.tensor hl).smul r
  have ht := h'.mapIso (b := _) (c := b') (asIso (weightAction W j))
    (by rw [Category.assoc]; exact he)
  simpa only [one_mul, actionImage_eq_mapIso, Function.comp_def] using ht

end Filtration.Action

end AlgebraicGeometry.Scheme.Modules
