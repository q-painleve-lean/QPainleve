/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Grade
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Flat
public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Flat

/-! # Flatness of ordered filtrations and all their principal parts

The flag at degree zero refines the integer filtration. Its intermediate
labels give flat principal parts by descending induction from the last
label. A local diagonal index then makes the labels themselves flat.
-/

public section

open CategoryTheory MonoidalCategory Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {π : Y ⟶ T}

open RayDiagram

variable {I D : Type*} {A : Y.Modules} [MonObj A] {n : I → ℕ}
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}

namespace Ordered

variable (X : Ordered j w b t d)

/-- Flat grades suffice for flatness of the principal parts at every label,
including the intermediate steps of every flag. No index is needed. -/
theorem isFlatOver_cokernel_label [Flat π] (hg : ∀ i k, IsFlatOver (X.grade i k) π)
    (l : RayIndex n) : IsFlatOver (cokernel (X.obj.step l ()).arrow) π := by
  have hf (i : I) (k : ℤ) : IsFlatOver (cokernel (filtration X.obj i k).arrow) π :=
    isFlatOver_cokernel_of_int_grades (X.property.steps.antitone i)
      (X.property.steps.iSup_eq_top i) k (fun m _ ↦ hg i m)
  rcases l with ⟨i, k⟩ | ⟨i, r⟩
  · rw [← filtration_def]
    exact hf i k
  · rw [← flag_def]
    exact (X.property.flags i).isFlatOver_cokernel (hf i 0) r

/-- All labels and the ambient module are flat over the base for any local
index. Stability and epimorphy of the degree-zero diagonal are unnecessary. -/
theorem isFlatOver_of_localIndex [Fintype I] {e : ℤ} {D' : I → ℕ}
    (hi : HasLocalDiagonalIndex (filtration X.obj) D' e)
    (hg : ∀ i k, IsFlatOver (X.grade i k) (𝟙 Y)) (π : Y ⟶ T) [Flat π] :
    X.obj.W.X.IsFlatOver π ∧ ∀ l : RayIndex n,
      IsFlatOver (X.obj.step l () : Y.Modules) π ∧
      IsFlatOver (cokernel (X.obj.step l ()).arrow) π := by
  have hw := hi.isFlatOver X.property.steps.antitone X.property.steps.iSup_eq_top
    (fun i k _ ↦ hg i k) π
  refine ⟨hw, fun l ↦ ?_⟩
  have hq : IsFlatOver (cokernel (X.obj.step l ()).arrow) π := by
    have := isFlatOver_id_iff.mp (X.isFlatOver_cokernel_label hg l)
    exact IsFlatOver.of_flat π
  have hs := TauCeti.cokernelSequence_shortExact (X.obj.step l ()).arrow
  exact ⟨(hs.isFlatOver_X₂_iff_of_isFlatOver_X₃ hq).mp hw, hq⟩

end Ordered

end AlgebraicGeometry.Scheme.Modules.Filtration
