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

/-- Only grades on the selected ray below the integer cut are needed.
For an intermediate flag label the upper endpoint is the step at zero. -/
theorem isFlatOver_cokernel_label [Flat π] (l : RayIndex n)
    (hg : ∀ m, m < Sum.elim Prod.snd (fun _ ↦ (0 : ℤ)) l →
      IsFlatOver (X.grade (Sum.elim Prod.fst Sigma.fst l) m) π) :
    IsFlatOver (cokernel (X.obj.step l ()).arrow) π := by
  rcases l with ⟨i, k⟩ | ⟨i, r⟩
  · rw [← filtration_def]
    exact isFlatOver_cokernel_of_int_grades (X.property.steps.antitone i)
      (X.property.steps.iSup_eq_top i) k hg
  · rw [← flag_def]
    exact (X.property.flags i).isFlatOver_cokernel
      (isFlatOver_cokernel_of_int_grades (X.property.steps.antitone i)
        (X.property.steps.iSup_eq_top i) 0 hg) r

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
    have := isFlatOver_id_iff.mp (X.isFlatOver_cokernel_label (π := 𝟙 Y) l
      (fun m _ ↦ hg _ m))
    exact IsFlatOver.of_flat π
  have hs := TauCeti.cokernelSequence_shortExact (X.obj.step l ()).arrow
  exact ⟨(hs.isFlatOver_X₂_iff_of_isFlatOver_X₃ hq).mp hw, hq⟩

end Ordered

end AlgebraicGeometry.Scheme.Modules.Filtration
