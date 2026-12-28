/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Rescaling

/-! # Comparing presentations of the ordered conditions -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y : Scheme.{u}} {I D : Type*} {n : I → ℕ} {A : Y.Modules} [MonObj A]
    {L K : D → Y.Modules} {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ A} {w : D → I → ℤ}
    {b c : I → (𝟙_ Y.Modules ⟶ A)} {t s : ∀ i, Fin (n i) → Γ(Y, ⊤)}
    {d : ∀ i, Fin (n i) → ℕ} {X : RayDiagram n A}

/-- The ordered conditions only see the images of the homogeneous generators. -/
theorem isOrdered_congr_image (hp : ∀ m, imageSubobject (k m) = imageSubobject (j m)) :
    IsOrdered k w b t d X ↔ IsOrdered j w b t d X := by
  rw [isOrdered_iff, isOrdered_iff]
  simp only [Action.actionImage_congr X.W (hp _) _]

/-- Comparison of presentations with the same homogeneous images and
a possibly different unit normalization on every ray. -/
theorem isOrdered_iff_of_normalization
    (hp : ∀ m, imageSubobject (k m) = imageSubobject (j m))
    (hbt : ∀ i, ∃ u : Γ(Y, ⊤)ˣ, c i = globalSectionsSmul _ ↑u ≫ b i ∧
      ∀ r, s i r = t i r * ↑u) :
    IsOrdered k w c s d X ↔ IsOrdered j w b t d X := by
  choose u hu he using hbt
  rw [isOrdered_congr_image hp, funext hu, show s = _ from funext fun i ↦ funext (he i)]
  exact isOrdered_rescale_iff u

end AlgebraicGeometry.Scheme.Modules.Filtration
