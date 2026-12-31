/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Commutation

/-!
# Invertibility detected on the regular module

If a section acts invertibly on the regular left module, applying the
inverse to the unit gives a single section acting as the inverse on
every left module. The algebra need not be commutative.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Action

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] (W : Mod Y.Modules A)

/-- Changing the parametrization of a weight by an isomorphism preserves
invertibility of its action. -/
theorem isIso_weightAction_precomp {L B : Y.Modules} (j : L ⟶ A) (e : B ≅ L)
    [IsIso (weightAction W j)] : IsIso (weightAction W (e.hom ≫ j)) := by
  unfold weightAction
  rw [comp_whiskerRight, Category.assoc]
  change IsIso (e.hom ▷ W.X ≫ weightAction W j)
  infer_instance

/-- Trivializing a weight with invertible action gives an invertible operator. -/
theorem isIso_operator_of_weight {L : Y.Modules} (j : L ⟶ A) (e : 𝟙_ Y.Modules ≅ L)
    [IsIso (weightAction W j)] : IsIso (operator W (e.hom ≫ j)) := by
  have := isIso_weightAction_precomp W j e
  rw [operator_def]
  change IsIso ((λ_ W.X).inv ≫ weightAction W (e.hom ≫ j))
  infer_instance

variable (c d : 𝟙_ Y.Modules ⟶ A)

@[simp] theorem operator_one : operator W MonObj.one = 𝟙 W.X := by
  rw [operator_def, ModObj.one_smul_self, Iso.inv_hom_id]

/-- Successive operators act by the product of their sections in reverse order. -/
theorem operator_comp_operator :
    operator W d ≫ operator W c =
      operator W ((λ_ (𝟙_ Y.Modules)).inv ≫ (c ⊗ₘ d) ≫ MonObj.mul) := by
  rw [operator_def W d]
  change ((λ_ W.X).inv ≫ weightAction W d) ≫ operator W c = _
  rw [Category.assoc, weightAction_comp_operator, operator_def]
  unfold weightAction
  simp only [comp_whiskerRight, Category.assoc]

local notation "reg" c:arg => (Iso.inv (λ_ A) ≫ c ▷ A ≫ MonObj.mul (X := A))

private theorem comp_regular :
    d ≫ reg c = (λ_ (𝟙_ Y.Modules)).inv ≫ (c ⊗ₘ d) ≫ MonObj.mul := by
  rw [tensorHom_def', Category.assoc, ← Category.assoc ((λ_ (𝟙_ Y.Modules)).inv),
    ← leftUnitor_inv_naturality, Category.assoc]

variable [IsIso (operator (Mod.regular A) c)]

/-- Acting by the inverse image of the unit under left multiplication
inverts the action of the section on every module. -/
theorem exists_inverse_section :
    ∃ d : 𝟙_ Y.Modules ⟶ A, ∀ W : Mod Y.Modules A,
      operator W d ≫ operator W c = 𝟙 W.X ∧ operator W c ≫ operator W d = 𝟙 W.X := by
  have hc : IsIso (reg c) := by
    have h := ‹IsIso (operator (Mod.regular A) c)›
    rw [operator_def] at h
    exact h
  let d := MonObj.one (X := A) ≫ inv (reg c)
  have hd : d ≫ reg c = MonObj.one := by simp [d]
  have hr : reg d ≫ reg c = 𝟙 A := by
    have h := operator_comp_operator (Mod.regular A) c d
    rw [← comp_regular, hd, operator_one, operator_def, operator_def] at h
    exact h
  have he : c ≫ reg d = MonObj.one := by
    apply (cancel_mono (reg c)).mp
    rw [Category.assoc, hr, Category.comp_id, comp_regular, MonObj.mul_one_hom,
      ← unitors_equal, Iso.inv_hom_id_assoc]
  refine ⟨d, fun W ↦ ?_⟩
  rw [operator_comp_operator, ← comp_regular, hd, operator_one,
    operator_comp_operator, ← comp_regular, he, operator_one]
  exact ⟨rfl, rfl⟩

/-- Invertibility on the regular module implies invertibility on any module. -/
theorem isIso_operator_of_regular : IsIso (operator W c) := by
  obtain ⟨d, hd⟩ := exists_inverse_section c
  exact ⟨operator W d, (hd W).2, (hd W).1⟩

end AlgebraicGeometry.Scheme.Modules.Filtration.Action
