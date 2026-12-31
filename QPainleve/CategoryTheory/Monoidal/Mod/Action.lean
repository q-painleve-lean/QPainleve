/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.WeightAction

/-!
# Invertibility detected on the regular module

If a section acts invertibly on the regular left module, applying the
inverse to the unit gives a single section acting as the inverse on
every left module. The algebra need not be commutative.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Mod

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {A : C} [MonObj A] (W : Mod C A)

/-- The action of a family of sections before taking any image. -/
def weightAction {L : C} (j : L ⟶ A) : L ⊗ W.X ⟶ W.X :=
  j ▷ W.X ≫ ModObj.smul (M := A) (X := W.X)

theorem weightAction_def {L : C} (j : L ⟶ A) :
    weightAction W j = j ▷ W.X ≫ ModObj.smul (M := A) (X := W.X) := by rfl

/-- The family parametrized by the algebra acts by the module structure. -/
@[simp] theorem weightAction_id :
    weightAction W (𝟙 A) = ModObj.smul (M := A) (X := W.X) := by
  rw [weightAction_def, id_whiskerRight, Category.id_comp]

/-- The unit acts by the left unitor. -/
@[simp] theorem weightAction_one :
    weightAction W MonObj.one = (λ_ W.X).hom := by
  rw [weightAction_def, ModObj.one_smul_self]

/-- Reparametrization acts on the first tensor factor. -/
theorem weightAction_comp {B L : C} (f : B ⟶ L) (j : L ⟶ A) :
    weightAction W (f ≫ j) = f ▷ W.X ≫ weightAction W j := by
  rw [weightAction_def, weightAction_def, comp_whiskerRight, Category.assoc]

/-- Multiplication of families acts by successive application. -/
theorem weightAction_mul {L K : C} (j : L ⟶ A) (k : K ⟶ A) :
    weightAction W ((j ⊗ₘ k) ≫ MonObj.mul) =
      (α_ L K W.X).hom ≫ L ◁ weightAction W k ≫ weightAction W j := by
  rw [weightAction_def, weightAction_def, weightAction_def, ModObj.tensorHom_mul_smul]

/-- Module maps intertwine the actions of every family. -/
@[reassoc] theorem weightAction_hom {W Z : Mod C A} (b : W ⟶ Z) {L : C} (j : L ⟶ A) :
    weightAction W j ≫ b.hom = L ◁ b.hom ≫ weightAction Z j := by
  have hb : ModObj.smul (M := A) (X := W.X) ≫ b.hom =
      A ◁ b.hom ≫ ModObj.smul (M := A) (X := Z.X) := b.isModHom.smul_hom
  rw [weightAction_def, weightAction_def, Category.assoc, hb, ← whisker_exchange_assoc]

/-- Restricting scalars evaluates the family through the algebra map. -/
@[simp] theorem weightAction_restrict {B L : C} [MonObj B] (a : B ⟶ A) [IsMonHom a]
    (j : L ⟶ B) :
    weightAction ((Mod.comap a).obj W) j = weightAction W (j ≫ a) := by
  rw [weightAction_comp]
  rfl

/-- The endomorphism defined by an algebra section acting on the module. -/
def operator (c : 𝟙_ C ⟶ A) : W.X ⟶ W.X :=
  (λ_ W.X).inv ≫ (c ▷ W.X) ≫ ModObj.smul (M := A) (X := W.X)

theorem operator_def (c : 𝟙_ C ⟶ A) :
    operator W c = (λ_ W.X).inv ≫ (c ▷ W.X) ≫ ModObj.smul (M := A) (X := W.X) := by rfl

/-- A section is a family parametrized by the tensor unit. -/
theorem operator_eq_weightAction (c : 𝟙_ C ⟶ A) :
    operator W c = (λ_ W.X).inv ≫ weightAction W c := by rfl

/-- Every section acts naturally in the module. -/
@[reassoc] theorem operator_hom {W Z : Mod C A} (b : W ⟶ Z) (c : 𝟙_ C ⟶ A) :
    operator W c ≫ b.hom = b.hom ≫ operator Z c := by
  rw [operator_eq_weightAction, operator_eq_weightAction, Category.assoc,
    weightAction_hom, leftUnitor_inv_naturality_assoc]

/-- Restricting scalars evaluates the section through the algebra map. -/
@[simp] theorem operator_restrict {B : C} [MonObj B] (a : B ⟶ A) [IsMonHom a]
    (b : 𝟙_ C ⟶ B) :
    operator ((Mod.comap a).obj W) b = operator W (b ≫ a) := by
  rw [operator_eq_weightAction, operator_eq_weightAction, weightAction_restrict]
  rfl

section

variable {L : C} (j : L ⟶ A) (c : 𝟙_ C ⟶ A)

local notation "mul" => MonObj.mul (X := A)

theorem weightAction_comp_operator :
    weightAction W j ≫ operator W c =
      (λ_ L).inv ▷ W.X ≫ weightAction W ((c ⊗ₘ j) ≫ mul) := by
  rw [operator_eq_weightAction, weightAction_mul,
    ← Category.assoc ((λ_ L).inv ▷ W.X), ← leftUnitor_tensor_inv,
    leftUnitor_inv_naturality_assoc]

theorem whiskerLeft_operator_comp_weightAction :
    L ◁ operator W c ≫ weightAction W j =
      (ρ_ L).inv ▷ W.X ≫ weightAction W ((j ⊗ₘ c) ≫ mul) := by
  rw [operator_eq_weightAction, weightAction_mul,
    triangle_assoc_comp_right_inv_assoc, whiskerLeft_comp, Category.assoc]

end

/-- Changing the parametrization of a weight by an isomorphism preserves
invertibility of its action. -/
theorem isIso_weightAction_precomp {L B : C} (j : L ⟶ A) (f : B ⟶ L) [IsIso f]
    [IsIso (weightAction W j)] : IsIso (weightAction W (f ≫ j)) := by
  rw [weightAction_comp]
  infer_instance

/-- Trivializing a weight with invertible action gives an invertible operator. -/
theorem isIso_operator_of_weight {L : C} (j : L ⟶ A) (f : 𝟙_ C ⟶ L) [IsIso f]
    [IsIso (weightAction W j)] : IsIso (operator W (f ≫ j)) := by
  have := isIso_weightAction_precomp W j f
  rw [operator_eq_weightAction]
  infer_instance

variable (c d : 𝟙_ C ⟶ A)

@[simp] theorem operator_one : operator W MonObj.one = 𝟙 W.X := by
  rw [operator_eq_weightAction, weightAction_one, Iso.inv_hom_id]

/-- Successive operators act by the product of their sections in reverse order. -/
theorem operator_comp_operator :
    operator W d ≫ operator W c =
      operator W ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ d) ≫ MonObj.mul) := by
  rw [operator_eq_weightAction W d, Category.assoc, weightAction_comp_operator,
    operator_eq_weightAction, weightAction_comp W (λ_ (𝟙_ C)).inv]

/-- The regular action on a section is left multiplication by the acting section. -/
theorem comp_operator_regular :
    d ≫ operator (Mod.regular A) c = (λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ d) ≫ MonObj.mul := by
  rw [operator_def, tensorHom_def', Category.assoc, ← Category.assoc ((λ_ (𝟙_ C)).inv),
    ← leftUnitor_inv_naturality, Category.assoc]
  rfl

local notation "reg" c:arg => (Iso.inv (λ_ A) ≫ c ▷ A ≫ MonObj.mul (X := A))

variable [IsIso (operator (Mod.regular A) c)]

/-- Acting by the inverse image of the unit under left multiplication
inverts the action of the section on every module. -/
theorem exists_inverse_section :
    ∃ d : 𝟙_ C ⟶ A, ∀ W : Mod C A,
      operator W d ≫ operator W c = 𝟙 W.X ∧ operator W c ≫ operator W d = 𝟙 W.X := by
  have comp_regular (c d : 𝟙_ C ⟶ A) :
      d ≫ reg c = (λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ d) ≫ MonObj.mul := by
    have h := comp_operator_regular c d
    rw [operator_def] at h
    exact h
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

end CategoryTheory.Mod
