/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Joint.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Rank
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic

/-! # The groupoid of ray filtrations with ordered flags

One integer filtration is attached to each ray. The finite family of
additional labels on that ray records inverse images of a flag on the
degree-zero quotient. This gives one ambient sheaf for all the labels.
The homogeneous families and boundary sections are supplied by the
algebra. No splitting or distinctness of the scalar values is assumed.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {I D : Type*} {A : Y.Modules} [MonObj A] {n : I → ℕ}

/-- The degree labels and the ordered intermediate labels, including both endpoints. -/
abbrev RayIndex (n : I → ℕ) := (I × ℤ) ⊕ (Σ i, Fin (n i + 1))

/-- All labels are placed on a single module, with no numerical window condition. -/
abbrev RayDiagram (n : I → ℕ) (A : Y.Modules) [MonObj A] := Labelled (RayIndex n) Unit A

namespace RayDiagram

variable (X : RayDiagram n A)

/-- The decreasing integer filtration on a ray. -/
def filtration (i : I) (k : ℤ) : Subobject X.W.X := X.step (.inl (i, k)) ()

/-- Inverse images of the increasing flag on the degree-zero quotient. -/
def flag (i : I) (r : Fin (n i + 1)) : Subobject X.W.X := X.step (.inr ⟨i, r⟩) ()

theorem filtration_def (i : I) (k : ℤ) :
    filtration X i k = X.step (.inl (i, k)) () := by rfl

theorem flag_def (i : I) (r : Fin (n i + 1)) :
    flag X i r = X.step (.inr ⟨i, r⟩) () := by rfl

/-- Assemble the two families of subobjects on a specified module. -/
@[expose, simps! W]
def ofFamilies (W : Mod Y.Modules A) (P : I → ℤ → Subobject W.X)
    (L : ∀ i, Fin (n i + 1) → Subobject W.X) : RayDiagram n A :=
  ⟨W, fun s _ ↦ Sum.elim (Function.uncurry P) (fun z ↦ L z.1 z.2) s⟩

/-- The filtration and flag recover every label of the diagram. -/
@[simp] theorem ofFamilies_eta :
    ofFamilies X.W (filtration X) (flag X) = X := by
  obtain ⟨W, step⟩ := X
  refine congrArg (Labelled.mk W) ?_
  funext s r
  cases r
  rcases s with (⟨i, k⟩ | ⟨i, r⟩) <;> rfl

section
variable (W : Mod Y.Modules A) (P : I → ℤ → Subobject W.X)
    (L : ∀ i, Fin (n i + 1) → Subobject W.X)

@[simp] theorem filtration_ofFamilies : filtration (ofFamilies W P L) = P := by rfl

@[simp] theorem flag_ofFamilies : flag (ofFamilies W P L) = L := by rfl

end

end RayDiagram

open RayDiagram

variable {L : D → Y.Modules} (j : ∀ m, L m ⟶ A) (w : D → I → ℤ)
    (b : I → (𝟙_ Y.Modules ⟶ A)) (t : ∀ i, Fin (n i) → Γ(Y, ⊤)) (d : ∀ i, Fin (n i) → ℕ)

/-- Raywise compatibility with an action and the ordered factor data.
The single separation condition concerns all rays together at geometric points. -/
@[mk_iff] structure IsOrdered (X : RayDiagram n A) : Prop where
  quasi : X.W.X.IsQuasicoherent
  steps : ExhaustiveSteps (filtration X)
  separated : JointlySeparated (filtration X)
  homogeneous : ∀ m i k,
    Action.actionImage X.W (j m) (filtration X i k) = filtration X i (k + w m i)
  flags : ∀ i, IsScalarFlag (Mod.operator X.W (b i)) (t i) (d i)
    (filtration X i 1) (filtration X i 0) (flag X i)

/-- The groupoid of filtered modules with ordered boundary flags. -/
abbrev Ordered := ObjectProperty.FullSubcategory (IsOrdered j w b t d)

namespace IsOrdered

variable {j w b t d} {X : RayDiagram n A} (h : IsOrdered j w b t d X)

include h

/-- All labels, including the inverse images of the finite flag, are quasicoherent. -/
theorem quasi_label (l : RayIndex n) (u : Unit) : (X.step l u : Y.Modules).IsQuasicoherent := by
  obtain ⟨⟩ := u
  rcases l with ⟨i, k⟩ | ⟨i, r⟩
  · rw [← filtration_def]
    exact h.steps.quasi i k
  · rw [← flag_def]
    exact (h.flags i).quasi (h.steps.quasi i 1) r

/-- The extra labels inherit universal injectivity from the integer steps. -/
theorem mono_label {T : Scheme.{u}} (f : T ⟶ Y) (l : RayIndex n) (u : Unit) :
    Mono ((pullback f).map (X.step l u).arrow) := by
  obtain ⟨⟩ := u
  rcases l with ⟨i, k⟩ | ⟨i, r⟩
  · rw [← filtration_def]
    exact h.steps.injective f i k
  · rw [← flag_def]
    exact (h.flags i).mono_pullback f (h.steps.injective f i 0) r

end IsOrdered

end AlgebraicGeometry.Scheme.Modules.Filtration
