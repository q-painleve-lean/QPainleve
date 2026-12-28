/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Groupoid
public import QPainleve.CategoryTheory.Monoidal.Mod.LabelledComap

/-!
# Restriction of scalars with the same homogeneous images
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y : Scheme.{u}} {I D : Type*} {A B : Y.Modules} [MonObj A] [MonObj B]
    {L K : D → Y.Modules} {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ B} {w : D → I → ℤ}
    {q : Γ(Y, ⊤)ˣ} {c : I → (𝟙_ Y.Modules ⟶ A)} {b : I → (𝟙_ Y.Modules ⟶ B)}

section

variable (a : B ⟶ A) [IsMonHom a] (p : ∀ m, K m ⟶ L m) [∀ m, Epi (p m)]
    (hp : ∀ m, k m ≫ a = p m ≫ j m) (hc : ∀ i, b i ≫ a = c i)

include hp hc in
/-- Equality of homogeneous images and of distinguished sections suffices to
preserve and reflect the action conditions under restriction of scalars. -/
theorem Compatible.restrict_iff (X : Labelled I ℤ A) :
    Compatible k w q b ((Labelled.restrict a).obj X) ↔ Compatible j w q c X := by
  let W := (Mod.comap a).obj X.W
  have hm (m : D) (U : Subobject X.W.X) :
      Action.actionImage W (k m) U = Action.actionImage X.W (j m) U :=
    Action.actionImage_restrict X.W a (p m) (hp m) U
  have hs (i : I) : Action.operator W (b i) = Action.operator X.W (c i) :=
    (Action.operator_restrict X.W a (b i)).trans (congrArg (Action.operator X.W) (hc i))
  constructor
  · intro h
    refine ⟨h.quasi, h.universal, fun m i n ↦ (hm m _).symm.trans (h.homogeneous m i n), ?_⟩
    intro i n
    rw [← hs]
    exact h.scalar i n
  · intro h
    refine ⟨h.quasi, h.universal, fun m i n ↦ (hm m _).trans (h.homogeneous m i n), ?_⟩
    intro i n
    have H := h.scalar i n
    rw [← hs] at H
    exact H

end

variable [Fintype I] {d : I → ℤ} {e : ℤ}
    (a : B ≅ A) [IsMonHom a.hom] (p : ∀ m, K m ⟶ L m) [∀ m, Epi (p m)]
    (hp : ∀ m, k m ≫ a.hom = p m ≫ j m) (hc : ∀ i, b i ≫ a.hom = c i)

/-- Transport along an algebra isomorphism by restricting the labelled objects. -/
@[expose] def Filtered.restrictEquivalence :
    Filtered j w q c d e ≌ Filtered k w q b d e :=
  (Labelled.restrictEquivalence a).congrFullSubcategory (by
    funext X
    apply propext
    change filteredAt k w q b d e ((Labelled.restrict a.hom).obj X) ↔ _
    rw [filteredAt_iff, filteredAt_iff]
    exact and_congr (Compatible.restrict_iff a.hom p hp hc X) Iff.rfl)

end AlgebraicGeometry.Scheme.Modules.Filtration
