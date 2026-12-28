/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Groupoid

/-!
# Integral shifts of the filtered groupoid
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)
open QPainleve

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y : Scheme.{u}} {I D : Type*} {A : Y.Modules} [MonObj A]
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {q : Γ(Y, ⊤)ˣ} {c c' : I → (𝟙_ Y.Modules ⟶ A)} {h : I → ℤ}
    (hc : ∀ i, c' i = globalSectionsSmul _ ↑(q ^ (-h i)) ≫ c i)

include hc in
/-- Moving a step by h changes the scalar condition by the opposite power of q. -/
theorem Compatible.shift {X : Labelled I ℤ A} (hx : Compatible j w q c X) :
    Compatible j w q c' ((Labelled.shift h).obj X) where
  quasi := hx.quasi
  universal := hx.universal.shift h
  homogeneous m i n := by
    change Action.actionImage X.W (j m) (shiftSteps h X.step i n) =
      shiftSteps h X.step i (n + w m i)
    simp only [shiftSteps_apply, hx.homogeneous, add_right_comm n (w m i)]
  scalar i n := by
    change (shiftSteps h X.step i (n + 1)).Factors ((shiftSteps h X.step i n).arrow ≫
      (Action.operator X.W (c' i) - X.W.X.globalSectionsSmul ↑(q ^ n)))
    rw [shiftSteps_apply, shiftSteps_apply, add_right_comm n 1, hc]
    have hs := Action.scalar_smul X.W (c := c i) (r := ↑(q ^ (n + h i)))
      (U := X.step i (n + h i)) (V := X.step i (n + h i + 1))
      (hx.scalar i (n + h i)) ↑(q ^ (-h i))
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel_right] at hs
    exact hs

include hc in
/-- The compatibility condition is recovered by the inverse reindexing. -/
theorem Compatible.shift_iff {X : Labelled I ℤ A} :
    Compatible j w q c' ((Labelled.shift h).obj X) ↔ Compatible j w q c X := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.shift hc⟩
  have hh : (Labelled.shift (-h)).obj ((Labelled.shift h).obj X) = X := by
    change Labelled.mk X.W (shiftSteps (-h) (shiftSteps h X.step)) = _
    simp
  rw [← hh]
  apply hx.shift
  intro i
  rw [hc, Pi.neg_apply, neg_neg, zpow_neg, ← Category.assoc, globalSectionsSmul_units_comp_inv,
    Category.id_comp]

variable [Fintype I] {d : I → ℤ} {e : ℤ}

include hc in
/-- Changing the constant term of the numerical condition permits arbitrary shifts. -/
theorem filteredAt_shift_iff {X : Labelled I ℤ A} :
    filteredAt j w q c' d (e - h ⬝ᵥ d) ((Labelled.shift h).obj X) ↔ filteredAt j w q c d e X := by
  rw [filteredAt_iff, filteredAt_iff]
  exact and_congr (Compatible.shift_iff hc) (AllWindows.shift_iff h)

namespace Filtered

variable {e' : ℤ} (he : e' = e - h ⬝ᵥ d)

/-- Shifting every label defines an equivalence with the indicated Euler constant.
This compares groupoids with the same algebra and period.
The step and arrow formulas require definitional equality of the source and shifted modules. -/
@[expose] def shiftEquivalence :
    Filtered j w q c d e ≌ Filtered j w q c' d e' :=
  (Labelled.shiftEquivalence h).congrFullSubcategory (by
    subst e'
    funext X
    exact propext (filteredAt_shift_iff hc))

local notation "S" => shiftEquivalence (j := j) (w := w) hc he

/-- Only the steps change, with no change of the underlying action. -/
@[simp] theorem shift_module (X : Filtered j w q c d e) :
    ((S).functor.obj X).obj.W = X.obj.W := by rfl

/-- The step at each index is the old step at the translated index. -/
@[simp] theorem shift_step (X : Filtered j w q c d e) (i : I) (n : ℤ) :
    ((S).functor.obj X).obj.step i n = X.obj.step i (n + h i) :=
  shiftSteps_apply h X.obj.step i n

/-- Reindexing does not change the module isomorphism. -/
@[simp] theorem shift_map_iso {X Z : Filtered j w q c d e} (g : X ⟶ Z) :
    ((S).functor.map g).hom.iso = g.hom.iso := by rfl

/-- The inverse functor subtracts the translation at each label. -/
@[simp] theorem shift_inverse_step (X : Filtered j w q c' d e') (i : I) (n : ℤ) :
    ((S).inverse.obj X).obj.step i n = X.obj.step i (n - h i) := by
  change shiftSteps (-h) X.obj.step i n = _
  rw [shiftSteps_apply, Pi.neg_apply, sub_eq_add_neg]

/-- The action is unchanged in the inverse direction as well. -/
@[simp] theorem shift_inverse_module (X : Filtered j w q c' d e') :
    ((S).inverse.obj X).obj.W = X.obj.W := by rfl

/-- The inverse preserves the underlying isomorphism. -/
@[simp] theorem shift_inverse_map_iso {X Z : Filtered j w q c' d e'} (g : X ⟶ Z) :
    ((S).inverse.map g).hom.iso = g.hom.iso := by rfl

/-- A translated intersection uses the sum of indices at every Euler characteristic. -/
@[simp] theorem shift_window (X : Filtered j w q c d e) (t : I → ℤ) :
    window ((S).functor.obj X) t = window X (t + h) := by
  simp only [window_eq_iInf, shift_step, Pi.add_apply]
  rfl

/-- The inverse translation subtracts the shift from the intersection index. -/
@[simp] theorem shift_inverse_window (X : Filtered j w q c' d e') (t : I → ℤ) :
    window ((S).inverse.obj X) t = window X (t - h) := by
  simp only [window_eq_iInf, shift_inverse_step, Pi.sub_apply]
  rfl

@[simp] theorem shift_unitIso_hom_app_hom (X : Filtered j w q c d e) :
    ((S).unitIso.hom.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Labelled.shiftEquivalence_unitIso_hom_app_hom h X.obj

@[simp] theorem shift_unitIso_inv_app_hom (X : Filtered j w q c d e) :
    ((S).unitIso.inv.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Labelled.shiftEquivalence_unitIso_inv_app_hom h X.obj

@[simp] theorem shift_counitIso_hom_app_hom (X : Filtered j w q c' d e') :
    ((S).counitIso.hom.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Labelled.shiftEquivalence_counitIso_hom_app_hom h X.obj

@[simp] theorem shift_counitIso_inv_app_hom (X : Filtered j w q c' d e') :
    ((S).counitIso.inv.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Labelled.shiftEquivalence_counitIso_inv_app_hom h X.obj

/-- Translation by zero is naturally isomorphic to the identity. -/
def shiftZeroIso :
    (shiftEquivalence (j := j) (w := w) (h := 0) (c := c) (c' := c) (q := q)
      (by intro i; simp)
      (show e = e - (0 : I → ℤ) ⬝ᵥ d by simp)).functor ≅ 𝟭 _ :=
  ((filteredAt j w q c d e).fullyFaithfulι.whiskeringRight _).preimageIso
    (eqToIso (congrArg (fun F ↦ (filteredAt j w q c d e).ι ⋙ F) Labelled.shift_zero))

/-- The comparison of successive translations with their sum. -/
def shiftCompIso {c'' : I → (𝟙_ Y.Modules ⟶ A)} {k : I → ℤ} {e'' : ℤ}
    (hk : ∀ i, c'' i = globalSectionsSmul _ ↑(q ^ (-k i)) ≫ c' i)
    (hek : e'' = e' - k ⬝ᵥ d) :
    (S).functor ⋙ (shiftEquivalence (j := j) (w := w) hk hek).functor ≅
      (shiftEquivalence (j := j) (w := w) (h := k + h) (c := c) (c' := c'') (q := q)
        (by
          intro i
          rw [hk, hc, ← Category.assoc, ← globalSectionsSmul_mul, ← Units.val_mul,
            ← zpow_add, Pi.add_apply, neg_add]
          simp [add_comm])
        (by rw [hek, he, add_dotProduct, sub_sub, add_comm (k ⬝ᵥ d)])).functor :=
  ((filteredAt j w q c'' d e'').fullyFaithfulι.whiskeringRight _).preimageIso
    (eqToIso (congrArg (fun F ↦ (filteredAt j w q c d e).ι ⋙ F) (Labelled.shift_comp h k)))

@[simp] theorem shiftZeroIso_hom_app_hom
    (X : Filtered j w q c d e) :
    ((shiftZeroIso (j := j) (w := w) (q := q) (c := c)
      (d := d) (e := e)).hom.app X).hom.iso.hom.hom =
      𝟙 X.obj.W.X := by
  let F := Labelled.forget (I := I) (G := ℤ) ⋙ Mod.forget A
  change F.map ((eqToHom (congrArg (fun G ↦ (filteredAt j w q c d e).ι ⋙ G)
    Labelled.shift_zero)).app X) = _
  erw [eqToHom_app, eqToHom_map, eqToHom_refl]
  rfl

@[simp] theorem shiftZeroIso_inv_app_hom
    (X : Filtered j w q c d e) :
    ((shiftZeroIso (j := j) (w := w) (q := q) (c := c)
      (d := d) (e := e)).inv.app X).hom.iso.hom.hom =
      𝟙 X.obj.W.X := by
  let F := Labelled.forget (I := I) (G := ℤ) ⋙ Mod.forget A
  change F.map ((eqToHom (congrArg (fun G ↦ (filteredAt j w q c d e).ι ⋙ G)
    Labelled.shift_zero).symm).app X) = _
  erw [eqToHom_app, eqToHom_map, eqToHom_refl]
  rfl

@[simp] theorem shiftCompIso_hom_app_hom {c'' : I → (𝟙_ Y.Modules ⟶ A)} {k : I → ℤ}
    {e'' : ℤ} (hk : ∀ i, c'' i = globalSectionsSmul _ ↑(q ^ (-k i)) ≫ c' i)
    (hek : e'' = e' - k ⬝ᵥ d)
    (X : Filtered j w q c d e) :
    ((shiftCompIso (j := j) (w := w) hc he hk hek).hom.app X).hom.iso.hom.hom =
      𝟙 X.obj.W.X := by
  let F := Labelled.forget (I := I) (G := ℤ) ⋙ Mod.forget A
  change F.map ((eqToHom (congrArg (fun G ↦ (filteredAt j w q c d e).ι ⋙ G)
    (Labelled.shift_comp h k))).app X) = _
  erw [eqToHom_app, eqToHom_map, eqToHom_refl]
  rfl

@[simp] theorem shiftCompIso_inv_app_hom {c'' : I → (𝟙_ Y.Modules ⟶ A)} {k : I → ℤ}
    {e'' : ℤ} (hk : ∀ i, c'' i = globalSectionsSmul _ ↑(q ^ (-k i)) ≫ c' i)
    (hek : e'' = e' - k ⬝ᵥ d)
    (X : Filtered j w q c d e) :
    ((shiftCompIso (j := j) (w := w) hc he hk hek).inv.app X).hom.iso.hom.hom =
      𝟙 X.obj.W.X := by
  let F := Labelled.forget (I := I) (G := ℤ) ⋙ Mod.forget A
  change F.map ((eqToHom (congrArg (fun G ↦ (filteredAt j w q c d e).ι ⋙ G)
    (Labelled.shift_comp h k)).symm).app X) = _
  erw [eqToHom_app, eqToHom_map, eqToHom_refl]
  rfl

end Filtered

end AlgebraicGeometry.Scheme.Modules.Filtration
