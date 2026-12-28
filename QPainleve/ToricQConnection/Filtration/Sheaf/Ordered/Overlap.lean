/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Subquotient
public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Basic
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Grade

/-! # Testing ordered descent on the quotient flags -/

public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {I : Type*} {n : I → ℕ} {A : Y.Modules}
    {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsIso (a l)]
    {Δ : qcohPseudofunctor.DescentData f} (Z : LocalStructures (RayIndex n) Unit B Δ)

/-- The overlap criterion separates the action, the integer filtration and the
intermediate steps. It makes sense before imposing any conditions on these steps. -/
theorem hasDescentStructure_iff_rayDiagram :
    HasDescentStructure a Z ↔
      HasDescentActions a Δ (fun l ↦ (Z l).1) ∧
      (∀ i k, HasDescentSubobjects Δ (fun l ↦ filtration (Z l).labelled i k)) ∧
      (∀ i r, HasDescentSubobjects Δ (fun l ↦ flag (Z l).labelled i r)) := by
  simp only [filtration_def, flag_def]
  constructor
  · intro h
    exact ⟨h.actions, fun _ _ ↦ h.steps _ (), fun _ _ ↦ h.steps _ ()⟩
  · rintro ⟨ha, hp, hl⟩
    refine ⟨ha, ?_⟩
    rintro (⟨i, k⟩ | ⟨i, r⟩) ⟨⟩
    · exact hp i k
    · exact hl i r

namespace Ordered

variable {D : Type*} {K : ∀ l, D → (T l).Modules}
    {k : ∀ l m, K l m ⟶ B l} {w : D → I → ℤ}
    {c : ∀ l, I → (𝟙_ (T l).Modules ⟶ B l)}
    {s : ∀ l i, Fin (n i) → Γ(T l, ⊤)} {d : ∀ i, Fin (n i) → ℕ}
    (hZ : ∀ l, IsOrdered (k l) w (c l) (s l) d (Z l).labelled)
    (hp : ∀ i k, HasDescentSubobjects Δ (fun l ↦ filtration (Z l).labelled i k))

local notation "X[" l "]" =>
  ObjectProperty.FullSubcategory.mk (P := IsOrdered (k l) w (c l) (s l) d)
    (CategoryTheory.Mod.Labelled.OnObject.labelled (Z l)) (hZ l)

local notation "sq[" l "," m "]" =>
  IsPullback.toCommSq (IsPullback.of_hasPullback (f l) (f m))

/-- Once the integer filtrations agree, one can test the remaining
overlap condition on the degree-zero flags. Only interior steps matter. -/
theorem hasDescentStructure_iff_gradeFlag :
    HasDescentStructure a Z ↔ HasDescentActions a Δ (fun l ↦ (Z l).1) ∧
      ∀ i (r : Fin (n i + 1)), r ≠ 0 → r ≠ Fin.last (n i) → ∀ l m,
        Subobject.mapIsoToOrderIso
          (descentSubquotientIso (fun j ↦ presentation X[j] i) sq[l,m]
            ((hZ l).steps.injective _ i 0) ((hZ m).steps.injective _ i 0)
            (hp i 0 l m) (hp i 1 l m))
          (pulled (Limits.pullback.fst (f l) (f m)) (gradeFlag X[l] i r)) =
            pulled (Limits.pullback.snd (f l) (f m)) (gradeFlag X[m] i r) := by
  rw [hasDescentStructure_iff_rayDiagram, and_iff_right hp]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun r ↦ ?_
  by_cases h₀ : r = 0
  · rw [h₀, show (fun l ↦ flag (Z l).labelled i 0) = _ from
      funext fun l ↦ ((hZ l).flags i).first]
    exact iff_of_true (hp i 1) (fun h ↦ False.elim (h rfl))
  by_cases h₁ : r = Fin.last (n i)
  · rw [h₁, show (fun l ↦ flag (Z l).labelled i (Fin.last (n i))) = _ from
      funext fun l ↦ ((hZ l).flags i).last]
    exact iff_of_true (hp i 0) (fun _ h ↦ False.elim (h rfl))
  rw [imp_iff_right h₀, imp_iff_right h₁]
  refine forall_congr' fun l ↦ forall_congr' fun m ↦ ?_
  have h := subobjectsCommute_preimage_iff (Δ := Δ) (fun j ↦ presentation X[j] i) sq[l,m]
    ((hZ l).steps.injective _ i 0) ((hZ m).steps.injective _ i 0) (hp i 0 l m) (hp i 1 l m)
    (fun j ↦ gradeFlag X[j] i r)
  simpa only [preimage_gradeFlag] using h

end Ordered

end AlgebraicGeometry.Scheme.Modules.Filtration
