/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Descent
import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Normalization

/-! # Checking ordered filtrations in different local normalizations -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram

universe u

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ l, T l ⟶ Y) [∀ l, Flat (f l)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {I D : Type*} {n : I → ℕ} {A : Y.Modules} [MonObj A]
    {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]
    {L : D → Y.Modules} {K : ∀ l, D → (T l).Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ l m, K l m ⟶ B l}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {c : ∀ l, I → (𝟙_ (T l).Modules ⟶ B l)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {s : ∀ l i, Fin (n i) → Γ(T l, ⊤)}
    (hp : ∀ l m, imageSubobject (k l m ≫ a l) =
      imageSubobject ((pullback (f l)).map (j m)))
    (hbt : ∀ l i, ∃ u : Γ(T l, ⊤)ˣ,
      c l i ≫ a l = globalSectionsSmul _ ↑u ≫ ε (pullback (f l)) ≫ (pullback (f l)).map (b i) ∧
        ∀ r, s l i r = (f l).appTop (t i r) * ↑u)
    (w : D → I → ℤ) (d : ∀ i, Fin (n i) → ℕ) (X : RayDiagram n A) [X.W.X.IsQuasicoherent]

include hf hp hbt

/-- Flat fpqc detection allows different boundary normalizations on
each member of the cover. The units are only required to exist. -/
theorem isOrdered_iff_forall_baseChange_rescale :
    IsOrdered j w b t d X ↔ ∀ l, IsOrdered (k l) w (c l) (s l) d
      (((pullback (f l)).mapLabelled ⋙ Labelled.restrict (a l)).obj X) := by
  rw [isOrdered_iff_forall_mapLabelled f hf]
  refine forall_congr' fun l ↦ ?_
  symm
  refine (IsOrdered.restrict_iff (j := fun m ↦ k l m ≫ a l)
    (b := fun i ↦ c l i ≫ a l) (a l) (fun _ ↦ rfl) (fun _ ↦ rfl) _).trans ?_
  exact isOrdered_iff_of_normalization (hp l) (hbt l)

end AlgebraicGeometry.Scheme.Modules.Filtration
