/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.BaseChange
import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Normalization
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Joint
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Steps
import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Action
import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Descent
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-! # Detecting ordered ray filtrations on a flat fpqc family -/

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
    (hb : ∀ l i, c l i ≫ a l = ε (pullback (f l)) ≫ (pullback (f l)).map (b i))
    (ht : ∀ l i r, (f l).appTop (t i r) = s l i r)
    (w : D → I → ℤ) (d : ∀ i, Fin (n i) → ℕ) (X : RayDiagram n A) [X.W.X.IsQuasicoherent]

include hf in
/-- Detect the ordered conditions directly on the pullbacks with their
canonical generators, operators and scalar lists. -/
theorem isOrdered_iff_forall_mapLabelled :
    IsOrdered j w b t d X ↔ ∀ l, IsOrdered (fun m ↦ (pullback (f l)).map (j m)) w
      (fun i ↦ ε (pullback (f l)) ≫ (pullback (f l)).map (b i))
      (fun i r ↦ (f l).appTop (t i r)) d ((pullback (f l)).mapLabelled.obj X) := by
  refine ⟨fun h l ↦ h.mapLabelled (f l), fun H ↦ ?_⟩
  have he : ExhaustiveSteps (filtration X) := by
    apply (exhaustiveSteps_iff_forall_pulled f hf _).mpr
    intro l
    rw [← filtration_mapLabelled]
    exact (H l).steps
  refine ⟨inferInstance, he, ?_, ?_, ?_⟩
  · apply (jointlySeparated_iff_forall_pulled f
      (TauCeti.AlgebraicGeometry.Scheme.jointlySurjective_of_mem_fpqcTopology hf) _).mpr
    intro l
    rw [← filtration_mapLabelled]
    exact (H l).separated
  · intro m i r
    apply (Action.actionImage_iff_pulled f hf X.W (j m) _ _).mpr
    intro l
    have Hm := (H l).homogeneous m i r
    rw [filtration_mapLabelled] at Hm
    exact Hm
  · intro i
    have := he.quasi i 1
    apply (isScalarFlag_iff_forall_pulled f hf _ _ _ _ _ _).mpr
    intro l
    have Hi := (H l).flags i
    rw [filtration_mapLabelled, flag_mapLabelled] at Hi
    erw [Action.operator_map (f l) X.W] at Hi
    exact Hi

include hf hp hbt in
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

include hf hp hb ht in
/-- Detect ordered conditions with the strict comparisons used by descent
of labelled modules. The comparison unit on every ray is one. -/
theorem isOrdered_iff_forall_baseChange :
    IsOrdered j w b t d X ↔ ∀ l, IsOrdered (k l) w (c l) (s l) d
      (((pullback (f l)).mapLabelled ⋙ Labelled.restrict (a l)).obj X) :=
  isOrdered_iff_forall_baseChange_rescale f hf a hp (fun l i ↦
    ⟨1, by rw [Units.val_one, globalSectionsSmul_one, Category.id_comp, hb],
      fun r ↦ by rw [Units.val_one, mul_one, ht]⟩) w d X

end AlgebraicGeometry.Scheme.Modules.Filtration
