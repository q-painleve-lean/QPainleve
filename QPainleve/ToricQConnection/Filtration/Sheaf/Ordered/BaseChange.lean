/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Rescaling
public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.BaseChange
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Comap
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Pullback

/-! # Base change for ordered ray filtrations -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
open scoped CategoryTheory.Obj
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Functor.LaxMonoidal

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram

universe u

section

variable {Y : Scheme.{u}} {I D : Type*} {n : I → ℕ}
    {A B : Y.Modules} [MonObj A] [MonObj B] (a : B ⟶ A) [IsMonHom a]
    {L K : D → Y.Modules} {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ B} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {c : I → (𝟙_ Y.Modules ⟶ B)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}
    (hp : ∀ m, imageSubobject (k m ≫ a) = imageSubobject (j m)) (hb : ∀ i, c i ≫ a = b i)

/-- Restriction of scalars keeps each integer filtration on the underlying module. -/
@[simp] theorem RayDiagram.filtration_restrict (X : RayDiagram n A) :
    filtration ((Labelled.restrict a).obj X) = filtration X := by
  funext i r
  rw [filtration_def, filtration_def]
  rfl

/-- Restriction of scalars keeps every labelled flag on the underlying module. -/
@[simp] theorem RayDiagram.flag_restrict (X : RayDiagram n A) :
    flag ((Labelled.restrict a).obj X) = flag X := by
  funext i r
  rw [flag_def, flag_def]
  rfl

include hp hb in
/-- Equal images of the homogeneous generators and matching boundary
sections suffice to preserve and reflect compatibility with the action. -/
theorem IsOrdered.restrict_iff (X : RayDiagram n A) :
    IsOrdered k w c t d ((Labelled.restrict a).obj X) ↔ IsOrdered j w b t d X := by
  let W := (Mod.comap a).obj X.W
  have hm (m : D) (U : Subobject X.W.X) :
      Action.actionImage W (k m) U = Action.actionImage X.W (j m) U :=
    Action.actionImage_restrict X.W a (hp m) U
  have hs (i : I) : Action.operator W (c i) = Action.operator X.W (b i) :=
    (Action.operator_restrict X.W a (c i)).trans (congrArg (Action.operator X.W) (hb i))
  rw [isOrdered_iff, isOrdered_iff, filtration_restrict, flag_restrict]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
  · refine forall_congr' fun m ↦ forall_congr' fun i ↦ forall_congr' fun r ↦ ?_
    erw [hm]
    exact Iff.rfl
  · refine forall_congr' fun i ↦ ?_
    erw [hs]
    exact Iff.rfl

end

variable {Y T : Scheme.{u}} {I D : Type*} {n : I → ℕ}
    {A : Y.Modules} [MonObj A] {B : T.Modules} [MonObj B]
    (f : T ⟶ Y) (a : B ⟶ (pullback f).obj A) [IsMonHom a]
    {L : D → Y.Modules} {K : D → T.Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ B} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {c : I → (𝟙_ T.Modules ⟶ B)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {s : ∀ i, Fin (n i) → Γ(T, ⊤)}
    {d : ∀ i, Fin (n i) → ℕ}
    (hp : ∀ m, imageSubobject (k m ≫ a) = imageSubobject ((pullback f).map (j m)))
    (hbt : ∀ i, ∃ u : Γ(T, ⊤),
      c i ≫ a = globalSectionsSmul _ u ≫ ε (pullback f) ≫ (pullback f).map (b i) ∧
        ∀ r, s i r = f.appTop (t i r) * u)

@[simp] theorem RayDiagram.filtration_mapLabelled (X : RayDiagram n A) :
    filtration ((pullback f).mapLabelled.obj X) = fun i r ↦ pulled f (filtration X i r) := by
  funext i r
  rw [filtration_def, filtration_def, mapLabelled_step]

@[simp] theorem RayDiagram.flag_mapLabelled (X : RayDiagram n A) (i : I) :
    flag ((pullback f).mapLabelled.obj X) i = pulled f ∘ flag X i := by
  funext r
  rw [Function.comp_apply, flag_def, flag_def, mapLabelled_step]

/-- Pure pullback of a ray diagram uses the pullbacks of the generator
maps, boundary sections and eigenvalues, without a change of algebra. -/
theorem IsOrdered.mapLabelled {X : RayDiagram n A} (h : IsOrdered j w b t d X) :
    IsOrdered (fun m ↦ (pullback f).map (j m)) w
      (fun i ↦ ε (pullback f) ≫ (pullback f).map (b i))
      (fun i r ↦ f.appTop (t i r)) d ((pullback f).mapLabelled.obj X) := by
  constructor
  · have := h.quasi
    exact isQuasicoherent_pullback f X.W.X
  · rw [filtration_mapLabelled]
    exact h.steps.baseChange f
  · rw [filtration_mapLabelled]
    exact h.separated.baseChange f
  · intro m i r
    rw [filtration_mapLabelled]
    exact (Action.actionImage_map f X.W (j m) (filtration X i r)).trans
      (congrArg (pulled f) (h.homogeneous m i r))
  · intro i
    rw [filtration_mapLabelled, flag_mapLabelled]
    erw [Action.operator_map f X.W]
    exact (h.flags i).baseChange f (h.steps.injective f i 0)

include hp hbt in
/-- Each new ray operator and its eigenvalues can differ from their
pullbacks by a common scalar. Preservation needs no invertibility. -/
theorem IsOrdered.baseChange_rescale {X : RayDiagram n A} (h : IsOrdered j w b t d X) :
    IsOrdered k w c s d (((pullback f).mapLabelled ⋙ Labelled.restrict a).obj X) := by
  choose u hu he using hbt
  refine (IsOrdered.restrict_iff (j := fun m ↦ (pullback f).map (j m))
    (b := fun i ↦ globalSectionsSmul _ (u i) ≫ ε (pullback f) ≫ (pullback f).map (b i))
    a hp hu _).mpr ?_
  rw [show s = _ from funext fun i ↦ funext (he i)]
  exact (h.mapLabelled f).rescale u

namespace Ordered

/-- Pull back with independently normalized ray operators. Only the existence
of the scalar comparisons is needed. -/
@[expose] def rescaledBaseChange : Ordered j w b t d ⥤ Ordered k w c s d :=
  ObjectProperty.lift (IsOrdered k w c s d) (ObjectProperty.ι (IsOrdered j w b t d) ⋙
    (pullback f).mapLabelled ⋙ Labelled.restrict a)
      fun X ↦ X.property.baseChange_rescale f a hp hbt

local notation "F" => rescaledBaseChange (w := w) (d := d) f a hp hbt

@[simp] theorem rescaledBaseChange_module (X : Ordered j w b t d) :
    ((F).obj X).obj.W = (Mod.comap a).obj (((pullback f).mapMod A).obj X.obj.W) := by rfl

@[simp] theorem rescaledBaseChange_filtration (X : Ordered j w b t d) (i : I) (r : ℤ) :
    filtration ((F).obj X).obj i r = pulled f (filtration X.obj i r) := by
  change filtration ((Labelled.restrict a).obj ((pullback f).mapLabelled.obj X.obj)) i r = _
  rw [filtration_restrict, filtration_mapLabelled]

@[simp] theorem rescaledBaseChange_flag (X : Ordered j w b t d) (i : I) (r : Fin (n i + 1)) :
    flag ((F).obj X).obj i r = pulled f (flag X.obj i r) := by
  change flag ((Labelled.restrict a).obj ((pullback f).mapLabelled.obj X.obj)) i r = _
  rw [flag_restrict, flag_mapLabelled]
  rfl

@[simp] theorem rescaledBaseChange_map_hom {X Z : Ordered j w b t d} (g : X ⟶ Z) :
    ((F).map g).hom.iso.hom.hom = (pullback f).map g.hom.iso.hom.hom := by rfl

end Ordered

variable (hb : ∀ i, c i ≫ a = ε (pullback f) ≫ (pullback f).map (b i))
    (ht : ∀ i r, f.appTop (t i r) = s i r)

include hp hb ht

/-- The pullback used by strict descent data, with all comparison scalars equal to one. -/
abbrev Ordered.baseChange : Ordered j w b t d ⥤ Ordered k w c s d :=
  Ordered.rescaledBaseChange f a hp fun i ↦
    ⟨1, by rw [globalSectionsSmul_one, Category.id_comp, hb], fun r ↦ by rw [mul_one, ht]⟩

/-- Pullback preserves the conditions when the boundary operators and
their prescribed scalars agree with their pullbacks. -/
theorem IsOrdered.baseChange {X : RayDiagram n A} (h : IsOrdered j w b t d X) :
    IsOrdered k w c s d (((pullback f).mapLabelled ⋙ Labelled.restrict a).obj X) :=
  ((Ordered.baseChange f a hp hb ht).obj ⟨X, h⟩).property

end AlgebraicGeometry.Scheme.Modules.Filtration
