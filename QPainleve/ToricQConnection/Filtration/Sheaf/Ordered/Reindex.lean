/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.BaseChange
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Rescaling

/-! # Reindexing ordered flags with a change of normalization -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
open scoped CategoryTheory.Obj
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Functor.LaxMonoidal

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram

universe u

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

/-- Reindex with independently normalized ray operators. Only the existence
of the scalar comparisons is needed. -/
@[expose] def reindex : Ordered j w b t d ⥤ Ordered k w c s d :=
  ObjectProperty.lift (IsOrdered k w c s d) (ObjectProperty.ι (IsOrdered j w b t d) ⋙
    (pullback f).mapLabelled ⋙ Labelled.restrict a)
      fun X ↦ X.property.baseChange_rescale f a hp hbt

local notation "F" => reindex (w := w) (d := d) f a hp hbt

@[simp] theorem reindex_module (X : Ordered j w b t d) :
    ((F).obj X).obj.W = (Mod.comap a).obj (((pullback f).mapMod A).obj X.obj.W) := by rfl

@[simp] theorem reindex_filtration (X : Ordered j w b t d) (i : I) (r : ℤ) :
    filtration ((F).obj X).obj i r = pulled f (filtration X.obj i r) := by
  change filtration ((Labelled.restrict a).obj ((pullback f).mapLabelled.obj X.obj)) i r = _
  rw [filtration_restrict, filtration_mapLabelled]

@[simp] theorem reindex_flag (X : Ordered j w b t d) (i : I) (r : Fin (n i + 1)) :
    flag ((F).obj X).obj i r = pulled f (flag X.obj i r) := by
  change flag ((Labelled.restrict a).obj ((pullback f).mapLabelled.obj X.obj)) i r = _
  rw [flag_restrict, flag_mapLabelled]
  rfl

@[simp] theorem reindex_map_hom {X Z : Ordered j w b t d} (g : X ⟶ Z) :
    ((F).map g).hom.iso.hom.hom = (pullback f).map g.hom.iso.hom.hom := by rfl

variable (hb : ∀ i, c i ≫ a = ε (pullback f) ≫ (pullback f).map (b i))
    (ht : ∀ i r, f.appTop (t i r) = s i r)

/-- Strictly compatible boundary data give the usual base change functor. -/
theorem reindex_eq_baseChange :
    reindex (w := w) (d := d) f a hp hbt = baseChange f a hp hb ht := by rfl

end Ordered

end AlgebraicGeometry.Scheme.Modules.Filtration
