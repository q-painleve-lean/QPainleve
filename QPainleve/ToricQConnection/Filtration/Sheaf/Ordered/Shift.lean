/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Arrows
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Weight

/-! # The translated ordered flag on a ray -/

public noncomputable section

open CategoryTheory MonoidalCategory Subobject
open CategoryTheory.Mod (operator weightAction)
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj
open CategoryTheory.Limits hiding pullback
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram Action

variable {Y : Scheme.{u}} {I D : Type*} {A : Y.Modules} [MonObj A] {n : I → ℕ}
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}

namespace RayDiagram

variable (X : RayDiagram n A) (i : I) {H : Y.Modules} (j₀ : H ⟶ A)

/-- Translate every stage, including the endpoints, by a homogeneous family. -/
def shiftedFlag := actionImage X.W j₀ ∘ flag X i

theorem shiftedFlag_apply (s : Fin (n i + 1)) :
    shiftedFlag X i j₀ s = actionImage X.W j₀ (flag X i s) := by rfl

@[simp↓] theorem map_shiftedFlag {Z : RayDiagram n A} (f : X ⟶ Z) (s : Fin (n i + 1)) :
    (Subobject.map ((Mod.forget A).mapIso f.iso).hom).obj (shiftedFlag X i j₀ s) =
      shiftedFlag Z i j₀ s := by
  rw [shiftedFlag_apply, shiftedFlag_apply, ← map_flag f]
  exact (actionImage_iso f.iso _ _).symm

/-- Translated stages commute with arbitrary pullback and restriction of
scalars. Only equality of the two images is required in the algebra. -/
theorem shiftedFlag_baseChange {T : Scheme.{u}} (f : T ⟶ Y)
    {B : T.Modules} [MonObj B] (a : B ⟶ (pullback f).obj A) [IsMonHom a]
    {K : T.Modules} (k : K ⟶ B) (h : imageSubobject (k ≫ a) =
      imageSubobject ((pullback f).map j₀)) :
    shiftedFlag ((Mod.Labelled.restrict a).obj ((pullback f).mapLabelled.obj X)) i k =
      pulled f ∘ shiftedFlag X i j₀ := by
  funext s
  rw [shiftedFlag_apply, flag_restrict, flag_mapLabelled, Function.comp_apply,
    Function.comp_apply, shiftedFlag_apply]
  exact (actionImage_restrict (((pullback f).mapMod A).obj X.W) a h _).trans
    (actionImage_map f X.W j₀ _)

end RayDiagram

namespace Ordered

variable (X : Ordered j w b t d) (i : I) (m : D)
@[simp] theorem shiftedFlag_zero :
    X.obj.shiftedFlag i (j m) 0 = filtration X.obj i (w m i + 1) := by
  rw [shiftedFlag_apply, (X.property.flags i).first, X.property.homogeneous, add_comm]

@[simp] theorem shiftedFlag_last :
    X.obj.shiftedFlag i (j m) (Fin.last (n i)) = filtration X.obj i (w m i) := by
  rw [shiftedFlag_apply, (X.property.flags i).last, X.property.homogeneous, zero_add]

variable [SheafOfModules.isInvertible Y (L m)] [IsIso (weightAction X.obj.W (j m))]

/-- A homogeneous family of degree `k` transports the flag to the interval
from step `k + 1` to step `k`, with the same ranks and rescaled eigenvalues. -/
theorem shiftedFlag_scalar (r : Γ(Y, ⊤))
    (h : (L m ⊗ X.obj.W.X).globalSectionsSmul r ≫
      L m ◁ operator X.obj.W (b i) ≫ weightAction X.obj.W (j m) =
        weightAction X.obj.W (j m) ≫ operator X.obj.W (b i)) :
    IsScalarFlag (operator X.obj.W (b i)) (fun s ↦ t i s * r) (d i)
      (filtration X.obj i (w m i + 1)) (filtration X.obj i (w m i))
        (shiftedFlag X.obj i (j m)) := by
  simpa only [shiftedFlag, X.property.homogeneous, zero_add,
    show 1 + w m i = w m i + 1 from add_comm _ _] using
    isScalarFlag_actionImage X.obj.W (j m) (X.property.flags i) r h

/-- The ordered pullback functor transports each translated stage. -/
@[simp] theorem baseChange_shiftedFlag {T : Scheme.{u}} (f : T ⟶ Y)
    {B : T.Modules} [MonObj B] (a : B ⟶ (pullback f).obj A) [IsMonHom a]
    {K : D → T.Modules} {k : ∀ m, K m ⟶ B} {c : I → (𝟙_ T.Modules ⟶ B)}
    {s : ∀ i, Fin (n i) → Γ(T, ⊤)}
    (hp : ∀ m, imageSubobject (k m ≫ a) = imageSubobject ((pullback f).map (j m)))
    (hbt : ∀ i, ∃ u : Γ(T, ⊤),
      c i ≫ a = globalSectionsSmul _ u ≫ ε (pullback f) ≫ (pullback f).map (b i) ∧
        ∀ r, s i r = f.appTop (t i r) * u)
    (X : Ordered j w b t d) (i : I) (m : D) (r : Fin (n i + 1)) :
    shiftedFlag ((baseChange (w := w) (d := d) f a hp hbt).obj X).obj i (k m) r =
      pulled f (shiftedFlag X.obj i (j m) r) :=
  congrFun (RayDiagram.shiftedFlag_baseChange X.obj i (j m) f a (k m) (hp m)) r

end Ordered

end AlgebraicGeometry.Scheme.Modules.Filtration
