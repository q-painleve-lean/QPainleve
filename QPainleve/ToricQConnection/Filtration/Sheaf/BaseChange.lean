/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Restriction
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Image
import TauCeti.Algebra.Group.Units.Basic

/-!
# Base change for filtered modules
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Functor.LaxMonoidal

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y T : Scheme.{u}} {I D : Type*} {A : Y.Modules} [MonObj A] {B : T.Modules} [MonObj B]
    (f : T ⟶ Y) (a : B ⟶ (pullback f).obj A) [IsMonHom a]

variable {L : D → Y.Modules} {K : D → T.Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ B} {w : D → I → ℤ}
    {q : Γ(Y, ⊤)ˣ} {r : Γ(T, ⊤)ˣ}
    {c : I → (𝟙_ Y.Modules ⟶ A)} {b : I → (𝟙_ T.Modules ⟶ B)}
    (p : ∀ m, K m ⟶ (pullback f).obj (L m)) [∀ m, Epi (p m)]
    (hp : ∀ m, k m ≫ a = p m ≫ (pullback f).map (j m))
    (hq : f.appTop ↑q = ↑r)
    (hc : ∀ i, b i ≫ a = ε (pullback f) ≫ (pullback f).map (c i))

/-- Pullback carries a family of steps to the family of pullback images. -/
theorem mapLabelled_step {G : Type*} (X : Labelled I G A) :
    ((pullback f).mapLabelled.obj X).step = fun i n ↦ pulled f (X.step i n) :=
  funext fun i ↦ funext fun n ↦ (pulled_eq_imageSubobject f (X.step i n)).symm

include hp hq hc in
/-- Surjectivity on each family of homogeneous elements suffices for base change. -/
theorem Compatible.baseChange {X : Labelled I ℤ A} (hx : Compatible j w q c X) :
    Compatible k w r b (((pullback f).mapLabelled ⋙ Labelled.restrict a).obj X) := by
  refine (Compatible.restrict_iff (j := fun m ↦ (pullback f).map (j m))
    (c := fun i ↦ ε (pullback f) ≫ (pullback f).map (c i)) a p hp hc _).mpr ?_
  constructor
  · have := hx.quasi
    exact isQuasicoherent_pullback f X.W.X
  · rw [mapLabelled_step]
    exact hx.universal.baseChange f
  · intro m i n
    rw [mapLabelled_step]
    exact (Action.actionImage_map f X.W (j m) (X.step i n)).trans
      (congrArg (pulled f) (hx.homogeneous m i n))
  · intro i n
    have h := Action.scalar f X.W
      (U := X.step i n) (V := X.step i (n + 1)) (r := ↑(q ^ n))
      (hx.scalar i n)
    rw [Units.map_val_zpow hq] at h
    rw [mapLabelled_step]
    exact h

namespace Filtered

variable [Fintype I] {d : I → ℤ} {e : ℤ}

/-- The induced functor between the two full subgroupoids.
The step and window formulas compare subobjects of definitionally equal carrier sheaves. -/
@[expose] def baseChange : Filtered j w q c d e ⥤ Filtered k w r b d e :=
  (filteredAt k w r b d e).lift ((filteredAt j w q c d e).ι ⋙ (pullback f).mapLabelled ⋙
      Labelled.restrict a) fun X ↦ by
    obtain ⟨hx, hw⟩ := filteredAt_iff.mp X.property
    refine filteredAt_iff.mpr ⟨hx.baseChange f a p hp hq hc, ?_⟩
    change AllWindows e d ((pullback f).mapLabelled.obj X.obj).step
    rw [mapLabelled_step]
    exact hw.baseChange f

local notation "F" => baseChange (w := w) (d := d) (e := e) f a p hp hq hc

/-- The pulled-back action is restricted along the comparison of algebras. -/
@[simp] theorem baseChange_module (X : Filtered j w q c d e) :
    ((F).obj X).obj.W = (Mod.comap a).obj (((pullback f).mapMod A).obj X.obj.W) := by rfl

/-- After any base change the steps are the images of their pullbacks. -/
@[simp] theorem baseChange_step (X : Filtered j w q c d e) (i : I) (n : ℤ) :
    ((F).obj X).obj.step i n = pulled f (X.obj.step i n) :=
  (pulled_eq_imageSubobject f (X.obj.step i n)).symm

/-- Underlying maps are obtained by ordinary pullback. -/
@[simp] theorem baseChange_map_hom {X Z : Filtered j w q c d e} (g : X ⟶ Z) :
    ((F).map g).hom.iso.hom.hom = (pullback f).map g.hom.iso.hom.hom := by rfl

/-- Every window is recomputed from pulled steps, including at Euler characteristic zero. -/
@[simp] theorem baseChange_window (X : Filtered j w q c d e) (t : I → ℤ) :
    window ((F).obj X) t = ⨅ i, pulled f (X.obj.step i (t i)) := by
  rw [window_eq_iInf]
  exact iInf_congr fun i ↦ baseChange_step f a p hp hq hc X i (t i)

/-- At nonzero Euler characteristic one can also pull back the original intersection. -/
theorem baseChange_window_of_ne_zero (X : Filtered j w q c d e) (t : I → ℤ)
    (ht : e - t ⬝ᵥ d ≠ 0) : window ((F).obj X) t = pulled f (window X t) := by
  rw [baseChange_window, window_eq_iInf]
  exact ((allWindows_iff.mp (filteredAt_iff.mp X.property).2 t).comparison_of_ne_zero ht f).symm

end Filtered

end AlgebraicGeometry.Scheme.Modules.Filtration
