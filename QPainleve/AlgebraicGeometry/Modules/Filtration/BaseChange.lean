/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Groupoid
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

/-- Pull back a module with its labelled steps, then restrict scalars. -/
@[expose] def pullLabelled {G : Type*} : Labelled I G A ⥤ Labelled I G B where
  obj X := ⟨(Mod.comap a).obj (((pullback f).mapMod A).obj X.W),
    fun i n ↦ pulled f (X.step i n)⟩
  map g := ⟨(Mod.comap a).mapIso (((pullback f).mapMod A).mapIso g.iso),
    fun i n ↦ (pulled_mapIso f ((Mod.forget A).mapIso g.iso) _).symm.trans
      (congrArg (pulled f) (g.map_step i n))⟩
  map_id X := Labelled.Arrow.ext (Iso.ext (Mod.hom_ext _ _ ((pullback f).map_id X.W.X)))
  map_comp g h := Labelled.Arrow.ext (Iso.ext (Mod.hom_ext _ _
    ((pullback f).map_comp g.iso.hom.hom h.iso.hom.hom)))

variable {L : D → Y.Modules} {K : D → T.Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ B} {w : D → I → ℤ}
    {q : Γ(Y, ⊤)ˣ} {r : Γ(T, ⊤)ˣ}
    {c : I → (𝟙_ Y.Modules ⟶ A)} {b : I → (𝟙_ T.Modules ⟶ B)}
    (p : ∀ m, K m ⟶ (pullback f).obj (L m)) [∀ m, Epi (p m)]
    (hp : ∀ m, k m ≫ a = p m ≫ (pullback f).map (j m))
    (hq : f.appTop ↑q = ↑r)
    (hc : ∀ i, b i ≫ a = ε (pullback f) ≫ (pullback f).map (c i))

include hp hq hc in
/-- Surjectivity on each family of homogeneous elements suffices for base change. -/
theorem Compatible.baseChange {X : Labelled I ℤ A} (hx : Compatible j w q c X) :
    Compatible k w r b ((pullLabelled f a).obj X) where
  quasi := by
    have := hx.quasi
    exact isQuasicoherent_pullback f X.W.X
  universal := hx.universal.baseChange f
  homogeneous m i n := Action.homogeneous_comap f X.W a
    (j := j m) (i := k m) (U := X.step i n) (V := X.step i (n + w m i))
    (hx.homogeneous m i n) (p m) (hp m)
  scalar i n := by
    have h := Action.scalar_comap f X.W a
      (U := X.step i n) (V := X.step i (n + 1)) (r := ↑(q ^ n))
      (hx.scalar i n) (hc i)
    rw [Units.map_val_zpow hq] at h
    exact h

namespace Filtered

variable [Fintype I] {d : I → ℤ} {e : ℤ}

/-- The induced functor between the two full subgroupoids. -/
@[expose] def baseChange : Filtered j w q c d e ⥤ Filtered k w r b d e :=
  (filteredAt k w r b d e).lift ((filteredAt j w q c d e).ι ⋙ pullLabelled f a) fun X ↦ by
    obtain ⟨hx, hw⟩ := filteredAt_iff.mp X.property
    exact filteredAt_iff.mpr ⟨hx.baseChange f a p hp hq hc, hw.baseChange f⟩

local notation "F" => baseChange (w := w) (d := d) (e := e) f a p hp hq hc

/-- The carrier sheaf after pullback and restriction of scalars. -/
@[simp] theorem baseChange_X (X : Filtered j w q c d e) :
    ((F).obj X).obj.W.X = (pullback f).obj X.obj.W.X := by rfl

/-- After any base change the steps are the images of their pullbacks. -/
@[simp] theorem baseChange_step (X : Filtered j w q c d e) (i : I) (n : ℤ) :
    ((F).obj X).obj.step i n = pulled f (X.obj.step i n) := by rfl

/-- Underlying maps are obtained by ordinary pullback. -/
@[simp] theorem baseChange_map_hom {X Z : Filtered j w q c d e} (g : X ⟶ Z) :
    ((F).map g).hom.iso.hom.hom = (pullback f).map g.hom.iso.hom.hom := by rfl

/-- At nonzero Euler characteristic one can also pull back the original intersection. -/
theorem baseChange_window_of_ne_zero (X : Filtered j w q c d e) (t : I → ℤ)
    (ht : e - t ⬝ᵥ d ≠ 0) : window ((F).obj X) t = pulled f (window X t) := by
  rw [window_eq_iInf, window_eq_iInf]
  exact (((filteredAt_iff.mp X.property).2 t).comparison_of_ne_zero ht f).symm

end Filtered

end AlgebraicGeometry.Scheme.Modules.Filtration
