/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.BaseChange
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Window.Functor
import QPainleve.AlgebraicGeometry.Modules.Subobject.PullbackComparison

/-! # Evaluation of a window under a single change of base -/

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

namespace Filtered

variable [Fintype I] {d : I → ℤ} {e : ℤ} (t : I → ℤ) (ht : e - t ⬝ᵥ d ≠ 0)

local notation "F" => baseChange (w := w) (d := d) (e := e) f a p hp hq hc
local notation "M₀" => Filtered j w q c d e

/-- The window inclusion of nonzero Euler characteristic remains injective after pullback. -/
theorem mono_window (M : M₀) (h : e - t ⬝ᵥ d ≠ 0) : Mono ((pullback f).map (window M t).arrow) := by
  rw [window_eq_iInf]
  exact (allWindows_iff.mp (filteredAt_iff.mp M.property).2 t).injective_of_ne_zero h _

/-- Recomputing the intersection after base change gives the pullback of a nonzero window. -/
def windowBaseChange (M : M₀) :
    (window ((F).obj M) t : T.Modules) ≅ (pullback f).obj (window M t) :=
  pulledIsoOfEq f (baseChange_window_of_ne_zero f a p hp hq hc M t ht) (mono_window f t M ht)

local notation "T₀" => windowBaseChange (w := w) (d := d) (e := e) f a p hp hq hc t ht

@[reassoc (attr := simp)]
theorem windowBaseChange_inv_arrow (M : M₀) :
    (T₀ M).inv ≫ (window ((F).obj M) t).arrow = (pullback f).map (window M t).arrow := by
  exact pulledIsoOfEq_inv_arrow f (baseChange_window_of_ne_zero f a p hp hq hc M t ht)
    (mono_window f t M ht)

@[reassoc (attr := simp)]
theorem windowBaseChange_hom_arrow (M : M₀) :
    (T₀ M).hom ≫ (pullback f).map (window M t).arrow = (window ((F).obj M) t).arrow := by
  symm
  exact ((T₀ M).inv_comp_eq).mp (windowBaseChange_inv_arrow f a p hp hq hc t ht M)

@[reassoc] theorem windowBaseChange_naturality {M N : M₀} (g : M ⟶ N) :
    (Mod.Labelled.windowIso t ((F).map g).hom).hom ≫ (T₀ N).hom =
      (T₀ M).hom ≫ (pullback f).map (Mod.Labelled.windowIso t g.hom).hom := by
  exact pulledIsoOfEq_naturality f
    (baseChange_window_of_ne_zero f a p hp hq hc M t ht) (mono_window f t M ht)
    (baseChange_window_of_ne_zero f a p hp hq hc N t ht) (mono_window f t N ht)
    g.hom.iso.hom.hom _ _ (Mod.Labelled.windowIso_hom_arrow t g.hom)
    (Mod.Labelled.windowIso_hom_arrow t ((F).map g).hom)

end Filtered

end AlgebraicGeometry.Scheme.Modules.Filtration
