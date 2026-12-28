/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Comparison
import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.FullComparison

/-!
# Uniqueness of ordered descent up to unique compatible isomorphism
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
open CategoryTheory.Mod.Labelled
open CategoryTheory.Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Ordered

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {I D : Type*} {n : I → ℕ} {A : Y.Modules} [MonObj A]
    {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]
    {L : D → Y.Modules} {K : ∀ l, D → (T l).Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ l m, K l m ⟶ B l}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {c : ∀ l, I → (𝟙_ (T l).Modules ⟶ B l)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {s : ∀ l i, Fin (n i) → Γ(T l, ⊤)}
    (hp : ∀ l m, imageSubobject (k l m ≫ a l) =
      imageSubobject ((pullback (f l)).map (j m)))
    (hb : ∀ l i, c l i ≫ a l = ε (pullback (f l)) ≫ (pullback (f l)).map (b i))
    (ht : ∀ l i r, (f l).appTop (t i r) = s l i r)
    {w : D → I → ℤ} {d : ∀ i, Fin (n i) → ℕ}
    {Δ : qcohPseudofunctor.DescentData f} {W W' : QuasicoherentSheaf Y}

local notation "P" => IsOrdered j w b t d
local notation "Q[" l "]" => IsOrdered (k l) w (c l) (s l) d
local notation "F[" l "]" => baseChange (w := w) (d := d) (f l) (a l) (hp l) (hb l) (ht l)

variable [∀ l, Epi (a l)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf

/-- Two global objects realizing the same local family are identified by a
unique ordered arrow compatible with the specified lifts. -/
theorem existsUnique_comparison
    (u : (qcohPseudofunctor.toDescentData f).obj W ≅ Δ)
    (v : (qcohPseudofunctor.toDescentData f).obj W' ≅ Δ)
    (X : OnObject (RayIndex n) Unit A (W.obj : Y.Modules)) (hX : P X.labelled)
    (Y' : OnObject (RayIndex n) Unit A (W'.obj : Y.Modules)) (hY : P Y'.labelled)
    (Z : LocalStructures (RayIndex n) Unit B Δ) (hZ : ∀ l, Q[l] (Z l).labelled)
    (x : ∀ l, (⟨(Z l).labelled, hZ l⟩ : Ordered (k l) w (c l) (s l) d) ⟶
      (F[l]).obj ⟨X.labelled, hX⟩)
    (y : ∀ l, (⟨(Z l).labelled, hZ l⟩ : Ordered (k l) w (c l) (s l) d) ⟶
      (F[l]).obj ⟨Y'.labelled, hY⟩)
    (hx : ∀ l, (x l).hom.iso.hom.hom = (qcohPullbackIsoOfToDescentDataIso u l).inv)
    (hy : ∀ l, (y l).hom.iso.hom.hom = (qcohPullbackIsoOfToDescentDataIso v l).inv) :
    ∃! g : (⟨X.labelled, hX⟩ : Ordered j w b t d) ⟶ ⟨Y'.labelled, hY⟩,
      ∀ l, x l ≫ (F[l]).map g = y l := by
  exact existsUnique_comparison_fullSubcategory a P (fun l ↦ Q[l])
    (fun l M ↦ ((F[l]).obj M).property) hf u v X hX Y' hY Z hZ x y hx hy

end AlgebraicGeometry.Scheme.Modules.Filtration.Ordered
