/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Restriction
public import QPainleve.ToricQConnection.Filtration.Sheaf.Descent.Compatible

/-!
# Filtered structures in a realization of a quasicoherent descent datum
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Mod.Labelled
open CategoryTheory.Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {I D : Type*} {A : Y.Modules} [MonObj A] {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]
    {L : D → Y.Modules} {K : ∀ l, D → (T l).Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ l m, K l m ⟶ B l}
    {q : Γ(Y, ⊤)ˣ} {r : ∀ l, Γ(T l, ⊤)ˣ}
    {c : I → (𝟙_ Y.Modules ⟶ A)} {b : ∀ l, I → (𝟙_ (T l).Modules ⟶ B l)}
    (p : ∀ l m, K l m ⟶ (pullback (f l)).obj (L m)) [∀ l m, Epi (p l m)]
    (hp : ∀ l m, k l m ≫ a l = p l m ≫ (pullback (f l)).map (j m))
    (hq : ∀ l, (f l).appTop ↑q = ↑(r l))
    (hc : ∀ l i, b l i ≫ a l = ε (pullback (f l)) ≫ (pullback (f l)).map (c i))
    (w : D → I → ℤ) [Fintype I] (d : I → ℤ) (e : ℤ)
    {Δ : qcohPseudofunctor.DescentData f} {W : QuasicoherentSheaf Y}
    (u : (qcohPseudofunctor.toDescentData f).obj W ≅ Δ)

local notation "E[" l "]" => qcohPullbackIsoOfToDescentDataIso u l
local notation "P" => filteredAt j w q c d e
local notation "Q[" l "]" => filteredAt (k l) w (r l) (b l) d e
local notation "F[" l "]" => Filtered.baseChange (w := w) (d := d) (e := e) (f l) (a l)
  (p l) (hp l) (hq l) (hc l)

variable (X : OnObject I ℤ A (W.obj : Y.Modules)) (Z : LocalStructures I ℤ B Δ)

/-- With both structures filtered these lifts are precisely morphisms in
the filtered groupoids for the actual base change functors. -/
theorem eq_restrictDescentStructure_iff_filtered_lifts
    (hX : P X.labelled) (hZ : ∀ l, Q[l] (Z l).labelled) :
    Z = restrictDescentStructure a u X ↔ ∀ l,
      ∃! t : (⟨(Z l).labelled, hZ l⟩ : Filtered (k l) w (r l) (b l) d e) ⟶
        (F[l]).obj ⟨X.labelled, hX⟩, t.hom.iso.hom.hom = (E[l]).inv := by
  exact eq_restrictDescentStructure_iff_full_lifts a u X Z (fun l ↦ Q[l]) P
    (fun l M ↦ ((F[l]).obj M).property) hX hZ

variable [∀ l, Flat (f l)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf hp hq hc in
/-- The filtration predicate can be tested after restriction to the components
of any realization. -/
theorem filteredAt_iff_restrictDescentStructure :
    P X.labelled ↔ ∀ l, Q[l] (restrictDescentStructure a u X l).labelled := by
  let : X.labelled.W.X.IsQuasicoherent := W.property
  refine (filteredAt_iff_forall_baseChange f hf a p hp hq hc w X.labelled d e).trans ?_
  exact forall_mapLabelled_iff_restrictDescentStructure a u X (fun l ↦ Q[l])

end AlgebraicGeometry.Scheme.Modules.Filtration
