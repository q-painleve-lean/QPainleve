/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Descent.Hom
public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Uniqueness of filtered descent up to unique compatible isomorphism
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod.Labelled
open CategoryTheory.Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Filtered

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
    {w : D → I → ℤ} [Fintype I] {d : I → ℤ} {e : ℤ}
    {Δ : qcohPseudofunctor.DescentData f} {W : QuasicoherentSheaf Y}
    {W' : QuasicoherentSheaf Y}

local notation "P" => filteredAt j w q c d e
local notation "Q[" l "]" => filteredAt (k l) w (r l) (b l) d e
local notation "F[" l "]" => Filtered.baseChange (w := w) (d := d) (e := e) (f l) (a l)
  (p l) (hp l) (hq l) (hc l)

variable [∀ l, Epi (a l)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf

/-- Two global objects realizing the same local family are identified by a
unique filtered arrow compatible with the specified lifts. -/
theorem existsUnique_comparison
    (u : (qcohPseudofunctor.toDescentData f).obj W ≅ Δ)
    (v : (qcohPseudofunctor.toDescentData f).obj W' ≅ Δ)
    (X : OnObject I ℤ A (W.obj : Y.Modules)) (hX : P X.labelled)
    (Y' : OnObject I ℤ A (W'.obj : Y.Modules)) (hY : P Y'.labelled)
    (Z : LocalStructures I ℤ B Δ) (hZ : ∀ l, Q[l] (Z l).labelled)
    (x : ∀ l, (⟨(Z l).labelled, hZ l⟩ : Filtered (k l) w (r l) (b l) d e) ⟶
      (F[l]).obj ⟨X.labelled, hX⟩)
    (y : ∀ l, (⟨(Z l).labelled, hZ l⟩ : Filtered (k l) w (r l) (b l) d e) ⟶
      (F[l]).obj ⟨Y'.labelled, hY⟩)
    (hx : ∀ l, (x l).hom.iso.hom.hom = (qcohPullbackIsoOfToDescentDataIso u l).inv)
    (hy : ∀ l, (y l).hom.iso.hom.hom = (qcohPullbackIsoOfToDescentDataIso v l).inv) :
    ∃! g : (⟨X.labelled, hX⟩ : Filtered j w q c d e) ⟶ ⟨Y'.labelled, hY⟩,
      ∀ l, x l ≫ (F[l]).map g = y l := by
  let V : Filtered j w q c d e := ⟨X.labelled, hX⟩
  let V' : Filtered j w q c d e := ⟨Y'.labelled, hY⟩
  let t (l : J) : (F[l]).obj V ⟶ (F[l]).obj V' := inv (x l) ≫ y l
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor f hf
  let g := (qcohPseudofunctor.toDescentData f).preimage (u.hom ≫ v.inv)
  have he (l : J) : (pullback (f l)).map g.hom = (t l).hom.iso.hom.hom := by
    have hu : underlying.map (x l) = (qcohPullbackIsoOfToDescentDataIso u l).inv := hx l
    have hv : underlying.map (y l) = (qcohPullbackIsoOfToDescentDataIso v l).inv := hy l
    change _ = underlying.map (inv (x l) ≫ y l)
    have hu' := congrArg Iso.inv
      (show asIso (underlying.map (x l)) =
        (qcohPullbackIsoOfToDescentDataIso u l).symm from Iso.ext hu)
    rw [Functor.map_comp, Functor.map_inv, hv]
    erw [show inv (underlying.map (x l)) = (qcohPullbackIsoOfToDescentDataIso u l).hom from hu']
    erw [← qcohPseudofunctor_toDescentData_map_hom_hom, Functor.map_preimage,
      qcohPullbackIsoOfToDescentDataIso_hom, qcohPullbackIsoOfToDescentDataIso_inv]
    rfl
  have ht : MapsAgreeOnOverlaps f (M := V.obj.W.X) (N := V'.obj.W.X)
      (fun l ↦ (t l).hom.iso.hom.hom) := by
    rw [← funext he]
    exact mapsAgreeOnOverlaps_map f _
  refine (existsUnique_congr ?_).mp
    (existsUnique_hom_of_cover a p hp hq hc (X := V) (Z := V') hf t ht)
  intro b
  exact forall_congr' fun l ↦ IsIso.eq_inv_comp (x l)

end AlgebraicGeometry.Scheme.Modules.Filtration.Filtered
