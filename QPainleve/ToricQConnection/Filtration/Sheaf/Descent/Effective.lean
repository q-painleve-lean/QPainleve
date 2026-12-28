/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Descent.Realization
import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Property

/-!
# Effective fpqc descent of filtered modules

Only the underlying quasicoherent sheaves are supplied with descent data.
Linearity and identification of the labelled steps on pairwise overlaps
then suffice to descend the full filtered structure, with its prescribed
numerical windows and its underlying local identifications.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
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
local notation "S" => OnObject I ℤ A (ObjectProperty.FullSubcategory.obj W : Y.Modules)
local notation "P" => filteredAt j w q c d e
local notation "Q[" l "]" => filteredAt (k l) w (r l) (b l) d e
local notation "F[" l "]" => Filtered.baseChange (w := w) (d := d) (e := e) (f l) (a l)
  (p l) (hp l) (hq l) (hc l)

variable [∀ l, IsIso (a l)] [∀ l, Flat (f l)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hp hq hc hf

/-- For any realization, compatibility on overlaps is equivalent to unique
descent on its ambient sheaf, with the global filtration conditions. -/
theorem hasDescentStructure_iff_existsUnique_filtered (Z : LocalStructures I ℤ B Δ)
    (hZ : ∀ l, Q[l] (Z l).labelled) :
    HasDescentStructure a Z ↔
      ∃! X : S, P X.labelled ∧ Z = restrictDescentStructure a u X := by
  exact hasDescentStructure_iff_existsUnique_of_property a u hf P (fun l ↦ Q[l])
    (fun X ↦ (filteredAt_iff_restrictDescentStructure a p hp hq hc w d e u X hf).mpr)
    Z hZ (fun l ↦ (filteredAt_iff.mp (hZ l)).1.universal.quasi)

/-- For a fixed realization, global filtered structures correspond bijectively
to compatible local filtered structures. -/
def filteredDescentEquiv :
    {X : S // P X.labelled} ≃
      {Z : LocalStructures I ℤ B Δ // (∀ l, Q[l] (Z l).labelled) ∧ HasDescentStructure a Z} := by
  exact descentStructureEquiv a u hf P (fun l ↦ Q[l])
    (fun X ↦ filteredAt_iff_restrictDescentStructure a p hp hq hc w d e u X hf)
    (fun _ _ h ↦ (filteredAt_iff.mp h).1.universal.quasi)

local notation "Φ" => filteredDescentEquiv a p hp hq hc w d e u hf

@[simp] theorem filteredDescentEquiv_apply (X : {X : S // P X.labelled}) :
    (Φ X).val = restrictDescentStructure a u X.val := by
  unfold filteredDescentEquiv
  exact descentStructureEquiv_apply ..

@[simp] theorem restrictDescentStructure_symm
    (Z : {Z : LocalStructures I ℤ B Δ //
      (∀ l, Q[l] (Z l).labelled) ∧ HasDescentStructure a Z}) :
    restrictDescentStructure a u ((Φ).symm Z).val = Z.val := by
  unfold filteredDescentEquiv
  exact restrictDescentStructure_descentStructureEquiv_symm ..

/-- Descent on a prescribed realization, expressed by unique lifts of the
underlying identifications to filtered isomorphisms. -/
theorem hasDescentStructure_iff_filtered_lifts (Z : LocalStructures I ℤ B Δ)
    (hZ : ∀ l, Q[l] (Z l).labelled) :
    HasDescentStructure a Z ↔ ∃! X : S, ∃ hX : P X.labelled, ∀ l,
      ∃! t : (⟨(Z l).labelled, hZ l⟩ : Filtered (k l) w (r l) (b l) d e) ⟶
        (F[l]).obj ⟨X.labelled, hX⟩, t.hom.iso.hom.hom = (E[l]).inv := by
  exact hasDescentStructure_iff_full_lifts a u hf P (fun l ↦ Q[l])
    (fun X ↦ (filteredAt_iff_restrictDescentStructure a p hp hq hc w d e u X hf).mpr)
    (fun l M ↦ ((F[l]).obj M).property) Z hZ
    (fun l ↦ (filteredAt_iff.mp (hZ l)).1.universal.quasi)

/-- Effective descent including the construction of the underlying quasicoherent
sheaf. The action and the steps are unique on this realization, and the prescribed
local maps lift uniquely to the filtered groupoids. -/
theorem effective_filtered (Z : LocalStructures I ℤ B Δ)
    (hZ : ∀ l, Q[l] (Z l).labelled) (h : HasDescentStructure a Z) :
    ∃ (M : QuasicoherentSheaf Y) (v : (qcohPseudofunctor.toDescentData f).obj M ≅ Δ),
      ∃! X : OnObject I ℤ A (M.obj : Y.Modules), ∃ hX : P X.labelled, ∀ l,
        ∃! t : (⟨(Z l).labelled, hZ l⟩ : Filtered (k l) w (r l) (b l) d e) ⟶
          (F[l]).obj ⟨X.labelled, hX⟩,
            t.hom.iso.hom.hom = (qcohPullbackIsoOfToDescentDataIso v l).inv := by
  exact HasDescentStructure.effective_of_property a hf P (fun l ↦ Q[l])
    (fun l M ↦ ((F[l]).obj M).property) Z hZ
    (fun l ↦ (filteredAt_iff.mp (hZ l)).1.universal.quasi) h
    (fun _ v X ↦ (filteredAt_iff_restrictDescentStructure a p hp hq hc w d e v X hf).mpr)

end AlgebraicGeometry.Scheme.Modules.Filtration
