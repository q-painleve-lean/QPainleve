/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import QPainleve.CategoryTheory.Bicategory.Equivalence.Comparison.Naturality

import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.FullyFaithful

/-! # Two-cells between changes of presentations -/

public section

open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.Equivalence

variable {B : Type*} [Bicategory B]

/-- Compatibility with two-cells on the presentations over a two-cell on the
common objects. The two-cell on the common objects cancels in the middle. -/
theorem comparisonSquare_naturality {a b c d w z : B}
    {e : a ≌ w} {e' : b ≌ z} {f : c ≌ w} {f' : d ≌ z}
    {t t' : a ⟶ b} {u u' : c ⟶ d} {h h' : w ⟶ z}
    {p : t ≫ e'.hom ≅ e.hom ≫ h} {p' : t' ≫ e'.hom ≅ e.hom ≫ h'}
    {q : u ≫ f'.hom ≅ f.hom ≫ h} {q' : u' ≫ f'.hom ≅ f.hom ≫ h'}
    {σ : t ⟶ t'} {τ : u ⟶ u'} {η : h ⟶ h'}
    (hp : σ ▷ e'.hom ≫ p'.hom = p.hom ≫ e.hom ◁ η)
    (hq : τ ▷ f'.hom ≫ q'.hom = q.hom ≫ f.hom ◁ η) :
    (e.hom ≫ f.inv) ◁ τ ≫ (comparisonSquare p' q').hom =
      (comparisonSquare p q).hom ≫ σ ▷ (e'.hom ≫ f'.inv) := by
  have hp' : e.hom ◁ η ≫ p'.inv = p.inv ≫ σ ▷ e'.hom := by
    exact (CommSq.vert_inv (g := p) (h := p') ⟨hp⟩).w
  simp only [comparisonSquare_hom, rightAdjointSquare.hcomp]
  calc
    _ = 𝟙 _ ⊗≫ e.hom ◁ (f.inv ◁ τ ≫ mateEquiv f.adj f'.adj q'.hom) ⊗≫
        p'.inv ▷ f'.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ mateEquiv f.adj f'.adj q.hom ⊗≫
        (e.hom ◁ η ≫ p'.inv) ▷ f'.inv ⊗≫ 𝟙 _ := by
      rw [(Adjunction.whiskerLeft_comp_mateEquiv_eq_iff f.adj f'.adj).mpr hq]
      bicategory
    _ = _ := by rw [hp']; bicategory

variable {I : Type*} [Bicategory I] {A D : I → B} {w z : B}
    {e : ∀ i, A i ≌ w} {d : ∀ i, D i ≌ z}
    {t t' : ∀ i, A i ⟶ D i} {h h' : w ⟶ z}
    {p : ∀ i, t i ≫ (d i).hom ≅ (e i).hom ≫ h}
    {p' : ∀ i, t' i ≫ (d i).hom ≅ (e i).hom ≫ h'}

/-- Simultaneous compatible two-cells induce a modification of comparison maps. -/
def comparisonMap₂ (σ : ∀ i, t i ⟶ t' i) (η : h ⟶ h')
    (H : ∀ i, σ i ▷ (d i).hom ≫ (p' i).hom = (p i).hom ≫ (e i).hom ◁ η) :
    comparisonMap e d t h p ⟶ comparisonMap e d t' h' p' where
  as := {
    app := σ
    naturality := fun {i j} _ ↦ comparisonSquare_naturality (H i) (H j) }

/-- At each presentation the induced modification has the prescribed component. -/
@[simp] theorem comparisonMap₂_as_app (σ : ∀ i, t i ⟶ t' i) (η : h ⟶ h')
    (H : ∀ i, σ i ▷ (d i).hom ≫ (p' i).hom = (p i).hom ≫ (e i).hom ◁ η) (i : I) :
    (comparisonMap₂ σ η H).as.app i = σ i := (rfl)

/-- For any two changes of presentations, each two-cell between the
underlying common arrows has a unique compatible lift to a modification. -/
theorem existsUnique_comparisonMap₂
    (p : ∀ i, t i ≫ (d i).hom ≅ (e i).hom ≫ h)
    (p' : ∀ i, t' i ≫ (d i).hom ≅ (e i).hom ≫ h') (η : h ⟶ h') :
    ∃! σ : comparisonMap e d t h p ⟶ comparisonMap e d t' h' p',
      ∀ i, σ.as.app i ▷ (d i).hom ≫ (p' i).hom = (p i).hom ≫ (e i).hom ◁ η := by
  have he (i : I) : ∃! θ : t i ⟶ t' i,
      θ ▷ (d i).hom ≫ (p' i).hom = (p i).hom ≫ (e i).hom ◁ η := by
    have : IsIso (d i).adj.unit := by rw [adj_unit]; infer_instance
    let F := ((d i).adj.postcomp (A i)).fullyFaithfulLOfIsIsoUnit
    simp only [← Iso.eq_comp_inv]
    exact F.homEquiv.bijective.existsUnique _
  unfold ExistsUnique at he
  choose σ hσ hu using he
  refine ⟨comparisonMap₂ σ η hσ, hσ, ?_⟩
  intro τ hτ
  exact Pseudofunctor.StrongTrans.homCategory.ext (fun i ↦ hu i _ (hτ i))

end CategoryTheory.Bicategory.Equivalence
