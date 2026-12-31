/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Adjunction.Mate
public import QPainleve.CategoryTheory.Bicategory.Equivalence.Comparison.Square

/-! # Pasting changes of presentations -/

public section

open CategoryTheory Bicategory leftAdjointSquare

namespace CategoryTheory.Bicategory.Equivalence

variable {B : Type*} [Bicategory B] {a b c d i j w z y : B}

/-- Changing neither presentation gives just the unitors on the comparison. -/
@[simp] theorem comparisonSquare_id (e : a ≌ w) (f : c ≌ w) :
    comparisonSquare (λ_ e.hom ≪≫ (ρ_ e.hom).symm) (λ_ f.hom ≪≫ (ρ_ f.hom).symm)
      (e := e) (e' := e) (f := f) (f' := f) =
    ρ_ (e.hom ≫ f.inv) ≪≫ (λ_ (e.hom ≫ f.inv)).symm := by
  apply Iso.ext
  simp only [comparisonSquare_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    mateEquiv_leftUnitor_hom_rightUnitor_inv]
  bicategory

/-- Two successive changes induce the vertical pasting of their comparison squares.
Interchange moves the second mate past the first change of source. -/
theorem comparisonSquare_vcompIso
    {e : a ≌ w} {e' : b ≌ z} {e'' : i ≌ y}
    {f : c ≌ w} {f' : d ≌ z} {f'' : j ≌ y}
    {t : a ⟶ b} {u : c ⟶ d} {v : b ⟶ i} {s : d ⟶ j} {h : w ⟶ z} {k : z ⟶ y}
    (p : t ≫ e'.hom ≅ e.hom ≫ h) (q : u ≫ f'.hom ≅ f.hom ≫ h)
    (r : v ≫ e''.hom ≅ e'.hom ≫ k) (δ : s ≫ f''.hom ≅ f'.hom ≫ k) :
    (comparisonSquare (vcompIso p r) (vcompIso q δ)).hom =
      rightAdjointSquare.vcomp (comparisonSquare p q).hom (comparisonSquare r δ).hom := by
  simp only [comparisonSquare_hom, vcompIso_hom, vcompIso_inv,
    mateEquiv_vcomp f.adj f'.adj f''.adj, rightAdjointSquare.vcomp]
  calc
    _ = 𝟙 _ ⊗≫ e.hom ◁ (mateEquiv f.adj f'.adj q.hom) ▷ s ⊗≫
        ((e.hom ≫ h) ◁ (mateEquiv f'.adj f''.adj δ.hom) ≫ p.inv ▷ (k ≫ f''.inv)) ⊗≫
        t ◁ r.inv ▷ f''.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end CategoryTheory.Bicategory.Equivalence
