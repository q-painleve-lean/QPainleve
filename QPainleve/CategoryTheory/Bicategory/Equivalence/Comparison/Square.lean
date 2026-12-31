/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Adjunction.Mate

/-! # Changing presentations across a comparison square -/

public section

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Equivalence

variable {B : Type*} [Bicategory B] {a b c d w z : B}
    {e : a ≌ w} {e' : b ≌ z} {t : a ⟶ b} {h : w ⟶ z}

/-- Change from the first presentation to the second over a common arrow `h`.
The mate of the target square runs in the opposite direction on the inverses. -/
def comparisonSquare {f : c ≌ w} {f' : d ≌ z} {u : c ⟶ d}
    (p : t ≫ e'.hom ≅ e.hom ≫ h) (q : u ≫ f'.hom ≅ f.hom ≫ h) :
    (e.hom ≫ f.inv) ≫ u ≅ t ≫ e'.hom ≫ f'.inv :=
  leftAdjointSquare.vcompIso p.symm (f.mateIsoEquiv f' q)

/-- The comparison pastes the mate of the target square with the inverse source square. -/
theorem comparisonSquare_hom {f : c ≌ w} {f' : d ≌ z} {u : c ⟶ d}
    (p : t ≫ e'.hom ≅ e.hom ≫ h) (q : u ≫ f'.hom ≅ f.hom ≫ h) :
    (comparisonSquare p q).hom =
      rightAdjointSquare.hcomp (mateEquiv f.adj f'.adj q.hom) p.inv := by
  rw [comparisonSquare, leftAdjointSquare.vcompIso_hom, mateIsoEquiv_apply_hom]
  rfl

/-- The inverse comparison uses the original source square and the inverse mate. -/
theorem comparisonSquare_inv {f : c ≌ w} {f' : d ≌ z} {u : c ⟶ d}
    (p : t ≫ e'.hom ≅ e.hom ≫ h) (q : u ≫ f'.hom ≅ f.hom ≫ h) :
    (comparisonSquare p q).inv =
      rightAdjointSquare.vcomp p.hom (f.mateIsoEquiv f' q).inv :=
  leftAdjointSquare.vcompIso_inv _ _

/-- A repeated index in the comparison square cancels by the unit equation for mates. -/
theorem comparisonSquare_unit (p : t ≫ e'.hom ≅ e.hom ≫ h) :
    (comparisonSquare p p).hom ≫ t ◁ e'.unit.inv =
      e.unit.inv ▷ t ≫ (λ_ t).hom ≫ (ρ_ t).inv := by
  rw [← cancel_epi (e.unit.hom ▷ t)]
  rw [comparisonSquare_hom, rightAdjointSquare.hcomp]
  have he := Adjunction.unit_mateEquiv e.adj e'.adj p.hom
  rw [adj_unit, adj_unit] at he
  simp [reassoc_of% he]

end CategoryTheory.Bicategory.Equivalence
