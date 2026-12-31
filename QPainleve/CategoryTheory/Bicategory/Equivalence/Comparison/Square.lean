/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Equivalence.Contraction
public import QPainleve.CategoryTheory.Bicategory.Adjunction.Mate
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Mate

/-! # Changing presentations across a comparison square -/

public section

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Equivalence

variable {B : Type*} [Bicategory B] {a b c d w z : B}
    {e : a ≌ w} {e' : b ≌ z} {t : a ⟶ b} {h : w ⟶ z}

/-- A square and its mate cancel past the counits. -/
theorem mateIsoEquiv_contract (p : t ≫ e'.hom ≅ e.hom ≫ h) :
    e.inv ◁ p.inv ≫ (α_ e.inv t e'.hom).inv ≫ (e.mateIsoEquiv e' p).hom ▷ e'.hom ≫
      (α_ h e'.inv e'.hom).hom ≫ h ◁ e'.counit.hom =
    (α_ e.inv e.hom h).inv ≫ e.counit.hom ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv := by
  have he := Adjunction.mateEquiv_counit e.adj e'.adj p.hom
  rw [adj_counit, adj_counit] at he
  rw [mateIsoEquiv_apply_hom, he]
  simp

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

/-- Changing presentations commutes with removing an intermediate
presentation. The two outside squares pass the counits by interchange,
and the middle square disappears by the mate equation. -/
theorem comparisonSquare_contract {i j : B}
    {f : c ≌ w} {f' : d ≌ z} {u : c ⟶ d}
    {g : i ≌ w} {g' : j ≌ z} {v : i ⟶ j}
    (p : t ≫ e'.hom ≅ e.hom ≫ h) (q : u ≫ f'.hom ≅ f.hom ≫ h)
    (s : v ≫ g'.hom ≅ g.hom ≫ h) :
    (α_ (e.hom ≫ f.inv) (f.hom ≫ g.inv) v).hom ≫
      (e.hom ≫ f.inv) ◁ (comparisonSquare q s).hom ≫ (α_ _ _ _).inv ≫
      (comparisonSquare p q).hom ▷ (f'.hom ≫ g'.inv) ≫ (α_ _ _ _).hom ≫
      t ◁ (contractIso e'.hom f'.counit g'.inv).hom =
    (contractIso e.hom f.counit g.inv).hom ▷ v ≫ (comparisonSquare p s).hom := by
  calc
    _ = 𝟙 _ ⊗≫
        (e.hom ≫ f.inv ≫ f.hom) ◁ (g.mateIsoEquiv g' s).hom ⊗≫
        e.hom ◁ f.inv ◁ q.inv ▷ g'.inv ⊗≫
        e.hom ◁ (f.mateIsoEquiv f' q).hom ▷ (f'.hom ≫ g'.inv) ⊗≫
        (p.inv ▷ (f'.inv ≫ f'.hom) ≫ (t ≫ e'.hom) ◁ f'.counit.hom) ▷ g'.inv ⊗≫
        𝟙 _ := by
      simp only [comparisonSquare, leftAdjointSquare.vcompIso_hom, Iso.symm_hom,
        leftAdjointSquare.vcomp, contractIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫
        (e.hom ≫ f.inv ≫ f.hom) ◁ (g.mateIsoEquiv g' s).hom ⊗≫
        e.hom ◁ (f.inv ◁ q.inv ≫ (α_ f.inv u f'.hom).inv ≫
          (f.mateIsoEquiv f' q).hom ▷ f'.hom ≫ (α_ h f'.inv f'.hom).hom ≫
          h ◁ f'.counit.hom) ▷ g'.inv ⊗≫
        p.inv ▷ g'.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫
        e.hom ◁ ((f.inv ≫ f.hom) ◁ (g.mateIsoEquiv g' s).hom ≫
          f.counit.hom ▷ (h ≫ g'.inv)) ⊗≫
        p.inv ▷ g'.inv ⊗≫ 𝟙 _ := by
      rw [mateIsoEquiv_contract]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      simp only [comparisonSquare, leftAdjointSquare.vcompIso_hom, Iso.symm_hom,
        leftAdjointSquare.vcomp, contractIso_hom]
      bicategory

end CategoryTheory.Bicategory.Equivalence
