/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Contraction
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Mate

/-! # Pasting squares and contracting mates -/

public section

namespace CategoryTheory.Bicategory.leftAdjointSquare

variable {B : Type*} [Bicategory B] {a b c d e f : B}
    {t : a ⟶ c} {u : c ⟶ e} {h : b ⟶ d} {k : d ⟶ f}
    {l : a ⟶ b} {m : c ⟶ d} {n : e ⟶ f}
    (p : t ≫ m ≅ l ≫ h) (q : u ≫ n ≅ m ≫ k)

/-- Pasting squares and contracting mates, with the same orientation as
`leftAdjointSquare.vcomp`. -/
def vcompIso : (t ≫ u) ≫ n ≅ l ≫ h ≫ k :=
  α_ _ _ _ ≪≫ whiskerLeftIso t q ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso p k ≪≫ α_ _ _ _

@[simp] theorem vcompIso_hom : (vcompIso p q).hom = vcomp p.hom q.hom := (rfl)

@[simp] theorem vcompIso_inv : (vcompIso p q).inv =
    rightAdjointSquare.vcomp p.inv q.inv := by
  simp [vcompIso, rightAdjointSquare.vcomp]

end CategoryTheory.Bicategory.leftAdjointSquare

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type*} [Bicategory B] {a b c d i j w z : B}
    {l : c ⟶ w} {r : w ⟶ c} {l' : d ⟶ z} {r' : z ⟶ d}
    {u : c ⟶ d} {h : w ⟶ z} (adj : l ⊣ r) (adj' : l' ⊣ r')

/-- Pasting a square with the mate of a second square preserves compatible
two-cells. Neither square needs to be invertible. -/
theorem hcomp_mateEquiv_naturality {F : a ⟶ w} {F' : b ⟶ z}
    {t t' : a ⟶ b} {u' : c ⟶ d} {h' : w ⟶ z}
    {P : F ≫ h ⟶ t ≫ F'} {P' : F ≫ h' ⟶ t' ≫ F'}
    {q : u ≫ l' ⟶ l ≫ h} {q' : u' ≫ l' ⟶ l ≫ h'}
    {σ : t ⟶ t'} {τ : u ⟶ u'} {η : h ⟶ h'}
    (hp : F ◁ η ≫ P' = P ≫ σ ▷ F')
    (hq : τ ▷ l' ≫ q' = q ≫ l ◁ η) :
    (F ≫ r) ◁ τ ≫ rightAdjointSquare.hcomp (mateEquiv adj adj' q') P' =
      rightAdjointSquare.hcomp (mateEquiv adj adj' q) P ≫ σ ▷ (F' ≫ r') := by
  simp only [rightAdjointSquare.hcomp]
  calc
    _ = 𝟙 _ ⊗≫ F ◁ (r ◁ τ ≫ mateEquiv adj adj' q') ⊗≫ P' ▷ r' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ F ◁ mateEquiv adj adj' q ⊗≫ (F ◁ η ≫ P') ▷ r' ⊗≫ 𝟙 _ := by
      rw [(adj.whiskerLeft_comp_mateEquiv_eq_iff adj').mpr hq]
      bicategory
    _ = _ := by rw [hp]; bicategory

/-- An invertible square and its mate cancel past the counits of two adjunctions. -/
theorem whiskerLeft_inv_mateEquiv_counit (q : u ≫ l' ≅ l ≫ h) :
    r ◁ q.inv ≫ (α_ r u l').inv ≫ (mateEquiv adj adj' q.hom) ▷ l' ≫
      (α_ h r' l').hom ≫ h ◁ adj'.counit =
    (α_ r l h).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv := by
  rw [adj.mateEquiv_counit adj' q.hom]
  simp

/-- Contracting the middle adjunction commutes with pasting the two outer squares.
Only the middle square needs to be invertible. -/
theorem hcomp_contract {F : a ⟶ w} {F' : b ⟶ z} {G : w ⟶ i} {G' : z ⟶ j}
    {t : a ⟶ b} {v : i ⟶ j} (P : F ≫ h ⟶ t ≫ F') (q : u ≫ l' ≅ l ≫ h)
    (S : G ≫ v ⟶ h ≫ G') :
    (α_ (F ≫ r) (l ≫ G) v).hom ≫
      (F ≫ r) ◁ rightAdjointSquare.hcomp S q.inv ≫ (α_ _ _ _).inv ≫
      rightAdjointSquare.hcomp (mateEquiv adj adj' q.hom) P ▷ (l' ≫ G') ≫
      (α_ _ _ _).hom ≫ t ◁ contract F' adj'.counit G' =
    contract F adj.counit G ▷ v ≫ rightAdjointSquare.hcomp S P := by
  calc
    _ = 𝟙 _ ⊗≫
        (F ≫ r ≫ l) ◁ S ⊗≫
        F ◁ r ◁ q.inv ▷ G' ⊗≫
        F ◁ (mateEquiv adj adj' q.hom) ▷ (l' ≫ G') ⊗≫
        (P ▷ (r' ≫ l') ≫ (t ≫ F') ◁ adj'.counit) ▷ G' ⊗≫
        𝟙 _ := by
      simp only [rightAdjointSquare.hcomp, contract_def]
      bicategory
    _ = 𝟙 _ ⊗≫
        (F ≫ r ≫ l) ◁ S ⊗≫
        F ◁ (r ◁ q.inv ≫ (α_ r u l').inv ≫
          (mateEquiv adj adj' q.hom) ▷ l' ≫ (α_ h r' l').hom ≫
          h ◁ adj'.counit) ▷ G' ⊗≫
        P ▷ G' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫
        F ◁ ((r ≫ l) ◁ S ≫
          adj.counit ▷ (h ≫ G')) ⊗≫
        P ▷ G' ⊗≫ 𝟙 _ := by
      rw [adj.whiskerLeft_inv_mateEquiv_counit adj' q]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      simp only [rightAdjointSquare.hcomp, contract_def]
      bicategory

end CategoryTheory.Bicategory.Adjunction
