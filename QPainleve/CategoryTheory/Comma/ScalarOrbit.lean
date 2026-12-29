/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Quotient.ScalarOrbit
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-! # Framing an object before passing to the scalar quotient

When all arrows to the chosen object are invertible, the costructured arrow category
records a choice of identification with a fixed object. Forgetting the identification
becomes fully faithful modulo scalars when each orbit contains exactly one arrow
respecting the frames.
-/

public section

open CategoryTheory CategoryTheory.CostructuredArrow

namespace MonoidHom

variable {C D G : Type*} [Category* C] [Category* D] [Group G]
    (s : G →* Aut (𝟭 C)) (F : C ⥤ D) (L : D)

local notation "R" => scalarOrbit s
local notation "Q" => Quotient.functor (R)
local notation "π" => proj F L ⋙ Q
local notation "a" g:arg X:arg => NatTrans.app (Iso.hom (Aut.asIso (s g))) X

/-- Transitivity allows any quotient morphism to be represented by one
respecting the two given identifications. -/
theorem full_proj_scalarOrbit
    (hi : ∀ (X : C) (b : F.obj X ⟶ L), IsSplitEpi b)
    (h : ∀ {X Y}, (F.obj Y ⟶ L) → ∀ (f : X ⟶ Y) (e : F.obj X ⟶ F.obj Y),
      ∃ g, F.map (f ≫ a g Y) = e) :
    (π).Full where
  map_surjective {Z W} k := by
    obtain ⟨f, rfl⟩ := (Q).map_surjective (X := Z.left) (Y := W.left) k
    have := hi _ W.hom
    obtain ⟨g, hg⟩ := h W.hom f (Z.hom ≫ section_ W.hom)
    exact ⟨homMk (f ≫ a g W.left) (by rw [hg]; simp),
      (CategoryTheory.Quotient.sound (r := R) (f₁ := f) (f₂ := f ≫ a g W.left)
        ((scalarOrbit_iff _ _ _).mpr ⟨g, rfl⟩)).symm⟩

/-- Faithfulness only requires uniqueness of the normalized arrow in its orbit.
The scalar producing that arrow need not be unique. -/
theorem faithful_proj_scalarOrbit
    (hi : ∀ (X : C) (b : F.obj X ⟶ L), Mono b)
    (h : ∀ {X Y}, (F.obj Y ⟶ L) → ∀ (f : X ⟶ Y) (g : G),
      F.map (f ≫ a g Y) = F.map f → f ≫ a g Y = f) :
    (π).Faithful where
  map_injective {Z W} {f k} he := by
    have := hi _ W.hom
    obtain ⟨g, hg⟩ := (scalarOrbit_iff _ _ _).mp <|
      (Quotient.functor_map_eq_iff (R) f.left k.left).mp he
    have hg' := h W.hom f.left g (by rw [hg, ← cancel_mono W.hom, w, w])
    exact CostructuredArrow.ext f k (hg'.symm.trans hg)

/-- The essential image detects existence of a frame, without choosing one
for every object. -/
theorem mem_essImage_proj_scalarOrbit_iff
    (hi : ∀ (X : C) (b : F.obj X ⟶ L), IsIso b) (X : C) :
    (π).essImage ((Q).obj X) ↔ Nonempty (F.obj X ≅ L) := by
  constructor
  · rintro ⟨Z, ⟨e⟩⟩
    obtain ⟨f, _⟩ := (Q).mapIso_surjective (X := Z.left) (Y := X) e
    have := hi _ Z.hom
    exact ⟨(F.mapIso f).symm ≪≫ asIso Z.hom⟩
  · rintro ⟨e⟩
    exact ⟨CostructuredArrow.mk e.hom, ⟨Iso.refl _⟩⟩

end MonoidHom
