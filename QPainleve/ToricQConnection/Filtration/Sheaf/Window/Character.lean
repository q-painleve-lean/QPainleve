/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Window.Functor
public import QPainleve.ToricQConnection.Filtration.Sheaf.Groupoid
public import QPainleve.AlgebraicGeometry.Modules.LabelledScalars

/-! # Scalar automorphisms and the character on a rank-one window -/

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Filtered

variable {Y : Scheme.{u}} {I D : Type*} [Fintype I] {A : Y.Modules} [MonObj A]
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {q : Γ(Y, ⊤)ˣ} {c : I → (𝟙_ Y.Modules ⟶ A)} {d : I → ℤ} {e : ℤ}

variable (V : Filtered j w q c d e) (t : I → ℤ)

variable (ht : e - t ⬝ᵥ d = 1)

include ht in
/-- A window of Euler characteristic one is an invertible sheaf. -/
theorem window_invertible :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y (window V t) := by
  rw [← isVectorBundleOfRank_one]
  have h := window_rank V (t := t) (by omega)
  rwa [ht, Int.toNat_one] at h

section

variable {Y : Scheme.{u}} {I G : Type*} {A : Y.Modules} [MonObj A]
    {P : ObjectProperty (Mod.Labelled I G A)} (V : P.FullSubcategory) (t : I → G)

local notation "s" => labelledScalars P V

/-- Scalar automorphisms have weight one on every window, without an
Euler characteristic condition. -/
@[simp] theorem windowIso_hom_scalar (u : Γ(Y, ⊤)ˣ) :
    (windowIso t (s u).asIso.hom).hom = (window V t : Y.Modules).globalSectionsSmul u := by
  apply (cancel_mono (window V t).arrow).mp
  exact (windowIso_hom_arrow t (s u).asIso.hom).trans
    ((congrArg ((window V t).arrow ≫ ·) (labelledScalars_hom _ _ u)).trans
      (globalSectionsSmul_naturality _ _).symm)

variable (hV : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y (window V t))

/-- The character by which automorphisms act on a line window. -/
def windowCharacter : Aut V →* Γ(Y, ⊤)ˣ :=
  letI := hV
  (unitsGlobalSectionsMulEquivAut (window V t : Y.Modules)).symm.toMonoidHom.comp
    ((Iso.conjAut (eqToIso (windowFunctor_obj t V))).toMonoidHom.comp ((windowFunctor t).mapAut V))

theorem windowCharacter_spec (a : Aut V) :
    (window V t : Y.Modules).globalSectionsSmul (windowCharacter V t hV a) =
      (windowIso t a.asIso.hom).hom := by
  let _ := hV
  simp [windowCharacter, Iso.conjAut]

/-- The scalar subgroup is split by any invertible window. -/
@[simp] theorem windowCharacter_scalar (u : Γ(Y, ⊤)ˣ) :
    windowCharacter V t hV (s u) = u := by
  let _ := hV
  apply Units.ext
  apply globalSectionsSmul_injective (window V t : Y.Modules)
  rw [windowCharacter_spec, windowIso_hom_scalar]

include hV in
/-- Each scalar orbit of isomorphisms contains a unique representative
inducing a prescribed identification of the window lines. -/
theorem existsUnique_scalar_normalization {W : P.FullSubcategory} (a : W ⟶ V)
    (b : (window W t : Y.Modules) ≅ (window V t : Y.Modules)) :
    ∃! u : Γ(Y, ⊤)ˣ, (windowIso t (a ≫ (s u).asIso.hom)).hom = b.hom := by
  let _ := hV
  simp only [windowIso_comp, windowIso_hom_scalar]
  exact existsUnique_comp_globalSectionsSmul_eq _ (windowIso t a) b

include hV in
/-- Scalar automorphisms are detected by the line window. -/
theorem injective_labelledScalars : Function.Injective s :=
  Function.LeftInverse.injective (windowCharacter_scalar V t hV)

include hV in
/-- Intertwined automorphisms have the same character on a line window. -/
theorem windowCharacter_eq_of_intertwines {W : P.FullSubcategory}
    (hW : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y (window W t))
    (a : V ⟶ W) (x : Aut V) (y : Aut W) (h : x.asIso.hom ≫ a = a ≫ y.asIso.hom) :
    windowCharacter V t hV x = windowCharacter W t hW y := by
  let _ := hV
  apply Units.ext
  apply globalSectionsSmul_injective (window V t : Y.Modules)
  apply (cancel_mono (windowIso t a).hom).mp
  rw [windowCharacter_spec, globalSectionsSmul_naturality, windowCharacter_spec]
  rw [← windowIso_comp, h, windowIso_comp]

end

end AlgebraicGeometry.Scheme.Modules.Filtration.Filtered
