/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Window.Functor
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

local notation "s" => labelledScalars (filteredAt j w q c d e) V

/-- Scalar automorphisms have weight one on every window, without an
Euler characteristic condition. -/
@[simp] theorem windowIso_hom_scalar (u : Γ(Y, ⊤)ˣ) :
    (windowIso t (s u).asIso.hom).hom = (window V t : Y.Modules).globalSectionsSmul u := by
  apply (cancel_mono (window V t).arrow).mp
  exact (windowIso_hom_arrow t (s u).asIso.hom).trans
    ((congrArg ((window V t).arrow ≫ ·) (labelledScalars_hom _ _ u)).trans
      (globalSectionsSmul_naturality _ _).symm)

variable (ht : e - t ⬝ᵥ d = 1)

include ht in
/-- A window of Euler characteristic one is an invertible sheaf. -/
theorem window_invertible :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y (window V t) := by
  rw [← isVectorBundleOfRank_one]
  have h := window_rank V (t := t) (by omega)
  rwa [ht, Int.toNat_one] at h

/-- The character by which automorphisms act on a line window. -/
def windowCharacter : Aut V →* Γ(Y, ⊤)ˣ :=
  letI := window_invertible V t ht
  (unitsGlobalSectionsMulEquivAut (window V t : Y.Modules)).symm.toMonoidHom.comp
    ((windowFunctor t).mapAut V)

theorem windowCharacter_spec (a : Aut V) :
    (window V t : Y.Modules).globalSectionsSmul (windowCharacter V t ht a) =
      (windowFunctor t).map a.asIso.hom := by
  let _ := window_invertible V t ht
  exact globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm
    (window V t : Y.Modules) ((windowFunctor t).mapAut V a)

/-- The scalar subgroup is split by any window of Euler characteristic one. -/
@[simp] theorem windowCharacter_scalar (u : Γ(Y, ⊤)ˣ) :
    windowCharacter V t ht (s u) = u := by
  let _ := window_invertible V t ht
  apply Units.ext
  apply globalSectionsSmul_injective (window V t : Y.Modules)
  rw [windowCharacter_spec, windowFunctor_map, windowIso_hom_scalar]

include ht in
/-- Each scalar orbit of isomorphisms contains a unique representative
inducing a prescribed identification of the window lines. -/
theorem existsUnique_scalar_normalization {W : Filtered j w q c d e} (a : W ⟶ V)
    (b : (window W t : Y.Modules) ≅ (window V t : Y.Modules)) :
    ∃! u : Γ(Y, ⊤)ˣ, (windowFunctor t).map (a ≫ (s u).asIso.hom) = b.hom := by
  let _ := window_invertible V t ht
  simp only [Functor.map_comp]
  simp only [windowFunctor_map, windowIso_hom_scalar]
  exact existsUnique_comp_globalSectionsSmul_eq _ (windowIso t a) b

include ht in
/-- Scalar automorphisms are detected by the line window. -/
theorem injective_labelledScalars : Function.Injective s :=
  Function.LeftInverse.injective (windowCharacter_scalar V t ht)

include ht in
/-- Intertwined automorphisms have the same character on a line window. -/
theorem windowCharacter_eq_of_intertwines {W : Filtered j w q c d e}
    (a : V ⟶ W) (x : Aut V) (y : Aut W) (h : x.asIso.hom ≫ a = a ≫ y.asIso.hom) :
    windowCharacter V t ht x = windowCharacter W t ht y := by
  let _ := window_invertible V t ht
  apply Units.ext
  apply globalSectionsSmul_injective (window V t : Y.Modules)
  apply (cancel_mono (windowIso t a).hom).mp
  rw [windowCharacter_spec, globalSectionsSmul_naturality, windowCharacter_spec]
  exact ((windowFunctor t).map_comp x.asIso.hom a).symm.trans
    ((congrArg (windowFunctor t).map h).trans ((windowFunctor t).map_comp a y.asIso.hom))

end AlgebraicGeometry.Scheme.Modules.Filtration.Filtered
