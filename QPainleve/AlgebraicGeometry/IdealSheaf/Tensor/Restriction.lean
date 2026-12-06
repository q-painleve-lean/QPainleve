/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import QPainleve.AlgebraicGeometry.IdealSheaf.Quotient
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Product
import QPainleve.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Restriction of a line bundle to a closed subscheme

The quotient of a line bundle by its ideal-sheaf twist is the direct image of the
restricted line bundle. The canonical projection morphism identifies the quotient
arrow with restriction, and identifies the map of quotients with the pullback of
the original map of line bundles.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open TauCeti (isEffectiveCartier_pow)
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Scheme.Modules Scheme.Hom

universe u

variable {X : Scheme.{u}} (I : X.IdealSheafData)

local notation "i" => I.subschemeι
local notation "F" => pullback i
local notation "G" => pushforward i

/-- A global section of a line bundle restricts to zero on the closed subscheme
exactly when it comes from the ideal-sheaf twist. -/
theorem exact_pullbackSections (M : InvertibleSheaf X) :
    Function.Exact
      ((M.obj ◁ (I.sheafι : I.sheaf ⟶ 𝟙_ X.Modules) ≫ (ρ_ M.obj).hom).app ⊤)
      ((i).pullbackSections M.obj ⊤) := by
  let N := M.obj
  have : N.IsLocallyFree := inferInstanceAs M.obj.IsLocallyFree
  have : N.IsFiniteType := inferInstanceAs M.obj.IsFiniteType
  have : IsIso (I.tensorPushforwardSubschemeHom M.obj) := I.isIso_tensorPushforwardSubschemeHom
    ((InvertibleSheaf.toFiniteLocallyFree _).obj M)
  intro s
  let t := ((I.tensorPushforwardSubschemeHom M.obj).app ⊤).hom
  have ht : Function.Injective t :=
    (ConcreteCategory.bijective_of_isIso ((I.tensorPushforwardSubschemeHom M.obj).app ⊤)).injective
  have he : t ((N ◁ I.toPushforwardSubscheme).app ⊤ ((ρ_ N).inv.app ⊤ s)) =
      (i).pullbackSections M.obj ⊤ s := by
    rw [pullbackSections_apply]
    exact congrArg (fun g ↦ g.app ⊤ s) (I.tensorPushforwardSubschemeHom_unit M.obj)
  have hex : Function.Exact ((N ◁ (I.sheafι : I.sheaf ⟶ 𝟙_ X.Modules)).app ⊤)
      ((N ◁ I.toPushforwardSubscheme).app ⊤) :=
    (TauCeti.AlgebraicGeometry.Scheme.Modules.exact_sections
      (I.shortExact_tensor_toPushforwardSubscheme N))
  refine (he.symm.congr_left.trans (map_eq_zero_iff t ht)).trans
    ((hex ((ρ_ N).inv.app ⊤ s)).trans ?_)
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ha]
    have he' := ConcreteCategory.congr_hom
      (congrArg (fun g : N ⟶ N ↦ g.app ⊤) (ρ_ N).inv_hom_id) s
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using he'
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    have he' := ConcreteCategory.congr_hom
      (congrArg (fun g : N ⊗ 𝟙_ X.Modules ⟶ N ⊗ 𝟙_ X.Modules ↦ g.app ⊤)
        (ρ_ N).hom_inv_id) ((N ◁ I.sheafι).app ⊤ a)
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using he'.symm

/-- A section of the `n`th power of a Cartier ideal restricts to zero on the
divisor exactly when its underlying function belongs to the next power. -/
theorem IsEffectiveCartier.pullbackSections_pow_eq_zero_iff {E : X.IdealSheafData}
    (hE : E.IsEffectiveCartier) (n : ℕ)
    (s : Γ((E ^ n).sheaf, ⊤)) :
    E.subschemeι.pullbackSections (E ^ n).sheaf ⊤ s = 0 ↔
      (E ^ n).sheafι.app ⊤ s ∈ (E ^ (n + 1)).sections ⊤ := by
  rw [pow_succ]
  let N := (isEffectiveCartier_pow hE n).toInvertibleSheaf
  let a := (E ^ n).sheaf ◁ E.sheafι ≫ (ρ_ (E ^ n).sheaf).hom
  let b := sheafHomOfLE _ (mul_le_of_le_one_right' (a := E ^ n) (b := E) le_top)
  have hab : (E ^ n).sheafMul E ≫ b = a := sheafMul_sheafHomOfLE_mul _ _
  have hex := E.exact_pullbackSections N
  rw [IsEffectiveCartier.toInvertibleSheaf_obj] at hex
  rw [hex s]
  constructor
  · rintro ⟨w, rfl⟩
    let z := ((E ^ n).sheafMul E).app ⊤ w
    have hb : a.app ⊤ w = b.app ⊤ z :=
      (ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app ⊤) hab) w).symm
    rw [hb]
    exact (ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app ⊤)
      (sheafHomOfLE_sheafι _ (mul_le_of_le_one_right' (a := E ^ n) (b := E) le_top))) z).symm ▸
        (E ^ n * E).sheafι_app_mem ⊤ z
  · intro hs
    let z := (E ^ n * E).sectionMk ((E ^ n).sheafι.app ⊤ s) hs
    have hz : b.app ⊤ z = s := by
      apply (E ^ n).sheafι_app_injective ⊤
      have hc := ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app ⊤)
        (sheafHomOfLE_sheafι _ (mul_le_of_le_one_right' (a := E ^ n) (b := E) le_top))) z
      exact hc.trans (sheafι_app_sectionMk _ _ _)
    have := (E ^ n).isIso_sheafMul_of_isEffectiveCartier E hE
    obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso (((E ^ n).sheafMul E).app ⊤)).2 z
    refine ⟨w, ?_⟩
    have hh := ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app ⊤) hab) w
    exact hh.symm.trans ((congrArg (b.app ⊤) hw).trans hz)

/-- Sections of the `n`th conormal power lift to sections of the ambient Cartier
ideal power when the next ideal power has vanishing first cohomology. -/
theorem IsEffectiveCartier.surjective_pullbackSections_pow_of_subsingleton_cohomology_one
    {E : X.IdealSheafData} (hE : E.IsEffectiveCartier)
    (n : ℕ) (hvan : Subsingleton (Cohomology (E ^ (n + 1)).sheaf 1)) :
    Function.Surjective (E.subschemeι.pullbackSections (E ^ n).sheaf ⊤) := by
  let N := (isEffectiveCartier_pow hE n).toInvertibleSheaf
  have hmul := (E ^ n).isIso_sheafMul_of_isEffectiveCartier E hE
  let e : N.obj ⊗ E.sheaf ≅ (E ^ (n + 1)).sheaf :=
    eqToIso (congrArg (fun M : X.Modules ↦ M ⊗ E.sheaf)
      (IsEffectiveCartier.toInvertibleSheaf_obj _)) ≪≫
    asIso ((E ^ n).sheafMul E) ≪≫ eqToIso (congrArg sheaf (pow_succ E n).symm)
  have hv : Subsingleton (Cohomology (N.obj ⊗ E.sheaf) 1) :=
    @Function.Injective.subsingleton _ _ _
      ((cohomologyFunctor _ 1).mapIso e).addCommGroupIsoToAddEquiv.injective hvan
  have hs : Function.Surjective (E.subschemeι.pullbackSections N.obj ⊤) := by
    intro y
    obtain ⟨x, hx⟩ := E.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
      ((InvertibleSheaf.toFiniteLocallyFree X).obj N) hv y
    exact ⟨x, by simpa only [Scheme.Hom.pullbackSectionsLE_top] using! hx⟩
  exact IsEffectiveCartier.toInvertibleSheaf_obj _ ▸ hs

end AlgebraicGeometry.Scheme.IdealSheafData
