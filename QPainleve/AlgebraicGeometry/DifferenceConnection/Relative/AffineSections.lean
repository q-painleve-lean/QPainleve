/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineOpenHom
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Basic

/-!
# Relative difference connections from an affine complement

Only the open complement of the pole ideal is used. It may be specified
by an equality, so that the formula for the connection on sections need
not mention the ideal. Horizontality is checked on those same sections.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} {U : X.Opens} {I : X.IdealSheafData}
    {σ : X ⟶ X}

local notation "S" => Scheme.Modules.pullback σ
local notation "T" => FiniteLocallyFreeSheaf.pullback σ
local notation "J" => FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)

/-- The bundle isomorphism on the complement, written on the two
pullbacks in the category of finite locally free sheaves. -/
def isoOnAffineComplement (hU : IsAffineOpen U) (hI : I.support.compl = U)
    (E : FiniteLocallyFreeSheaf X)
    (a : Γ(E.obj, U) ≃ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback σ).obj E.obj, U)) :
    (J).obj E ≅ (J).obj ((T).obj E) := by
  subst U
  refine ObjectProperty.isoMk _ ?_
  exact eqToIso (pullback_obj_obj _ _) ≪≫ isoOfAffineOpenSections hU a ≪≫
    eqToIso (by rw [pullback_obj_obj, pullback_obj_obj])

/-- Extend an invertible linearization of sections to a relative
difference connection with the specified pole ideal. -/
abbrev ofAffineSections (hU : IsAffineOpen U) (hI : I.support.compl = U)
    (E : FiniteLocallyFreeSheaf X)
    (a : Γ(E.obj, U) ≃ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback σ).obj E.obj, U)) :
    RelativeDifferenceConnection σ I :=
  mk E (isoOnAffineComplement hU hI E a)

variable (hU : IsAffineOpen U) (hI : I.support.compl = U)
    (E F : FiniteLocallyFreeSheaf X)
    (a : Γ(E.obj, U) ≃ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback σ).obj E.obj, U))
    (b : Γ(F.obj, U) ≃ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback σ).obj F.obj, U))

local notation "C" => ofAffineSections (σ := σ) hU hI E a
local notation "D" => ofAffineSections (σ := σ) hU hI F b

/-- On the complement itself the underlying sheaf map is the lift of the
given map on sections, up to the canonical identification of pullbacks. -/
@[simp] theorem toModuleHom_isoOnAffineComplement_hom
    (h : IsAffineOpen I.support.compl)
    (u : Γ(E.obj, I.support.compl) ≃ₗ[Γ(X, I.support.compl)] Γ((S).obj E.obj, I.support.compl)) :
    FiniteLocallyFreeSheaf.toModuleHom (isoOnAffineComplement (I := I) h rfl E u).hom =
      (isoOfAffineOpenSections h u).hom ≫
        (Scheme.Modules.pullback (Scheme.Opens.ι I.support.compl)).map
          (eqToHom (pullback_obj_obj σ E).symm) := by
  simp [isoOnAffineComplement, FiniteLocallyFreeSheaf.toModuleHom_def, eqToHom_map]

/-- The categorical square is equivalent to the linear square on sections. -/
theorem comm_ofAffineSections_iff (f : E.obj ⟶ F.obj) :
    (C).iso.hom ≫ (J).map ((T).map (ObjectProperty.homMk f)) =
      (J).map (ObjectProperty.homMk f) ≫ (D).iso.hom ↔
    (((S).map f).appₗ U) ∘ₗ a.toLinearMap = b.toLinearMap ∘ₗ (f.appₗ U) := by
  subst U
  rw [← (show Function.Injective (FiniteLocallyFreeSheaf.toModuleHom
    (j := (Scheme.Opens.ι I.support.compl)) (E := E) (F := (T).obj F)) from
      fun _ _ ↦ hom_ext_of_toModuleHom_eq).eq_iff]
  simp only [FiniteLocallyFreeSheaf.toModuleHom_comp, FiniteLocallyFreeSheaf.toModuleHom_map]
  simp only [ofAffineSections, mk_iso, toModuleHom_isoOnAffineComplement_hom,
    isoOfAffineOpenSections_hom, ObjectProperty.homMk_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc, cancel_mono]
  rw [← (affineOpenHomEquiv hU E.obj ((S).obj F.obj)).injective.eq_iff]
  simp

/-- Horizontal maps between connections given on an affine complement
are exactly the global module maps satisfying the square on sections. -/
def ofAffineSectionsHomEquiv :
    ((C) ⟶ (D)) ≃
      {f : E.obj ⟶ F.obj //
        (((S).map f).appₗ U) ∘ₗ a.toLinearMap = b.toLinearMap ∘ₗ (f.appₗ U)} where
  toFun g := ⟨g.hom.hom.hom, (comm_ofAffineSections_iff hU hI E F a b _).mp (comm g)⟩
  invFun f := homMk (ObjectProperty.homMk f.val)
    ((comm_ofAffineSections_iff hU hI E F a b f.val).mpr f.property)
  left_inv _ := hom_ext (ObjectProperty.hom_ext _ rfl)
  right_inv _ := Subtype.ext rfl

@[simp] theorem ofAffineSectionsHomEquiv_apply (g : (C) ⟶ (D)) :
    (ofAffineSectionsHomEquiv hU hI E F a b g).val = g.hom.hom.hom := by rfl

@[simp] theorem ofAffineSectionsHomEquiv_symm_apply (f) :
    ((ofAffineSectionsHomEquiv hU hI E F a b).symm f).hom.hom.hom = f.val := by rfl

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
