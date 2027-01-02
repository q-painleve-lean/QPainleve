/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineOpen.Hom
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
def ofAffineSections (hU : IsAffineOpen U) (hI : I.support.compl = U)
    (E : FiniteLocallyFreeSheaf X)
    (a : Γ(E.obj, U) ≃ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback σ).obj E.obj, U)) :
    RelativeDifferenceConnection σ I :=
  mk E (isoOnAffineComplement hU hI E a)

/-- Recover the invertible linearization over any affine open identified
with the complement, including for connections given abstractly. -/
def affineSectionsEquiv (hU : IsAffineOpen U) (hI : I.support.compl = U)
    (V : FiniteLocallyFreeSheaf X) :
    ((J).obj V ≅ (J).obj ((T).obj V)) ≃
      (Γ(V.obj, U) ≃ₗ[Γ(X, U)] Γ((S).obj V.obj, U)) := by
  subst U
  refine (isFiniteLocallyFree _).fullyFaithfulι.isoEquiv.trans ?_
  change (((J).obj V).obj ≅ ((J).obj ((T).obj V)).obj) ≃ _
  let e := eqToIso (pullback_obj_obj (Scheme.Opens.ι I.support.compl) V)
  let f := eqToIso (show ((J).obj ((T).obj V)).obj =
    (Scheme.Modules.pullback (Scheme.Opens.ι I.support.compl)).obj ((S).obj V.obj) by
      rw [pullback_obj_obj, pullback_obj_obj])
  exact (Iso.isoCongr e f).trans (affineOpenIsoEquiv hU V.obj ((S).obj V.obj))

variable (hU : IsAffineOpen U) (hI : I.support.compl = U)
    (E F : FiniteLocallyFreeSheaf X)
    (a : Γ(E.obj, U) ≃ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback σ).obj E.obj, U))
    (b : Γ(F.obj, U) ≃ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback σ).obj F.obj, U))

local notation "A" => affineSectionsEquiv (σ := σ) hU hI

@[simp] theorem affineSectionsEquiv_symm_apply :
    ((A) E).symm a = isoOnAffineComplement hU hI E a := by
  subst U
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp [affineSectionsEquiv, isoOnAffineComplement, Functor.FullyFaithful.isoEquiv]

@[simp] theorem affineSectionsEquiv_isoOnAffineComplement :
    (A) E (isoOnAffineComplement hU hI E a) = a := by
  rw [← affineSectionsEquiv_symm_apply, Equiv.apply_symm_apply]

@[simp] theorem isoOnAffineComplement_affineSectionsEquiv (e : (J).obj E ≅ (J).obj ((T).obj E)) :
    isoOnAffineComplement hU hI E ((A) E e) = e := by
  rw [← affineSectionsEquiv_symm_apply, Equiv.symm_apply_apply]

local notation "C" => ofAffineSections (σ := σ) hU hI E a
local notation "D" => ofAffineSections (σ := σ) hU hI F b

@[simp] theorem ofAffineSections_sheaf : (C).sheaf = E := by rfl

/-- Express the connection using the associated isomorphism of restricted bundles. -/
theorem ofAffineSections_def :
    (C) = mk E (isoOnAffineComplement hU hI E a) := by rfl

local notation "η" => ofAffineSections_sheaf hU hI E a
local notation "θ" => ofAffineSections_sheaf hU hI F b

@[simp] theorem ofAffineSections_iso :
    (C).iso = eqToIso (congrArg (J).obj η) ≪≫ isoOnAffineComplement hU hI E a ≪≫
      eqToIso (congrArg (fun V ↦ (J).obj ((T).obj V)) (η).symm) := by
  unfold ofAffineSections
  erw [mk_iso, eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]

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

@[simp] theorem toModuleHom_isoOnAffineComplement_inv
    (h : IsAffineOpen I.support.compl)
    (u : Γ(E.obj, I.support.compl) ≃ₗ[Γ(X, I.support.compl)] Γ((S).obj E.obj, I.support.compl)) :
    FiniteLocallyFreeSheaf.toModuleHom (isoOnAffineComplement (I := I) h rfl E u).inv =
      (Scheme.Modules.pullback (Scheme.Opens.ι I.support.compl)).map
        (eqToHom (pullback_obj_obj σ E)) ≫ (isoOfAffineOpenSections h u).inv := by
  simp [isoOnAffineComplement, FiniteLocallyFreeSheaf.toModuleHom_def, eqToHom_map]

/-- The linearization is obtained by taking sections of the open
module map with the target identified via pullback. -/
theorem affineSectionsEquiv_toLinearMap (h : IsAffineOpen I.support.compl)
    (a : (J).obj E ≅ (J).obj ((T).obj E)) :
    (affineSectionsEquiv (I := I) h rfl E a).toLinearMap =
      (eqToHom (pullback_obj_obj σ E)).appₗ I.support.compl ∘ₗ
        affineOpenHomEquiv h E.obj ((T).obj E).obj (FiniteLocallyFreeSheaf.toModuleHom a.hom) := by
  conv_rhs =>
    rw [← isoOnAffineComplement_affineSectionsEquiv h rfl E a,
      toModuleHom_isoOnAffineComplement_hom, ← affineOpenHomEquiv_map h,
      ← affineOpenHomEquiv_comp, Category.assoc, ← Functor.map_comp]
  simp

/-- The categorical square is equivalent to the linear square on sections. -/
theorem comm_ofAffineSections_iff (f : E.obj ⟶ F.obj) :
    (isoOnAffineComplement hU hI E a).hom ≫ (J).map ((T).map (ObjectProperty.homMk f)) =
      (J).map (ObjectProperty.homMk f) ≫ (isoOnAffineComplement hU hI F b).hom ↔
    (((S).map f).appₗ U) ∘ₗ a.toLinearMap = b.toLinearMap ∘ₗ (f.appₗ U) := by
  subst U
  rw [← (show Function.Injective (FiniteLocallyFreeSheaf.toModuleHom
    (j := (Scheme.Opens.ι I.support.compl)) (E := E) (F := (T).obj F)) from
      fun _ _ ↦ hom_ext_of_toModuleHom_eq).eq_iff]
  simp only [FiniteLocallyFreeSheaf.toModuleHom_comp, FiniteLocallyFreeSheaf.toModuleHom_map]
  simp only [toModuleHom_isoOnAffineComplement_hom,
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
  toFun g := ⟨g.hom.hom.hom, (comm_ofAffineSections_iff hU hI E F a b _).mp (by
    simpa only [ofAffineSections, mk_iso] using! comm g)⟩
  invFun f := homMk (ObjectProperty.homMk f.val)
    (by simpa only [ofAffineSections, mk_iso] using
      (comm_ofAffineSections_iff hU hI E F a b f.val).mpr f.property)
  left_inv _ := hom_ext (ObjectProperty.hom_ext _ rfl)
  right_inv _ := Subtype.ext rfl

@[simp] theorem ofAffineSectionsHomEquiv_apply (g : (C) ⟶ (D)) :
    (ofAffineSectionsHomEquiv hU hI E F a b g).val =
      eqToHom (congrArg (fun V : FiniteLocallyFreeSheaf X ↦ V.obj) (η).symm) ≫ g.hom.hom.hom ≫
        eqToHom (congrArg (fun V : FiniteLocallyFreeSheaf X ↦ V.obj) θ) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp] theorem ofAffineSectionsHomEquiv_symm_apply (f) :
    ((ofAffineSectionsHomEquiv hU hI E F a b).symm f).hom.hom.hom =
      eqToHom (congrArg (fun V : FiniteLocallyFreeSheaf X ↦ V.obj) η) ≫ f.val ≫
        eqToHom (congrArg (fun V : FiniteLocallyFreeSheaf X ↦ V.obj) (θ).symm) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

variable (V W : RelativeDifferenceConnection σ I)

@[simp] theorem ofAffineSections_affineSectionsEquiv :
    ofAffineSections hU hI V.sheaf ((A) V.sheaf V.iso) = V := by
  unfold ofAffineSections
  rw [isoOnAffineComplement_affineSectionsEquiv]
  simp [mk, iso_hom]

/-- Test horizontality of a bundle map on sections of the affine complement. -/
theorem comm_iff_affineSectionsEquiv (f : V.sheaf ⟶ W.sheaf) :
    V.iso.hom ≫ (J).map ((T).map f) = (J).map f ≫ W.iso.hom ↔
      (((S).map f.hom).appₗ U) ∘ₗ ((A) V.sheaf V.iso).toLinearMap =
        ((A) W.sheaf W.iso).toLinearMap ∘ₗ (f.hom.appₗ U) := by
  simpa only [isoOnAffineComplement_affineSectionsEquiv] using!
    comm_ofAffineSections_iff hU hI V.sheaf W.sheaf ((A) V.sheaf V.iso)
      ((A) W.sheaf W.iso) f.hom

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
