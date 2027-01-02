/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Affine.Sections
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Pullback
public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineOpen.Map
import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Basic

/-! # Equivariant pullback on affine pole complements -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open FiniteLocallyFreeSheaf (toModuleHom pullback_obj_obj)

universe u

variable {X Y : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {I : X.IdealSheafData}
    (p : Y ⟶ X) (e : p ≫ σ = τ ≫ p) (E : RelativeDifferenceConnection σ I)

local notation "B" => FiniteLocallyFreeSheaf.pullback
local notation "U" => I.support.compl
local notation "V" => TopologicalSpace.Closeds.compl (Scheme.IdealSheafData.support (I.comap p))
local notation "P" => Scheme.Modules.pullback p
local notation "S" => Scheme.Modules.pullback σ
local notation "T" => Scheme.Modules.pullback τ

local notation "δ" => pullbackCompIsoOfCommSq (CommSq.mk e)
local notation "η" => pullback_obj_obj p E.sheaf

/-- The pullback connection on sections is scalar extension followed by
the comparison for the equivariance square. -/
theorem affineSectionsEquiv_pullbackIso
    {W : X.Opens} {Z : Y.Opens} (hW : IsAffineOpen W) (hZ : IsAffineOpen Z)
    (hI : U = W) (hJ : V = Z) :
    ((T).map (eqToHom η)).appₗ Z ∘ₗ
      (affineSectionsEquiv (I := I.comap p) hZ hJ ((B p).obj E.sheaf)
        (pullbackIso p e I E)).toLinearMap ∘ₗ (eqToHom (η).symm).appₗ Z =
      ((δ).hom.app E.sheaf.obj).appₗ Z ∘ₗ
        (p.pullbackSectionsLinearEquiv hW hZ (by rw [← hI, ← hJ, I.compl_support_comap p])
          (affineSectionsEquiv (I := I) hW hI E.sheaf E.iso)).toLinearMap := by
  subst W Z
  have he := toModuleHom_pullbackIso_hom p e E
  dsimp only at he
  conv_rhs at he =>
    rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ ((pullbackCompIsoOfCommSq
      ⟨Scheme.Hom.resLE_comp_ι p (I.compl_support_comap p).le⟩).hom.app _),
      pullbackCompIsoOfCommSq_inv_app_eq_flip (CommSq.mk e.symm)]
  have hh := congrArg (affineOpenHomEquiv hZ ((P).obj E.sheaf.obj)
    ((T).obj ((P).obj E.sheaf.obj))) he
  rw [affineOpenHomEquiv_comp, affineOpenHomEquiv_map, affineOpenHomEquiv_comp,
    affineOpenHomEquiv_comp, affineOpenHomEquiv_map, affineOpenHomEquiv_map] at hh
  conv_rhs at hh =>
    rw [affineOpenHomEquiv_comp (N := (P).obj ((S).obj E.sheaf.obj)),
      affineOpenHomEquiv_map, affineOpenHomEquiv_pullback_resLE p hW hZ,
      openMap_def, affineOpenHomEquiv_comp, affineOpenHomEquiv_map]
  simp only [affineSectionsEquiv_toLinearMap, Scheme.Hom.pullbackSectionsLinearEquiv_toLinearMap,
    LinearMap.comp_assoc] at hh ⊢
  exact hh

local notation "K" => B (Scheme.Opens.ι V)
local notation "ρ" => eqToHom η

/-- Test a map from the pullback on any affine presentations of the
two complements, without transporting the bundle map across the open immersions. -/
theorem pullbackIso_comm_ofAffineSections_iff
    {W : X.Opens} {Z : Y.Opens} (hW : IsAffineOpen W) (hZ : IsAffineOpen Z)
    (hI : U = W) (hJ : V = Z)
    (F : FiniteLocallyFreeSheaf Y)
    (b : Γ(F.obj, Z) ≃ₗ[Γ(Y, Z)] Γ((Scheme.Modules.pullback τ).obj F.obj, Z))
    (f : (P).obj E.sheaf.obj ⟶ F.obj) :
    (pullbackIso p e I E).hom ≫ (K).map ((B τ).map (ObjectProperty.homMk (ρ ≫ f))) =
      (K).map (ObjectProperty.homMk (ρ ≫ f)) ≫ (isoOnAffineComplement hZ hJ F b).hom ↔
    (((δ).hom.app E.sheaf.obj ≫ (T).map f).appₗ Z) ∘ₗ
      (p.pullbackSectionsLinearEquiv hW hZ (by rw [← hI, ← hJ, I.compl_support_comap p])
        (affineSectionsEquiv hW hI E.sheaf E.iso)).toLinearMap =
      b.toLinearMap ∘ₗ f.appₗ Z := by
  subst W Z
  let a := affineSectionsEquiv (I := I.comap p) hZ rfl ((B p).obj E.sheaf) (pullbackIso p e I E)
  have hc := comm_ofAffineSections_iff (I := I.comap p) hZ rfl
    ((B p).obj E.sheaf) F a b (ρ ≫ f)
  unfold a at hc
  rw [isoOnAffineComplement_affineSectionsEquiv] at hc
  rw [hc, Hom.appₗ_comp ((δ).hom.app E.sheaf.obj), LinearMap.comp_assoc,
    ← affineSectionsEquiv_pullbackIso p e E hW hZ rfl rfl, Functor.map_comp, Hom.appₗ_comp,
    Hom.appₗ_comp]
  constructor
  · intro h
    simpa only [LinearMap.comp_assoc, ← Hom.appₗ_comp (eqToHom (η).symm) ρ,
      eqToHom_trans, eqToHom_refl, Hom.appₗ_id, LinearMap.comp_id] using
      congrArg (fun t ↦ LinearMap.comp t ((eqToHom (η).symm).appₗ V)) h
  · intro h
    simpa only [LinearMap.comp_assoc, ← Hom.appₗ_comp ρ (eqToHom (η).symm),
      eqToHom_trans, eqToHom_refl, Hom.appₗ_id, LinearMap.comp_id] using
      congrArg (fun t ↦ LinearMap.comp t ((ρ).appₗ V)) h

section

variable {W : X.Opens} {Z : Y.Opens} (hW : IsAffineOpen W) (hZ : IsAffineOpen Z)
    (hI : I.support.compl = W) (hJ : (I.comap p).support.compl = Z)
    (D : FiniteLocallyFreeSheaf X) (F : FiniteLocallyFreeSheaf Y)
    (a : Γ(D.obj, W) ≃ₗ[Γ(X, W)] Γ((Scheme.Modules.pullback σ).obj D.obj, W))
    (b : Γ(F.obj, Z) ≃ₗ[Γ(Y, Z)] Γ((Scheme.Modules.pullback τ).obj F.obj, Z))
    (g : (Scheme.Modules.pullback p).obj D.obj ≅ F.obj)
    (hg : (((pullbackCompIsoOfCommSq (CommSq.mk e)).hom.app D.obj ≫
      (Scheme.Modules.pullback τ).map g.hom).appₗ Z) ∘ₗ
      (p.pullbackSectionsLinearEquiv hW hZ (by rw [← hI, ← hJ, I.compl_support_comap p])
        a).toLinearMap = b.toLinearMap ∘ₗ g.hom.appₗ Z)

local notation "C" => ofAffineSections hW hI D a
local notation "C'" => ofAffineSections hZ hJ F b

/-- Lift an isomorphism of the underlying modules to a comparison
with geometric pullback, using the scalar extension square on sections. -/
noncomputable def pullbackOfAffineSectionsIso :
    (pullback p e I).obj C ≅ C' := by
  refine (pullback p e I).mapIso (eqToIso (ofAffineSections_def hW hI D a)) ≪≫
    ?_ ≪≫ eqToIso (ofAffineSections_def hZ hJ F b).symm
  refine isoMk (ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj p D) ≪≫ g)) ?_
  rw [pullback_obj_iso, mk_iso]
  apply (pullbackIso_comm_ofAffineSections_iff p e
    (mk D (isoOnAffineComplement hW hI D a)) hW hZ hI hJ F b g.hom).mpr
  rw [mk_iso, affineSectionsEquiv_isoOnAffineComplement]
  exact hg

local notation "φ" => pullbackOfAffineSectionsIso p e hW hZ hI hJ D F a b g hg
local notation "α" => congrArg (fun L : FiniteLocallyFreeSheaf X ↦ L.obj)
  (ofAffineSections_sheaf hW hI D a)
local notation "β" => congrArg (fun L : FiniteLocallyFreeSheaf Y ↦ L.obj)
  (ofAffineSections_sheaf hZ hJ F b)

@[simp] theorem pullbackOfAffineSectionsIso_hom_hom_hom_hom :
    (φ).hom.hom.hom.hom =
      eqToHom (pullback_obj_obj p (C).sheaf) ≫
        (P).map (eqToHom α) ≫ g.hom ≫ eqToHom (β).symm := by
  simp only [pullbackOfAffineSectionsIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
    eqToHom_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    isoMk_hom_hom_hom, ObjectProperty.isoMk_hom]
  erw [eqToHom_hom_hom_hom, eqToHom_hom_hom_hom, ObjectProperty.homMk_hom, eqToIso.hom]
  simp only [Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
  rfl

@[simp] theorem pullbackOfAffineSectionsIso_inv_hom_hom_hom :
    (φ).inv.hom.hom.hom =
      eqToHom β ≫ g.inv ≫ (P).map (eqToHom (α).symm) ≫
        eqToHom (pullback_obj_obj p (C).sheaf).symm := by
  simp only [pullbackOfAffineSectionsIso, Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv,
    eqToHom_map, ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    isoMk_inv_hom_hom, ObjectProperty.isoMk_inv]
  erw [eqToHom_hom_hom_hom, eqToHom_hom_hom_hom, ObjectProperty.homMk_hom, eqToIso.inv]
  simp only [Category.assoc, eqToHom_trans]
  rfl

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
