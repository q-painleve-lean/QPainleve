/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.PoleBound

/-!
# The open map of a pulled-back connection

Transport the connection around the square of pole complements and the
equivariance square. This gives a test for horizontality entirely in the
category of modules, including for bundle maps defined only after pullback.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {X Y : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {I : X.IdealSheafData}
    (p : Y ⟶ X) (e : p ≫ σ = τ ≫ p) (E : RelativeDifferenceConnection σ I)

local notation "B" => FiniteLocallyFreeSheaf.pullback
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (toModuleHom pullback_obj_obj)

/-- The pullback connection expressed using the two comparison isomorphisms
for the pullback of modules. -/
theorem toModuleHom_pullbackIso_hom :
    let K := Scheme.Modules.pullback (Scheme.Opens.ι (I.comap p).support.compl)
    let T := Scheme.Modules.pullback
      (p.resLE I.support.compl (I.comap p).support.compl (I.compl_support_comap p).le)
    let v := Scheme.Modules.pullbackCompIsoOfCommSq
      ⟨Scheme.Hom.resLE_comp_ι p (I.compl_support_comap p).le⟩
    let w := Scheme.Modules.pullbackCompIsoOfCommSq (⟨e.symm⟩ : CommSq τ p p σ)
    K.map (eqToHom (pullback_obj_obj p E.sheaf).symm) ≫
      toModuleHom (pullbackIso p e I E).hom ≫
      K.map (eqToHom (pullback_obj_obj τ ((B p).obj E.sheaf))) ≫
      K.map ((Scheme.Modules.pullback τ).map (eqToHom (pullback_obj_obj p E.sheaf))) =
    v.inv.app E.sheaf.obj ≫ T.map E.openMap ≫
      v.hom.app ((Scheme.Modules.pullback σ).obj E.sheaf.obj) ≫
      K.map (w.inv.app E.sheaf.obj) := by
  intro K T v w
  have hn := v.hom.naturality (eqToHom (pullback_obj_obj σ E.sheaf))
  simp only [Functor.comp_map, eqToHom_map] at hn
  simp only [pullbackIso_hom_eq_pullbackOpenHom, FiniteLocallyFreeSheaf.toModuleHom_comp,
    Scheme.Hom.toModuleHom_pullbackOpenHom, FiniteLocallyFreeSheaf.toModuleHom_map,
    FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_inv_app_hom, openMap_def, Functor.map_comp,
    Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rw [reassoc_of% hn]

/-- The horizontal square on bundles is the horizontal square on modules
conjugated by the pullback comparison isomorphisms. -/
theorem pullbackIso_comm_iff (F : RelativeDifferenceConnection σ I)
    (f : (B p).obj E.sheaf ⟶ (B p).obj F.sheaf) :
    let k := Scheme.Opens.ι (I.comap p).support.compl
    let K := Scheme.Modules.pullback k
    let T := Scheme.Modules.pullback
      (p.resLE I.support.compl (I.comap p).support.compl (I.compl_support_comap p).le)
    let v := Scheme.Modules.pullbackCompIsoOfCommSq
      ⟨Scheme.Hom.resLE_comp_ι p (I.compl_support_comap p).le⟩
    let w := Scheme.Modules.pullbackCompIsoOfCommSq (⟨e.symm⟩ : CommSq τ p p σ)
    let A := fun H : RelativeDifferenceConnection σ I ↦
      v.inv.app H.sheaf.obj ≫ T.map H.openMap ≫
        v.hom.app ((Scheme.Modules.pullback σ).obj H.sheaf.obj)
    (pullbackIso p e I E).hom ≫ (B k).map ((B τ).map f) =
      (B k).map f ≫ (pullbackIso p e I F).hom ↔
    A E ≫ K.map (w.inv.app E.sheaf.obj ≫
      (Scheme.Modules.pullback τ).map (toModuleHom f) ≫ w.hom.app F.sheaf.obj) =
      K.map (toModuleHom f) ≫ A F := by
  intro k K T v w A
  have he : _ = A E ≫ K.map (w.inv.app E.sheaf.obj) := toModuleHom_pullbackIso_hom p e E
  have hf : _ = A F ≫ K.map (w.inv.app F.sheaf.obj) := toModuleHom_pullbackIso_hom p e F
  rw [← (show Function.Injective (toModuleHom (j := k)
    (E := (B p).obj E.sheaf) (F := (B τ).obj ((B p).obj F.sheaf))) from
      fun _ _ h ↦ FiniteLocallyFreeSheaf.hom_ext_of_toModuleHom_eq h).eq_iff]
  have hw : w.hom.app F.sheaf.obj ≫ w.inv.app F.sheaf.obj =
      𝟙 ((Scheme.Modules.pullback τ).obj ((Scheme.Modules.pullback p).obj F.sheaf.obj)) :=
    w.hom_inv_id_app _
  conv_rhs =>
    rw [← cancel_mono (K.map (w.inv.app F.sheaf.obj)),
      Category.assoc (A E), ← K.map_comp, Category.assoc (w.inv.app E.sheaf.obj),
      Category.assoc ((Scheme.Modules.pullback τ).map (toModuleHom f)),
      hw, Category.comp_id, K.map_comp, ← Category.assoc (A E), ← he,
      Category.assoc (K.map (toModuleHom f)), ← hf]
  conv_lhs =>
    rw [← cancel_epi (K.map (eqToHom (pullback_obj_obj p E.sheaf).symm)),
      ← cancel_mono (K.map (eqToHom (pullback_obj_obj τ ((B p).obj F.sheaf))) ≫
      K.map ((Scheme.Modules.pullback τ).map (eqToHom (pullback_obj_obj p F.sheaf))))]
  simp only [FiniteLocallyFreeSheaf.toModuleHom_comp, FiniteLocallyFreeSheaf.toModuleHom_map,
    FiniteLocallyFreeSheaf.pullback_map_hom]
  simp only [FiniteLocallyFreeSheaf.toModuleHom_def,
    Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_trans]
  rfl

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
