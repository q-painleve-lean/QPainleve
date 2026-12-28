/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Basic

/-! # Automorphisms of a torsor with an equivariant map

For a commutative acting group, suppose all stabilizers are given by
the kernel of the same morphism of sheaves of groups. This also computes
automorphisms of unframed objects, even for torsors without a global section.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {G H : Sheaf J GrpCat.{w}} [∀ U, IsMulCommutative (G.obj.obj U)]
    {X : MulActionSheaf G} {I : Type*} (φ : I → (G ⟶ H))
    (hφ : ∀ (T : Cᵒᵖ) (g : G.obj.obj T) (x : X.sheaf.obj.obj T),
      g • x = x ↔ ∀ i, (φ i).hom.app T g = 1)
    {U : C} (A : TorsorWithMap X U)

local notation "sec" g:arg => MulEquiv.symm (overSectionsMulEquiv G U) g

include hφ in
/-- Translation preserves the map exactly for sections in the common
stabilizer. The forward direction is checked wherever the torsor has a point. -/
theorem translationHom_comp_iff (g : G.obj.obj (op U)) :
    (A.left.translationHom (sec g)).hom ≫ A.hom.hom = A.hom.hom ↔
      ∀ i, (φ i).hom.app (op U) g = 1 := by
  have aux (T : (Over U)ᵒᵖ) (p : A.left.sheaf.obj.obj T) :
      ((A.left.translationHom (sec g)).hom ≫ A.hom.hom).hom.app T p =
        A.hom.hom.hom.app T p ↔
          ∀ i, H.obj.map T.unop.hom.op ((φ i).hom.app (op U) g) = 1 := by
    change A.hom.hom.hom.app T ((A.left.translationHom (sec g)).hom.hom.app T p) = _ ↔ _
    erw [Torsor.translationHom_hom_app, A.hom.map_smul]
    have hv : GrpCat.sectionsπMonoidHom (G.over U).obj T (sec g) =
        G.obj.map T.unop.hom.op g := overSectionsMulEquiv_symm_apply_val G U g T
    rw [hv]
    refine (hφ (op T.unop.left) _ _).trans (forall_congr' fun i ↦ ?_)
    exact iff_of_eq (congrArg (· = 1) (ConcreteCategory.congr_hom
      ((φ i).hom.naturality T.unop.hom.op) g))
  constructor
  · intro h i
    apply (overSectionsMulEquiv H U).symm.injective
    apply A.left.coversTop.sections_ext ((sheafCompose (J.over U) (forget GrpCat.{w})).obj
      (H.over U))
    rintro ⟨T, ⟨p⟩⟩
    dsimp only
    rw [overSectionsMulEquiv_symm_apply_val, overSectionsMulEquiv_symm_apply_val, map_one]
    exact (aux (op T) p).mp (by rw [h]; rfl) i
  · intro h
    ext T p
    exact (aux T p).mpr (fun i ↦ by rw [h, map_one])

/-- The subgroup of translations preserving a torsor with map acts by
automorphisms of the pair. -/
private def stabilizerAut :
    (⨅ i, ((φ i).hom.app (op U)).hom.ker : Subgroup (G.obj.obj (op U))) →* Aut A where
  toFun g :=
    let a : A ⟶ A := CostructuredArrow.homMk (A.left.translationHom (sec g.val))
      (MulActionSheaf.hom_ext ((translationHom_comp_iff φ hφ A g.val).mpr
        (Subgroup.mem_iInf.mp g.property)))
    Aut.of (@asIso _ _ _ _ a (IsGroupoid.all_isIso _))
  map_one' := by
    refine Aut.ext (Iso.ext (CostructuredArrow.hom_ext _ _ ?_))
    change A.left.translationHom (sec (1 : G.obj.obj (op U))) = 𝟙 _
    rw [map_one, Torsor.translationHom_one]
  map_mul' g h := by
    refine Aut.ext (Iso.ext (CostructuredArrow.hom_ext _ _ ?_))
    have e := congrArg (fun e : Aut A.left ↦ e.asIso.hom)
      (map_mul A.left.translation (sec g.val) (sec h.val))
    rw [← map_mul] at e
    simpa only [Aut.mul_asIso, Iso.trans_hom, Torsor.translation_asIso_hom] using! e

/-- Automorphisms of a torsor with map are exactly translations by the
common kernel of the characters cutting out its stabilizer. -/
def stabilizerEquiv :
    (⨅ i, ((φ i).hom.app (op U)).hom.ker : Subgroup (G.obj.obj (op U))) ≃* Aut A := by
  refine MulEquiv.ofBijective (stabilizerAut φ hφ A) ⟨?_, ?_⟩
  · intro g h e
    apply Subtype.ext
    apply (overSectionsMulEquiv G U).symm.injective
    apply A.left.translation_injective
    refine Aut.ext (Iso.ext ?_)
    rw [Torsor.translation_asIso_hom, Torsor.translation_asIso_hom]
    exact congrArg (fun a : Aut A ↦ a.asIso.hom.left) e
  · intro a
    obtain ⟨s, hs⟩ := A.left.exists_translationHom_eq a.asIso.hom.left
    let g := overSectionsMulEquiv G U s
    have hg : A.left.translationHom (sec g) = a.asIso.hom.left := by
      rw [show (sec g) = s from (overSectionsMulEquiv G U).symm_apply_apply s, hs]
    have h : g ∈ (⨅ i, ((φ i).hom.app (op U)).hom.ker : Subgroup (G.obj.obj (op U))) :=
      Subgroup.mem_iInf.mpr
      ((translationHom_comp_iff φ hφ A g).mp (by rw [hg, left_hom_comp_hom_hom]))
    exact ⟨⟨g, h⟩, Aut.ext (Iso.ext (CostructuredArrow.hom_ext _ _ hg))⟩

@[simp] theorem stabilizerEquiv_left
    (g : (⨅ i, ((φ i).hom.app (op U)).hom.ker : Subgroup (G.obj.obj (op U)))) :
    (stabilizerEquiv φ hφ A g).asIso.hom.left = A.left.translationHom (sec g.val) := by
  rfl

/-- The identification is independent of the object in the fibre. -/
theorem stabilizerEquiv_naturality {B : TorsorWithMap X U} (a : A ⟶ B)
    (g : (⨅ i, ((φ i).hom.app (op U)).hom.ker : Subgroup (G.obj.obj (op U)))) :
    (stabilizerEquiv φ hφ A g).asIso.hom ≫ a =
      a ≫ (stabilizerEquiv φ hφ B g).asIso.hom := by
  apply CostructuredArrow.hom_ext
  simp only [CostructuredArrow.comp_left, stabilizerEquiv_left]
  exact A.left.translationHom_naturality a.left _

/-- Pullback carries translations to translations by the restricted section. -/
theorem mapAut_stabilizerEquiv {V : C} (a : V ⟶ U)
    (g : (⨅ i, ((φ i).hom.app (op U)).hom.ker : Subgroup (G.obj.obj (op U))))
    (g' : (⨅ i, ((φ i).hom.app (op V)).hom.ker : Subgroup (G.obj.obj (op V))))
    (he : G.obj.map a.op g.val = g'.val) :
    (overMapPullback a).mapAut A (stabilizerEquiv φ hφ A g) =
      stabilizerEquiv φ hφ ((overMapPullback a).obj A) g' := by
  refine Aut.ext (Iso.ext (CostructuredArrow.hom_ext _ _ ?_))
  rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom, overMapPullback_map_left,
    stabilizerEquiv_left, stabilizerEquiv_left, Torsor.overMapPullback_map_translationHom,
    sectionsPrecomp_overSectionsMulEquiv_symm, he]
  rfl

end CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap
