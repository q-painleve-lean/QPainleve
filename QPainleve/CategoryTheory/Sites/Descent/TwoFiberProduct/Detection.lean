/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Sites.Descent.TwoFiberProduct.Pair

/-! # Testing descent after a change of parameters

If the target is a stack in groupoids, the source is a stack whenever
one can lift every object of the target to a test parameter on which the
base change of the source is a stack. The transformation need not be
faithful. We use the target to glue the image first.
-/

public section

open CategoryTheory Bicategory Limits CategoricalPullback Opposite
open scoped Pseudofunctor.StrongTrans

universe t u' v' v u

namespace TauCeti.Stack.twoFiberProduct

open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C]
    {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
    (α : F ⟶ H) (β : G ⟶ H)
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

/-- Effectivity of the paired datum implies effectivity of its second component. -/
theorem mem_essImage_snd_of_descentDataMk
    (d : CategoricalPullback (α.mapDescentData f) (β.mapDescentData f))
    (h : ((twoFiberProduct α β).toDescentData f).essImage (descentDataMk α β f d)) :
    (G.toDescentData f).essImage d.snd := by
  obtain ⟨x, ⟨e⟩⟩ := h
  let i := (descentDataSnd α β f).mapIso e ≪≫
    eqToIso (descentDataSnd_obj_descentDataMk α β f d)
  refine ⟨x.snd, ⟨DescentData.isoMk (fun j ↦ DescentData.isoApp i j) ?_⟩⟩
  intro Y q j k u v hu hv
  have hw := i.hom.comm q u v hu hv
  rw [descentDataSnd_obj_hom, toDescentData_obj_hom_snd] at hw
  rw [DescentData.isoApp_hom, DescentData.isoApp_hom]
  exact hw

/-- A descent datum is effective if it admits a compatible lift to a
2-fibre product with effective descent. -/
theorem mem_essImage_of_lift_image [((twoFiberProduct α β).toDescentData f).EssSurj]
    (d : G.DescentData f) (D₁ : F.DescentData f)
    (i : (α.mapDescentData f).obj D₁ ≅ (β.mapDescentData f).obj d) :
    (G.toDescentData f).essImage d :=
  mem_essImage_snd_of_descentDataMk α β f ⟨D₁, d, i⟩
    ⟨_, ⟨CategoryTheory.Functor.objObjPreimageIso _ _⟩⟩

/-- Test effectivity after lifting the glued image of the descent datum. -/
theorem essSurj_of_pointwise_lifts [(H.toDescentData f).EssSurj]
    (h : ∀ x : H.obj (.mk (op S)),
      ∃ (T : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}) (γ : T ⟶ H),
        (γ.app (.mk (op S))).toFunctor.essImage x ∧
        ((twoFiberProduct γ β).toDescentData f).EssSurj) :
    (G.toDescentData f).EssSurj where
  mem_essImage d := by
    let x := (H.toDescentData f).objPreimage ((β.mapDescentData f).obj d)
    obtain ⟨T, γ, ⟨y, ⟨i⟩⟩, hγ⟩ := h x
    exact mem_essImage_of_lift_image γ β f d ((T.toDescentData f).obj y)
      ((γ.toDescentDataCompMapDescentDataIso f).app y ≪≫
        (H.toDescentData f).mapIso i ≪≫
        (H.toDescentData f).objObjPreimageIso _)

variable {β f}

/-- Descent of morphisms reduces to lifting the image of the source.
The image of the morphism identifies the two parameter objects. -/
theorem full_of_pointwise_lifts
    [hH : (H.toDescentData f).Full]
    [IsGroupoid (H.obj (.mk (op S)))]
    (h : ∀ x : H.obj (.mk (op S)),
      ∃ (T : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}) (γ : T ⟶ H),
        (γ.app (.mk (op S))).toFunctor.essImage x ∧
        ((twoFiberProduct γ β).toDescentData f).Full) :
    (G.toDescentData f).Full where
  map_surjective {M N} b := by
    let i := β.toDescentDataCompMapDescentDataIso f
    obtain ⟨u, hu⟩ := hH.map_surjective
      (i.inv.app M ≫ (β.mapDescentData f).map b ≫ i.hom.app N)
    obtain ⟨T, γ, ⟨y, ⟨e⟩⟩, hγ⟩ := h ((β.app _).toFunctor.obj M)
    let m : (twoFiberProduct γ β).obj (.mk (op S)) := ⟨y, M, e⟩
    let n : (twoFiberProduct γ β).obj (.mk (op S)) := ⟨y, N, e ≪≫ asIso u⟩
    have hw (j : ι) : γ.mapPullHom (M₁ := y) (M₂ := y) (f₁ := f j) (f₂ := f j) (𝟙 _) ≫
        (H.map (f j).op.toLoc).toFunctor.map n.iso.hom =
        (H.map (f j).op.toLoc).toFunctor.map m.iso.hom ≫ β.mapPullHom (b.hom j) := by
      change _ ≫ (H.map (f j).op.toLoc).toFunctor.map (e.hom ≫ u) =
        (H.map (f j).op.toLoc).toFunctor.map e.hom ≫ _
      rw [StrongTrans.mapPullHom_id, Category.id_comp, CategoryTheory.Functor.map_comp]
      apply congrArg (_ ≫ ·)
      have h := congrArg (fun z ↦ z.hom j) hu
      dsimp only [i] at h
      rw [DescentData.comp_hom, DescentData.comp_hom,
        StrongTrans.toDescentDataCompMapDescentDataIso_inv_app_hom,
        StrongTrans.toDescentDataCompMapDescentDataIso_hom_app_hom,
        StrongTrans.mapDescentData_map_hom] at h
      exact h.trans (β.mapPullHom_def _).symm
    obtain ⟨p, hp⟩ := hγ.map_surjective
      (descentDataHomMk (M := m) (N := n) (𝟙 _) b hw)
    have hs := congrArg (homSnd γ β f) hp
    erw [homSnd_descentDataHomMk] at hs
    refine ⟨p.snd, Eq.trans ?_ hs⟩
    apply DescentData.hom_ext
    intro j
    rw [homSnd_hom]
    rfl

/-- Detect uniqueness of glued morphisms after changing parameters. -/
theorem faithful_of_pointwise_lifts
    [(H.toDescentData f).Faithful] [IsGroupoid (H.obj (.mk (op S)))]
    (h : ∀ x : H.obj (.mk (op S)),
      ∃ (T : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}) (γ : T ⟶ H),
        (γ.app (.mk (op S))).toFunctor.essImage x ∧
        ((twoFiberProduct γ β).toDescentData f).Faithful) :
    (G.toDescentData f).Faithful where
  map_injective {M N} a b hab := by
    let B := (β.app (.mk (op S))).toFunctor
    have he : B.map a = B.map b := by
      apply (H.toDescentData f).map_injective
      let i := β.toDescentDataCompMapDescentDataIso f
      have ha := i.hom.naturality a
      have hb := i.hom.naturality b
      rw [CategoryTheory.Functor.comp_map, hab] at ha
      rw [CategoryTheory.Functor.comp_map] at hb
      exact (cancel_epi (i.hom.app M)).mp (ha.symm.trans hb)
    obtain ⟨T, γ, ⟨y, ⟨e⟩⟩, hγ⟩ := h (B.obj M)
    let m : (twoFiberProduct γ β).obj (.mk (op S)) := ⟨y, M, e⟩
    let n : (twoFiberProduct γ β).obj (.mk (op S)) := ⟨y, N, e ≪≫ asIso (B.map a)⟩
    let c (z : M ⟶ N) (hz : B.map a = B.map z) : m ⟶ n :=
      ⟨𝟙 y, z, by
        change (γ.app _).toFunctor.map (𝟙 y) ≫ (e.hom ≫ B.map a) = e.hom ≫ B.map z
        rw [CategoryTheory.Functor.map_id, Category.id_comp, hz]⟩
    have hc : c a rfl = c b he := by
      apply ((twoFiberProduct γ β).toDescentData f).map_injective
      apply DescentData.hom_ext
      intro j
      exact CategoricalPullback.hom_ext rfl (congrArg (fun z ↦ z.hom j) hab)
    exact congrArg (fun z ↦ z.snd) hc

/-- Test the comparison with descent data one family at a time.
The tests can depend on both the cover and the glued image. -/
theorem isEquivalence_toDescentData_of_pointwise_lifts
    [(H.toDescentData f).IsEquivalence] [IsGroupoid (H.obj (.mk (op S)))]
    (h : ∀ x : H.obj (.mk (op S)),
      ∃ (T : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}) (γ : T ⟶ H),
        (γ.app (.mk (op S))).toFunctor.essImage x ∧
        ((twoFiberProduct γ β).toDescentData f).IsEquivalence) :
    (G.toDescentData f).IsEquivalence := by
  constructor
  · apply faithful_of_pointwise_lifts (β := β)
    intro x
    obtain ⟨T, γ, hy, hT⟩ := h x
    exact ⟨T, γ, hy, hT.faithful⟩
  · apply full_of_pointwise_lifts (β := β)
    intro x
    obtain ⟨T, γ, hy, hT⟩ := h x
    exact ⟨T, γ, hy, hT.full⟩
  · apply essSurj_of_pointwise_lifts β f
    intro x
    obtain ⟨T, γ, hy, hT⟩ := h x
    exact ⟨T, γ, hy, hT.essSurj⟩

end TauCeti.Stack.twoFiberProduct
