/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Functor.SigmaOver.Desc

/-! # Equivalences of families indexed by maps into a fixed object -/

public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.sigmaOver

variable {C : Type u} [Category.{v} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', max v u'}}
    (η : F ⟶ G)
    (R : ∀ i, G.obj i ⥤ F.obj i)
    (unit : ∀ i, 𝟭 _ ≅ (η.app i).toFunctor ⋙ R i)
    (counit : ∀ i, R i ⋙ (η.app i).toFunctor ≅ 𝟭 _)
    (triangle : ∀ i x, (η.app i).toFunctor.map ((unit i).hom.app x) ≫
      (counit i).hom.app ((η.app i).toFunctor.obj x) = 𝟙 _)

local notation "A" => desc (G := G.sigmaOver) (η ≫ ιStrongTrans G)

private abbrev assemble {H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', max v u'}}
    (q : ∀ i, H.obj i ⥤ K.obj i) (T : C) : Obj H T ⥤ Obj K T :=
  descFunctor fun a ↦ q (.mk (op (Over.mk a))) ⋙ ι K a

private theorem assemble_map {H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', max v u'}}
    (q : ∀ i, H.obj i ⥤ K.obj i) {T : C} (a : T ⟶ S)
    {x y : H.obj (.mk (op (Over.mk a)))} (g : x ⟶ y) :
    (assemble q T).map ((ι H a).map g) = (ι K a).map ((q _).map g) :=
  descFunctor_map_ι _ a g

local notation "L" => assemble (H := F) (K := G) (fun i ↦ Cat.Hom.toFunctor (StrongTrans.app η i))
local notation "B" => assemble (H := G) (K := F) R

private def unitIso (T : C) :
    𝟭 _ ≅ L T ⋙ B T := by
  refine NatIso.ofComponents (fun x : Obj F T ↦ (ι F x.base).mapIso ((unit _).app x.fiber)) ?_
  intro x y g
  induction g using hom_induction_on with
  | h a g =>
    erw [Functor.id_map, Functor.comp_map, assemble_map _ a g,
      assemble_map, Functor.mapIso_hom, Functor.mapIso_hom,
      Iso.app_hom, Iso.app_hom, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (ι F a).map ((unit _).hom.naturality g)

private def counitIso (T : C) :
    (B T) ⋙ L T ≅ 𝟭 _ := by
  refine NatIso.ofComponents (fun x : Obj G T ↦ (ι G x.base).mapIso ((counit _).app x.fiber)) ?_
  intro x y g
  induction g using hom_induction_on with
  | h a g =>
    erw [Functor.comp_map, assemble_map _ a g,
      assemble_map, Functor.mapIso_hom, Functor.mapIso_hom,
      Iso.app_hom, Iso.app_hom, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (ι G a).map ((counit _).hom.naturality g)

private theorem leftTriangle {X Y : Cat.{v', u'}} {P : X ⟶ Y} {Q : Y ⟶ X}
    (e : 𝟭 _ ≅ P.toFunctor ⋙ Q.toFunctor) (d : Q.toFunctor ⋙ P.toFunctor ≅ 𝟭 _)
    (h : ∀ x, P.toFunctor.map (e.hom.app x) ≫ d.hom.app (P.toFunctor.obj x) = 𝟙 _) :
    leftZigzagIso (f := P) (g := Q) (Cat.Hom.isoMk e) (Cat.Hom.isoMk d) = λ_ P ≪≫ (ρ_ P).symm := by
  apply Iso.ext
  ext x
  simpa [leftZigzagIso, leftZigzag, bicategoricalComp] using h x

/-- Assemble component equivalences over the slice, retaining the chosen inverse
on each summand. Its pullback comparisons are mates of those of the forward map. -/
def equivalenceMk : Bicategory.Equivalence F.sigmaOver G.sigmaOver :=
  (A).equivalenceMk
    (fun i ↦ (B i.as.unop).toCatHom)
    (fun i ↦ Cat.Hom.isoMk (unitIso η R unit i.as.unop))
    (fun i ↦ Cat.Hom.isoMk (counitIso η R counit i.as.unop))
    (fun i ↦ by
      apply leftTriangle
      intro x
      have h := congrArg (ι G x.base).map (triangle (.mk (op (Over.mk x.base))) x.fiber)
      rw [Functor.map_comp, Functor.map_id] at h
      change (L i.as.unop).map ((ι F x.base).map ((unit _).hom.app x.fiber)) ≫
        (ι G x.base).map ((counit _).hom.app _) = 𝟙 _
      rw [assemble_map]
      exact h)

@[simp] theorem equivalenceMk_hom :
    (equivalenceMk η R unit counit triangle).hom = A := by rfl

@[simp] theorem equivalenceMk_inv_app_toFunctor (i) :
    ((equivalenceMk η R unit counit triangle).inv.app i).toFunctor =
      descFunctor (F := G) (T := i.as.unop) fun a ↦
        R (.mk (op (Over.mk a))) ⋙ ι F a := by rfl

end CategoryTheory.Pseudofunctor.sigmaOver
