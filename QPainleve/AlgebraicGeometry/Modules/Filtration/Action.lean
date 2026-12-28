/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSections
public import TauCeti.CategoryTheory.Monoidal.Mod.Map
public import TauCeti.CategoryTheory.Subobject.FactorThru

/-!
# Images and scalar relations for actions of sheaves of algebras
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y T : Scheme.{u}} (f : T ⟶ Y)

namespace Action

variable {A : Y.Modules} [MonObj A] (W : Mod Y.Modules A)

/-- The endomorphism defined by an algebra section acting on the module. -/
def operator (c : 𝟙_ Y.Modules ⟶ A) : W.X ⟶ W.X :=
  (λ_ W.X).inv ≫ (c ▷ W.X) ≫ ModObj.smul (M := A) (X := W.X)

/-- The submodule image of the action of a family of algebra elements on a step. -/
def actionImage {L : Y.Modules} (j : L ⟶ A) (U : Subobject W.X) : Subobject W.X :=
  imageSubobject ((j ⊗ₘ U.arrow) ≫ ModObj.smul (M := A) (X := W.X))

theorem operator_def (c : 𝟙_ Y.Modules ⟶ A) :
    operator W c = (λ_ W.X).inv ≫ (c ▷ W.X) ≫ ModObj.smul (M := A) (X := W.X) := by rfl

theorem actionImage_def {L : Y.Modules} (j : L ⟶ A) (U : Subobject W.X) :
    actionImage W j U = imageSubobject ((j ⊗ₘ U.arrow) ≫ ModObj.smul (M := A) (X := W.X)) := by rfl

local notation "F" => pullback f
local notation "W'" => Functor.obj (Functor.mapMod (pullback f) A) W

/-- The pullback of a section acts by the pullback of its endomorphism. -/
theorem operator_map (c : 𝟙_ Y.Modules ⟶ A) :
    operator W' (ε F ≫ (F).map c) = (F).map (operator W c) := by
  erw [operator, Functor.mapMod_obj_smul]
  change (λ_ ((F).obj W.X)).inv ≫ (ε F ≫ (F).map c) ▷ (F).obj W.X ≫
    μ F A W.X ≫ (F).map (ModObj.smul (M := A) (X := W.X)) = _
  rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, left_unitality_inv_assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Pullback commutes with the image of the homogeneous action. Tensoring the
epimorphism onto the new step with the pulled back weight sheaf is still epic. -/
theorem actionImage_map {L : Y.Modules} (j : L ⟶ A) (U : Subobject W.X) :
    actionImage W' ((F).map j) (pulled f U) = pulled f (actionImage W j U) := by
  unfold actionImage
  refine (congrArg (fun z ↦ imageSubobject (((F).map j ⊗ₘ (pulled f U).arrow) ≫ z))
    ((F).mapMod_obj_smul A W)).trans ?_
  change imageSubobject (((F).map j ⊗ₘ (pulled f U).arrow) ≫
    μ F A W.X ≫ (F).map (ModObj.smul (M := A) (X := W.X))) = _
  rw [pulled_imageSubobject, pulled, ← imageSubobject_comp_eq_of_epi
      ((F).obj L ◁ factorThruImageSubobject ((F).map U.arrow)),
    whiskerLeft_comp_tensorHom_assoc, imageSubobject_arrow_comp,
    μ_natural_assoc, imageSubobject_iso_comp, ← Functor.map_comp]

/-- A scalar relation on the quotient of successive steps persists on the images
of those steps. The scalar is transported by the map on global sections. -/
theorem scalar {c : 𝟙_ Y.Modules ⟶ A} {r : Γ(Y, ⊤)} {U V : Subobject W.X}
    (h : V.Factors (U.arrow ≫ (operator W c - W.X.globalSectionsSmul r))) :
    (pulled f V).Factors ((pulled f U).arrow ≫
      (operator W' (ε F ≫ (F).map c) - (W').X.globalSectionsSmul (f.appTop r))) := by
  have ht := pulled_factors f h
  rw [Functor.map_sub, pullback_map_globalSectionsSmul, ← operator_map] at ht
  exact ht

section

variable {B : Y.Modules} [MonObj B] (a : B ⟶ A) [IsMonHom a]

/-- Restricting scalars evaluates the section through the algebra map. -/
theorem operator_restrict (b : 𝟙_ Y.Modules ⟶ B) :
    operator ((Mod.comap a).obj W) b = operator W (b ≫ a) := by
  unfold operator
  rw [comp_whiskerRight, Category.assoc]
  rfl

/-- A surjection on the parameter sheaves preserves the complete action image. -/
theorem actionImage_restrict {L K : Y.Modules} {j : L ⟶ A} {i : K ⟶ B}
    (p : K ⟶ L) [Epi p] (hp : i ≫ a = p ≫ j) (U : Subobject W.X) :
    actionImage ((Mod.comap a).obj W) i U = actionImage W j U := by
  unfold actionImage
  refine (congrArg (fun z ↦ imageSubobject ((i ⊗ₘ U.arrow) ≫ z))
    (Mod.comap_obj_smul a W)).trans ?_
  erw [tensorHom_comp_whiskerRight_assoc, hp, ← whiskerRight_comp_tensorHom_assoc,
    imageSubobject_comp_eq_of_epi]
  rfl

end

variable {B : T.Modules} [MonObj B] (a : B ⟶ (pullback f).obj A) [IsMonHom a]

local notation "R" => Functor.obj (Mod.comap a) W'

/-- Restricting along an algebra comparison carries a compatible section to the
pullback of the original operator. -/
theorem operator_comap {c : 𝟙_ Y.Modules ⟶ A} {b : 𝟙_ T.Modules ⟶ B}
    (hb : b ≫ a = ε F ≫ (F).map c) :
    operator R b = (F).map (operator W c) := by
  rw [operator_restrict, hb, operator_map]

/-- After pullback and restriction of scalars, the homogeneous image is the
prescribed step whenever the new weight sheaf maps onto the pulled back one. -/
theorem homogeneous_comap {L : Y.Modules} {j : L ⟶ A} {U V : Subobject W.X}
    (h : actionImage W j U = V) {K : T.Modules} {i : K ⟶ B}
    (p : K ⟶ (F).obj L) [Epi p] (hp : i ≫ a = p ≫ (F).map j) :
    actionImage R i (pulled f U) = pulled f V := by
  exact (actionImage_restrict (W') a p hp (pulled f U)).trans
    ((actionImage_map f W j U).trans (congrArg (pulled f) h))

/-- Restriction of scalars preserves the pulled back scalar condition when
the new distinguished section corresponds to the old one. -/
theorem scalar_comap {c : 𝟙_ Y.Modules ⟶ A} {r : Γ(Y, ⊤)} {U V : Subobject W.X}
    (h : V.Factors (U.arrow ≫ (operator W c - W.X.globalSectionsSmul r)))
    {b : 𝟙_ T.Modules ⟶ B} (hb : b ≫ a = ε F ≫ (F).map c) :
    (pulled f V).Factors ((pulled f U).arrow ≫
      (operator R b - (R).X.globalSectionsSmul (f.appTop r))) := by
  rw [operator_comap f W a hb, ← operator_map]
  exact scalar f W h

/-- A module isomorphism carrying a step onto another does so after pulling
back the action and restricting scalars. -/
theorem mapIso_step {Z : Mod Y.Modules A} (e : W ≅ Z)
    {U : Subobject W.X} {V : Subobject Z.X}
    (h : Subobject.mapIsoToOrderIso ((Mod.forget A).mapIso e) U = V) :
    Subobject.mapIsoToOrderIso
      ((Mod.forget B).mapIso ((Mod.comap a).mapIso (((F).mapMod A).mapIso e))) (pulled f U) =
        pulled f V :=
  (pulled_mapIso f ((Mod.forget A).mapIso e) U).symm.trans (congrArg (pulled f) h)

/-- Rescaling a section rescales its action. -/
theorem operator_smul (c : 𝟙_ Y.Modules ⟶ A) (r : Γ(Y, ⊤)) :
    operator W (globalSectionsSmul _ r ≫ c) = W.X.globalSectionsSmul r ≫ operator W c := by
  rw [operator, operator, comp_whiskerRight, globalSectionsSmul_whiskerRight,
    globalSectionsSmul_naturality_assoc, Category.assoc]

/-- A scalar relation on a step scales by the same coefficient. -/
theorem scalar_smul {c : 𝟙_ Y.Modules ⟶ A} {r : Γ(Y, ⊤)} {U V : Subobject W.X}
    (h : V.Factors (U.arrow ≫ (operator W c - W.X.globalSectionsSmul r)))
    (s : Γ(Y, ⊤)) :
    V.Factors (U.arrow ≫
      (operator W (globalSectionsSmul _ s ≫ c) - W.X.globalSectionsSmul (r * s))) := by
  rw [operator_smul, globalSectionsSmul_mul, ← Preadditive.comp_sub, ← Category.assoc,
    ← globalSectionsSmul_naturality, Category.assoc]
  exact Subobject.factors_of_factors_right _ h

variable {W Z : Mod Y.Modules A} (a : W ≅ Z)
/-- The isomorphism of underlying sheaves of modules. -/
abbrev underlyingIso : W.X ≅ Z.X := (Mod.forget A).mapIso a
local notation "φ" => underlyingIso a
local notation "L" => Subobject.mapIsoToOrderIso φ

/-- Homogeneous images are carried along module isomorphisms. -/
theorem actionImage_iso {B : Y.Modules} (j : B ⟶ A) (V : Subobject W.X) :
    actionImage Z j ((L) V) = (L) (actionImage W j V) := by
  unfold actionImage
  rw [Subobject.mapIsoToOrderIso_apply (φ)
      (imageSubobject _), ← Subobject.exists_iso_map, Subobject.exists_obj_imageSubobject,
    Category.assoc,
    ← imageSubobject_comp_eq_of_epi (B ◁ (Subobject.mapIsoToOrderIsoObjIso φ V).hom),
    whiskerLeft_comp_tensorHom_assoc, Subobject.mapIsoToOrderIsoObjIso_hom_arrow,
    ← tensorHom_comp_whiskerLeft_assoc]
  exact congrArg (fun z ↦ imageSubobject ((j ⊗ₘ V.arrow) ≫ z)) a.hom.isModHom.smul_hom.symm

/-- Every section acts naturally in the module. -/
@[reassoc] theorem operator_hom (b : W ⟶ Z) (c : 𝟙_ Y.Modules ⟶ A) :
    operator W c ≫ b.hom = b.hom ≫ operator Z c := by
  have hb : ModObj.smul (M := A) (X := W.X) ≫ b.hom =
      A ◁ b.hom ≫ ModObj.smul (M := A) (X := Z.X) := b.isModHom.smul_hom
  rw [operator, operator, Category.assoc, Category.assoc, hb,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

theorem scalar_iso {c : 𝟙_ Y.Modules ⟶ A} {r : Γ(Y, ⊤)} {U V : Subobject W.X}
    (h : V.Factors (U.arrow ≫ (operator W c - W.X.globalSectionsSmul r))) :
    ((L) V).Factors (((L) U).arrow ≫ (operator Z c - Z.X.globalSectionsSmul r)) := by
  rw [Subobject.factors_mapIsoToOrderIso_iff,
    ← Subobject.factors_comp_iff_of_isSplitEpi V (Subobject.mapIsoToOrderIsoObjIso φ U).hom,
    Category.assoc, Subobject.mapIsoToOrderIsoObjIso_hom_arrow_assoc,
    ← Category.assoc (φ).hom, Preadditive.comp_sub]
  change V.Factors (U.arrow ≫ (a.hom.hom ≫ _ - a.hom.hom ≫ _) ≫ a.inv.hom)
  have hi : a.hom.hom ≫ a.inv.hom = 𝟙 W.X := congrArg Mod.Hom.hom a.hom_inv_id
  rw [← operator_hom, ← globalSectionsSmul_naturality, ← Preadditive.sub_comp, Category.assoc,
    hi, Category.comp_id]
  exact h

end Action

end AlgebraicGeometry.Scheme.Modules.Filtration
