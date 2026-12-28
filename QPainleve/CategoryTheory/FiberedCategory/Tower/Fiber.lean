/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.Tower.Basic
public import Mathlib.CategoryTheory.IsoCat

/-!
# Fibres of a composite projection

Fixing the base object leaves a projection to the fibre of the
intermediate category. Its fibre over an intermediate object recovers
the original fibre, including all vertical arrows.
-/

public section

namespace CategoryTheory.Functor.Fiber

variable {C D S : Type*} [Category* C] [Category* D] [Category* S]
    (p : C ⥤ D) (q : D ⥤ S)

/-- Forget the top level, staying over the same base object. -/
abbrev projection (U : S) : Fiber (p ⋙ q) U ⥤ Fiber q U :=
  mapSquare (p := p ⋙ q) (q := q) (F := p) (f := 𝟭 S) rfl U

variable {U : S} {X Y : Fiber (p ⋙ q) U} {A B : Fiber q U}

/-- Lifting in the fixed fibre can be checked in the total categories. -/
theorem isHomLift_projection_iff (a : A ⟶ B) (φ : X ⟶ Y) :
    (projection p q U).IsHomLift a φ ↔
      p.IsHomLift (fiberInclusion.map a) (fiberInclusion.map φ) := by
  rw [← isHomLift_comp_iff (projection p q U) fiberInclusion fiberInclusion_obj_inj]
  exact isHomLift_precomp_iff p fiberInclusion _ _

/-- Restricting to one base fibre preserves strong cartesian lifts. -/
theorem isStronglyCartesian_projection (a : A ⟶ B) (φ : X ⟶ Y)
    [p.IsStronglyCartesian (fiberInclusion.map a) (fiberInclusion.map φ)] :
    (projection p q U).IsStronglyCartesian a φ where
  toIsHomLift := (isHomLift_projection_iff p q a φ).mpr inferInstance
  universal_property' {Z} g ψ hψ := by
    have := (isHomLift_projection_iff p q _ _).mp hψ
    obtain ⟨l, ⟨hl, he⟩, h⟩ := IsStronglyCartesian.universal_property p (fiberInclusion.map a)
      (fiberInclusion.map φ) (fiberInclusion.map g) (fiberInclusion.map (g ≫ a)) rfl
      (fiberInclusion.map ψ)
    have hv := IsHomLift.tower p q (𝟙 U) l (fiberInclusion.map g)
    refine ⟨⟨l, hv⟩, ⟨(isHomLift_projection_iff p q _ _).mpr hl, hom_ext he⟩, ?_⟩
    rintro k ⟨hk, hfac⟩
    exact hom_ext (h (fiberInclusion.map k)
      ⟨(isHomLift_projection_iff p q _ _).mp hk, congrArg fiberInclusion.map hfac⟩)

/-- The projection on each base fibre is fibred as soon as the first projection is. -/
instance isFibered_projection [p.IsFibered] : (projection p q U).IsFibered := by
  apply IsFibered.of_exists_isStronglyCartesian
  intro Y A a
  obtain ⟨Z, z, hz⟩ := (IsFibered.iff_exists_isStronglyCartesian p).mp inferInstance
    (fiberInclusion.obj Y) (fiberInclusion.obj A) (fiberInclusion.map a)
  have : p.IsStronglyCartesian (fiberInclusion.map a) z := hz
  have hv := IsHomLift.tower p q (𝟙 U) z (fiberInclusion.map a)
  refine ⟨⟨Z, IsHomLift.domain_eq (p ⋙ q) (𝟙 U) z⟩, ⟨z, hv⟩,
    @isStronglyCartesian_projection _ _ _ _ _ _ p q _ _ _ _ _ a _ ?_⟩
  exact hz

/-- Groupoid fibres are retained after fixing a base object. -/
instance isFiberedInGroupoids_projection [p.IsFiberedInGroupoids] :
    (projection p q U).IsFiberedInGroupoids where
  isStronglyCartesian a φ h := by
    have := (isHomLift_projection_iff p q _ _).mp h
    exact isStronglyCartesian_projection p q a φ

/-- Fixing the intermediate object after the base object gives the fibre
at that intermediate object. This is a strict isomorphism of categories.
The map formulas use the definitional identities on objects. -/
def projectionIso (A : Fiber q U) :
    IsoCat (Fiber (projection p q U) A) (Fiber p (fiberInclusion.obj A)) where
  functor := mapSquare (p := projection p q U) (q := p)
    (F := fiberInclusion) (f := fiberInclusion) rfl A
  inverse :=
    { obj X := ⟨⟨X.val, (congrArg q.obj X.property).trans A.property⟩,
        fiberInclusion_obj_inj X.property⟩
      map {X Y} φ := by
        have : p.IsHomLift (fiberInclusion.map (𝟙 A)) (fiberInclusion.map φ) := φ.property
        have h : (p ⋙ q).IsHomLift (𝟙 U) (fiberInclusion.map φ) :=
          IsHomLift.tower p q (𝟙 U) (fiberInclusion.map φ) (fiberInclusion.map (𝟙 A))
        exact ⟨⟨_, h⟩, (isHomLift_projection_iff p q (𝟙 A) _).mpr φ.property⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  unit_eq := rfl
  counit_eq := rfl

/-- Projecting to the original fibre commutes with the fibre inclusions. -/
theorem projectionIso_functor_comp_fiberInclusion (A : Fiber q U) :
    (projectionIso p q A).functor ⋙ fiberInclusion =
      fiberInclusion ⋙ fiberInclusion := by rfl

/-- The inverse inserts the base fibre without changing the total object. -/
theorem projectionIso_inverse_comp_fiberInclusion (A : Fiber q U) :
    (projectionIso p q A).inverse ⋙ fiberInclusion ⋙ fiberInclusion =
      fiberInclusion := by rfl

/-- The forward functor simply removes the intermediate fibre membership. -/
@[simp] theorem projectionIso_functor_obj (A : Fiber q U) (x : Fiber (projection p q U) A) :
    fiberInclusion.obj ((projectionIso p q A).functor.obj x) =
      fiberInclusion.obj (fiberInclusion.obj x) := by rfl

@[simp] theorem projectionIso_functor_map (A : Fiber q U) {x y : Fiber (projection p q U) A}
    (φ : x ⟶ y) :
    fiberInclusion.map ((projectionIso p q A).functor.map φ) =
      eqToHom (projectionIso_functor_obj p q A x) ≫ fiberInclusion.map (fiberInclusion.map φ) ≫
        eqToHom (projectionIso_functor_obj p q A y).symm := by
  have h := (eqToHom (projectionIso_functor_comp_fiberInclusion p q A)).naturality φ
  erw [eqToHom_app, eqToHom_app] at h
  rw [← Category.assoc]
  exact (comp_eqToHom_iff _ _ _).mp h

/-- The inverse regards an object over the intermediate point as an object over the base. -/
@[simp] theorem projectionIso_inverse_obj (A : Fiber q U) (x : Fiber p (fiberInclusion.obj A)) :
    fiberInclusion.obj (fiberInclusion.obj ((projectionIso p q A).inverse.obj x)) =
      fiberInclusion.obj x := by rfl

@[simp] theorem projectionIso_inverse_map (A : Fiber q U) {x y : Fiber p (fiberInclusion.obj A)}
    (φ : x ⟶ y) :
    fiberInclusion.map (fiberInclusion.map ((projectionIso p q A).inverse.map φ)) =
      eqToHom (projectionIso_inverse_obj p q A x) ≫ fiberInclusion.map φ ≫
        eqToHom (projectionIso_inverse_obj p q A y).symm := by
  have h := (eqToHom (projectionIso_inverse_comp_fiberInclusion p q A)).naturality φ
  erw [eqToHom_app, eqToHom_app] at h
  rw [← Category.assoc]
  exact (comp_eqToHom_iff _ _ _).mp h

end CategoryTheory.Functor.Fiber
