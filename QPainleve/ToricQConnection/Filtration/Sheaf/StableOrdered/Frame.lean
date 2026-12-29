/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Labelled.WindowFrame
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Tensor
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Integer
import QPainleve.CategoryTheory.Subobject.Diagonal.Iso

/-!
# Splitting the common line from stable ordered diagrams

Consider the full subgroupoid of stable diagrams whose diagonal at zero
is epic. When their zero intersections are lines, twisting by a line
splits this groupoid as the product of its framed objects and the groupoid
of lines. This is a statement on each fibre.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod.Labelled
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.StableOrdered

open RayDiagram

variable {Y : Scheme.{u}} {I D : Type*} [Fintype I] {A : Y.Modules} [MonObj A]
    {n : I → ℕ} {H : D → Y.Modules}
    {j : ∀ m, H m ⟶ A} {w : D → I → ℤ} {b : I → (𝟙_ Y.Modules ⟶ A)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}

/-- Stable ordered diagrams with simultaneous lifting at zero. -/
def epiAtZero (j : ∀ m, H m ⟶ A) (w : D → I → ℤ)
    (b : I → (𝟙_ Y.Modules ⟶ A)) (t : ∀ i, Fin (n i) → Γ(Y, ⊤)) (d : ∀ i, Fin (n i) → ℕ) :
    ObjectProperty (RayDiagram n A) :=
  fun M ↦ IsStableOrdered j w b t d M ∧
    Epi (Subobject.quotientDiagonal (fun i ↦ filtration M i 0))

local notation "P" => epiAtZero j w b t d
local notation "S" => ObjectProperty.FullSubcategory (epiAtZero j w b t d)

theorem epiAtZero_iff {M : RayDiagram n A} :
    (P) M ↔ IsStableOrdered j w b t d M ∧
      Epi (Subobject.quotientDiagonal (fun i ↦ filtration M i 0)) := by rfl

instance : (P).IsClosedUnderIsomorphisms where
  of_iso {M N} e h := by
    rw [epiAtZero_iff] at h ⊢
    refine ⟨ObjectProperty.prop_of_iso (IsStableOrdered j w b t d) e h.1, ?_⟩
    exact (Subobject.epi_quotientDiagonal_iff_of_iso ((Mod.forget A).mapIso e.hom.iso)
      (U := fun i ↦ filtration M i 0) (V := fun i ↦ filtration N i 0)
      (fun i ↦ map_filtration e.hom i 0)).mp h.2

/-- The full inclusion of diagrams with surjective zero diagonal. -/
abbrev forgetEpiAtZero : S ⥤ StableOrdered j w b t d :=
  ObjectProperty.ιOfLE (fun _ h ↦ (epiAtZero_iff.mp h).1)

/-- Twisting preserves simultaneous lifting of the principal parts. -/
theorem epiAtZero_tensor_line (L : InvertibleSheaf Y) {M : RayDiagram n A} (h : (P) M) :
    (P) ((tensorBy L.obj).obj M) := by
  rw [epiAtZero_iff] at h ⊢
  refine ⟨h.1.tensor_line L, ?_⟩
  refine (congrArg (fun Z ↦ Epi (Subobject.quotientDiagonal Z))
    (congrArg (fun p ↦ fun i ↦ p i 0) (filtration_tensorBy L M))).mpr ?_
  exact (epi_quotientDiagonal_tensor_line_iff L (fun i ↦ filtration M i 0)).mpr h.2

local notation "𝓛" => Core (InvertibleSheaf Y)
local notation "Inv" => TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y

variable (h : ∀ M : (epiAtZero j w b t d).FullSubcategory,
    SheafOfModules.isInvertible Y (⨅ i, filtration M.obj i 0 : Subobject _))

local notation "hw" => fun M ↦ Eq.mpr (congrArg (Inv) (Eq.trans
  (windowFunctor_obj (0 : I → ℤ)
    (CategoryTheory.Functor.obj (Mod.Labelled.select (integerLabels n)) M.obj))
  (congrArg Subobject.underlying.obj (window_select_integerLabels M.obj 0)))) (h M)

/-- The common line at zero, retaining the line isomorphism induced by each
isomorphism of stable diagrams. -/
abbrev zeroLine : S ⥤ 𝓛 :=
  windowLine (P) (integerLabels n) 0 (hw)

local notation "F" => zeroLine h

/-- A stable diagram with an identification of its common zero step
with the unit line. No basis of a ray quotient is part of the frame. -/
abbrev WithFrame := CostructuredArrow (F) (𝟙_ 𝓛)

local notation "tw" => fun (L : InvertibleSheaf Y) (M : RayDiagram n A) (a : (P) M) ↦
  epiAtZero_tensor_line L a

/-- Recover the stable diagram by tensoring every integer step and every
flag step with the prescribed line. -/
abbrev frameEquivalence : WithFrame h × 𝓛 ≌ S :=
  windowFrameEquivalence (P) (tw) (integerLabels n) 0 (hw)

local notation "E" => frameEquivalence h

/-- Compute the stable diagram before simplifying the underlying window functor. -/
@[simp↓] theorem frameEquivalence_functor_obj_obj (X : WithFrame h × 𝓛) :
    ((E).functor.obj X).obj = (tensorBy X.2.of.obj).obj X.1.left.obj := by
  simp only [windowFrameEquivalence_functor, CostructuredArrow.tensorAction_obj,
    tensorLines_obj_obj]

@[simp] theorem frameEquivalence_functor_map {X Z : WithFrame h × 𝓛} (f : X ⟶ Z) :
    ((E).functor.map f).hom =
      eqToHom (frameEquivalence_functor_obj_obj h X) ≫
        ((tensorByIso ((Inv).ι.mapIso f.2.iso)).hom.app X.1.left.obj ≫
        (tensorBy Z.2.of.obj).map f.1.left.hom) ≫
        eqToHom (frameEquivalence_functor_obj_obj h Z).symm := by
  rw [CategoryTheory.Functor.congr_hom (windowFrameEquivalence_functor (P) (tw)
    (integerLabels n) 0 (hw)), ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom, ObjectProperty.eqToHom_hom,
    CostructuredArrow.tensorAction_map, ObjectProperty.FullSubcategory.comp_hom]
  rfl

/-- The projection on the second factor is the common zero step,
including the maps on that step. -/
abbrev frameLineIso :
    (E).functor ⋙ (F) ≅ CategoryTheory.Prod.snd _ _ :=
  windowFrameLineIso (P) (tw) (integerLabels n) 0 (hw)

/-- The first coordinate of the inverse has underlying labelled module
given by tensoring every step by the dual of the common line. -/
@[simps! hom inv]
def frameInverseIso (M : S) :
    ((E).inverse.obj M).1.left.obj ≅ (tensorBy ((F).obj M).of.dual.obj).obj M.obj :=
  (ObjectProperty.ι (P)).mapIso
    (windowFrameInverseIso (P) (tw) (integerLabels n) 0 (hw) M)

end AlgebraicGeometry.Scheme.Modules.Filtration.StableOrdered
