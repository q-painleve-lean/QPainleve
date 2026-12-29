/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Labelled.WindowFrame
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Tensor
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Intersection

/-!
# Splitting the common line from stable ordered diagrams

At each test scheme where the common zero steps give lines, the groupoid
of stable diagrams is the product of the groupoid with a chosen frame of
that line and the groupoid of lines. This is a statement on each fibre.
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

local notation "P" => IsStableOrdered j w b t d
local notation "S" => StableOrdered j w b t d
local notation "𝓛" => Core (InvertibleSheaf Y)
local notation "Inv" => TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y

variable (h : ∀ M : StableOrdered j w b t d,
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
  a.tensor_line L

/-- Recover the stable diagram by tensoring every integer step and every
flag step with the prescribed line. -/
abbrev frameEquivalence : WithFrame h × 𝓛 ≌ S :=
  windowFrameEquivalence (P) (tw) (integerLabels n) 0 (hw)

local notation "E" => frameEquivalence h

@[simp] theorem frameEquivalence_functor_map {X Z : WithFrame h × 𝓛} (f : X ⟶ Z) :
    ((E).functor.map f).hom =
      (tensorByIso ((Inv).ι.mapIso f.2.iso)).hom.app X.1.left.obj ≫
        (tensorBy Z.2.of.obj).map f.1.left.hom := by
  exact congrArg (fun a : (E).functor.obj X ⟶ (E).functor.obj Z ↦ a.hom)
    (CostructuredArrow.tensorAction_map (F) (tensorLines (P) (tw)) f)

/-- The projection on the second factor is the common zero step,
including the maps on that step. -/
abbrev frameLineIso :
    (E).functor ⋙ (F) ≅ CategoryTheory.Prod.snd _ _ :=
  windowFrameLineIso (P) (tw) (integerLabels n) 0 (hw)

/-- The first coordinate of the inverse has underlying labelled module
given by tensoring every step by the dual of the common line. -/
@[expose, simps! hom inv]
def frameInverseIso (M : S) :
    ((E).inverse.obj M).1.left.obj ≅ (tensorBy ((F).obj M).of.dual.obj).obj M.obj :=
  (ObjectProperty.ι (P)).mapIso
    (windowFrameInverseIso (P) (tw) (integerLabels n) 0 (hw) M)

end AlgebraicGeometry.Scheme.Modules.Filtration.StableOrdered
