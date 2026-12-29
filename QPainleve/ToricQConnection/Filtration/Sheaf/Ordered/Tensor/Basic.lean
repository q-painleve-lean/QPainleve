/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Arrows
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import QPainleve.AlgebraicGeometry.Modules.Labelled.Tensor.Basic
import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Descent
import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Trivialization

/-! # Tensoring ordered ray diagrams by a line -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram Mod.Labelled

variable {Y : Scheme.{u}} (L : InvertibleSheaf Y)
    {I D : Type*} {A : Y.Modules} [MonObj A] {n : I → ℕ} {H : D → Y.Modules}
    {j : ∀ m, H m ⟶ A} {w : D → I → ℤ} {b : I → (𝟙_ Y.Modules ⟶ A)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}

@[simp] theorem RayDiagram.filtration_tensorBy (M : RayDiagram n A) :
    filtration ((tensorBy L.obj).obj M) =
      fun i k ↦ imageSubobject ((tensorRight L.obj).map (filtration M i k).arrow) := by
  funext i k
  rw [filtration_def, filtration_def]
  rfl

@[simp] theorem RayDiagram.flag_tensorBy (M : RayDiagram n A) (i : I) :
    flag ((tensorBy L.obj).obj M) i =
      fun r ↦ imageSubobject ((tensorRight L.obj).map (flag M i r).arrow) := by
  funext r
  rw [flag_def, flag_def]
  rfl

/-- The ordered conditions can be tested after trivializing the line
on the base, retaining every intermediate flag step. -/
theorem IsOrdered.tensor_line {M : RayDiagram n A} (h : IsOrdered j w b t d M) :
    IsOrdered j w b t d ((tensorBy L.obj).obj M) := by
  obtain ⟨ι, W, hW, e⟩ := SheafOfModules.isInvertible_iff_exists_isOpenCover.mp L.property
  have hf : Sieve.ofArrows _ (fun i ↦ (W i).ι) ∈ Scheme.fpqcTopology Y :=
    Scheme.zariskiTopology_le_fpqcTopology _
      (Y.openCoverOfIsOpenCover W hW).mem_grothendieckTopology
  have := h.quasi
  have : L.obj.IsQuasicoherent := InvertibleSheaf.isInvertible_le_isQuasicoherent Y _ L.property
  have : ((tensorBy L.obj).obj M).W.X.IsQuasicoherent :=
    isQuasicoherent_tensorObj Y M.W.X L.obj
  apply (isOrdered_iff_forall_mapLabelled _ hf w d _).mpr
  intro i
  let a : (pullback (W i).ι).obj L.obj ≅ 𝟙_ (W i : Scheme).Modules :=
    ((restrictFunctorIsoPullback (W i).ι).app L.obj).symm ≪≫ (e i).some.symm
  exact (h.mapLabelled (W i).ι).map ((pullback (W i).ι).mapLabelledUntwist a M).inv

/-- Line twist on ordered modules without any index hypothesis. -/
abbrev Ordered.tensorLineEquivalence : Ordered j w b t d ≌ Ordered j w b t d :=
  Modules.tensorLineEquivalence L (IsOrdered j w b t d)
    (fun _ h ↦ h.tensor_line L) (fun _ h ↦ h.tensor_line L.dual)

end AlgebraicGeometry.Scheme.Modules.Filtration
