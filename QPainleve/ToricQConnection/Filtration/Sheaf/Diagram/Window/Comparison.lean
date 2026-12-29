/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Comparison
public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Pseudofunctor

/-! # Naturality of nonzero windows under a change of base

With `QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Character.BaseChange` imported,
apply `PreservesWindow.windowCharacter_map` or `PreservesWindow.windowCharacter_transport`
to `E.preservesWindow w d e t ht` for character comparisons at a nonzero index.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Diagram

open Filtered

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type*} {D : Type*} [Fintype I]
    (E : Diagram A I D) (w : D → I → ℤ) (d : I → ℤ) (e : ℤ)
    (t : I → ℤ) (ht : e - t ⬝ᵥ d ≠ 0)

include ht in
/-- Each nonzero window of the filtered diagram can be evaluated by
the general comparison for a single preserved intersection. -/
theorem preservesWindow : PreservesWindow (E.property w d e) t := by
  apply preservesWindow_of_forall
  intro X M
  exact ⟨_, ht, allWindows_iff.mp (filteredAt_iff.mp M.property).2 t⟩

end AlgebraicGeometry.Scheme.Modules.Filtration.Diagram
