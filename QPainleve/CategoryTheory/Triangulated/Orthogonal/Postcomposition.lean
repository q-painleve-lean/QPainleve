/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Generators
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic

/-! # Testing postcomposition on a generator -/

public section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C] {G E F X : C} {f : E ⟶ F}

namespace ObjectProperty

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- If a map induces bijections on all graded morphisms out of a generator,
it does so throughout the triangulated envelope of that generator. -/
theorem bijective_postcomp_shift_of_triangEnvelope
    (h : ∀ n : ℤ, Function.Bijective (fun g : G ⟶ E⟦n⟧ ↦ g ≫ f⟦n⟧'))
    (hX : (singleton G).triangEnvelope X) (n : ℤ) :
    Function.Bijective (fun g : X ⟶ E⟦n⟧ ↦ g ≫ f⟦n⟧') := by
  obtain ⟨Z, p, δ, ht⟩ := distinguished_cocone_triangle f
  have hb (Y : C) (hY : ((singleton G).shiftClosure ℤ) Y) :
      Function.Bijective (fun g : Y ⟶ E ↦ g ≫ f) := by
    obtain ⟨_, a, e, ⟨⟩⟩ := hY
    rw [← Function.Bijective.of_comp_iff' (e.homFromEquiv (Z := F)).bijective,
      ← Function.Bijective.of_comp_iff _ (e.symm.homFromEquiv (Z := E)).bijective]
    convert! ((shiftEquiv C a).toAdjunction.comp_map_bijective_iff f G).mp (h (-a)) using 1
    funext g
    simp
  have hi : (singleton G).triangEnvelope.isColocal f := by
    apply (rightOrthogonal_obj₃_iff_isColocal _ ht).mp
    rw [rightOrthogonal_triangEnvelope, rightOrthogonal_obj₃_iff_isColocal _ ht]
    exact fun Y hY ↦ hb Y hY
  apply ((shiftEquiv' C (-n) n (neg_add_cancel n)).toAdjunction.comp_map_bijective_iff f X).mpr
  exact hi _ ((singleton G).triangEnvelope.le_shift (-n) _ hX)

/-- The equivalence on graded morphisms induced by postcomposition. -/
noncomputable def postcompShiftLinearEquivOfTriangEnvelope (k : Type*) [Semiring k] [Linear k C]
    (h : ∀ n : ℤ, Function.Bijective (fun g : G ⟶ E⟦n⟧ ↦ g ≫ f⟦n⟧'))
    (hX : (singleton G).triangEnvelope X) (n : ℤ) :
    (X ⟶ E⟦n⟧) ≃ₗ[k] (X ⟶ F⟦n⟧) :=
  LinearEquiv.ofBijective (Linear.rightComp k X (f⟦n⟧'))
    (bijective_postcomp_shift_of_triangEnvelope h hX n)

@[simp] theorem postcompShiftLinearEquivOfTriangEnvelope_apply
    (k : Type*) [Semiring k] [Linear k C]
    (h : ∀ n : ℤ, Function.Bijective (fun g : G ⟶ E⟦n⟧ ↦ g ≫ f⟦n⟧'))
    (hX : (singleton G).triangEnvelope X) (n : ℤ) (g : X ⟶ E⟦n⟧) :
    postcompShiftLinearEquivOfTriangEnvelope k h hX n g = g ≫ f⟦n⟧' := by rfl

end ObjectProperty

end CategoryTheory
