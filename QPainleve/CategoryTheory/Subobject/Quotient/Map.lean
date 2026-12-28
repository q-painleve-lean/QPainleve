/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Quotient.Interval

/-! # Maps of subquotients when both endpoints move -/

public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Subobject

section

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasCokernels C] {M : C}

variable {S T S' T' S'' T'' : Subobject M}
    (h : S ≤ T) (h' : S' ≤ T') (u : S ≤ S') (v : T ≤ T')

/-- The arrow on the interval quotients induced by two inclusions. -/
def intervalMap : cokernel (ofLE S T h) ⟶ cokernel (ofLE S' T' h') :=
  cokernel.map _ _ (ofLE _ _ u) (ofLE _ _ v) (by simp)

theorem intervalMap_def :
    intervalMap h h' u v = cokernel.map _ _ (ofLE _ _ u) (ofLE _ _ v) (by simp) := by rfl

@[reassoc (attr := simp)]
theorem π_intervalMap :
    cokernel.π (ofLE _ _ h) ≫ intervalMap h h' u v =
      ofLE _ _ v ≫ cokernel.π (ofLE _ _ h') := by
  simp [intervalMap, cokernel.map]

@[simp] theorem intervalMap_refl :
    intervalMap h h le_rfl le_rfl = 𝟙 _ := by
  rw [← cancel_epi (cokernel.π _)]
  simp

@[reassoc (attr := simp)]
theorem intervalMap_comp (h'' : S'' ≤ T'') (u' : S' ≤ S'') (v' : T' ≤ T'') :
    intervalMap h h' u v ≫ intervalMap h' h'' u' v' =
      intervalMap h h'' (u.trans u') (v.trans v') := by
  rw [← cancel_epi (cokernel.π _)]
  simp

/-- An interval maps to zero in the immediately following interval. -/
@[simp] theorem intervalMap_zero (h : S ≤ T) (k : T ≤ T') : intervalMap h k h k = 0 := by
  rw [← cancel_epi (cokernel.π _), π_intervalMap, cokernel.condition, comp_zero]

instance epi_intervalMap (h' : S' ≤ T) : Epi (intervalMap h h' u le_rfl) := by
  have he := π_intervalMap h h' u le_rfl
  rw [ofLE_refl, Category.id_comp] at he
  exact epi_of_epi_fac he

end

variable {C : Type*} [Category* C] [Abelian C] {M : C}
    {S T S' T' : Subobject M} (h : S ≤ T) (h' : S' ≤ T') (u : S ≤ S') (v : T ≤ T')

/-- Compatibility with the inclusions into the quotients by the lower endpoints. -/
@[reassoc (attr := simp)]
theorem intervalMap_comp_intervalKernelIso_hom_ι :
    intervalMap h h' u v ≫ (intervalKernelIso h').hom ≫ kernel.ι _ =
      (intervalKernelIso h).hom ≫ kernel.ι _ ≫ quotientProjection u := by
  rw [← cancel_epi (cokernel.π _)]
  simp

instance mono_intervalMap (h' : S ≤ T') : Mono (intervalMap h h' le_rfl v) := by
  have he := intervalMap_comp_intervalKernelIso_hom_ι h h' le_rfl v
  rw [quotientProjection_refl, Category.comp_id] at he
  exact mono_of_mono_fac he

end CategoryTheory.Subobject
