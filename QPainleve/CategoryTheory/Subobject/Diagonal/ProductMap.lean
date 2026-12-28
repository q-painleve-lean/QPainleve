/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Quotient.Map
public import QPainleve.CategoryTheory.Subobject.Diagonal.Interval

/-! # Maps between products of intervals -/

public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Subobject

section

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasCokernels C] {M : C}

variable {I : Type*} [HasProductsOfShape I C]
    {U V U' V' U'' V'' : I → Subobject M}
    (h : U ≤ V) (h' : U' ≤ V') (u : U ≤ U') (v : V ≤ V')

/-- Componentwise comparison on the interval terms of two diagonal computations. -/
def intervalProductMap :
    (∏ᶜ fun i ↦ cokernel (ofLE _ _ (h i))) ⟶ ∏ᶜ fun i ↦ cokernel (ofLE _ _ (h' i)) :=
  Limits.Pi.map fun i ↦ intervalMap (h i) (h' i) (u i) (v i)

theorem intervalProductMap_def :
    intervalProductMap h h' u v =
      Limits.Pi.map (fun i ↦ intervalMap (h i) (h' i) (u i) (v i)) := by rfl

@[reassoc (attr := simp)]
theorem intervalProductMap_π (i : I) :
    intervalProductMap h h' u v ≫ Pi.π _ i =
      Pi.π (fun j ↦ cokernel (ofLE _ _ (h j))) i ≫ intervalMap (h i) (h' i) (u i) (v i) := by
  rw [intervalProductMap, Pi.map_π]

@[simp] theorem intervalProductMap_refl :
    intervalProductMap h h le_rfl le_rfl = 𝟙 _ := by
  ext i
  simp

@[reassoc (attr := simp)]
theorem intervalProductMap_comp (h'' : U'' ≤ V'') (u' : U' ≤ U'') (v' : V' ≤ V'') :
    intervalProductMap h h' u v ≫ intervalProductMap h' h'' u' v' =
      intervalProductMap h h'' (u.trans u') (v.trans v') := by
  ext i
  simp

@[simp]
theorem intervalProductMap_zero {W : I → Subobject M} (h : U ≤ V) (k : V ≤ W) :
    intervalProductMap h k h k = 0 := by
  ext i
  simp

end

variable {C : Type*} [Category* C] [Abelian C] {M : C}
    {I : Type*} [HasProductsOfShape I C] {U V U' V' : I → Subobject M}
    (h : U ≤ V) (h' : U' ≤ V') (u : U ≤ U') (v : V ≤ V')

/-- The comparison restricts the natural map of the ambient quotient products. -/
@[reassoc (attr := simp)]
theorem intervalProductMap_comp_intervalProductIso_hom_ι :
    intervalProductMap h h' u v ≫ (intervalProductIso h').hom ≫ kernel.ι _ =
      (intervalProductIso h).hom ≫ kernel.ι _ ≫ quotientProductProjection u := by
  ext i
  simp

instance mono_intervalProductMap (h' : U ≤ V') :
    Mono (intervalProductMap h h' le_rfl v) :=
  Pi.map_mono (fun i ↦ intervalMap (h i) (h' i) le_rfl (v i))

instance epi_intervalProductMap [Finite I] (h' : U' ≤ V) :
    Epi (intervalProductMap h h' u le_rfl) := by
  let : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact Pi.map_epi (fun i ↦ intervalMap (h i) (h' i) (u i) le_rfl)

end CategoryTheory.Subobject
