/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.ToricQConnection.Filtration.RayModule

/-!
# Linear structure and isomorphisms of ray modules

The morphisms form a linear subspace of the maps on Laurent sections.
An inverse on sections defines an inverse in this category precisely
when the intertwiner carries each step onto the corresponding step.
-/

public noncomputable section

open CategoryTheory Module Submodule TauCeti

namespace QPainleve.IntegralTorus.RayModule

universe u w

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    {X Y Z : RayModule.{u, w} o h q v}

/-- The linear space of intertwiners preserving every filtration step. -/
def homSpace (X Y : RayModule.{u, w} o h q v) :
    Submodule R (X.carrier →ₗ[R] Y.carrier) where
  carrier := {f | (∀ z, Function.Semiconj f (X.action z) (Y.action z)) ∧
    ∀ i n, Set.MapsTo f (X.step i n) (Y.step i n)}
  zero_mem' := ⟨fun z x ↦ (map_zero (Y.action z)).symm,
    fun i n _ _ ↦ (Y.step i n).zero_mem⟩
  add_mem' := by
    rintro f g ⟨hf, h⟩ ⟨hg, k⟩
    exact ⟨fun z x ↦ by simp only [LinearMap.add_apply, map_add, hf z x, hg z x],
      fun i n _ hx ↦ (Y.step i n).add_mem (h i n hx) (k i n hx)⟩
  smul_mem' := by
    rintro r f ⟨hf, h⟩
    exact ⟨fun z x ↦ by simp only [LinearMap.smul_apply, map_smul, hf z x],
      fun i n _ hx ↦ (Y.step i n).smul_mem r (h i n hx)⟩

theorem mem_homSpace_iff (f : X.carrier →ₗ[R] Y.carrier) :
    f ∈ homSpace X Y ↔ (∀ z, Function.Semiconj f (X.action z) (Y.action z)) ∧
      ∀ i n, Set.MapsTo f (X.step i n) (Y.step i n) := by rfl

/-- View categorical morphisms as elements of the linear space of intertwiners. -/
def homSpaceEquiv (X Y : RayModule.{u, w} o h q v) : (X ⟶ Y) ≃ homSpace X Y where
  toFun f := ⟨f.linear, (mem_homSpace_iff _).mpr ⟨f.intertwine, f.mapsTo⟩⟩
  invFun f := ⟨f.val, ((mem_homSpace_iff _).mp f.property).1,
    ((mem_homSpace_iff _).mp f.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem homSpaceEquiv_apply (f : X ⟶ Y) :
    (homSpaceEquiv X Y f).val = f.linear := by rfl

@[simp] theorem homSpaceEquiv_symm_apply (f : homSpace X Y) :
    ((homSpaceEquiv X Y).symm f).linear = f.val := by rfl

instance : Preadditive (RayModule.{u, w} o h q v) where
  homGroup X Y := (homSpaceEquiv X Y).addCommGroup
  add_comp _ _ _ _ _ _ := by exact hom_ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := by exact hom_ext rfl

instance : Linear R (RayModule.{u, w} o h q v) where
  homModule X Y := (homSpaceEquiv X Y).addEquiv.module R
  smul_comp _ _ _ _ _ _ := by exact hom_ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := by exact hom_ext rfl

@[simp] theorem zero_linear : (0 : X ⟶ Y).linear = 0 := by rfl

@[simp] theorem add_linear (f g : X ⟶ Y) : (f + g).linear = f.linear + g.linear := by rfl

@[simp] theorem sub_linear (f g : X ⟶ Y) : (f - g).linear = f.linear - g.linear := by rfl

@[simp] theorem neg_linear (f : X ⟶ Y) : (-f).linear = -f.linear := by rfl

@[simp] theorem smul_linear (r : R) (f : X ⟶ Y) : (r • f).linear = r • f.linear := by rfl

/-- Identify morphisms linearly with the submodule of maps on sections. -/
def homLinearEquiv (X Y : RayModule.{u, w} o h q v) : (X ⟶ Y) ≃ₗ[R] homSpace X Y :=
  (homSpaceEquiv X Y).addEquiv.linearEquiv R

@[simp] theorem homLinearEquiv_apply (f : X ⟶ Y) :
    (homLinearEquiv X Y f).val = f.linear := by rfl

@[simp] theorem homLinearEquiv_symm_apply (f : homSpace X Y) :
    ((homLinearEquiv X Y).symm f).linear = f.val := by rfl

@[simp] theorem linear_eq_zero_iff (f : X ⟶ Y) : f.linear = 0 ↔ f = 0 :=
  ⟨fun h ↦ hom_ext (h.trans zero_linear.symm), fun h ↦ h ▸ zero_linear⟩

@[simp] theorem inv_linear_apply_linear_apply (f : X ⟶ Y) [IsIso f] (x : X.carrier) :
    (inv f).linear (f.linear x) = x := by
  rw [← LinearMap.comp_apply, ← comp_linear, IsIso.hom_inv_id, id_linear, LinearMap.id_apply]

@[simp] theorem linear_apply_inv_linear_apply (f : X ⟶ Y) [IsIso f] (y : Y.carrier) :
    f.linear ((inv f).linear y) = y := by
  rw [← LinearMap.comp_apply, ← comp_linear, IsIso.inv_hom_id, id_linear, LinearMap.id_apply]

/-- A bijection on sections is invertible in the category precisely
when each filtration step maps onto the corresponding step. -/
theorem isIso_iff (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.linear ∧
      ∀ i n, (X.step i n).map f.linear = Y.step i n := by
  constructor
  · intro hf
    refine ⟨⟨Function.LeftInverse.injective (inv_linear_apply_linear_apply f),
      Function.RightInverse.surjective (linear_apply_inv_linear_apply f)⟩, fun i n ↦ ?_⟩
    refine le_antisymm (map_le_iff_le_comap.mpr (f.mapsTo i n)) fun y hy ↦ ?_
    exact ⟨(inv f).linear y, (inv f).mapsTo i n hy, linear_apply_inv_linear_apply f y⟩
  · rintro ⟨hf, hm⟩
    let e := LinearEquiv.ofBijective f.linear hf
    let g : Y ⟶ X :=
      { linear := e.symm.toLinearMap
        intertwine := fun z ↦
          (f.intertwine z).inverse_left e.symm_apply_apply e.apply_symm_apply
        mapsTo := fun i n ↦ by
          rintro y hy
          rw [← hm] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          change e.symm (e x) ∈ X.step i n
          rwa [e.symm_apply_apply] }
    exact ⟨g, hom_ext (LinearMap.ext e.symm_apply_apply),
      hom_ext (LinearMap.ext e.apply_symm_apply)⟩

end QPainleve.IntegralTorus.RayModule
