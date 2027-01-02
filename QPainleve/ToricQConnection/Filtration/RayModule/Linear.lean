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
    Submodule R (X.carrier →ₗ[R] Y.carrier) :=
  (⨅ z, (LinearMap.lcomp R Y.carrier (X.action z)).eqLocus
    (LinearMap.compRight R (Y.action z))) ⊓
  ⨅ i, ⨅ n, (X.step i n).compatibleMaps (Y.step i n)

/-- The intertwining equations and the filtration constraints as an intersection. -/
theorem homSpace_def (X Y : RayModule.{u, w} o h q v) :
    homSpace X Y =
      (⨅ z, (LinearMap.lcomp R Y.carrier (X.action z)).eqLocus
        (LinearMap.compRight R (Y.action z))) ⊓
      ⨅ i, ⨅ n, (X.step i n).compatibleMaps (Y.step i n) := by rfl

@[simp] theorem mem_homSpace_iff (f : X.carrier →ₗ[R] Y.carrier) :
    f ∈ homSpace X Y ↔ (∀ z, Function.Semiconj f (X.action z) (Y.action z)) ∧
      ∀ i n, Set.MapsTo f (X.step i n) (Y.step i n) := by
  simp only [homSpace_def, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.ext_iff, mem_compatibleMaps]
  rfl

private def homSpaceEquiv (X Y : RayModule.{u, w} o h q v) : (X ⟶ Y) ≃ homSpace X Y :=
  (X.homEquiv Y 0).trans (Equiv.subtypeEquivRight fun f ↦ by
    simp only [Pi.zero_apply, zero_add, mem_homSpace_iff])

private theorem homSpaceEquiv_apply (f : X ⟶ Y) :
    (homSpaceEquiv X Y f).val = f.linear :=
  homEquiv_apply 0 f

private theorem homSpaceEquiv_symm_apply (f : homSpace X Y) :
    ((homSpaceEquiv X Y).symm f).linear = f.val :=
  homEquiv_symm_apply 0 _

private theorem add_linear_aux (f g : X ⟶ Y) :
    ((homSpaceEquiv X Y).symm (homSpaceEquiv X Y f + homSpaceEquiv X Y g)).linear =
      f.linear + g.linear := by
  rw [homSpaceEquiv_symm_apply, Submodule.coe_add, homSpaceEquiv_apply, homSpaceEquiv_apply]

@[no_expose] instance : Preadditive (RayModule.{u, w} o h q v) where
  homGroup X Y := (homSpaceEquiv X Y).addCommGroup
  add_comp _ _ _ f g h := by
    apply hom_ext
    exact (congrArg h.linear.comp (add_linear_aux f g)).trans
      ((LinearMap.comp_add _ _ _).trans (add_linear_aux (f ≫ h) (g ≫ h)).symm)
  comp_add _ _ _ f g h := by
    apply hom_ext
    exact (congrArg (fun k ↦ k.comp f.linear) (add_linear_aux g h)).trans
      ((LinearMap.add_comp _ _ _).trans (add_linear_aux (f ≫ g) (f ≫ h)).symm)

@[simp] theorem zero_linear : (0 : X ⟶ Y).linear = 0 :=
  homSpaceEquiv_symm_apply (0 : homSpace X Y)

@[simp] theorem add_linear (f g : X ⟶ Y) : (f + g).linear = f.linear + g.linear :=
  add_linear_aux f g

@[simp] theorem sub_linear (f g : X ⟶ Y) : (f - g).linear = f.linear - g.linear := by
  change ((homSpaceEquiv X Y).symm (homSpaceEquiv X Y f - homSpaceEquiv X Y g)).linear = _
  rw [homSpaceEquiv_symm_apply, Submodule.coe_sub, homSpaceEquiv_apply, homSpaceEquiv_apply]

@[simp] theorem neg_linear (f : X ⟶ Y) : (-f).linear = -f.linear := by
  change ((homSpaceEquiv X Y).symm (-homSpaceEquiv X Y f)).linear = _
  rw [homSpaceEquiv_symm_apply, Submodule.coe_neg, homSpaceEquiv_apply]

private theorem smul_linear_aux (r : R) (f : X ⟶ Y) :
    ((homSpaceEquiv X Y).symm (r • homSpaceEquiv X Y f)).linear = r • f.linear := by
  rw [homSpaceEquiv_symm_apply, Submodule.coe_smul_of_tower, homSpaceEquiv_apply]

@[no_expose] instance : Linear R (RayModule.{u, w} o h q v) where
  homModule X Y := (homSpaceEquiv X Y).addEquiv.module R
  smul_comp _ _ _ r f g := by
    apply hom_ext
    exact (congrArg g.linear.comp (smul_linear_aux r f)).trans
      ((LinearMap.comp_smul _ _ _).trans (smul_linear_aux r (f ≫ g)).symm)
  comp_smul _ _ _ f r g := by
    apply hom_ext
    exact (congrArg (fun k ↦ k.comp f.linear) (smul_linear_aux r g)).trans
      (smul_linear_aux r (f ≫ g)).symm

@[simp] theorem smul_linear (r : R) (f : X ⟶ Y) : (r • f).linear = r • f.linear :=
  smul_linear_aux r f

/-- Identify morphisms linearly with the submodule of maps on sections. -/
def homLinearEquiv (X Y : RayModule.{u, w} o h q v) : (X ⟶ Y) ≃ₗ[R] homSpace X Y :=
  (homSpaceEquiv X Y).addEquiv.linearEquiv R

@[simp] theorem homLinearEquiv_apply (f : X ⟶ Y) :
    (homLinearEquiv X Y f).val = f.linear := homSpaceEquiv_apply f

@[simp] theorem homLinearEquiv_symm_apply (f : homSpace X Y) :
    ((homLinearEquiv X Y).symm f).linear = f.val := homSpaceEquiv_symm_apply f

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
        mapsTo := fun i n ↦ ((map_equiv_eq_iff_mapsTo e _ _).mp (hm i n)).2 }
    exact ⟨g, hom_ext (LinearMap.ext e.symm_apply_apply),
      hom_ext (LinearMap.ext e.apply_symm_apply)⟩

end QPainleve.IntegralTorus.RayModule
