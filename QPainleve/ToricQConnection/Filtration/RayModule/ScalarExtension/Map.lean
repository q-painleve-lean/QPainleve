/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.ScalarExtension.Lift
public import QPainleve.ToricQConnection.Filtration.RayModule.Linear
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # Transport of morphisms to arbitrary realizations of scalar extensions -/

public noncomputable section

open CategoryTheory Module Submodule TauCeti Function

namespace QPainleve.IntegralTorus.RayModule

universe u w s t

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {S : Type s} [CommRing S] [Algebra R S]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {q' : Sˣ} {v : ι → L}
    {X : RayModule.{u, w} o h q v} {Y : RayModule.{s, t} o h q' v}
    [Module R Y.carrier] [IsScalarTower R S Y.carrier]
    {f : X.carrier →ₗ[R] Y.carrier}
    {X' X'' : RayModule.{u, w} o h q v} {Y' Y'' : RayModule.{s, t} o h q' v}
    [Module R Y'.carrier] [IsScalarTower R S Y'.carrier]
    [Module R Y''.carrier] [IsScalarTower R S Y''.carrier]
    {f' : X'.carrier →ₗ[R] Y'.carrier} {f'' : X''.carrier →ₗ[R] Y''.carrier}

namespace IsScalarExtension

variable (hf : IsScalarExtension X Y f) (hf' : IsScalarExtension X' Y' f')
    (hf'' : IsScalarExtension X'' Y'' f'')

/-- Extend a morphism between two objects to chosen realizations. -/
def map (a : X ⟶ X') : Y ⟶ Y' :=
  hf.lift (f'.comp a.linear) (fun m ↦ (hf'.intertwine m).comp_left (a.intertwine _))
    (fun i n ↦ (hf'.mapsTo i n).comp (a.mapsTo i n))

@[simp] theorem map_linear_apply (a : X ⟶ X') (x : X.carrier) :
    (hf.map hf' a).linear (f x) = f' (a.linear x) := by
  rw [map, lift_linear_apply, LinearMap.comp_apply]

@[simp] theorem map_id : hf.map hf (𝟙 X) = 𝟙 Y := by
  apply hf.hom_ext
  simp

theorem map_comp (a : X ⟶ X') (b : X' ⟶ X'') :
    hf.map hf'' (a ≫ b) = hf.map hf' a ≫ hf'.map hf'' b := by
  apply hf.hom_ext
  simp

@[simp] theorem map_zero : hf.map hf' 0 = 0 := by
  apply hf.hom_ext
  simp

@[simp] theorem map_add (a b : X ⟶ X') :
    hf.map hf' (a + b) = hf.map hf' a + hf.map hf' b := by
  apply hf.hom_ext
  simp

@[simp] theorem map_smul (r : R) (a : X ⟶ X') :
    hf.map hf' (r • a) = algebraMap R S r • hf.map hf' a := by
  apply hf.hom_ext
  simp [IsScalarTower.algebraMap_smul S]

/-- Transport an isomorphism between two objects to chosen realizations. -/
def mapIso (e : X ≅ X') : Y ≅ Y' where
  hom := hf.map hf' e.hom
  inv := hf'.map hf e.inv
  hom_inv_id := by rw [← map_comp, e.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, e.inv_hom_id, map_id]

@[simp] theorem mapIso_hom (e : X ≅ X') : (hf.mapIso hf' e).hom = hf.map hf' e.hom := by rfl

@[simp] theorem mapIso_inv (e : X ≅ X') : (hf.mapIso hf' e).inv = hf'.map hf e.inv := by rfl

instance isIso_map (a : X ⟶ X') [IsIso a] : IsIso (hf.map hf' a) :=
  (hf.mapIso hf' (asIso a)).isIso_hom

section

/-- Comparison of two realizations, normalized on the original sections. -/
def iso {g : X.carrier →ₗ[R] Y'.carrier} (hg : IsScalarExtension X Y' g) : Y ≅ Y' where
  hom := hf.map hg (𝟙 X)
  inv := hg.map hf (𝟙 X)
  hom_inv_id := by rw [← map_comp, Category.id_comp, map_id]
  inv_hom_id := by rw [← map_comp, Category.id_comp, map_id]

variable {g : X.carrier →ₗ[R] Y'.carrier} {k : X.carrier →ₗ[R] Y''.carrier}
    (hg : IsScalarExtension X Y' g) (hk : IsScalarExtension X Y'' k)

theorem iso_hom : (hf.iso hg).hom = hf.map hg (𝟙 X) := by rfl

theorem iso_inv : (hf.iso hg).inv = hg.map hf (𝟙 X) := by rfl

@[simp] theorem iso_hom_linear_apply (x : X.carrier) :
    (hf.iso hg).hom.linear (f x) = g x := by simp [iso_hom]

@[simp] theorem iso_inv_linear_apply (x : X.carrier) :
    (hf.iso hg).inv.linear (g x) = f x := by simp [iso_inv]

/-- The comparison is the only isomorphism identifying the two structure maps. -/
theorem eq_iso_iff (e : Y ≅ Y') : e = hf.iso hg ↔ ∀ x, e.hom.linear (f x) = g x := by
  refine ⟨fun h x ↦ h ▸ ?_, fun h ↦ Iso.ext (hf.hom_ext ?_)⟩
  · exact iso_hom_linear_apply hf hg x
  · simpa only [iso_hom_linear_apply] using h

@[simp] theorem iso_refl : hf.iso hf = Iso.refl Y := by
  apply Iso.ext
  rw [iso_hom, map_id, Iso.refl_hom]

@[simp] theorem iso_symm : (hf.iso hg).symm = hg.iso hf := by
  apply Iso.ext
  rw [Iso.symm_hom, iso_inv, iso_hom]

/-- The canonical comparisons satisfy the cocycle identity. -/
@[simp] theorem iso_trans : hf.iso hg ≪≫ hg.iso hk = hf.iso hk := by
  apply Iso.ext
  rw [Iso.trans_hom, iso_hom, iso_hom, iso_hom, ← map_comp, Category.id_comp]

end

/-- Transporting a morphism commutes with changing either realization. -/
@[reassoc] theorem iso_hom_naturality {Y₂ Z : RayModule.{s, t} o h q' v}
    [Module R Y₂.carrier] [IsScalarTower R S Y₂.carrier]
    [Module R Z.carrier] [IsScalarTower R S Z.carrier]
    {g : X.carrier →ₗ[R] Y₂.carrier} {l : X'.carrier →ₗ[R] Z.carrier}
    (hg : IsScalarExtension X Y₂ g) (hl : IsScalarExtension X' Z l) (a : X ⟶ X') :
    (hf.iso hg).hom ≫ hg.map hl a = hf.map hf' a ≫ (hf'.iso hl).hom := by
  rw [iso_hom, iso_hom, ← map_comp, ← map_comp, Category.id_comp, Category.comp_id]

private theorem map_linear_comp_equiv (a : X ⟶ X') :
    (hf.map hf' a).linear.comp hf.isBaseChange.equiv.toLinearMap =
      hf'.isBaseChange.equiv.toLinearMap.comp (a.linear.baseChange S) := by
  apply (TensorProduct.isBaseChange R X.carrier S).algHom_ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply,
    IsBaseChange.equiv_tmul, one_smul, map_linear_apply, LinearMap.baseChange_tmul]

/-- Over a faithfully flat coefficient extension, transporting morphisms
to any realizations is injective. -/
theorem map_injective [Module.FaithfullyFlat R S] : Function.Injective (hf.map hf') := by
  intro a b h
  apply RayModule.hom_ext
  apply LinearMap.baseChange_injective (A := S)
  refine LinearMap.ext fun y ↦ hf'.isBaseChange.equiv.injective ?_
  have ha := LinearMap.congr_fun (hf.map_linear_comp_equiv hf' a) y
  have hb := LinearMap.congr_fun (hf.map_linear_comp_equiv hf' b) y
  exact ha.symm.trans ((by rw [h] : ((hf.map hf' a).linear ∘ₗ _) y = _).trans hb)

/-- Over a faithfully flat coefficient extension, a morphism is an
isomorphism precisely when its transport to any realizations is. -/
theorem isIso_map_iff [Module.FaithfullyFlat R S] (a : X ⟶ X') :
    IsIso (hf.map hf' a) ↔ IsIso a := by
  refine ⟨fun ha ↦ ?_, fun _ ↦ inferInstance⟩
  have hlin := hf.map_linear_comp_equiv hf' a
  have ⟨hbij, hstep⟩ := (isIso_iff (hf.map hf' a)).mp ha
  refine (isIso_iff a).mpr ⟨?_, fun i n ↦ ?_⟩
  · have hbc : Function.Bijective (a.linear.baseChange S) := by
      refine (hf'.isBaseChange.equiv.bijective.of_comp_iff' _).mp ?_
      change Function.Bijective (hf'.isBaseChange.equiv.toLinearMap.comp (a.linear.baseChange S))
      rw [← hlin]
      exact hbij.comp hf.isBaseChange.equiv.bijective
    rwa [LinearMap.baseChange_bijective_iff] at hbc
  · apply Submodule.baseChange_injective (A := S)
    apply Submodule.map_injective_of_injective hf'.isBaseChange.equiv.injective
    rw [Submodule.baseChange_map, ← Submodule.map_comp, ← hlin, Submodule.map_comp,
      ← hf.isBaseChange.span_image_eq_map_baseChange, ← hf.step_eq,
      ← hf'.isBaseChange.span_image_eq_map_baseChange, ← hf'.step_eq]
    exact hstep i n

variable {T : Type*} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {q'' : Tˣ} {Z Z' : RayModule o h q'' v}
    [Module R Z.carrier] [Module S Z.carrier] [IsScalarTower R S Z.carrier]
    [IsScalarTower R T Z.carrier] [IsScalarTower S T Z.carrier]
    [Module R Z'.carrier] [Module S Z'.carrier] [IsScalarTower R S Z'.carrier]
    [IsScalarTower R T Z'.carrier] [IsScalarTower S T Z'.carrier]
    {u : Y.carrier →ₗ[S] Z.carrier} {u' : Y'.carrier →ₗ[S] Z'.carrier}

/-- In a tower, transporting a morphism in two stages gives exactly
the transport for the composite structure maps. -/
theorem map_map (hu : IsScalarExtension Y Z u) (hu' : IsScalarExtension Y' Z' u')
    (a : X ⟶ X') :
    hu.map hu' (hf.map hf' a) = (hf.comp_iff.mpr hu).map (hf'.comp_iff.mpr hu') a := by
  apply (hf.comp_iff.mpr hu).hom_ext
  intro x
  rw [map_linear_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, map_linear_apply,
    map_linear_apply]

end IsScalarExtension

end QPainleve.IntegralTorus.RayModule
