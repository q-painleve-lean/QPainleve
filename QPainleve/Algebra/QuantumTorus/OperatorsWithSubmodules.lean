/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Intertwiner
public import Mathlib.Algebra.Category.ModuleCat.Semi

/-!
# Quantum torus operators with labelled submodules

The submodules are bounds on sections, so neither generator is required
to preserve them. Morphisms intertwine the operators and carry each bound
into the corresponding one. Isomorphisms are detected on the underlying
semimodule together with equality of the images of the bounds.
-/

public section

open CategoryTheory

namespace QPainleve.IntegralTorus

universe u v w

variable {R : Type u} [CommSemiring R]

/-- A quantum torus action together with an indexed family of submodules. -/
structure OperatorsWithSubmodules (q : Rˣ) (ι : Type w) where
  /-- The common module. -/
  carrier : SemimoduleCat.{v} R
  /-- The two generators of the action. -/
  operators : Operators q (Module.End R carrier)
  /-- The bounds indexed by the labels. -/
  bound : ι → Submodule R carrier

namespace OperatorsWithSubmodules

variable {q : Rˣ} {ι : Type w} {X Y Z : OperatorsWithSubmodules.{u, v, w} q ι}

/-- An intertwiner carrying each specified submodule into the corresponding one. -/
@[ext] structure Hom (X Y : OperatorsWithSubmodules.{u, v, w} q ι) where
  /-- The underlying linear map. -/
  linear : X.carrier →ₗ[R] Y.carrier
  intertwine : linear ∈ X.operators.intertwiners Y.operators
  mapsTo : ∀ i, Set.MapsTo linear (X.bound i) (Y.bound i)

instance : Category (OperatorsWithSubmodules.{u, v, w} q ι) where
  Hom := Hom
  id X := ⟨LinearMap.id, (X.operators.mem_intertwiners_iff _ _).mpr
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ ↦ Set.mapsTo_id _⟩
  comp {X Y Z} f g := by
    obtain ⟨hf, hx⟩ := (X.operators.mem_intertwiners_iff _ _).mp f.intertwine
    obtain ⟨hg, hy⟩ := (Y.operators.mem_intertwiners_iff _ _).mp g.intertwine
    exact ⟨g.linear.comp f.linear, (X.operators.mem_intertwiners_iff _ _).mpr
      ⟨hg.comp_left hf, hy.comp_left hx⟩, fun i ↦ (g.mapsTo i).comp (f.mapsTo i)⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.linear = g.linear) : f = g := Hom.ext h

@[simp] theorem id_linear (X : OperatorsWithSubmodules.{u, v, w} q ι) :
    (𝟙 X : X ⟶ X).linear = LinearMap.id := (rfl)

@[simp] theorem comp_linear (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).linear = g.linear.comp f.linear := (rfl)

/-- Forget the operators and bounds. -/
@[expose, simps] def forget : OperatorsWithSubmodules.{u, v, w} q ι ⥤ SemimoduleCat R where
  obj := carrier
  map f := SemimoduleCat.ofHom f.linear

instance : (forget (q := q) (ι := ι)).Faithful where
  map_injective h := hom_ext (congrArg SemimoduleCat.Hom.hom h)

variable (e : X.carrier ≃ₗ[R] Y.carrier)
    (hu : e.toLinearMap ∈ X.operators.intertwiners Y.operators)
    (hb : ∀ i, Set.BijOn e (X.bound i) (Y.bound i))

/-- The isomorphism induced by a linear equivalence intertwining the
operators and taking each bound onto its counterpart. -/
def isoMk : X ≅ Y where
  hom := ⟨e.toLinearMap, hu, fun i ↦ (hb i).mapsTo⟩
  inv := ⟨e.symm.toLinearMap, by
    obtain ⟨hf, hx⟩ := (X.operators.mem_intertwiners_iff _ _).mp hu
    exact (Y.operators.mem_intertwiners_iff _ _).mpr
      ⟨hf.inverse_left e.symm_apply_apply e.apply_symm_apply,
        hx.inverse_left e.symm_apply_apply e.apply_symm_apply⟩,
    fun i ↦ (e.toEquiv.bijOn_symm.mpr (hb i)).mapsTo⟩
  hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply)

@[simp] theorem isoMk_hom_linear : (isoMk e hu hb).hom.linear = e.toLinearMap := by rfl

@[simp] theorem isoMk_inv_linear : (isoMk e hu hb).inv.linear = e.symm.toLinearMap := by rfl

/-- An isomorphism maps each of the specified submodules bijectively
onto the corresponding target submodule. -/
theorem bijOn_hom_linear (φ : X ≅ Y) (i : ι) :
    Set.BijOn φ.hom.linear (X.bound i) (Y.bound i) := by
  have hl := congrArg Hom.linear φ.hom_inv_id
  have hr := congrArg Hom.linear φ.inv_hom_id
  rw [comp_linear, id_linear] at hl
  rw [comp_linear, id_linear] at hr
  have hi : Set.InvOn φ.inv.linear φ.hom.linear (X.bound i) (Y.bound i) :=
    ⟨fun x _ ↦ LinearMap.congr_fun hl x, fun y _ ↦ LinearMap.congr_fun hr y⟩
  exact hi.bijOn (φ.hom.mapsTo i) (φ.inv.mapsTo i)

/-- An intertwiner of the underlying semimodules lifts uniquely to an
isomorphism if and only if it identifies the indexed submodules. -/
theorem existsUnique_iso_hom_linear_eq_iff :
    (∃! φ : X ≅ Y, φ.hom.linear = e.toLinearMap) ↔
      e.toLinearMap ∈ X.operators.intertwiners Y.operators ∧
        ∀ i, Set.BijOn e (X.bound i) (Y.bound i) := by
  constructor
  · rintro ⟨φ, hφ, _⟩
    have hu := φ.hom.intertwine
    have hb := bijOn_hom_linear φ
    rw [hφ] at hu hb
    exact ⟨hu, hb⟩
  · rintro ⟨h, h'⟩
    refine ⟨isoMk e h h', isoMk_hom_linear e h h', fun ψ hψ ↦ ?_⟩
    exact Iso.ext (hom_ext (hψ.trans (isoMk_hom_linear e h h').symm))

end OperatorsWithSubmodules

end QPainleve.IntegralTorus
