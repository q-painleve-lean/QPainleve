/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.Algebra.Module.LinearMap.CompHom

/-! # Families of lattices in one module -/

public section

open CategoryTheory Function

universe v u

namespace ModuleCat

variable {ι : Type*} {R : ι → Type u} [∀ i, Ring (R i)] {S : Type u} [Ring S]

/-- Modules on charts embedded in a common module over the overlap ring.
Each image is required to span, with no freeness assumption. -/
structure LatticeFamily (ρ : ∀ i, R i →+* S) where
  /-- The module on the overlap. -/
  overlap : ModuleCat.{v} S
  /-- The module on each chart. -/
  chart : ∀ i, ModuleCat.{v} (R i)
  /-- Restriction to the overlap in the given coordinates. -/
  res : ∀ i, chart i →ₛₗ[ρ i] overlap
  /-- Sections are determined on the overlap. -/
  injective : ∀ i, Injective (res i)
  /-- Each chart separately generates the common module. -/
  span : ∀ i, Submodule.span S (Set.range (res i)) = ⊤

namespace LatticeFamily

variable {ρ : ∀ i, R i →+* S}

/-- A map on the overlap preserving every lattice. -/
structure Hom (M N : LatticeFamily.{v} ρ) where
  /-- The linear map on the overlap. -/
  linear : M.overlap →ₗ[S] N.overlap
  /-- Regularity on each chart. -/
  mapsTo : ∀ i, Set.MapsTo linear (Set.range (M.res i)) (Set.range (N.res i))

instance : Category (LatticeFamily.{v} ρ) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ ↦ Set.mapsTo_id _⟩
  comp f g := ⟨g.linear.comp f.linear, fun i ↦ (g.mapsTo i).comp (f.mapsTo i)⟩

variable {M N P : LatticeFamily.{v} ρ}

/-- A morphism is determined by the map on the overlap. -/
@[ext] theorem hom_ext {f g : M ⟶ N} (h : f.linear = g.linear) : f = g := by
  cases f
  cases g
  congr

@[simp] theorem id_linear (M : LatticeFamily.{v} ρ) : (𝟙 M : Hom M M).linear = LinearMap.id := rfl

@[simp] theorem comp_linear (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g : Hom M P).linear = g.linear.comp f.linear := rfl

/-- Evaluation on the overlap. -/
@[expose, simps] def overlapFunctor (ρ : ∀ i, R i →+* S) :
    LatticeFamily.{v} ρ ⥤ ModuleCat.{v} S where
  obj M := M.overlap
  map f := ofHom f.linear

instance : (overlapFunctor.{v} ρ).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

private theorem exists_chartMap (f : M ⟶ N) (i : ι) :
    ∃ g : M.chart i →ₗ[R i] N.chart i, ∀ x, N.res i (g x) = f.linear (M.res i x) := by
  let := Module.compHom N.overlap (ρ i)
  let r := (N.res i).toLinearMapOfCompHom (fun _ _ ↦ rfl)
  let g := (f.linear.comp (M.res i)).toLinearMapOfCompHom (fun _ _ ↦ rfl)
  have hi : Injective r := by simpa [r] using N.injective i
  have hr (x) : g x ∈ LinearMap.range r := by
    simpa only [g, r, LinearMap.mem_range, LinearMap.coe_toLinearMapOfCompHom,
      LinearMap.comp_apply, Set.mem_range] using f.mapsTo i (Set.mem_range_self x)
  -- The chart rings need not be commutative.
  refine ⟨(LinearEquiv.ofInjective r hi).symm.toLinearMap.comp (g.codRestrict _ hr), fun x ↦ ?_⟩
  have he := LinearEquiv.ofInjective_symm_apply (f := r) (h := hi) (g.codRestrict _ hr x)
  change r _ = g x at he
  rw [show ⇑r = ⇑(N.res i) from LinearMap.coe_toLinearMapOfCompHom _ _,
    show ⇑g = ⇑(f.linear.comp (M.res i)) from LinearMap.coe_toLinearMapOfCompHom _ _] at he
  exact he

/-- The map on a chart determined by the map on the overlap. -/
noncomputable def Hom.chartMap (f : M ⟶ N) (i : ι) : M.chart i →ₗ[R i] N.chart i :=
  (exists_chartMap f i).choose

/-- Restriction intertwines the maps on a chart and the overlap. -/
@[simp] theorem Hom.res_chartMap (f : M ⟶ N) (i : ι) (x : M.chart i) :
    N.res i (f.chartMap i x) = f.linear (M.res i x) :=
  (exists_chartMap f i).choose_spec x

@[simp] theorem id_chartMap (M : LatticeFamily.{v} ρ) (i : ι) :
    (𝟙 M : M ⟶ M).chartMap i = LinearMap.id := by
  ext x
  apply M.injective i
  simp

@[simp] theorem comp_chartMap (f : M ⟶ N) (g : N ⟶ P) (i : ι) :
    (f ≫ g).chartMap i = (g.chartMap i).comp (f.chartMap i) := by
  ext x
  apply P.injective i
  simp

/-- Evaluation on a chart, including the uniquely determined maps. -/
@[expose, simps] noncomputable def chartFunctor (ρ : ∀ i, R i →+* S) (i : ι) :
    LatticeFamily.{v} ρ ⥤ ModuleCat.{v} (R i) where
  obj M := M.chart i
  map f := ofHom (f.chartMap i)
  map_id M := by rw [id_chartMap]; rfl
  map_comp f g := by rw [comp_chartMap]; rfl

/-- An equivalence on the overlap carrying each lattice onto its counterpart
defines an isomorphism of families. -/
def isoMk (e : M.overlap ≃ₗ[S] N.overlap)
    (h : ∀ i, Set.BijOn e (Set.range (M.res i)) (Set.range (N.res i))) : M ≅ N where
  hom := ⟨e, fun i ↦ (h i).mapsTo⟩
  inv := ⟨e.symm, fun i ↦ ((h i).equiv_symm (e := e.toEquiv)).mapsTo⟩
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp] theorem isoMk_hom_linear (e : M.overlap ≃ₗ[S] N.overlap)
    (h : ∀ i, Set.BijOn e (Set.range (M.res i)) (Set.range (N.res i))) :
    (isoMk e h).hom.linear = e.toLinearMap := by rfl

@[simp] theorem isoMk_inv_linear (e : M.overlap ≃ₗ[S] N.overlap)
    (h : ∀ i, Set.BijOn e (Set.range (M.res i)) (Set.range (N.res i))) :
    (isoMk e h).inv.linear = e.symm.toLinearMap := by rfl

/-- An isomorphism on the overlap alone does not detect an isomorphism of
families. One also needs surjectivity on each lattice. -/
theorem isIso_iff (f : M ⟶ N) :
    IsIso f ↔ Bijective f.linear ∧
      ∀ i, Set.SurjOn f.linear (Set.range (M.res i)) (Set.range (N.res i)) := by
  constructor
  · intro h
    have hl : LeftInverse (inv f).linear f.linear := fun x ↦ by
      rw [← LinearMap.comp_apply, ← comp_linear, IsIso.hom_inv_id]
      rfl
    have hr : RightInverse (inv f).linear f.linear := fun x ↦ by
      rw [← LinearMap.comp_apply, ← comp_linear, IsIso.inv_hom_id]
      rfl
    exact ⟨⟨hl.injective, hr.surjective⟩,
      fun i y hy ↦ ⟨_, (inv f).mapsTo i hy, hr y⟩⟩
  · rintro ⟨hb, hs⟩
    let e := isoMk (M := M) (N := N) (LinearEquiv.ofBijective f.linear hb)
      (fun i ↦ ⟨f.mapsTo i, hb.1.injOn, hs i⟩)
    have he : f = e.hom := hom_ext rfl
    rw [he]
    infer_instance

/-- The finite projective condition on the individual lattices. -/
def isFiniteProjective (ρ : ∀ i, R i →+* S) : ObjectProperty (LatticeFamily.{v} ρ) :=
  fun M ↦ ∀ i, Module.Finite (R i) (M.chart i) ∧ Module.Projective (R i) (M.chart i)

/-- The finite projective property can be tested independently on each chart. -/
theorem isFiniteProjective_iff (M : LatticeFamily.{v} ρ) :
    isFiniteProjective ρ M ↔
      ∀ i, Module.Finite (R i) (M.chart i) ∧ Module.Projective (R i) (M.chart i) :=
  Iff.rfl

end LatticeFamily

end ModuleCat
