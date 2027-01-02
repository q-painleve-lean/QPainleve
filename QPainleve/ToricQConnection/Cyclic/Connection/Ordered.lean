/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.RayFunctor
public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Basic
import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Ordered

/-! # Fully faithful reconstruction with prescribed boundary data

The last stage specifies the integral row. The other stages define its
ordered refinement, so a morphism of these modules already satisfies
all the conditions for lifting to the two cyclic flags.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.CyclicConnection

universe u v w

variable {R : Type u} [CommRing R]

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
attribute [local instance] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

variable {I : (projectiveLine R).IdealSheafData}
    {ι : Fin 2 → Type w} {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {q : Rˣ} {hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1)}
open Module Module.Basis

section

variable (t : ∀ l : (Σ i, ι i), Fin (r l.1 l.2) → R)
    (d : ∀ l : (Σ i, ι i), Fin (r l.1 l.2) → ℕ)

/-- Boundary values in the negative chart are reciprocal to those
of the ray. Only these values are required to be invertible. -/
def rayParameters : ObjectProperty (CyclicConnection.{u, v, w} q hI m a r) :=
  fun E ↦ ∀ l : (Σ i, ι i), (E.factor l.1 l.2).weight = d l ∧
    (l.1 = 0 → (E.factor l.1 l.2).value = t l) ∧
    (l.1 ≠ 0 → ∀ j, t l j * (E.factor l.1 l.2).value j = 1)

theorem rayParameters_iff (E : CyclicConnection.{u, v, w} q hI m a r) :
    rayParameters (q := q) (hI := hI) (m := m) (a := a) (r := r) t d E ↔
      ∀ l : (Σ i, ι i), (E.factor l.1 l.2).weight = d l ∧
        (l.1 = 0 → (E.factor l.1 l.2).value = t l) ∧
        (l.1 ≠ 0 → ∀ j, t l j * (E.factor l.1 l.2).value j = 1) := by rfl

end

variable [∀ i, Finite (ι i)]
    {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {ρ : (Σ i, ι i) → N}
    (hx : ∀ l, b.repr (ρ l) 0 = m l.1 l.2 * (if l.1 = 0 then (1 : ℤ) else -1))
    (hy : ∀ l, b.repr (ρ l) 1 = a l.1 l.2)

local notation "lastStage" => fun l : (Σ i, ι i) ↦ Fin.last (r (Sigma.fst l) (Sigma.snd l))

variable (t : ∀ l : (Σ i, ι i), Fin (r l.1 l.2) → R)
    (d : ∀ l : (Σ i, ι i), Fin (r l.1 l.2) → ℕ)

local notation "P" => rayParameters (q := q) (hI := hI) (m := m) (a := a) (r := r) t d
local notation "T" => rayFunctor (q := q) (hI := hI) (r := r) h hb hx hy lastStage
local notation "δ(" l ")" => ite (Sigma.fst l = 0) (0 : ℤ)
  (m (Sigma.fst l) (Sigma.snd l) : ℤ)

/-- Recover all the ordered submodules on the torus sections.
The shift by one period at infinity is the same at every flag stage. -/
@[expose] def flaggedRayModule (E : (P).FullSubcategory) :
    FlaggedRayModule.{u, u} o h q ρ t d where
  underlying := (T).obj E.obj
  stage l n j := E.obj.step l.1 l.2 (n + δ(l)) j
  flag l := by
    have hE := (rayParameters_iff t d E.obj).mp E.property l
    rw [← hE.1]
    simp only [step_eq_expansionStep]
    have hf := E.obj.expansion_mem_intertwiners_and_span_eq_top l.1 l.2
    exact (E.obj.factor l.1 l.2).flag.isRayScalarFlag_expansionStep_of_span_range_eq_top
      h hb (l.1 = 0) (by split <;> simp) (hx l) (hy l) hf.1 hf.2 hE.2.1 hE.2.2

@[simp] theorem flaggedRayModule_underlying (E : (P).FullSubcategory) :
    (flaggedRayModule h hb hx hy t d E).underlying = (T).obj E.obj := by rfl

@[simp] theorem flaggedRayModule_stage (E : (P).FullSubcategory)
    (l : Σ i, ι i) (n : ℤ) (j : Fin (r l.1 l.2 + 1)) :
    (flaggedRayModule h hb hx hy t d E).stage l n j =
      E.obj.step l.1 l.2 (n + δ(l)) j := by rfl

/-- Ordered reconstruction on the full subcategory with fixed ranks
and boundary values. -/
@[expose] def flaggedRayFunctor :
    (P).FullSubcategory ⥤ FlaggedRayModule.{u, u} o h q ρ t d where
  obj := flaggedRayModule h hb hx hy t d
  map f := ⟨(T).map f.hom, (FlaggedRayModule.mem_homSpace_iff _).mpr fun l n j ↦
    f.hom.mapsTo_step l.1 l.2 (n + δ(l)) j⟩
  map_id E := FlaggedRayModule.hom_ext ((T).map_id E.obj)
  map_comp f g := FlaggedRayModule.hom_ext ((T).map_comp f.hom g.hom)

local notation "G" => flaggedRayFunctor (q := q) (hI := hI) (r := r) h hb hx hy t d

@[simp] theorem flaggedRayFunctor_obj (E : (P).FullSubcategory) :
    (G).obj E = flaggedRayModule h hb hx hy t d E := by rfl

@[simp] theorem flaggedRayFunctor_map_val {E F : (P).FullSubcategory} (f : E ⟶ F) :
    ((G).map f).val = (T).map f.hom := by rfl

instance : (G).Faithful where
  map_injective hf := ObjectProperty.hom_ext _ ((T).map_injective (congrArg Subtype.val hf))

instance : (G).Full where
  map_surjective {E F} g := by
    have hg := (FlaggedRayModule.mem_homSpace_iff _).mp g.property
    obtain ⟨f, hf, -⟩ := (existsUnique_rayFunctor_map_eq_iff h hb hx hy lastStage
      (E := E.obj) (F := F.obj) g.val (fun i j _ ↦ 0 + δ(⟨i, j⟩))).mpr
        (fun i j l _ ↦ hg ⟨i, j⟩ 0 l)
    exact ⟨ObjectProperty.homMk f, FlaggedRayModule.hom_ext hf⟩

end QPainleve.ToricQConnection.CyclicConnection
