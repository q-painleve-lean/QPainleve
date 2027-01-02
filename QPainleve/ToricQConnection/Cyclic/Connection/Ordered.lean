/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Ray.Functor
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
  underlying := E.obj.rayModule h hb hx hy lastStage
  stage l n j := E.obj.step l.1 l.2 (n + δ(l)) j
  flag l := by
    have hE := (rayParameters_iff t d E.obj).mp E.property l
    rw [← hE.1]
    simp only [step_eq_expansionStep]
    have hf := E.obj.expansion_mem_intertwiners_and_span_eq_top l.1 l.2
    exact (E.obj.factor l.1 l.2).flag.isRayScalarFlag_expansionStep_of_span_range_eq_top
      h hb (l.1 = 0) (by split <;> simp) (hx l) (hy l) hf.1 hf.2 hE.2.1 hE.2.2

@[simp] theorem flaggedRayModule_underlying (E : (P).FullSubcategory) :
    (flaggedRayModule h hb hx hy t d E).underlying = E.obj.rayModule h hb hx hy lastStage := by rfl

@[simp] theorem flaggedRayModule_stage (E : (P).FullSubcategory)
    (l : Σ i, ι i) (n : ℤ) (j : Fin (r l.1 l.2 + 1)) :
    (flaggedRayModule h hb hx hy t d E).stage l n j =
      E.obj.step l.1 l.2 (n + δ(l)) j := by rfl

/-- Ordered reconstruction on the full subcategory with fixed ranks
and boundary values. -/
def flaggedRayFunctor :
    (P).FullSubcategory ⥤ FlaggedRayModule.{u, u} o h q ρ t d where
  obj := flaggedRayModule h hb hx hy t d
  map {E F} f :=
    ⟨eqToHom (rayFunctor_obj h hb hx hy lastStage E.obj).symm ≫ (T).map f.hom ≫
      eqToHom (rayFunctor_obj h hb hx hy lastStage F.obj),
      (FlaggedRayModule.mem_homSpace_iff _).mpr fun l n j ↦ by
        erw [rayFunctor_map_linear]
        exact f.hom.mapsTo_step l.1 l.2 (n + δ(l)) j⟩
  map_id E := FlaggedRayModule.hom_ext (by
    change eqToHom (rayFunctor_obj h hb hx hy lastStage E.obj).symm ≫
      (T).map (𝟙 E.obj) ≫ eqToHom (rayFunctor_obj h hb hx hy lastStage E.obj) =
      𝟙 (E.obj.rayModule h hb hx hy lastStage)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl])
  map_comp f g := FlaggedRayModule.hom_ext (by
    change eqToHom (rayFunctor_obj h hb hx hy lastStage _).symm ≫
      (T).map (f.hom ≫ g.hom) ≫ eqToHom (rayFunctor_obj h hb hx hy lastStage _) =
      (eqToHom (rayFunctor_obj h hb hx hy lastStage _).symm ≫ (T).map f.hom ≫
        eqToHom (rayFunctor_obj h hb hx hy lastStage _)) ≫
      (eqToHom (rayFunctor_obj h hb hx hy lastStage _).symm ≫ (T).map g.hom ≫
        eqToHom (rayFunctor_obj h hb hx hy lastStage _))
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp])

local notation "G" => flaggedRayFunctor (q := q) (hI := hI) (r := r) h hb hx hy t d

/-- Forgetting the ordered flags recovers the last-stage ray functor
on the underlying cyclic connections. -/
theorem flaggedRayFunctor_comp_forget :
    (G) ⋙ FlaggedRayModule.forget = (P).ι ⋙ T := by
  refine CategoryTheory.Functor.ext
    (fun E ↦ (rayFunctor_obj h hb hx hy lastStage E.obj).symm) fun E F f ↦ ?_
  rfl

@[simp] theorem flaggedRayFunctor_obj (E : (P).FullSubcategory) :
    (G).obj E = flaggedRayModule h hb hx hy t d E := by rfl

@[simp] theorem flaggedRayFunctor_map_val {E F : (P).FullSubcategory} (f : E ⟶ F) :
    ((G).map f).val =
      eqToHom (by rw [flaggedRayFunctor_obj, flaggedRayModule_underlying, rayFunctor_obj]) ≫
        (T).map f.hom ≫
      eqToHom (by rw [flaggedRayFunctor_obj, flaggedRayModule_underlying, rayFunctor_obj]) := by
  rfl

instance : (G).Faithful := by
  have hcomp : ((G) ⋙ FlaggedRayModule.forget).Faithful := by
    rw [flaggedRayFunctor_comp_forget]
    infer_instance
  exact Functor.Faithful.of_comp G FlaggedRayModule.forget

instance : (G).Full where
  map_surjective {E F} g := by
    let g₀ : flaggedRayModule h hb hx hy t d E ⟶ flaggedRayModule h hb hx hy t d F :=
      eqToHom (flaggedRayFunctor_obj h hb hx hy t d E).symm ≫ g ≫
        eqToHom (flaggedRayFunctor_obj h hb hx hy t d F)
    have hg := (FlaggedRayModule.mem_homSpace_iff _).mp g₀.property
    let u₀ : E.obj.rayModule h hb hx hy lastStage ⟶ F.obj.rayModule h hb hx hy lastStage := g₀.val
    let g₁ : (T).obj E.obj ⟶ (T).obj F.obj :=
      eqToHom (rayFunctor_obj h hb hx hy lastStage E.obj) ≫ u₀ ≫
        eqToHom (rayFunctor_obj h hb hx hy lastStage F.obj).symm
    have hg₁ : eqToHom (rayFunctor_obj h hb hx hy lastStage E.obj).symm ≫ g₁ ≫
        eqToHom (rayFunctor_obj h hb hx hy lastStage F.obj) = u₀ := by
      simp only [g₁, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id]
    obtain ⟨f, hf, -⟩ := (existsUnique_rayFunctor_map_eq_iff h hb hx hy lastStage
      (E := E.obj) (F := F.obj) g₁ (fun i j _ ↦ 0 + δ(⟨i, j⟩))).mpr (fun i j l _ ↦ by
        rw [hg₁]
        exact hg ⟨i, j⟩ 0 l)
    refine ⟨ObjectProperty.homMk f, FlaggedRayModule.hom_ext ?_⟩
    have hval := flaggedRayFunctor_map_val h hb hx hy t d (ObjectProperty.homMk f)
    rw [ObjectProperty.homMk_hom, hf] at hval
    refine hval.trans ?_
    change eqToHom (rayFunctor_obj h hb hx hy lastStage E.obj).symm ≫ g₁ ≫
      eqToHom (rayFunctor_obj h hb hx hy lastStage F.obj) = g.val
    rw [hg₁]
    change (eqToHom (flaggedRayFunctor_obj h hb hx hy t d E).symm ≫ g ≫
      eqToHom (flaggedRayFunctor_obj h hb hx hy t d F)).val = g.val
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

end QPainleve.ToricQConnection.CyclicConnection
