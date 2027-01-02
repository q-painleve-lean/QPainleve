/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Linear
public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.BaseChange
public import QPainleve.Algebra.Module.Filtration.Diagonal.BaseChange

/-! # Arbitrary scalar extension of ordered ray modules

The flags give finite projectivity for every grade. In particular the
principal parts are flat, so a surjective cut with finite projective kernel
persists under arbitrary base change. Primitivity of the rays is unnecessary.
-/

public noncomputable section

open CategoryTheory Module Submodule TauCeti TensorProduct

namespace QPainleve.IntegralTorus.FlaggedRayModule

universe u w s

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    {r : ι → ℕ} {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    [Finite ι] (S : Type s) [CommRing S] [Algebra R S]
    {X Y : FlaggedRayModule.{u, w} o h q v t d}

local notation "qS" => Units.map (algebraMap R S : R →* S) q
local notation "tS" => fun i j ↦ algebraMap R S (t i j)

/-- Extend the representation and take the images of every step and flag stage.
The same cut still witnesses the finiteness condition. -/
@[expose] def baseChange (X : FlaggedRayModule.{u, w} o h q v t d) :
    FlaggedRayModule.{s, max s w} o h qS v tS d :=
  ofRows (ModuleCat.of S (S ⊗[R] X.underlying.carrier)) (baseChangeAction X.underlying.action S)
    (fun i n ↦ (X.underlying.step i n).baseChange S) (fun i n j ↦ (X.stage i n j).baseChange S)
    (fun i ↦ (X.flag i).baseChange_of_iSup_eq_top S (X.underlying.exhaustive i))
    (fun i ↦ by rw [← baseChange_iSup, X.underlying.exhaustive, baseChange_top]) (by
      obtain ⟨c, hc, hf, hp⟩ := X.underlying.exists_cut
      exact ⟨c, surjective_finite_projective_filtrationDiagonal_baseChange_of_flat S
        (fun i ↦ (X.flag i).flat_quotient (X.underlying.exhaustive i) (c i)) hc⟩)

@[simp] theorem baseChange_carrier (X : FlaggedRayModule.{u, w} o h q v t d) :
    (X.baseChange S).underlying.carrier = ModuleCat.of S (S ⊗[R] X.underlying.carrier) := (rfl)

@[simp] theorem baseChange_action (X : FlaggedRayModule.{u, w} o h q v t d) :
    (X.baseChange S).underlying.action = baseChangeAction X.underlying.action S := (rfl)

@[simp] theorem baseChange_step (X : FlaggedRayModule.{u, w} o h q v t d) (i : ι) (n : ℤ) :
    (X.baseChange S).underlying.step i n = (X.underlying.step i n).baseChange S := (rfl)

@[simp] theorem baseChange_stage (X : FlaggedRayModule.{u, w} o h q v t d) (i : ι) (n : ℤ)
    (j : Fin (r i + 1)) :
    (X.baseChange S).stage i n j = (X.stage i n j).baseChange S := (rfl)

/-- Scalar extension acts on arbitrary filtered intertwiners, including
those that are neither invertible nor strict on steps. -/
@[expose] def baseChangeFunctor : FlaggedRayModule.{u, w} o h q v t d ⥤
    FlaggedRayModule.{s, max s w} o h qS v tS d where
  obj := baseChange S
  map {X Y} f := ⟨{
    linear := f.val.linear.baseChange S
    intertwine := intertwines_baseChangeAction _ S _ _ f.val.intertwine
    mapsTo := fun i n _ hx ↦ baseChange_apply_mem_baseChange (f := f.val.linear)
      (P := X.underlying.step i n) (Q := Y.underlying.step i n)
      (fun _ h ↦ f.val.mapsTo i n h) hx },
    (mem_homSpace_iff _).mpr fun i n j _ hx ↦ baseChange_apply_mem_baseChange (f := f.val.linear)
      (P := X.stage i n j) (Q := Y.stage i n j)
      (fun _ h ↦ (mem_homSpace_iff _).mp f.property i n j h) hx⟩
  map_id _ := hom_ext (RayModule.hom_ext LinearMap.baseChange_id)
  map_comp _ _ := hom_ext (RayModule.hom_ext (LinearMap.baseChange_comp _ _))

local notation "B" => baseChangeFunctor (o := o) (h := h) (q := q) (v := v) (t := t) (d := d) S

@[simp] theorem baseChangeFunctor_obj (X : FlaggedRayModule.{u, w} o h q v t d) :
    (B).obj X = X.baseChange S := rfl

@[simp] theorem baseChangeFunctor_map_linear (f : X ⟶ Y) :
    ((B).map f).val.linear = f.val.linear.baseChange S := rfl

instance : (B).Additive where
  map_add {X Y} {f g} := by
    apply hom_ext
    apply RayModule.hom_ext
    simp only [add_val, RayModule.add_linear, baseChangeFunctor_map_linear,
      LinearMap.baseChange_add]
    rfl

@[simp] theorem baseChangeFunctor_map_smul (a : R) (f : X ⟶ Y) :
    (B).map (a • f) = algebraMap R S a • (B).map f := by
  apply hom_ext
  apply RayModule.hom_ext
  rw [baseChangeFunctor_map_linear, smul_val, RayModule.smul_linear,
    smul_val, RayModule.smul_linear, baseChangeFunctor_map_linear,
    LinearMap.baseChange_smul]
  exact (algebraMap_smul S a (f.val.linear.baseChange S)).symm

end QPainleve.IntegralTorus.FlaggedRayModule
