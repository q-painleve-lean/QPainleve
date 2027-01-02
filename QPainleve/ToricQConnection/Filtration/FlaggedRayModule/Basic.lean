/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.Linear
public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Flag
import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank.Basic

/-!
# Ordered flags on affine ray modules

A single integral row carries an ordered flag between each pair of
consecutive steps. We fix its successive ranks and boundary scalars,
allowing zero ranks and repeated values. Morphisms are arbitrary
intertwiners of the underlying ray modules preserving the refinements.
No projection, frame or test degree is part of an object.
-/

public noncomputable section

open CategoryTheory Module Submodule TauCeti

namespace QPainleve.IntegralTorus

universe u w

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {R : Type u} [CommRing R]

/-- A ray module with prescribed ordered refinements on all its grades.
The submodules are inverse images of the flag stages on the grades. -/
@[ext] structure FlaggedRayModule (o : Orientation ℤ N (Fin 2)) (h : finrank ℤ N = 2)
    (q : Rˣ) (v : ι → N) {r : ι → ℕ} (t : ∀ i, Fin (r i) → R)
    (d : ∀ i, Fin (r i) → ℕ) where
  /-- The integral filtrations with the ambient torus action. -/
  underlying : RayModule.{u, w} o h q v
  /-- Intermediate submodules between steps `n + 1` and `n`. -/
  stage : ∀ i, ℤ → Fin (r i + 1) → Submodule R underlying.carrier
  flag : ∀ i, IsRayScalarFlag underlying.action (v i) (underlying.step i) (t i) (d i) (stage i)

namespace FlaggedRayModule

variable {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    {r : ι → ℕ} {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {X Y : FlaggedRayModule.{u, w} o h q v t d}

/-- Assemble the object from exhaustive ordered rows and a good cut.
Equivariance, monotonicity and finite projectivity of the integral grades
follow from the flags, including for an empty list of parameters. -/
@[expose] def ofRows (M : ModuleCat.{w} R) (α : OrientedTorus o h q →ₐ[R] Module.End R M)
    (P : ι → ℤ → Submodule R M) (C : ∀ i, ℤ → Fin (r i + 1) → Submodule R M)
    (H : ∀ i, IsRayScalarFlag α (v i) (P i) (t i) (d i) (C i))
    (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hcut : ∃ c, Function.Surjective (filtrationDiagonal P c) ∧
      Module.Finite R (intersectionStep P c) ∧ Projective R (intersectionStep P c)) :
    FlaggedRayModule.{u, w} o h q v t d where
  underlying := {
    carrier := M
    action := α
    step := P
    antitone := fun i ↦ (H i).antitone
    exhaustive := hex
    equivariant := fun i ↦ (H i).row_equivariant
    finite := fun i ↦ ((H i).flag 0).finite_projective_rankAtStalk_endpoints.1
    projective := fun i ↦ ((H i).flag 0).finite_projective_rankAtStalk_endpoints.2.1
    exists_cut := hcut }
  stage := C
  flag := H

section

variable (M : ModuleCat.{w} R) (α : OrientedTorus o h q →ₐ[R] Module.End R M)
    (P : ι → ℤ → Submodule R M) (C : ∀ i, ℤ → Fin (r i + 1) → Submodule R M)
    (H : ∀ i, IsRayScalarFlag α (v i) (P i) (t i) (d i) (C i))
    (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hcut : ∃ c, Function.Surjective (filtrationDiagonal P c) ∧
      Module.Finite R (intersectionStep P c) ∧ Projective R (intersectionStep P c))

@[simp] theorem ofRows_carrier :
    (ofRows M α P C H hex hcut).underlying.carrier = M := (rfl)

@[simp] theorem ofRows_action :
    (ofRows M α P C H hex hcut).underlying.action = α := (rfl)

@[simp] theorem ofRows_step :
    (ofRows M α P C H hex hcut).underlying.step = P := (rfl)

@[simp] theorem ofRows_stage :
    (ofRows M α P C H hex hcut).stage = C := (rfl)

end

/-- The submodule of filtered intertwiners that also preserve each flag stage. -/
def homSpace (X Y : FlaggedRayModule.{u, w} o h q v t d) :
    Submodule R (X.underlying ⟶ Y.underlying) :=
  let f := (X.underlying.homSpace Y.underlying).subtype.comp
    (X.underlying.homLinearEquiv Y.underlying).toLinearMap
  ⨅ i, ⨅ n, ⨅ j, ((X.stage i n j).compatibleMaps (Y.stage i n j)).comap f

/-- The morphism space as the intersection of the stage compatibility subspaces. -/
theorem homSpace_def (X Y : FlaggedRayModule.{u, w} o h q v t d) :
    X.homSpace Y =
      ⨅ i, ⨅ n, ⨅ j, ((X.stage i n j).compatibleMaps (Y.stage i n j)).comap
        ((X.underlying.homSpace Y.underlying).subtype.comp
          (X.underlying.homLinearEquiv Y.underlying).toLinearMap) := by
  rfl

@[simp] theorem mem_homSpace_iff (f : X.underlying ⟶ Y.underlying) :
    f ∈ X.homSpace Y ↔ ∀ i n j, Set.MapsTo f.linear (X.stage i n j) (Y.stage i n j) := by
  simp only [homSpace_def, mem_iInf, mem_comap, mem_compatibleMaps, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, subtype_apply, RayModule.homLinearEquiv_apply]
  rfl

instance : Category (FlaggedRayModule.{u, w} o h q v t d) where
  Hom X Y := X.homSpace Y
  id X := ⟨𝟙 X.underlying, (mem_homSpace_iff _).mpr fun _ _ _ ↦ Set.mapsTo_id _⟩
  comp f g := ⟨f.val ≫ g.val, (mem_homSpace_iff _).mpr fun i n j ↦
    ((mem_homSpace_iff _).mp g.property i n j).comp
      ((mem_homSpace_iff _).mp f.property i n j)⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

@[ext] theorem hom_ext {f g : X ⟶ Y} (e : f.val = g.val) : f = g := Subtype.ext e

@[simp] theorem id_val (X : FlaggedRayModule.{u, w} o h q v t d) :
    (𝟙 X : X ⟶ X).val = 𝟙 X.underlying := by rfl

@[simp] theorem comp_val {Z : FlaggedRayModule.{u, w} o h q v t d} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ≫ g.val := by rfl

/-- Drop the ordered flags while retaining all integral filtration steps. -/
@[expose] def forget : FlaggedRayModule.{u, w} o h q v t d ⥤ RayModule.{u, w} o h q v where
  obj X := X.underlying
  map f := f.val

local notation "U" => forget (o := o) (h := h) (q := q) (v := v) (t := t) (d := d)

@[simp] theorem forget_obj (X : FlaggedRayModule.{u, w} o h q v t d) :
    (U).obj X = X.underlying := by rfl

@[simp] theorem forget_map (f : X ⟶ Y) : (U).map f = f.val := by rfl

instance : (U).Faithful where
  map_injective := hom_ext

/-- If every stage outside `test` is preserved automatically in all degrees,
then preserving the stages selected by `test` at one chosen degree each
suffices on primitive rays. -/
theorem mem_homSpace_iff_forall_imp_mapsTo {test : ∀ i, Fin (r i + 1) → Prop}
    (hv : ∀ i j, test i j → IsPrimitive (v i))
    (f : X.underlying ⟶ Y.underlying)
    (hauto : ∀ i j, ¬ test i j → ∀ n, Set.MapsTo f.linear (X.stage i n j) (Y.stage i n j))
    (k : ∀ i, Fin (r i + 1) → ℤ) :
    f ∈ X.homSpace Y ↔ ∀ i j, test i j →
      Set.MapsTo f.linear (X.stage i (k i j) j) (Y.stage i (k i j) j) := by
  rw [mem_homSpace_iff]
  refine ⟨fun H i j _ ↦ H i _ j, fun H i n j ↦ ?_⟩
  by_cases ht : test i j
  · have hm := (((X.flag i).equivariant j).mapsTo_add_iff ((Y.flag i).equivariant j)
      f.intertwine (hv i j ht) (k i j) (k i j) (n - k i j)).mpr (H i j ht)
    simpa only [add_sub_cancel] using hm
  · exact hauto i j ht n

/-- For rays with interior flag positions, primitivity reduces the test
to one degree per interior position. The two endpoints are already
preserved by every morphism of ray modules. -/
theorem mem_homSpace_iff_mapsTo (hv : ∀ i, 1 < r i → IsPrimitive (v i))
    (f : X.underlying ⟶ Y.underlying) (k : ∀ i, Fin (r i + 1) → ℤ) :
    f ∈ X.homSpace Y ↔ ∀ i j, j ≠ 0 → j ≠ Fin.last (r i) →
      Set.MapsTo f.linear (X.stage i (k i j) j) (Y.stage i (k i j) j) := by
  simpa only [and_imp] using mem_homSpace_iff_forall_imp_mapsTo
    (test := fun i j ↦ j ≠ 0 ∧ j ≠ Fin.last (r i))
    (fun i j ⟨h₀, h₁⟩ ↦ hv i (by
      have hpos := Fin.pos_iff_ne_zero.mpr h₀
      have hlt := Fin.lt_last_iff_ne_last.mpr h₁
      omega))
    f
    (fun i j h n ↦ by
      by_cases h₀ : j = 0
      · rw [h₀, ((X.flag i).flag n).first, ((Y.flag i).flag n).first]
        exact f.mapsTo i _
      · have h₁ : j = Fin.last (r i) := of_not_not fun h₁ ↦ h ⟨h₀, h₁⟩
        rw [h₁, ((X.flag i).flag n).last, ((Y.flag i).flag n).last]
        exact f.mapsTo i _)
    k

end FlaggedRayModule

end QPainleve.IntegralTorus
