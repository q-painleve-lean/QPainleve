/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Gluing.Universal
public import QPainleve.Algebra.QuantumTorus.Intertwiner.Basic

/-! # Restriction of intertwiners to the zeroth vertex -/

public noncomputable section

open Module QPainleve.DirectSum QPainleve.DirectSum.Gluing
open QPainleve QPainleve.IntegralTorus

namespace LinearMap

variable {R H K M : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H]
    [AddCommMonoid K] [Module R K] [AddCommMonoid M] [Module R M]

/-- Compatibility with the coordinate and with the two arrows of a single valley. -/
def compatibleVertexMaps (l r : K →ₗ[R] H) (U : End R H) (X F : End R M) :
    Submodule R (H →ₗ[R] M) :=
  (LinearMap.lcomp R M U).eqLocus (LinearMap.compRight R X) ⊓
    (LinearMap.lcomp R M l).eqLocus ((LinearMap.compRight R F).comp (LinearMap.lcomp R M r))

theorem compatibleVertexMaps_def (l r : K →ₗ[R] H) (U : End R H) (X F : End R M) :
    compatibleVertexMaps l r U X F =
      (LinearMap.lcomp R M U).eqLocus (LinearMap.compRight R X) ⊓
        (LinearMap.lcomp R M l).eqLocus ((LinearMap.compRight R F).comp (LinearMap.lcomp R M r)) :=
  (rfl)

theorem mem_compatibleVertexMaps_iff (l r : K →ₗ[R] H) (U : End R H) (X F : End R M)
    (f : H →ₗ[R] M) :
    f ∈ compatibleVertexMaps l r U X F ↔ Function.Semiconj f U X ∧ ∀ x, f (l x) = F (f (r x)) := by
  simp only [compatibleVertexMaps_def, Submodule.mem_inf, LinearMap.mem_eqLocus, LinearMap.ext_iff]
  rfl

end LinearMap

namespace Units

open LinearMap (compatibleVertexMaps mem_compatibleVertexMaps_iff)

variable {R H K : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [AddCommGroup K] [Module R K] (q : Rˣ) (l r : K →ₗ[R] H)

local notation "V" => (fun _ : ℤ ↦ H)
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "W" => Gluing V id (· + 1) L D
local notation "ι" => vertex V id (· + 1) L D

variable (U : (End R H)ˣ) {B : (End R K)ˣ}
    (hu : ∀ x, U.val (l x) = l (B.val x))
    (hv : ∀ x, U.val (r x) = (q : R) • r (B.val x))
    {M : Type*} [AddCommGroup M] [Module R M] (T : Operators q (End R M))

local notation "p" => gluingOperators q l r U hu hv

local notation "A" => Operators.intertwiners (p) T
local notation "C" => compatibleVertexMaps l r U.val T.X.val T.F.val

private theorem restrict_mem (g : A) : g.val.comp (ι 0) ∈ C := by
  obtain ⟨hF, hX⟩ := ((p).mem_intertwiners_iff T g.val).mp g.property
  rw [mem_compatibleVertexMaps_iff]
  constructor
  · intro x
    have e := hX (ι 0 x)
    simpa only [LinearMap.comp_apply, gluingOperators_X_vertex, neg_zero, zpow_zero,
      Units.val_one, one_smul] using e
  · intro y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hF (ι 0 (r y)), gluingOperators_F_vertex]
    exact congrArg g.val (vertex_left_eq_vertex_right V id (· + 1) L D 0 y)

/-- Evaluation at the zeroth vertex identifies the entire module of quantum
torus intertwiners with the space defined by the two compatibility equations. -/
def gluingIntertwinerEquiv : (A) ≃ₗ[R] (C) :=
  LinearEquiv.ofBijective
    (((LinearMap.lcomp R M (ι 0)).domRestrict (A)).codRestrict (C)
      (restrict_mem q l r U hu hv T)) (by
        rw [Function.bijective_iff_existsUnique]
        intro f
        obtain ⟨hx, hf⟩ := (mem_compatibleVertexMaps_iff _ _ _ _ _ _).mp f.property
        obtain ⟨g, ⟨h₀, hF, hX⟩, hg⟩ :=
          existsUnique_semiconj_gluingOperators q l r U hu hv T f.val hx hf
        refine ⟨⟨g, ((p).mem_intertwiners_iff T g).mpr ⟨hF, hX⟩⟩,
          Subtype.ext (LinearMap.ext h₀), ?_⟩
        intro u e
        refine Subtype.ext (hg u.val ⟨fun x ↦ ?_, ((p).mem_intertwiners_iff T _).mp u.property⟩)
        exact DFunLike.congr_fun (congrArg Subtype.val e) x)

local notation "E" => gluingIntertwinerEquiv q l r U hu hv T

@[simp↓] theorem gluingIntertwinerEquiv_apply (g : A) (x : H) :
    (E g).val x = g.val (ι 0 x) := by rfl

@[simp↓] theorem gluingIntertwinerEquiv_symm_vertex (f : C) (i : ℤ) (x : H) :
    ((E).symm f).val (ι i x) = (T.F ^ i).val (f.val x) := by
  let g := (E).symm f
  have hg := (((p).mem_intertwiners_iff T g.val).mp g.property).1
  rw [gluingOperators_F_val] at hg
  have e := apply_vertex_of_semiconj_translate (1 : ℤ) l r 1 T.F (g := g.val) hg i 0 x
  rw [zsmul_eq_mul, mul_one, Int.cast_id, add_zero, ← gluingIntertwinerEquiv_apply] at e
  dsimp only [g] at e
  rw [LinearEquiv.apply_symm_apply] at e
  exact e

end Units
