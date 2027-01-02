/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Automorphism
public import QPainleve.ToricQConnection.Cyclic.Step.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Kernel.Image
import QPainleve.Algebra.Group.Action.Pow

/-! # Intersections and quotients of cyclic filtrations -/

public section

open scoped Pointwise
open Submodule LinearMap

namespace QPainleve.ToricQConnection.HasCyclicStep

variable {R S M : Type*} [Ring R] [Ring S] [SMul R S] [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M]
    {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ} {P : Submodule R M}
    (c : HasCyclicStep z F m a u v P) (V : Submodule S M)
    (hz : z • V.restrictScalars R = V.restrictScalars R)
    (hf : F • V.restrictScalars R = V.restrictScalars R)

include hz hf

include c in
/-- The filtration on the generic subspace obeys the original cyclic relations. -/
theorem inf_restrictScalars :
    HasCyclicStep z F m a u v (P ⊓ V.restrictScalars R) := by
  have H := c.inf_ker (f := V.mkQ.restrictScalars R) (z' := V.quotientAut R ⟨z, hz⟩)
    (F' := V.quotientAut R ⟨F, hf⟩) (fun x ↦ (V.quotientAut_mk (R := R) ⟨z, hz⟩ x).symm)
    (fun x ↦ (V.quotientAut_mk (R := R) ⟨F, hf⟩ x).symm)
  rwa [ker_restrictScalars, ker_mkQ] at H

include c in
/-- The image in the quotient obeys the same cyclic relations for its
induced generators. -/
theorem map_mkQ :
    HasCyclicStep (V.quotientAut R ⟨z, hz⟩) (V.quotientAut R ⟨F, hf⟩) m a u v
      (P.map (V.mkQ.restrictScalars R)) :=
  c.map (fun x ↦ (V.quotientAut_mk (R := R) ⟨z, hz⟩ x).symm)
    (fun x ↦ (V.quotientAut_mk (R := R) ⟨F, hf⟩ x).symm)

/-- The quotient map intertwines every translate, including negative steps. -/
theorem mkQ_parameter (u v n : ℤ) (x : M) :
    V.mkQ ((z ^ u * F ^ v) ^ n • x) =
      (V.quotientAut R ⟨z, hz⟩ ^ u * V.quotientAut R ⟨F, hf⟩ ^ v) ^ n • V.mkQ x :=
  TauCeti.apply_zpow_smul (f := V.mkQ) (MulAction.apply_ordered_smul
    (z := z) (F := F) (z' := V.quotientAut R ⟨z, hz⟩) (F' := V.quotientAut R ⟨F, hf⟩)
    (fun x ↦ (V.quotientAut_mk (R := R) ⟨z, hz⟩ x).symm)
    (fun x ↦ (V.quotientAut_mk (R := R) ⟨F, hf⟩ x).symm)
    u v) n x

/-- Intersection with the invariant subspace commutes with every translate. -/
theorem parameter_inf (P : Submodule R M) (u v n : ℤ) :
    (z ^ u * F ^ v) ^ n • (P ⊓ V.restrictScalars R) =
      (z ^ u * F ^ v) ^ n • P ⊓ V.restrictScalars R := by
  have H := LinearMap.smul_inf_ker_of_intertwines (f := V.mkQ.restrictScalars R)
    (mkQ_parameter V hz hf u v n)
    (fun _ ↦ (smul_eq_zero_iff_eq _).mp) P
  rwa [ker_restrictScalars, ker_mkQ] at H

/-- Projection to the quotient commutes with every translate. -/
theorem parameter_map (P : Submodule R M) (u v n : ℤ) :
    (V.quotientAut R ⟨z, hz⟩ ^ u * V.quotientAut R ⟨F, hf⟩ ^ v) ^ n •
      P.map (V.mkQ.restrictScalars R) =
    ((z ^ u * F ^ v) ^ n • P).map (V.mkQ.restrictScalars R) :=
  smul_map_restrictScalars_of_forall (V.mkQ.restrictScalars R) _ _
    (fun x ↦ (mkQ_parameter V hz hf u v n x).symm) P

include c in
/-- Each cyclic interval gives a short exact sequence from the interval of
the intersection lattice to the original interval and on to that of the
quotient lattice. The maps are induced by inclusion and projection. -/
theorem shortExact_interval {i j : ℤ} (h : i ≤ j) :
    let T := z ^ u * F ^ v
    let T' := V.quotientAut R ⟨z, hz⟩ ^ u * V.quotientAut R ⟨F, hf⟩ ^ v
    let f := V.mkQ.restrictScalars R
    let U := P ⊓ V.restrictScalars R
    let ι := Subquotient.map (p := T ^ i • U) (q := T ^ j • U)
      (p' := T ^ i • P) (q' := T ^ j • P) LinearMap.id
      (smul_mono_right _ inf_le_left) (smul_mono_right _ inf_le_left)
    let π := Subquotient.map (p := T ^ i • P) (q := T ^ j • P)
      (p' := T' ^ i • P.map f) (q' := T' ^ j • P.map f) f
      (map_le_iff_le_comap.mp (parameter_map V hz hf P u v i).symm.le)
      (map_le_iff_le_comap.mp (parameter_map V hz hf P u v j).symm.le)
    Function.Exact ι π ∧ Function.Injective ι ∧ Function.Surjective π := by
  have hi (n : ℤ) :
      (z ^ u * F ^ v) ^ n • (P ⊓ V.restrictScalars R) =
        (z ^ u * F ^ v) ^ n • P ⊓ ker (V.mkQ.restrictScalars R) := by
    rw [ker_restrictScalars, ker_mkQ, parameter_inf V hz hf]
  have transport (f : M →ₗ[R] M ⧸ V) {P Q : Submodule R M}
      {I J : Submodule R M} {C D : Submodule R (M ⧸ V)}
      (h : Q ≤ P) (hi : I = P ⊓ ker f) (hj : J = Q ⊓ ker f)
      (hc : C = P.map f) (hd : D = Q.map f) :
      let ι := Subquotient.map (p := I) (q := J) (p' := P) (q' := Q)
        LinearMap.id (hi.le.trans inf_le_left) (hj.le.trans inf_le_left)
      let π := Subquotient.map (p := P) (q := Q) (p' := C) (q' := D)
        f (map_le_iff_le_comap.mp hc.symm.le) (map_le_iff_le_comap.mp hd.symm.le)
      Function.Exact ι π ∧ Function.Injective ι ∧ Function.Surjective π := by
    subst I J C D
    exact Subquotient.shortExact_inf_ker_map f h
  exact transport (V.mkQ.restrictScalars R)
    (c.antitone h) (hi i) (hi j)
    (parameter_map V hz hf P u v i) (parameter_map V hz hf P u v j)

end QPainleve.ToricQConnection.HasCyclicStep
