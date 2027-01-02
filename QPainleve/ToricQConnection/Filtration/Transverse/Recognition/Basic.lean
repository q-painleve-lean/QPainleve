/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule
public import QPainleve.Algebra.QuantumTorus.Projection.Basic

/-!
# Transverse filtrations on a fixed module of sections

The data to be tested are a pair of operators, two chart images and a cut.
Only two translations per ray are needed. Neither a choice of basis of the
module nor an action of the oriented torus is part of the test.
-/

public noncomputable section

open Module Submodule TauCeti Multiplicative TwistedMonoidAlgebra
open scoped Pointwise

namespace QPainleve.IntegralTorus

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    {B : Operators q (Module.End R M)} {c : ι → ℤ}
    {L : Fin 2 → Set M} {P Q : ι → ℤ → Submodule R M}

/-- A system of integral ray filtrations on a given representation of the
two generators, realizing the prescribed chart images. The functions `b`
and `a` record the degrees of the coordinate and shift, respectively. -/
structure IsTransverseFiltration (B : Operators q (Module.End R M))
    (b a c : ι → ℤ) (L : Fin 2 → Set M) (P : ι → ℤ → Submodule R M) : Prop where
  antitone : ∀ i, Antitone (P i)
  exhaustive : ∀ i, ⨆ n, P i n = ⊤
  coord : ∀ i n, B.X • P i n = P i (n + b i)
  shift : ∀ i n, B.F • P i n = P i (n + a i)
  finite : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1))
  projective : ∀ i, Projective R ((P i 0).Subquotient (P i 1))
  exists_cut : ∃ d, Function.Surjective (filtrationDiagonal P d) ∧
    Module.Finite R (intersectionStep P d) ∧ Projective R (intersectionStep P d)
  chart : ∀ i, L i = if i = 0 then {s | ∀ j, 0 < b j → s ∈ P j (c j)}
    else {s | ∀ j, b j < 0 → s ∈ P j (c j)}

namespace IsTransverseFiltration

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {v : ι → N} {x y : Dual ℤ N}

variable (H : IsTransverseFiltration B (x ∘ v) (y ∘ v) c L P)

include H in
/-- The two shift equations suffice for equivariance under all monomials. -/
theorem equivariant (hy : y (o.transverse h x) = 1) (i : ι) :
    IsRayEquivariant
      ((rayOperatorEquiv o h q ((o.apply_intersectionFormEquiv_symm h x y).trans hy)).symm B)
      (v i) (P i) := by
  rw [isRayEquivariant_iff_forall_smul _ ((o.apply_intersectionFormEquiv_symm h x y).trans hy),
    Equiv.apply_symm_apply, o.intersectionForm_intersectionFormEquiv_symm]
  exact ⟨H.coord i, H.shift i⟩

/-- Recover a ray module on the given carrier. The action is expressed
in the basis dual to the projection and complementary character. -/
@[expose] def rayModule (H : IsTransverseFiltration B (x ∘ v) (y ∘ v) c L P)
    (h : finrank ℤ N = 2) (hy : y (o.transverse h x) = 1) : RayModule o h q v where
  carrier := ModuleCat.of R M
  action := (rayOperatorEquiv o h q ((o.apply_intersectionFormEquiv_symm h x y).trans hy)).symm B
  step := P
  antitone := H.antitone
  exhaustive := H.exhaustive
  equivariant := H.equivariant hy
  finite := H.finite
  projective := H.projective
  exists_cut := H.exists_cut

variable (hy : y (o.transverse h x) = 1)

@[simp] theorem rayModule_carrier :
    (H.rayModule h hy).carrier = ModuleCat.of R M := by rfl

@[simp] theorem rayModule_step :
    (H.rayModule h hy).step = P := by rfl

theorem rayModule_action :
    (H.rayModule h hy).action =
      (rayOperatorEquiv o h q ((o.apply_intersectionFormEquiv_symm h x y).trans hy)).symm B := by
  rfl

/-- The normalized Laurent variable acts on the reconstructed ray module by `B.X`. -/
@[simp↓] theorem rayModule_action_projectionX :
    (H.rayModule h hy).action (o.projectionX h q x) = B.X.val := by
  have hop :=
    (rayOperatorEquiv o h q
      ((o.apply_intersectionFormEquiv_symm h x y).trans hy)).apply_symm_apply B
  have hX := congrArg (fun p : Operators q (Module.End R M) ↦ p.X.val) hop
  rw [o.rayOperatorEquiv_X_eq_map_projectionX] at hX
  exact hX

/-- The complementary monomial acts on the reconstructed ray module by `B.F`. -/
@[simp] theorem rayModule_action_of_ofAdd :
    (H.rayModule h hy).action (of (ofAdd y)) = B.F.val := by
  have hop :=
    (rayOperatorEquiv o h q
      ((o.apply_intersectionFormEquiv_symm h x y).trans hy)).apply_symm_apply B
  have hF := congrArg (fun p : Operators q (Module.End R M) ↦ p.F.val) hop
  rw [rayOperatorEquiv_F, o.intersectionForm_intersectionFormEquiv_symm] at hF
  exact hF

end IsTransverseFiltration

end QPainleve.IntegralTorus
