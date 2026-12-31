/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import QPainleve.Algebra.Module.Filtration.Orbit.Saturation
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import QPainleve.Algebra.QuantumTorus.Oriented.Rational

/-! # Flatness and rational spans for principal parts along rays -/

public section

open Module Function Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M}

/-- A flat initial grade suffices for flat principal parts at every cut.
An absent ray has zero principal parts. Only the data along the chosen
direction enter the hypotheses. -/
theorem flat_quotient_extend_of_rayEquivariant (u : N)
    (hp : ∀ i, v i = u → IsRayEquivariant a u (P i))
    (ha : ∀ i, v i = u → Antitone (P i))
    (he : ∀ i, v i = u → (⨆ n, P i n) = ⊤)
    (hm : ∀ i, v i = u → ∃ d : Dual ℤ N, d u = 1)
    (hf : ∀ i, v i = u → Module.Flat R ((P i 0).Subquotient (P i 1)))
    (r : ℤ) : Module.Flat R (M ⧸ extend v P (fun _ ↦ ⊤) u r) := by
  classical
  by_cases hu : ∃ i, v i = u
  · rw [extend_def, dite_eq_left hu]
    let i := hu.choose
    have hv : v i = u := hu.choose_spec
    have := hf i hv
    refine flat_quotient_of_lattice_shifts (ha i hv) (he i hv) ?_ (hm i hv)
    intro m
    exact (exists_ray_shift (ι := Unit) (v := fun _ ↦ u) (F := fun _ ↦ P i)
      (fun _ ↦ hp i hv) m).imp fun _ h ↦ h.1 ()
  · rw [extend_apply' _ _ _ hu, Pi.top_apply]
    infer_instance

section

open scoped nonZeroDivisors Pointwise
open Multiplicative TauCeti TwistedMonoidAlgebra LaurentPolynomial

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (ha : ∀ i, x (v i) ≠ 0 → Antitone (P i))
    (he : ∀ i, x (v i) ≠ 0 → ∀ j, a (of (ofAdd x)) • P i j = P i (j + x (v i)))
    (hex : ∀ i, x (v i) ≠ 0 → (⨆ j, P i j) = ⊤)
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    {L : Type*} [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsLocalization K[T;T⁻¹]⁰ L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    {V : Submodule L W} {S : Submodule K M}
    (hs : ∀ l, S ∈ (a l).invtSubmodule) (hV : span L (f '' S) = V)

local notation "D" => Submodule.restrictScalars K
  (Submodule.comap f (Submodule.restrictScalars K[T;T⁻¹] V))

include ha he hex hx hs hV in
/-- An invariant submodule lies in the full preimage of its rational span
and has the same principal parts there at every cut along rays moved
by the localizing character. Only the shifts by this character on
these rays are required. -/
theorem le_and_map_mkQ_eq_of_span_image_eq (n : ℤ) :
    S ≤ (D) ∧ ∀ i, x (v i) ≠ 0 → S.map (P i n).mkQ = (D).map (P i n).mkQ := by
  let B : InvariantSubmodule a := ⟨S, hs⟩
  have hd : (D) = (invariantSaturation hx B).val := by
    rw [← hV]
    exact comap_span_image_eq_invariantSaturation hx f L B
  rw [hd]
  refine ⟨(invariantSaturation hx).le_closure B, fun i hi ↦ ?_⟩
  rw [coe_invariantSaturation]
  have ht := map_mkQ_saturation_eq_of_shift (ha i hi) (hex i hi)
    (by rw [hx]; exact he i hi) hi (invariantLaurent hx B) n
  rw [restrictScalars_invariantLaurent] at ht
  exact ht.symm

end

end QPainleve.IntegralTorus
