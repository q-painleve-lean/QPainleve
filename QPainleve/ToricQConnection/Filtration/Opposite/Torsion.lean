/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Polynomial.Laurent.Torsion
public import QPainleve.ToricQConnection.Filtration.Opposite.Orbit
public import QPainleve.LinearAlgebra.Orientation.Primitive
public import QPainleve.Algebra.Module.Filtration.Orbit.LocallyFinite

/-! # Torsion freeness of the vertical intersections -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (hv : Injective v) (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hs : IsIndexStable (fun c ↦ a c) (fun i ↦ P i 0))

local notation "F" => Function.extend v P (fun _ ↦ ⊤)

variable [Finite ι] {x : Dual ℤ N} {w : N}

include hv ha he hs

/-- On every vertical intersection there is no polynomial torsion for
the horizontal monomial. It suffices to have a single proper step on
a nonvertical row. Only the nonvertical rows need to be exhaustive. -/
theorem disjoint_inf_opposite_locallyFiniteSubmodule
    (hw : x w = 1) (hprim : ∀ i, x (v i) = 0 → IsPrimitive (v i))
    (hex : ∀ i, x (v i) ≠ 0 → ⨆ n, P i n = ⊤)
    (hp : ∃ i, x (v i) ≠ 0 ∧ ∃ n, P i n ≠ ⊤) (j : ℤ) :
    Disjoint (F (o.transverse h x) j ⊓ F (-o.transverse h x) (-j))
      (a (of (ofAdd x))).locallyFiniteSubmodule := by
  let u := o.transverse h x
  let m := (-j) • o.intersectionForm w
  have hm : m u = -j := by simp [m, u, hw]
  rw [Submodule.disjoint_def]
  intro z hz ht
  have hu := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).map a
  apply hu.smul_eq_zero.mp
  apply eq_zero_of_mem_opposite hv ha he hs (u := u)
  · have hh := Submodule.smul_mem_pointwise_smul z (a (of (ofAdd m)))
      (F u j ⊓ F (-u) (-j)) hz
    rwa [smul_inf_opposite he, hm, add_neg_cancel, sub_self] at hh
  · intro i hi hi'
    have hne : x (v i) ≠ 0 := fun h0 ↦
      (o.eq_transverse_or_neg_of_apply_eq_zero h hw (hprim i h0) h0).elim hi hi'
    exact (he i).smul_mem_iInf m
      (Module.End.locallyFiniteSubmodule_le_iInf_of_shift (ha i) (hex i hne)
        ((he i).smul_mem_iff x) hne ht)
  · obtain ⟨i, hi, hn⟩ := hp
    exact ⟨i, fun e ↦ hi (by simp [e, u]), fun e ↦ hi (by simp [e, u]), hn⟩

open scoped nonZeroDivisors
open LaurentPolynomial

local notation "u" => o.transverse h x
local notation "H" j => (F u (j) ⊓ F (-u) (-(j)) : Submodule K M)

/-- Rationalization embeds every vertical shoulder, even when it fails
to embed the ambient representation. -/
theorem injOn_inf_opposite [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    (hw : x w = 1) (hprim : ∀ i, x (v i) = 0 → IsPrimitive (v i))
    (hex : ∀ i, x (v i) ≠ 0 → ⨆ n, P i n = ⊤)
    (hp : ∃ i, x (v i) ≠ 0 ∧ ∃ n, P i n ≠ ⊤) (j : ℤ) : Set.InjOn f (H j) := by
  rw [IsLocalizedModule.injOn_iff_disjoint_locallyFiniteSubmodule f (H j), hx]
  exact disjoint_inf_opposite_locallyFiniteSubmodule hv ha he hs hw hprim hex hp j

end QPainleve.IntegralTorus
