/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.FieldTheory.RatFunc.Divisor.Orbit
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.LinearAlgebra.CyclicVector

/-!
# Global comparison for the determinant of cyclic iterates

The first `r` iterates of any cyclic vector give a rational frame, hence
a determinant divisor of the same degree as the original frame. For a
simple module every nonzero section gives such a vector.
-/

public section

open scoped RatFunc
open TauCeti TauCeti.AlgebraicGeometry Polynomial Finset Module

namespace QPainleve.ToricQConnection

variable {K ι : Type*} [Field K]

local notation "Pt" => Place K (RatFunc K)
local notation "at₀" => Place.adicOfIrreducible (irreducible_X_sub_C (0 : K))
local notation "at∞" => Place.infty K

variable {V : Type*} [AddCommGroup V] [Module (RatFunc K) V]
  {σ : RatFunc K →+* RatFunc K}

local notation "r" => finrank (RatFunc K) V
local notation "Frame" => Basis (Fin r) (RatFunc K) V

/-- Order of the wedge of the first `r` iterates of `s` in the frame `e P`.
This uses the integer-valued place order, which assigns zero to the zero
function. Cyclicity ensures the determinant is nonzero. -/
noncomputable def cyclicOrderAt (F : V →ₛₗ[σ] V) (s : V) (e : Pt → Frame) (P : Pt) : ℤ :=
  P.ord ((e P).det fun j ↦ F^[j.val] s)

/-- Rewrite the local cyclic order as the order of the determinant of iterates. -/
theorem cyclicOrderAt_def (F : V →ₛₗ[σ] V) (s : V) (e : Pt → Frame) (P : Pt) :
    cyclicOrderAt F s e P = P.ord ((e P).det fun j ↦ F^[j.val] s) := (rfl)

/-- Global divisor estimate in §3.4. The coefficients of `D` are the orders
of a fixed rational frame `b` in the local frames `e P`. A cyclic vector
gives a wedge of the same degree. It suffices to
sum its orders at the endpoints and finitely many disjoint shift translates,
provided the local determinants are regular elsewhere. -/
theorem sum_cyclicOrderAt_le_degree_of_isCyclicVector [Fintype ι]
    (F : V →ₛₗ[σ] V) (s : V) (c : IsCyclicVector (RatFunc K) F.toAddMonoidHom r s)
    (e : Pt → Frame) (b : Frame) (D : Divisor K (RatFunc K))
    (hD : ∀ P : Pt, D.coeff P = P.ord ((e P).det b))
    (q : Kˣ) (hq : ¬ IsOfFinOrder q)
    (t : ι → Kˣ) (ht : ∀ i j, i ≠ j → t i / t j ∉ Subgroup.zpowers q)
    (I : ι → Finset ℤ)
    (hreg : ∀ P : Pt, P ≠ at₀ → P ≠ at∞ →
      (∀ i, ∀ k ∈ I i, P ≠ Place.adicOfIrreducible (irreducible_X_sub_C
        ((t i * q ^ k : Kˣ) : K))) → 0 ≤ cyclicOrderAt F s e P) :
    cyclicOrderAt F s e at₀ + cyclicOrderAt F s e at∞ + ∑ i, ∑ k ∈ I i, cyclicOrderAt F s e
      (Place.adicOfIrreducible (irreducible_X_sub_C ((t i * q ^ k : Kˣ) : K))) ≤
      Divisor.degree D := by
  let f := Units.mk0 _ (b.isUnit_det c.basis).ne_zero
  have he (P : Pt) : cyclicOrderAt F s e P =
      (D + Divisor.principal (IsFunctionField.ratFunc K) f).coeff P := by
    rw [cyclicOrderAt_def, WeilDivisor.coeff_add, hD, Divisor.coeff_principal, Units.val_mk0,
      ← P.ord_mul ((e P).isUnit_det b).ne_zero (b.isUnit_det c.basis).ne_zero,
      Basis.det_mul_det, c.coe_basis_eq_iterate]
    rfl
  simp only [he] at hreg ⊢
  have hd := Divisor.sum_two_ends_orbits_le_degree _ q hq t ht I hreg
  rwa [map_add, Divisor.degree_principal, add_zero] at hd

/-- In a simple module every nonzero section gives the global determinant
estimate at both endpoints and the specified finite orbit segments. -/
theorem sum_cyclicOrderAt_le_degree [Fintype ι]
    (F : V →ₛₗ[σ] V) (hsimple : ∀ W : Submodule (RatFunc K) V,
      Set.MapsTo F W W → W ≠ ⊥ → W = ⊤)
    (s : V) (hs : s ≠ 0) (e : Pt → Frame) (b : Frame) (D : Divisor K (RatFunc K))
    (hD : ∀ P : Pt, D.coeff P = P.ord ((e P).det b))
    (q : Kˣ) (hq : ¬ IsOfFinOrder q)
    (t : ι → Kˣ) (ht : ∀ i j, i ≠ j → t i / t j ∉ Subgroup.zpowers q)
    (I : ι → Finset ℤ)
    (hreg : ∀ P : Pt, P ≠ at₀ → P ≠ at∞ →
      (∀ i, ∀ k ∈ I i, P ≠ Place.adicOfIrreducible (irreducible_X_sub_C
        ((t i * q ^ k : Kˣ) : K))) → 0 ≤ cyclicOrderAt F s e P) :
    cyclicOrderAt F s e at₀ + cyclicOrderAt F s e at∞ + ∑ i, ∑ k ∈ I i, cyclicOrderAt F s e
      (Place.adicOfIrreducible (irreducible_X_sub_C ((t i * q ^ k : Kˣ) : K))) ≤
      Divisor.degree D := by
  exact sum_cyclicOrderAt_le_degree_of_isCyclicVector F s
    (F.isCyclicVector_of_eq_top_of_mapsTo hsimple s hs) e b D hD q hq t ht I hreg

end QPainleve.ToricQConnection
