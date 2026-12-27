/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.LinearAlgebra.CyclicVector

/-!
# Global comparison for the determinant of cyclic iterates

For a nonzero section of a simple rational difference module the first `r`
iterates form a basis. Local determinants then define a divisor of the same
degree as the determinant bundle. On the rational line the two endpoints and
any finite collection of disjoint orbit segments all have residue degree one.
Regularity elsewhere lets us discard the remaining terms, with their full
residue degrees, even over a field that is not algebraically closed.
-/

public section

open scoped RatFunc
open TauCeti TauCeti.AlgebraicGeometry Polynomial Finset Module

namespace QPainleve.ToricQConnection

variable {K ι : Type*} [Field K]

local notation "Pt" => Place K (RatFunc K)
local notation "at₀" => Place.adicOfIrreducible (irreducible_X_sub_C (0 : K))
local notation "at∞" => Place.infty K

private theorem sum_coeff_le_degree (D : Divisor K (RatFunc K)) (s : Finset Pt)
    (h : ∀ P ∈ s, P.degree = 1) (hout : ∀ P ∉ s, 0 ≤ D.coeff P) :
    ∑ P ∈ s, D.coeff P ≤ Divisor.degree D := by
  classical
  calc
    _ = ∑ P ∈ s, D P * (P.degree : ℤ) := sum_congr rfl fun P hP ↦ by
      rw [h P hP, Nat.cast_one, mul_one]
      rfl
    _ ≤ ∑ P ∈ s ∪ D.support, D P * (P.degree : ℤ) :=
      sum_le_sum_of_subset_of_nonneg subset_union_left fun P _ hP ↦
        mul_nonneg (hout P hP) (Int.natCast_nonneg _)
    _ = Divisor.degree D := by
      rw [Divisor.degree_eq_sum_support]
      symm
      exact sum_subset subset_union_right fun P _ hP ↦ by
        rw [Finsupp.notMem_support_iff.mp hP, zero_mul]

private theorem sum_two_ends_orbits_le_degree [Fintype ι]
    (D : Divisor K (RatFunc K)) (q : Kˣ) (hq : ¬ IsOfFinOrder q)
    (t : ι → Kˣ) (ht : ∀ i j, i ≠ j → t i / t j ∉ Subgroup.zpowers q)
    (I : ι → Finset ℤ)
    (hout : ∀ P : Pt, P ≠ at₀ → P ≠ at∞ →
      (∀ i, ∀ k ∈ I i, P ≠ Place.adicOfIrreducible (irreducible_X_sub_C
        ((t i * q ^ k : Kˣ) : K))) → 0 ≤ D.coeff P) :
    D.coeff at₀ + D.coeff at∞ + ∑ i, ∑ k ∈ I i, D.coeff
      (Place.adicOfIrreducible (irreducible_X_sub_C ((t i * q ^ k : Kˣ) : K))) ≤
      Divisor.degree D := by
  classical
  let C (x : Σ _ : ι, ℤ) : Pt :=
    Place.adicOfIrreducible (irreducible_X_sub_C ((t x.1 * q ^ x.2 : Kˣ) : K))
  have hi : Function.Injective C := by
    rintro ⟨i, k⟩ ⟨j, l⟩ he
    have hu : t i * q ^ k = t j * q ^ l :=
      Units.val_injective (Place.adicOfIrreducible_X_sub_C_injective he)
    have hij : i = j := by
      by_contra hn
      apply ht i j hn
      refine Subgroup.mem_zpowers_iff.mpr ⟨l - k, ?_⟩
      rw [zpow_sub, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul, mul_comm _ (t j), ← hu, mul_comm]
    subst j
    obtain rfl := injective_zpow_iff_not_isOfFinOrder.mpr hq (mul_left_cancel hu)
    rfl
  let J := (univ.sigma I).image C
  have hn : at∞ ∉ J := by
    intro he
    obtain ⟨x, _, he⟩ := mem_image.mp he
    exact Place.adicOfIrreducible_ne_infty _ he
  have hz : at₀ ∉ J := by
    intro he
    obtain ⟨x, _, he⟩ := mem_image.mp he
    exact (t x.1 * q ^ x.2).ne_zero (Place.adicOfIrreducible_X_sub_C_injective he)
  have he := sum_coeff_le_degree D (insert at₀ (insert at∞ J)) (by
    intro P hP
    simp only [mem_insert] at hP
    rcases hP with rfl | rfl | hP
    · exact Place.degree_adicOfIrreducible_X_sub_C _
    · exact Place.degree_infty K
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hP
      exact Place.degree_adicOfIrreducible_X_sub_C _) (by
    intro P hP
    simp only [mem_insert, not_or] at hP
    refine hout P hP.1 hP.2.1 fun i k hk he ↦ hP.2.2 ?_
    exact mem_image.mpr ⟨⟨i, k⟩, mem_sigma.mpr ⟨mem_univ _, hk⟩, he.symm⟩)
  have h₀ : at₀ ∉ insert at∞ J :=
    fun hx ↦ (mem_insert.mp hx).elim (Place.adicOfIrreducible_ne_infty _) hz
  rw [sum_insert h₀, sum_insert hn, ← add_assoc] at he
  unfold J at he
  rw [sum_image hi.injOn, sum_sigma] at he
  exact he

variable {V : Type*} [AddCommGroup V] [Module (RatFunc K) V]
  {σ : RatFunc K →+* RatFunc K}

local notation "r" => finrank (RatFunc K) V
local notation "Frame" => Basis (Fin r) (RatFunc K) V

/-- Order of the wedge of the first `r` iterates of `s` in the frame `e P`.
This uses the integer-valued place order, which assigns zero to the zero
function. Simplicity and `s ≠ 0` guarantee a nonzero wedge in the estimate. -/
noncomputable def cyclicOrderAt (F : V →ₛₗ[σ] V) (s : V) (e : Pt → Frame) (P : Pt) : ℤ :=
  P.ord ((e P).det fun j ↦ F^[j.val] s)

/-- Global divisor estimate in §3.4. The coefficients of `D` are the orders
of a fixed rational frame `b` in the local frames `e P`. A nonzero vector
in a simple module gives a cyclic wedge of the same degree. It suffices to
sum its orders at the endpoints and finitely many disjoint shift translates,
provided the local determinants are regular elsewhere. -/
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
  let c := F.isCyclicVector_of_eq_top_of_mapsTo hsimple s hs
  let f := Units.mk0 _ (b.isUnit_det c.basis).ne_zero
  have he (P : Pt) : cyclicOrderAt F s e P =
      (D + Divisor.principal (IsFunctionField.ratFunc K) f).coeff P := by
    rw [WeilDivisor.coeff_add, hD, Divisor.coeff_principal, Units.val_mk0,
      ← P.ord_mul ((e P).isUnit_det b).ne_zero (b.isUnit_det c.basis).ne_zero,
      Basis.det_mul_det, c.coe_basis_eq_iterate]
    rfl
  simp only [he] at hreg ⊢
  have hd := sum_two_ends_orbits_le_degree _ q hq t ht I hreg
  rwa [map_add, Divisor.degree_principal, add_zero] at hd

end QPainleve.ToricQConnection
