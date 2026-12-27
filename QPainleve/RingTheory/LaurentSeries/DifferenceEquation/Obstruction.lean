/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.PrimitivePair
import QPainleve.Data.ZMod.Units
import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.LinearAlgebra.WeightedCycle.Orbit

/-!
# Detecting resonance by one coefficient on a primitive orbit

For equal slopes a right hand side supported at a single position is a
test for invertibility of the monodromy difference. Even unrestricted
Laurent solutions for these tests force the full product condition.
-/

public section

open scoped LaurentSeries
open HahnSeries Matrix

namespace TauCeti.LaurentSeries

/-- A single input tests only the return map at its own orbit representative. -/
private theorem single_mem_range_sub_shift_iff
    {G K V : Type*} [AddGroup G] [Ring K] [DecidableEq G] [AddCommGroup V] [Module K V]
    (t : G) (ht : IsOfFinAddOrder t) (T : Module.End K (G → V))
    (hT : ∀ i, ∃ A : Module.End K V, ∀ x, T x (i + t) = A (x i))
    (S : G → Module.End K V) (hS : ∀ x i, (T ^ addOrderOf t) x i = S i (x i))
    (p : G) (y : V) :
    Pi.single p y ∈ Set.range (fun x ↦ x - T x) ↔ y ∈ LinearMap.range (S p - 1) := by
  classical
  let Q := G ⧸ AddSubgroup.zmultiples t
  let j : Q := p
  let σ : Q → G := Function.update Quotient.out j p
  have hσ : Function.LeftInverse (fun i : G ↦ (i : Q)) σ := by
    intro k
    simp only [σ, Function.update_apply]
    split
    · exact Eq.symm (by assumption : k = j)
    · exact Quotient.out_eq k
  have he := Module.End.orbitCokerEquiv_symm_apply t ht σ hσ T hT (S ∘ σ)
    (fun x k ↦ hS x (σ k)) (Pi.single j y)
  rw [Function.ExtendByZero.linearMap_single K hσ.injective, show σ j = p by simp [σ]] at he
  change Pi.single p y ∈ LinearMap.range (1 - T) ↔ _
  rw [← neg_sub T 1, LinearMap.range_neg, ← Submodule.Quotient.mk_eq_zero, ← he,
    LinearEquiv.map_eq_zero_iff, funext_iff]
  constructor
  · intro h
    simpa [Function.comp_def, σ] using h j
  · intro h k
    by_cases hk : k = j
    · subst k
      simpa [Function.comp_def, σ] using (Submodule.Quotient.mk_eq_zero _).mpr h
    · simp [Pi.single_eq_of_ne hk]

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {a : ℤ}

/-- For a Laurent input supported in a single entry, the coefficient
divisibilities are also sufficient. This works over rings with zero divisors,
where a nonunit obstruction can still allow some nonzero inputs. -/
theorem single_mem_range_sub_cyclicBlockShift_iff (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ) (i j : ZMod m) (y : R⸨X⸩) :
    Pi.single (i, j) y ∈ Set.range (fun x ↦ x - cyclicBlockShift a a
      (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) x) ↔
      ∀ k : ℤ, (↑((∏ h, u h) * (∏ h, v h)⁻¹ *
        q ^ ((m : ℤ) * k + i.val - j.val)) - (1 : R)) ∣ y.coeff k := by
  let T := (cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)).toLinearMap
  let t : ZMod m × ZMod m := (a, a)
  have ho : addOrderOf t = m := by
    have hu := (AddAut.mulRight ha.unit).addOrderOf_eq (1 : ZMod m)
    rw [AddAut.mulRight_apply, one_mul, ha.unit_spec, ZMod.addOrderOf_one] at hu
    simp [t, Prod.addOrderOf, hu]
  have hT (p : ZMod m × ZMod m) :
      ∃ A : Module.End R R⸨X⸩, ∀ x, T x (p + t) = A (x p) := by
    refine ⟨(LinearMap.proj (p + t)).comp (T.comp (LinearMap.single R (fun _ ↦ R⸨X⸩) p)), ?_⟩
    intro x
    rcases p with ⟨i, j⟩
    simp [T, t, Prod.mk_add_mk, cyclicBlockShift_apply_add]
  -- Read the return map by inserting one position and projecting there after a full turn.
  let S (p : ZMod m × ZMod m) : Module.End R R⸨X⸩ :=
    (LinearMap.proj p).comp ((T ^ m).comp (LinearMap.single R (fun _ ↦ R⸨X⸩) p))
  have hS (x : ZMod m × ZMod m → R⸨X⸩) (p : ZMod m × ZMod m) :
      (T ^ addOrderOf t) x p = S p (x p) := by
    rw [ho]
    apply HahnSeries.ext
    funext k
    simp [S, T, coeff_cyclicBlockShift_pow_rank ha]
  refine (single_mem_range_sub_shift_iff t (isOfFinAddOrder_of_finite t) T hT S hS
    (i, j) y).trans ?_
  constructor
  · rintro ⟨x, rfl⟩ k
    refine ⟨x.coeff k, ?_⟩
    simp [S, T, coeff_cyclicBlockShift_pow_rank ha, sub_mul]
  · intro hd
    classical
    choose z hz using hd
    let w : R⸨X⸩ :=
      ⟨fun k ↦ if y.coeff k = 0 then 0 else z k,
        y.isPWO_support.mono fun k hk h ↦ hk (by simp [h])⟩
    refine ⟨w, HahnSeries.ext ?_⟩
    funext k
    simp only [LinearMap.sub_apply, one_apply_eq_self, S, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.single_apply, coeff_sub, T,
      coeff_cyclicBlockShift_pow_rank ha, Pi.single_eq_same]
    by_cases h : y.coeff k = 0
    · simp [w, h]
    · simpa only [w, ite_eq_right h, sub_mul, one_mul] using (hz k).symm

/-- Every allowed integral weight is realized by a single Laurent coefficient
in column zero. Solvability for all such inputs forces nonresonance. -/
private theorem isUnit_of_single_mem_range_sub_cyclicBlockShift (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ) (d : ℤ)
    (h : Pi.single ((d : ZMod m), (0 : ZMod m)) (single (d / m) (1 : R)) ∈
      Set.range (fun x ↦ x - cyclicBlockShift a a
        (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) x)) :
    IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ d) - (1 : R)) := by
  have hd := (single_mem_range_sub_cyclicBlockShift_iff ha u v q _ _ _).mp h (d / m)
  rw [ZMod.val_zero, Nat.cast_zero, sub_zero, ZMod.val_intCast, add_comm,
    Int.emod_add_mul_ediv, coeff_single_same] at hd
  exact isUnit_of_dvd_one hd

variable {n : ℕ} [NeZero n] {b : ℤ} {u : ZMod m → Rˣ} {v : ZMod n → Rˣ} {q : Rˣ}
    {c : ℚ} (ha : IsUnit (a : ZMod m)) (hb : IsUnit (b : ZMod n))

include ha hb

/-- The nonresonance test is necessary even if all that is required is an
unrestricted Laurent solution for every input of weight at least c. -/
theorem fullProductCondition_of_subset_range_sub
    (hs : (cyclicMatrixLattice R R m n c : Set _) ⊆
      Set.range (fun X ↦ X - cyclicMatrixShift a b u v q X)) :
    FullProductCondition a b u v q c := by
  rw [fullProductCondition_iff]
  intro he d hd
  obtain ⟨rfl, rfl⟩ := ZMod.eq_of_div_eq_of_isUnit ha hb he
  let e := curryMatrixLinearEquiv R (V := R⸨X⸩) (ZMod m) (ZMod m)
  let y : ZMod m × ZMod m → R⸨X⸩ := Pi.single ((d : ZMod m), (0 : ZMod m)) (single (d / m) (1 : R))
  have hy : e y ∈ cyclicMatrixLattice R R m m c := by
    rw [mem_cyclicMatrixLattice_iff_uncurry, mem_weightedLattice_iff_forall_mem_lattice]
    have hu : Function.uncurry (e y) = y := by
      rw [← curryMatrixLinearEquiv_symm_apply (S := R), e.symm_apply_apply]
    rw [hu]
    have hm : 0 < (m : ℚ) := by exact_mod_cast NeZero.pos m
    have heq : ((d : ZMod m).val : ℚ) + m * ((d / (m : ℤ) : ℤ) : ℚ) = d := by
      exact_mod_cast (show (((d : ZMod m).val : ℤ)) + m * (d / m) = d by
        rw [ZMod.val_intCast, Int.emod_add_mul_ediv])
    have hsingle : y ∈ Submodule.pi Set.univ
        (fun p ↦ lattice R R ⌈c - cyclicWeight m m p⌉) := by
      refine Submodule.le_comap_single_pi _ (single_mem_lattice ?_ _)
      rw [Int.ceil_le, cyclicWeight_apply, ZMod.val_zero, Nat.cast_zero, zero_div, sub_zero]
      field_simp
      linarith
    exact fun p ↦ hsingle p trivial
  obtain ⟨X, hX⟩ := hs hy
  refine isUnit_of_single_mem_range_sub_cyclicBlockShift ha u v q d ⟨e.symm X, ?_⟩
  apply e.injective
  rw [map_sub, e.apply_symm_apply, ← cyclicMatrixShift_eq_curry]
  exact hX

/-- For primitive shifts the product condition is equivalent to
the sharp filtered bijection of the forward difference. -/
theorem bijOn_sub_cyclicMatrixShift_iff :
    Set.BijOn (fun X ↦ X - cyclicMatrixShift a b u v q X)
      (cyclicMatrixLattice R R m n c)
      (cyclicMatrixLattice R R m n (c + min 0 ((a : ℚ) / m - (b : ℚ) / n))) ↔
      FullProductCondition a b u v q c := by
  refine ⟨fun h ↦ fullProductCondition_of_subset_range_sub ha hb fun Y hy ↦ ?_,
    fun h ↦ h.bijOn_sub ha hb⟩
  exact h.subset_range (cyclicMatrixLattice_antitone R
    (add_le_of_nonpos_right (min_le_left _ _)) hy)

/-- The same obstruction detects bijectivity of the reverse difference,
with its own slope loss in the target. -/
theorem bijOn_symm_sub_cyclicMatrixShift_iff :
    Set.BijOn (fun X ↦ (cyclicMatrixShift a b u v q).symm X - X)
      (cyclicMatrixLattice R R m n c)
      (cyclicMatrixLattice R R m n (c + min 0 ((b : ℚ) / n - (a : ℚ) / m))) ↔
      FullProductCondition a b u v q c := by
  refine ⟨fun h ↦ fullProductCondition_of_subset_range_sub ha hb fun Y hy ↦ ?_,
    fun h ↦ h.bijOn_symm_sub ha hb⟩
  obtain ⟨X, he⟩ := h.subset_range (cyclicMatrixLattice_antitone R
    (add_le_of_nonpos_right (min_le_left _ _)) hy)
  exact ⟨(cyclicMatrixShift a b u v q).symm X, by simpa using he⟩

end TauCeti.LaurentSeries
