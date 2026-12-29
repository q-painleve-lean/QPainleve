/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.SelfIntersection
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Ample

import QPainleve.Geometry.Toric.Fan.CyclicOrder.Basic
import QPainleve.Geometry.Toric.Fan.Subdivision.Projective
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-!
# Positive boundary representatives on a toric surface

On a complete regular toric surface every class positive on all invariant curves
has a representative with strictly positive coefficients in each power of exponent at least three.
In particular the surface has an ample divisor with support the whole boundary.

For each adjacent pair of primitive generators, interpolate the two coefficients
by a character. A ray where this character dominates both neighbouring characters
belongs to the pair. Taking a maximum then shows that subtracting the character
makes every coefficient away from the pair strictly positive.
-/

public section

open AlgebraicGeometry Module
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

private theorem exists_interpolating_character (a : Φ.Ray → ℤ)
    {ρ τ : Φ.Ray} (c : Basis (Fin 2) ℤ N)
    (hc : c 0 = ρ.primitiveGenerator) (hc' : c 1 = τ.primitiveGenerator) :
    ∃ m : N →+ ℤ, m ρ.primitiveGenerator = a ρ ∧ m τ.primitiveGenerator = a τ := by
  refine ⟨(a ρ • c.coord 0 + a τ • c.coord 1).toAddMonoidHom, ?_, ?_⟩
  · rw [← hc]
    simp [Basis.coord_apply]
  · rw [← hc']
    simp [Basis.coord_apply]

private theorem ray_eq_or_eq_of_maximal_character
    {ρ τ : Φ.Ray} {σ : Φ.cones} (hσ : IsRegularCone i σ.val)
    (hne : ρ ≠ τ) (hρ : ρ.toCone ≤ σ) (hτ : τ.toCone ≤ σ)
    (c : Basis (Fin 2) ℤ N) (hc : c 0 = ρ.primitiveGenerator) (hc' : c 1 = τ.primitiveGenerator)
    {f g h : N →+ ℤ} (hf : f ρ.primitiveGenerator = g ρ.primitiveGenerator)
    (hf' : f τ.primitiveGenerator < g τ.primitiveGenerator)
    (hh : h ρ.primitiveGenerator < g ρ.primitiveGenerator)
    (hh' : h τ.primitiveGenerator = g τ.primitiveGenerator)
    {r : Φ.Ray} (hl : f r.primitiveGenerator ≤ g r.primitiveGenerator)
    (hr : h r.primitiveGenerator ≤ g r.primitiveGenerator) : r = ρ ∨ r = τ := by
  let x := c.repr r.primitiveGenerator 0
  let y := c.repr r.primitiveGenerator 1
  have he : r.primitiveGenerator = x • ρ.primitiveGenerator + y • τ.primitiveGenerator := by
    simpa only [Fin.sum_univ_two, hc, hc'] using (c.sum_repr r.primitiveGenerator).symm
  have hx : 0 ≤ x := by
    rw [he, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hh',
      add_le_add_iff_right, smul_eq_mul, smul_eq_mul] at hr
    exact le_of_not_gt fun hneg ↦ (mul_lt_mul_of_neg_left hh hneg).not_ge hr
  have hy : 0 ≤ y := by
    rw [he, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hf,
      add_le_add_iff_left, smul_eq_mul, smul_eq_mul] at hl
    exact le_of_not_gt fun hneg ↦ (mul_lt_mul_of_neg_left hf' hneg).not_ge hl
  exact ray_eq_or_eq_of_le hσ (by simpa using finrank_eq_card_basis c) hne hρ hτ
    (ray_toCone_le_of_eq_nonneg_smul_add r σ hρ hτ hx hy he)

private theorem ne_of_det_eq_one (b : Basis (Fin 2) ℤ N) {ρ τ : Φ.Ray}
    (h : b.detDualEquiv ρ.primitiveGenerator τ.primitiveGenerator = 1) : ρ ≠ τ := by
  rintro rfl
  rw [b.detDualEquiv_self] at h
  exact zero_ne_one h

private theorem exists_strict_support_characters
    (b : Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular)
    {n : ℕ} [NeZero n] (e : ZMod n → Φ.Ray)
    (he : ∀ j, b.detDualEquiv (e j).primitiveGenerator (e (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (e j).toCone ≤ σ ∧ (e (j + 1)).toCone ≤ σ)
    (a : Φ.Ray → ℤ)
    (hpos : ∀ (m : N →+ ℤ) (j : ZMod n), m (e j).primitiveGenerator = a (e j) →
      m (e (j - 1)).primitiveGenerator + m (e (j + 1)).primitiveGenerator <
        a (e (j - 1)) + a (e (j + 1))) :
    ∃ m : ZMod n → (N →+ ℤ), ∀ j (r : Φ.Ray), m j r.primitiveGenerator ≤ a r ∧
      (m j r.primitiveGenerator = a r ↔ r = e j ∨ r = e (j + 1)) := by
  have hne (j : ZMod n) := ne_of_det_eq_one b (he j).1
  have hb (j : ZMod n) : ∃ c : Basis (Fin 2) ℤ N,
      c 0 = (e j).primitiveGenerator ∧ c 1 = (e (j + 1)).primitiveGenerator := by
    obtain ⟨σ, hj, hj'⟩ := (he j).2
    exact exists_basis_of_ray_ne_of_le ((isRegular_iff.mp hΦ) _ σ.property)
      (by simpa using finrank_eq_card_basis b) (hne j) hj hj'
  choose c hc hc' using hb
  choose m hm hm' using fun j ↦ exists_interpolating_character a (c j) (hc j) (hc' j)
  -- At a maximum, the two neighbouring characters bound the two basis coordinates.
  have hmax (j : ZMod n) (r : Φ.Ray)
      (h : ∀ l, m l r.primitiveGenerator ≤ m j r.primitiveGenerator) :
      r = e j ∨ r = e (j + 1) := by
    obtain ⟨σ, hj, hj'⟩ := (he j).2
    refine ray_eq_or_eq_of_maximal_character ((isRegular_iff.mp hΦ) _ σ.property)
      (hne j) hj hj' (c j) (hc j) (hc' j) ?_ ?_ ?_ ?_ (h (j - 1)) (h (j + 1))
    · simpa only [sub_add_cancel, hm j] using hm' (j - 1)
    · have hp := hm' (j - 1)
      rw [sub_add_cancel] at hp
      have ht := hpos (m (j - 1)) j hp
      rw [hm (j - 1), add_lt_add_iff_left] at ht
      rwa [hm' j]
    · have ht := hpos (m (j + 1)) (j + 1) (hm _)
      rw [add_sub_cancel_right, hm' (j + 1), add_lt_add_iff_right] at ht
      rwa [hm j]
    · rw [hm, hm']
  have heq (j : ZMod n) (r : Φ.Ray) (h : r = e j ∨ r = e (j + 1)) :
      m j r.primitiveGenerator = a r := by
    rcases h with rfl | rfl
    · exact hm _
    · exact hm' _
  refine ⟨m, fun j r ↦ ?_⟩
  have hle (l : ZMod n) : m l r.primitiveGenerator ≤ a r := by
    obtain ⟨t, -, ht⟩ := Finset.univ.exists_max_image (fun k ↦ m k r.primitiveGenerator)
      Finset.univ_nonempty
    exact (ht l (Finset.mem_univ _)).trans_eq (heq t r (hmax t r fun k ↦ ht k (Finset.mem_univ _)))
  exact ⟨hle j, fun h ↦ hmax j r fun l ↦ (hle l).trans_eq h.symm, heq j r⟩

variable (k : Type u) [Field k] (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
  (b : Basis (Fin 2) ℤ N)

local notation "X" => Φ.finiteFanScheme k
local notation "R" => Φ.rayChartDivisorToPicard k hΦ

/-- A class of positive degree on every invariant curve has, for each consecutive
pair of rays, a boundary representative vanishing on that pair and strictly positive
on all other rays. The hypotheses do not require a choice of ample line bundle. -/
theorem exists_rayChartDivisor_pos_off_pair
    (L : LineBundleClass X)
    (hL : letI := hc.nonempty_cones
          letI := hΦ.uniqueFactorizationMonoid_stalk k
          ∀ ρ, 0 < classIntersectionNumber k X
            (LineBundleClass.primeDivisorClass (Φ.rayGenericPoint k ρ)) L)
    {ρ τ : Φ.Ray}
    (hpair : b.detDualEquiv ρ.primitiveGenerator τ.primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ) :
    letI := hc.nonempty_cones
    ∃ a : Φ.Ray → ℤ, R a = Additive.ofMul L ∧ ∀ r, 0 ≤ a r ∧
      (a r = 0 ↔ r = ρ ∨ r = τ) := by
  classical
  have : Nonempty Φ.Ray := ⟨ρ⟩
  have : NeZero (Nat.card Φ.Ray) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨e, he₀, he⟩ := (existsUnique_cyclicRayNumbering b hΦ hc ρ).exists
  have he₁ : e (0 + 1) = τ := by
    apply (exists_unique_ray_neighbor_on_each_side b hΦ hc ρ).1.unique _ hpair
    simpa only [he₀] using he 0
  have := hc.nonempty_cones
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  have hdim : finrank ℤ N = 2 := by simpa using finrank_eq_card_basis b
  have : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := by
    rw [← hdim]
    exact hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  have := hΦ.uniqueFactorizationMonoid_stalk k
  obtain ⟨a, ha⟩ := Φ.rayChartDivisorToPicard_surjective k hΦ (Additive.ofMul L)
  have heq (m : N →+ ℤ) : R (a - Φ.characterToRayDivisor m) = Additive.ofMul L := by
    rw [map_sub, ha,
      (Φ.exact_characterToRayDivisor_rayChartDivisorToPicard k hΦ).apply_apply_eq_zero,
      sub_zero]
  -- Once the middle coefficient is zero, the degree is the sum of its neighbours.
  have hpos (m : N →+ ℤ) (t : ZMod (Nat.card Φ.Ray)) (ht : m (e t).primitiveGenerator = a (e t)) :
      m (e (t - 1)).primitiveGenerator + m (e (t + 1)).primitiveGenerator <
        a (e (t - 1)) + a (e (t + 1)) := by
    have hp := he (t - 1)
    rw [sub_add_cancel] at hp
    have hd := Φ.intersectionBilinForm_rayChartDivisorToPicard_single k hΦ b hc
      (a - Φ.characterToRayDivisor m) hp (he t)
    rw [heq, Φ.rayChartDivisorToPicard_single k hΦ, one_smul, intersectionBilinForm_apply] at hd
    have h := (hL (e t)).trans_eq hd
    simp only [Pi.sub_apply, characterToRayDivisor_apply, ht, sub_self, mul_zero] at h
    omega
  obtain ⟨m, hm⟩ := exists_strict_support_characters b hΦ e he a hpos
  refine ⟨_, heq (m 0), fun r ↦ ?_⟩
  rw [Pi.sub_apply, characterToRayDivisor_apply, sub_nonneg, sub_eq_zero, eq_comm]
  simpa only [he₀, he₁] using hm 0 r

private theorem ne_two_steps {ρ τ υ : Φ.Ray}
    (h : b.detDualEquiv ρ.primitiveGenerator τ.primitiveGenerator = 1)
    (h' : b.detDualEquiv τ.primitiveGenerator υ.primitiveGenerator = 1) : ρ ≠ υ := by
  rintro rfl
  rw [b.detDualEquiv_swap, h] at h'
  omega

include b in
/-- Every power of exponent at least three of a class positive on all invariant
curves is represented by a strictly positive integral boundary divisor. The bound
is independent of the number of rays. Three consecutive maximal cones have no
common ray, so their three normalized representatives suffice. -/
theorem exists_pos_rayChartDivisor_pow_of_intersection_pos
    (L : LineBundleClass X)
    (hL : letI := hc.nonempty_cones
          letI := hΦ.uniqueFactorizationMonoid_stalk k
          ∀ ρ, 0 < classIntersectionNumber k X
            (LineBundleClass.primeDivisorClass (Φ.rayGenericPoint k ρ)) L)
    {d : ℕ} (hd : 3 ≤ d) :
    letI := hc.nonempty_cones
    ∃ a : Φ.Ray → ℤ, (∀ ρ, 0 < a ρ) ∧ (R a).toMul = L ^ d := by
  have := hc.nonempty_cones
  obtain ⟨n, hn, e, he⟩ := exists_cyclicRayNumbering b hΦ hc
  choose a ha hzero using fun j ↦ exists_rayChartDivisor_pos_off_pair k hΦ hc b L hL (he j)
  induction d, hd using Nat.le_induction with
  | base =>
    let j : ZMod n := 0
    refine ⟨a j + a (j + 1) + a (j + 1 + 1), fun r ↦ ?_, ?_⟩
    · simp only [Pi.add_apply]
      obtain ⟨h₀, e₀⟩ := hzero j r
      obtain ⟨h₁, e₁⟩ := hzero (j + 1) r
      obtain ⟨h₂, e₂⟩ := hzero (j + 1 + 1) r
      by_contra! h
      have hne (t : ZMod n) := ne_of_det_eq_one b (he t).1
      rcases e₀.mp (by omega) with rfl | rfl
      · exact (e₁.mp (by omega)).elim (hne j) (ne_two_steps b (he j).1 (he (j + 1)).1)
      · exact (e₂.mp (by omega)).elim (hne (j + 1))
          (ne_two_steps b (he (j + 1)).1 (he (j + 1 + 1)).1)
    · simp only [map_add, ha]
      rw [pow_succ, pow_two]
      rfl
  | succ d _ ih =>
    obtain ⟨c, hcpos, hcL⟩ := ih
    refine ⟨c + a 0, fun r ↦ add_pos_of_pos_of_nonneg (hcpos r) (hzero 0 r).1, ?_⟩
    rw [map_add, ha, pow_succ, ← hcL]
    rfl

include b in
/-- Over any field, the third and all higher powers of an ample class on a complete
regular toric surface have boundary representatives with every coefficient positive. -/
theorem exists_pos_rayChartDivisor_pow_of_isAmple
    {L : LineBundleClass X} (hL : L.IsAmple) {d : ℕ} (hd : 3 ≤ d) :
    letI := hc.nonempty_cones
    ∃ a : Φ.Ray → ℤ, (∀ ρ, 0 < a ρ) ∧ (R a).toMul = L ^ d := by
  have := hc.nonempty_cones
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  have := hΦ.uniqueFactorizationMonoid_stalk k
  have := hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  have hdim : topologicalKrullDim X = 2 := by
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := finrank ℤ N)
      (Φ.finiteFanSchemeToSpec k),
      finrank_eq_card_basis b, Fintype.card_fin]
    norm_num
  apply exists_pos_rayChartDivisor_pow_of_intersection_pos k hΦ hc b L _ hd
  exact fun ρ ↦ classIntersectionNumber_primeDivisorClass_pos_of_isAmple k hdim
    (Φ.rayGenericPoint k ρ) hL

include b in
/-- A complete regular toric surface admits an ample integral divisor supported on
the full toric boundary, with strictly positive multiplicity on every component. -/
theorem exists_pos_rayChartDivisor_isAmple :
    letI := hc.nonempty_cones
    ∃ a : Φ.Ray → ℤ, (∀ ρ, 0 < a ρ) ∧ (R a).toMul.IsAmple := by
  have := hc.nonempty_cones
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  obtain ⟨L, hL⟩ := Scheme.IsProjectiveOver.exists_isAmple k X
  obtain ⟨a, ha, he⟩ := exists_pos_rayChartDivisor_pow_of_isAmple k hΦ hc b hL (d := 3) le_rfl
  exact ⟨a, ha, he.symm ▸ hL.pow (by decide : 0 < 3)⟩

end TauCeti.Toric.Fan
