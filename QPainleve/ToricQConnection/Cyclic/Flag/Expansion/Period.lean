/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cohomology
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Translate

/-!
# A single pair of charts suffices for the diagonal condition

A full period of each local flag is multiplication by the local
coordinate. Starting with polynomial lattices for just one simultaneous
cut, translate the charts by Laurent monomials. Relaxing the positive
end alone eventually gives a surjective diagonal with finite projective
kernel. At the negative end any additional relaxation by periods is allowed.
-/

public section

open scoped PowerSeries LaurentSeries Pointwise
open LaurentPolynomial Submodule TauCeti TauCeti.LaurentSeries
open TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

variable {R : Type u} {ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    {W : Type u} [AddCommGroup W] [Module R W]
    [Finite ι] {f : ∀ i, W →ₗ[R] M i} (e : ι → Prop)

local notation "P(" i "," n "," j ")" => expansionStep (D i) (f i) n j

variable [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W]
    (h₀ : ∀ i, e i → ∀ x, f i ((T 1 : R[T;T⁻¹]) • x) = (unitX : R⸨X⸩ˣ) • f i x)
    (h₁ : ∀ i, ¬e i → ∀ x, f i ((T 1 : R[T;T⁻¹]) • x) = (unitX : R⸨X⸩ˣ)⁻¹ • f i x)
    (c : ι → ℤ) (s : ∀ i, Fin (r i + 1)) (K : PolynomialLattices R W)
    (hc : ∀ x, x ∈ K.chart 0 ↔ ∀ i, e i → x ∈ (D i).expansionStep (f i) (c i) (s i))
    (hd : ∀ x, x ∈ K.chart 1 ↔ ∀ i, ¬e i → x ∈ (D i).expansionStep (f i) (c i) (s i))

local notation "row" => fun i n ↦ P(i,n,s i)

include h₀ h₁ hc hd

/-- Relax the positive rows by `n` full periods, uniformly in the
number of periods removed at the opposite end. Only the original
chart bounds need be algebraized. The positive Laurent image may be
a proper product of submodules. -/
theorem eventually_surjective_filtrationDiagonal_and_finite_projective_of_chart
    [DecidablePred e]
    (hp : let H := span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : Subtype e ↦ M i.val)
      (fun i ↦ f i.val)))
      H = Submodule.pi Set.univ (fun i ↦ H.map (LinearMap.proj i)))
    (hm : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : {i // ¬e i} ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ b : ℕ,
      let l := fun i ↦ c i - (m i : ℤ) * (if e i then n else b : ℕ)
      Function.Surjective (filtrationDiagonal row l) ∧
        Module.Finite R (intersectionStep row l) ∧
        Module.Projective R (intersectionStep row l) := by
  let g := (LinearEquiv.smulOfUnit (M := W) (genericUnit R)).restrictScalars R
  obtain ⟨N, hl⟩ := exists_surjective_filtrationDiagonal_and_finite_projective_intersectionStep
    D e (T := g) (f := f) (fun i hi x ↦ by
      change f i (genericUnit R • x) = _
      rw [genericUnit_smul, h₀ i hi]) (fun i hi x ↦ by
      change f i (genericUnit R • x) = _
      rw [genericUnit_smul, h₁ i hi]) hm hp c
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  intro b l
  let J := K.translate ![-(n : ℤ), (b : ℤ)]
  have he (x : W) : x ∈ J.chart 0 ↔ ∀ i, e i → x ∈ P(i,l i,s i) := by
    simp only [J, PolynomialLattices.mem_translate_chart, Matrix.cons_val_zero, neg_neg, hc]
    refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
    simpa only [l, ite_eq_left hi, one_mul] using (D i).T_smul_mem_expansionStep_iff
      (f := f i) (b := 1) (by rw [zpow_one]; exact h₀ i hi) n (c i) (s i) x
  have hf (x : W) : x ∈ J.chart 1 ↔ ∀ i, ¬e i → x ∈ P(i,l i,s i) := by
    simp only [J, PolynomialLattices.mem_translate_chart, Matrix.cons_val_one,
      Matrix.cons_val_zero, hd]
    refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
    simpa only [l, ite_eq_right hi, neg_one_mul, neg_neg] using (D i).T_smul_mem_expansionStep_iff
      (f := f i) (b := -1) (by rw [zpow_neg_one]; exact h₁ i hi) (-b) (c i) (s i) x
  refine hl l (fun i hi ↦ ?_) (fun i hi ↦ ?_) s J (fun x ↦ (he x).mpr) (fun x ↦ (hf x).mpr) ?_
  · simp only [l, ite_eq_left hi]
    exact sub_le_sub_left ((Int.ofNat_le.mpr hn).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (D i).m_pos))) _
  · exact sub_le_self _ (by positivity)
  · ext x
    rw [mem_intersectionStep, mem_inf, PolynomialLattices.mem_baseChart,
      PolynomialLattices.mem_baseChart, he, hf]
    exact ⟨fun h ↦ ⟨fun i _ ↦ h i, fun i _ ↦ h i⟩,
      fun h i ↦ if hi : e i then h.1 i hi else h.2 i hi⟩

local notation "δ(" i ")" => ite (e i) (0 : ℤ) (m i : ℤ)
local notation "C(" i "," n ")" => expansionStep (D i) (f i) (n + δ(i))
local notation "row(" j ")" => fun i n ↦ C(i,n) (j i)

/-- The simultaneous diagonal at the given positions is surjective with
finite projective kernel at some global cut. The positive image needs
only to split as a product, and no shift operator is required. -/
theorem exists_surjective_finite_projective_filtrationDiagonal_of_charts
    [DecidablePred e]
    (hp : let H := span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : Subtype e ↦ M i.val)
      (fun i ↦ f i.val)))
      H = Submodule.pi Set.univ (fun i ↦ H.map (LinearMap.proj i)))
    (hm : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : {i // ¬e i} ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤) :
    ∃ l : ι → ℤ, Function.Surjective (filtrationDiagonal row(s) l) ∧
      Module.Finite R (intersectionStep row(s) l) ∧
      Module.Projective R (intersectionStep row(s) l) := by
  obtain ⟨n, hn⟩ := (eventually_surjective_filtrationDiagonal_and_finite_projective_of_chart
    D e h₀ h₁ c s K hc hd hp hm).exists
  let k := fun i ↦ c i - (m i : ℤ) * (if e i then n else 0 : ℕ)
  let l := fun i ↦ k i - δ(i)
  let G := fun i n ↦ (D i).expansionStep (f i) n (s i)
  have he (i) : C(i,l i) (s i) = G i (k i) := by simp only [l, sub_add_cancel, G]
  refine ⟨l, ?_⟩
  rw [surjective_filtrationDiagonal_iff_of_eq _ (G := G) (l := k) he,
    intersectionStep_eq_of_eq _ (G := G) (l := k) he]
  exact hn 0

end QPainleve.ToricQConnection.CyclicEndFlag
