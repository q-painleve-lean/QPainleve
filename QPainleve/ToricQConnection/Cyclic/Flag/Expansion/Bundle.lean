/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.RayModule
public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
import QPainleve.Algebra.QuantumTorus.Projection.Coordinates
import QPainleve.LinearAlgebra.Dual.Primitive
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Coordinate

/-!
# Recovering the algebraized bundle through transverse gluing

Apply the transverse construction to the rows of the two ends, at
the positions used by the original charts. Subtract the extra period
at infinity when specifying the global cut. The projection operator
then recovers the original Laurent action, so the two glued bundles
agree. This comparison concerns the bundle before any further twist.
-/

public section

open scoped PowerSeries LaurentSeries Pointwise
open LaurentPolynomial Submodule TauCeti Module
open TauCeti.AlgebraicGeometry.projectiveLine QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

variable {R : Type u} {ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    {W : Type u} [AddCommGroup W] [Module R W]
    [Finite ι] {f : ∀ i, W →ₗ[R] M i} (e : ι → Prop) [DecidablePred e]
    [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W]
    {q : Rˣ} {B : Operators q (Module.End R W)}
    (hB : Algebra.lsmul R R W (T 1 : R[T;T⁻¹]) = B.X.val)
    (hp : ∀ i, p i ^ (if e i then (1 : ℤ) else -1) = q)
    (hf : ∀ i, f i ∈ B.intertwiners (Operators.ofRescale (D i).semilinear (hp i)))
    (h₀ : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : Subtype e ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤)
    (h₁ : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : {i // ¬e i} ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤)
    (c : ι → ℤ) (s : ∀ i, Fin (r i + 1)) (K : PolynomialLattices R W)
    (hc : ∀ x, x ∈ K.chart 0 ↔ ∀ i, e i → x ∈ (D i).expansionStep (f i) (c i) (s i))
    (hd : ∀ x, x ∈ K.chart 1 ↔ ∀ i, ¬e i → x ∈ (D i).expansionStep (f i) (c i) (s i))

local notation "δ(" i ")" => ite (e i) (0 : ℤ) (m i : ℤ)

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {v : ι → N} {u : ∀ i, Fin (r i) → R}
    (hx : ∀ i, b.repr (v i) 0 = m i * (if e i then (1 : ℤ) else -1))
    (hy : ∀ i, b.repr (v i) 1 = a i)
    (ht : ∀ i, e i → t i = u i) (hu : ∀ i, ¬e i → ∀ j, u i j * t i j = 1)

local notation "X" => rayModule D e hB hp hf h₀ h₁ c s K hc hd h hb hx hy ht hu s
local notation "ε" => fun i ↦ c i - δ(i)
local notation "ξ" => b.coord 0

/-- Transverse gluing at the original bounds returns the given bundle.
The cyclic Bézout equations ensure primitivity of every direction,
and positivity of each local period makes the projection transverse. -/
theorem exists_transverseBundle_rayModule_eq
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1)) :
    ∃ (hv : ∀ i, IsPrimitive (v i)) (hx' : IsPrimitive ξ) (hb' : ∀ i, ξ (v i) ≠ 0),
    letI := (X).exists_cut.choose_spec.2.1
    letI := (X).exists_cut.choose_spec.2.2
    transverseBundle (X).antitone (X).exhaustive (X).exists_cut.choose_spec.1
      hq (X).equivariant hv (X).finite (X).projective hx' hb' ε = K.bundle := by
  have hv (i : ι) : IsPrimitive (v i) := by
    obtain ⟨z, y, hc'⟩ := (D i).flag
    have hc'' : IsCoprime (m i : ℤ) (a i) :=
      ⟨z, y, by rw [mul_comm z, mul_comm y, hc'.cyclic.bezout]⟩
    rw [b.isPrimitive_iff_isCoprime_repr, hx, hy]
    by_cases hi : e i
    · simpa only [ite_eq_left hi, mul_one] using hc''
    · simpa only [ite_eq_right hi, mul_neg_one] using hc''.neg_left
  have hx' : IsPrimitive ξ := Dual.isPrimitive_iff_exists_apply_eq_one.mpr
    ⟨b 0, by simp⟩
  have hb' (i : ι) : ξ (v i) ≠ 0 := by
    change b.repr (v i) 0 ≠ 0
    rw [hx]
    have := (D i).m_pos
    split <;> simp [this.ne']
  refine ⟨hv, hx', hb', ?_⟩
  have hf' := (X).exists_cut.choose_spec.2.1
  have hp' := (X).exists_cut.choose_spec.2.2
  let Z : (Module.End R W)ˣ := Units.map (X).action.toMonoidHom (o.projectionX h q ξ)
  have hZ : Algebra.lsmul R R W (T 1 : R[T;T⁻¹]) = Z.val :=
    hB.trans (congrArg Units.val (B.map_projectionX_coord_zero h hb).symm)
  refine PolynomialLattices.bundle_eq_of_laurentEval (R := R) (W := W) K Z hZ
    (transverseLattices (X).antitone (X).exhaustive (X).exists_cut.choose_spec.1
      hq (X).equivariant hv (X).finite (X).projective hx' hb' ε) (fun l ↦ ?_)
  exact coe_chart_eq_of_isDiagonal_rayModule D e _ hB hp hf h₀ h₁ c s K hc hd h hb hx hy ht hu
    (transverseLattices (X).antitone (X).exhaustive (X).exists_cut.choose_spec.1
      hq (X).equivariant hv (X).finite (X).projective hx' hb')
    (coe_transverseLattices_chart (X).antitone (X).exhaustive (X).exists_cut.choose_spec.1
      hq (X).equivariant hv (X).finite (X).projective hx' hb') l

end QPainleve.ToricQConnection.CyclicEndFlag
