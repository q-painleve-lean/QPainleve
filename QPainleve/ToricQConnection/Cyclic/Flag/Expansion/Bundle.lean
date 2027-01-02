/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Ray.Module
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
    {v : ι → N}
    (hx : ∀ i, b.repr (v i) 0 = m i * (if e i then (1 : ℤ) else -1))
    (hy : ∀ i, b.repr (v i) 1 = a i)

local notation "X" => rayModule D e hB hp hf h₀ h₁ c s K hc hd h hb hx hy s
local notation "ε" => fun i ↦ c i - δ(i)
local notation "ξ" => b.coord 0

/-- Transverse gluing at the original bounds returns the given bundle.
The auxiliary surjective cut may be chosen independently of the bounds. -/
theorem transverseBundle_rayModule_eq
    {l : ι → ℤ} (hD : Function.Surjective (filtrationDiagonal (X).step l))
    [Module.Finite R (intersectionStep (X).step l)]
    [Module.Projective R (intersectionStep (X).step l)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hv : ∀ i, IsPrimitive (v i)) (hx' : IsPrimitive ξ) (hb' : ∀ i, ξ (v i) ≠ 0) :
    transverseBundle (X).antitone (X).exhaustive hD
      hq (X).equivariant hv (X).finite (X).projective hx' hb' ε = K.bundle := by
  let Z : (Module.End R W)ˣ := Units.map (X).action.toMonoidHom (o.projectionX h q ξ)
  have hZ : Algebra.lsmul R R W (T 1 : R[T;T⁻¹]) = Z.val := by
    have hX : Z = B.X := by
      rw [show Z = Units.map (B.lift.comp (coordinateEquiv o h q hb).toAlgHom : _ →* _)
        (o.projectionX h q ξ) from Units.ext rfl]
      simp only [map_projectionX_coord_zero, operators_lift]
    exact hB.trans (congrArg Units.val hX.symm)
  refine PolynomialLattices.bundle_laurentEval_eq_of_T_one_eq_of_chart_eq (R := R) (W := W) K Z hZ
    (transverseLattices (X).antitone (X).exhaustive hD
      hq (X).equivariant hv (X).finite (X).projective hx' hb' ε) (fun l ↦ ?_)
  have hJ : @PolynomialLattices.IsDiagonal ι R W _ _ _
      (Module.compHom W (laurentEval (R := R) Z).toRingHom)
      (transverseLattices (X).antitone (X).exhaustive hD
        hq (X).equivariant hv (X).finite (X).projective hx' hb')
      (X).step (fun i ↦ b.repr (v i) 0) :=
    coe_transverseLattices_chart (X).antitone (X).exhaustive hD
      hq (X).equivariant hv (X).finite (X).projective hx' hb'
  exact hJ.coe_chart_eq_of_mem_chart_iff K ε
    (fun x ↦ by
      rw [hc]
      refine forall_congr' fun i ↦ ?_
      rw [((D i).repr_zero_pos_iff_and_neg_iff (hx i)).1, rayModule_step, sub_add_cancel]
      rfl)
    (fun x ↦ by
      rw [hd]
      refine forall_congr' fun i ↦ ?_
      rw [((D i).repr_zero_pos_iff_and_neg_iff (hx i)).2, rayModule_step, sub_add_cancel]
      rfl) l

/-- The cyclic flags supply the primitivity and transversality witnesses
for bundle recovery simultaneously at every admissible auxiliary cut. -/
theorem exists_transverseBundle_rayModule_eq :
    ∃ (hv : ∀ i, IsPrimitive (v i)) (hx' : IsPrimitive ξ) (hb' : ∀ i, ξ (v i) ≠ 0),
    ∀ (l : ι → ℤ) (hD : Function.Surjective (filtrationDiagonal (X).step l))
      [Module.Finite R (intersectionStep (X).step l)]
      [Module.Projective R (intersectionStep (X).step l)]
      (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1)),
      transverseBundle (X).antitone (X).exhaustive hD
        hq (X).equivariant hv (X).finite (X).projective hx' hb' ε = K.bundle := by
  have hs (i : ι) : IsUnit (if e i then (1 : ℤ) else -1) := by split <;> simp
  refine ⟨fun i ↦ (D i).isPrimitive_of_repr (hs i) (hx i) (hy i),
    Dual.isPrimitive_iff_exists_apply_eq_one.mpr ⟨b 0, by simp⟩,
    fun i ↦ (D i).coord_ne_zero_of_repr (hs i).ne_zero (hx i), ?_⟩
  intro l hD _ _ hq
  exact transverseBundle_rayModule_eq D e hB hp hf h₀ h₁ c s K hc hd h hb hx hy
    hD hq _ _ _

end QPainleve.ToricQConnection.CyclicEndFlag
