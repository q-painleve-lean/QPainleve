/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Coordinates
public import QPainleve.Algebra.QuantumTorus.Laurent.Expansion
public import QPainleve.ToricQConnection.Cyclic.Step.Span
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion

/-!
# Recovering cyclic bounds from a single cut of an equivariant row

The global coordinate acts as the local coordinate to the power `s`,
where `s` is either sign. Pullback of a single bound determines the
entire integral filtration. When the expansion spans the punctured
module, the row itself supplies both cyclic lattice conditions.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule
open Module LinearMap.GeneralLinearGroup

namespace QPainleve.IntegralTorus.IsRayEquivariant

open Operators ToricQConnection

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {b : Basis (Fin 2) ℤ N} {hb : b.orientation = o} {w : N}

section

variable {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
    {p q : Rˣ} {B : Operators q (Module.End R W)} {P : ℤ → Submodule R W}
    (hP : IsRayEquivariant (B.lift.comp (coordinateEquiv o h q hb).toAlgHom) w P)
    {s a u v : ℤ} {m : ℕ} (hx : s * b.repr w 0 = m) (hy : b.repr w 1 = a)
    (huv : (m : ℤ) * u + a * v = 1)

local notation "X" => (toLinearEquiv B.X ^ s)
local notation "Y" => (toLinearEquiv B.F)

section

include hP hx hy

private theorem signed_ordered_smul (i j k : ℤ) :
    (X ^ i * Y ^ j) • P k = P (k + (m * i + a * j)) := by
  rw [← zpow_mul, hP.ordered_smul, hy, ← hx]
  congr 1
  ring

include huv

/-- An integral ray row is cyclic at every cut for any degree-one
parameter, using the signed coordinate as the first generator. -/
theorem hasCyclicStep {k : ℤ} (ha : P (k + 1) ≤ P k) :
    HasCyclicStep X Y m a u v (P k) where
  bezout := huv
  turn := by
    rw [hP.signed_ordered_smul hx hy]
    congr 1
    ring
  step := by
    rw [hP.signed_ordered_smul hx hy, huv]
    exact ha

end

variable {M : Type*} [AddCommMonoid M] [Module R M] [Module R⸨X⸩ M]
    [IsScalarTower R R⸨X⸩ M] {F : M ≃ₗ[R] M}
    {hF : ∀ b : R⸨X⸩, ∀ x, F (b • x) = rescale p b • F x} {hp : p ^ s = q}
    {f : W →ₗ[R] M} (hs : s * s = 1) (hf : f ∈ B.intertwiners (ofRescale hF hp))

local notation "z" => coordinate R M

include hs hf

private theorem intertwine_signed :
    (∀ x, f (X • x) = z • f x) ∧ (∀ x, f (Y • x) = F • f x) := by
  obtain ⟨eF, ez⟩ := (B.mem_intertwiners_iff _ _).mp hf
  have he : ∀ x, f (toLinearEquiv B.X • x) = z ^ s • f x := by
    rw [← toLinearEquiv_ofRescale_X hF hp]
    exact ez
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [TauCeti.apply_zpow_smul he, ← zpow_mul, hs, zpow_one]
  · rw [← toLinearEquiv_ofRescale_F hF hp]
    exact eF

include hP hx hy huv

/-- If one bound pulls back to the row at index `k`, every parameter
translate pulls back to the corresponding shifted row. This does not
require spanning or injectivity of the expansion. -/
theorem comap_parameter_zpow_smul {L : Submodule R M} {k : ℤ}
    (he : L.comap f = P k) (n : ℤ) :
    ((z ^ u * F ^ v) ^ n • L).comap f = P (k + n) := by
  have ht := hP.comap_ordered_zpow_smul hf he (s * u) v n
  rw [toLinearEquiv_ofRescale_X, toLinearEquiv_ofRescale_F, ← zpow_mul,
    ← mul_assoc, hs, one_mul, hy,
    show s * u * b.repr w 0 + v * a = 1 by rw [← huv, ← hx]; ring, mul_one] at ht
  exact ht

end

variable {R W : Type*} [CommRing R] [AddCommMonoid W] [Module R W]
    {p q : Rˣ} {B : Operators q (Module.End R W)} {P : ℤ → Submodule R W}
    (hP : IsRayEquivariant (B.lift.comp (coordinateEquiv o h q hb).toAlgHom) w P)
    {s a u v : ℤ} {m : ℕ} (hx : s * b.repr w 0 = m) (hy : b.repr w 1 = a)
    (huv : (m : ℤ) * u + a * v = 1)

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

variable {M : Type*} [AddCommGroup M] [Module R M] [Module R⸨X⸩ M]
    [Module R⟦X⟧ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {F : M ≃ₗ[R] M}
    {hF : ∀ b : R⸨X⸩, ∀ x, F (b • x) = rescale p b • F x} {hp : p ^ s = q}
    {f : W →ₗ[R] M} (hs : s * s = 1) (hf : f ∈ B.intertwiners (ofRescale hF hp))

local notation "z" => coordinate R M

include hP hx hy huv hs hf

/-- A power series lattice and an equivariant row with the same bound at one
cut give a cyclic step whenever the two Laurent spans agree. The common
span may be a proper submodule of the target. -/
theorem hasCyclicStep_of_comap_eq {L : Submodule R⟦X⟧ M}
    (hsp : span R⸨X⸩ (L : Set M) = span R⸨X⸩ (Set.range f)) {k : ℤ}
    (he : (L.restrictScalars R).comap f = P k) (ha : P (k + 1) ≤ P k) :
    HasCyclicStep z F m a u v (L.restrictScalars R) := by
  obtain ⟨ez, eF⟩ := intertwine_signed hs hf
  have hc := (hP.hasCyclicStep hx hy huv ha).map ez eF
  have hz := unitX_smul_range_of_mem_intertwiners hf hs
  rw [← he] at hc
  have hspan := hc.span_powerSeries hF
  erw [map_coe, f.span_image_preimage_eq_of_span_eq hz hsp] at hspan
  exact hspan

end QPainleve.IntegralTorus.IsRayEquivariant
