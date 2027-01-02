/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Projective
import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Character

/-!
# Oriented ray filtrations of a projective cyclic flag

For a ray with coordinates `(b, a)`, the boundary character has coordinates
`(-a, b)`. Every intermediate step is an equivariant filtration, and the
normalized boundary values are the same in both charts.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule
open QPainleve.IntegralTorus LinearMap.GeneralLinearGroup

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {p q : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}

open Module Module.Basis Multiplicative TwistedMonoidAlgebra

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {w : N}

omit [Free ℤ N] in
/-- The signed period and slope numerator of a cyclic flag give a primitive ray. -/
theorem isPrimitive_of_repr (D : CyclicEndFlag p F m a t d L)
    {s : ℤ} (hs : IsUnit s) (hx : b.repr w 0 = m * s) (hy : b.repr w 1 = a) :
    IsPrimitive w := by
  obtain ⟨z, y, hc⟩ := D.flag
  rw [b.isPrimitive_iff_isCoprime_repr, hx, hy, isCoprime_mul_unit_right_left hs]
  exact ⟨z, y, by rw [mul_comm z, mul_comm y, hc.cyclic.bezout]⟩

omit [Free ℤ N] in
/-- A nonzero multiple of the local period gives a transverse first coordinate. -/
theorem coord_ne_zero_of_repr (D : CyclicEndFlag p F m a t d L)
    {s : ℤ} (hs : s ≠ 0) (hx : b.repr w 0 = m * s) : b.coord 0 w ≠ 0 := by
  change b.repr w 0 ≠ 0
  rw [hx]
  exact mul_ne_zero (Int.natCast_ne_zero.mpr D.m_pos.ne') hs

omit [Free ℤ N] in
/-- The sign of the first coordinate detects the chosen end, even
when several rows have the same period. -/
theorem repr_zero_pos_iff_and_neg_iff (D : CyclicEndFlag p F m a t d L)
    {e : Prop} [Decidable e] (hx : b.repr w 0 = m * (if e then (1 : ℤ) else -1)) :
    (0 < b.repr w 0 ↔ e) ∧ (b.repr w 0 < 0 ↔ ¬e) := by
  rw [hx]
  by_cases he : e <;> simp [he, D.m_pos]

local notation "α(" B ")" =>
  AlgHom.comp (Operators.lift B) (AlgEquiv.toAlgHom (coordinateEquiv o h q hb))
local notation "β" => o.intersectionForm w

/-- In a positive basis with `X = z ^ s`, each refined preimage is an
equivariant row for the oriented action. The index origin is arbitrary. -/
theorem isRayEquivariant_expansionStep {W : Type*} [AddCommMonoid W] [Module R W]
    {B : Operators q (Module.End R W)} {f : W →ₗ[R] M} (D : CyclicEndFlag p F m a t d L)
    {s : ℤ} (hx : b.repr w 0 = m * s) (hy : b.repr w 1 = a)
    (hX : ∀ w, f (toLinearEquiv B.X • w) = (coordinate R M ^ s) • f w)
    (hY : ∀ w, f (toLinearEquiv B.F • w) = F • f w)
    (l : ℤ) (j : Fin (r + 1)) :
    IsRayEquivariant α(B) w (fun k ↦ D.expansionStep f (k + l) j) := by
  rw [isRayEquivariant_def]
  intro χ k
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, coordinateEquiv_of,
    ← degree_characterCoordinates b w χ, hx, hy,
    degree_apply]
  obtain ⟨x, y⟩ := characterCoordinates b χ
  change (D.expansionStep f (k + l) j).map (B.lift (Z q (x, y))) =
    D.expansionStep f (k + (x * (m * s) + y * a) + l) j
  rw [D.map_character_expansionStep hX hY]
  congr 1
  ring

variable {W : Type*} [AddCommGroup W] [Module R W]
    {B : Operators q (Module.End R W)} {f : W →ₗ[R] M}

/-- The boundary character on the positive ray acts by the prescribed
graded scalars at every degree. No Bézout solution is needed as input. -/
theorem isScalarFlag_expansionStep_zero (D : CyclicEndFlag q F m a t d L)
    (hx : b.repr w 0 = m) (hy : b.repr w 1 = a)
    (hX : ∀ w, f (toLinearEquiv B.X • w) = coordinate R M • f w)
    (hY : ∀ w, f (toLinearEquiv B.F • w) = F • f w)
    (hd : L.toSubmodule.restrictScalars R ≤
      (D.stage 0).toSubmodule.restrictScalars R ⊔ f.range) (n : ℤ) :
    IsScalarFlag (α(B) (of (ofAdd β))) (fun i ↦ (↑(q ^ n) : R) * t i) d
      (D.expansionStep f (n + 1) (Fin.last r)) (D.expansionStep f n (Fin.last r))
      (D.expansionStep f n) := by
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, coordinateEquiv_of,
    characterCoordinates_boundary hb, hx, hy]
  exact D.isScalarFlag_lift_Z_expansionStep_zero hX hY hd n

/-- On a negative ray the extra period cancels the scalar discrepancy of
the inverse boundary character. Thus the original labels reappear. -/
theorem isScalarFlag_expansionStep_infty {t : Fin r → Rˣ}
    (D : CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L)
    (hx : b.repr w 0 = -(m : ℤ)) (hy : b.repr w 1 = a)
    (hX : ∀ w, f (toLinearEquiv B.X • w) = (coordinate R M)⁻¹ • f w)
    (hY : ∀ w, f (toLinearEquiv B.F • w) = F • f w)
    (hd : L.toSubmodule.restrictScalars R ≤
      (D.stage 0).toSubmodule.restrictScalars R ⊔ f.range) (n : ℤ) :
    IsScalarFlag (α(B) (of (ofAdd β))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
      (D.expansionStep f (n + m + 1) (Fin.last r)) (D.expansionStep f (n + m) (Fin.last r))
      (D.expansionStep f (n + m)) := by
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, coordinateEquiv_of,
    characterCoordinates_boundary hb, hx, hy, add_right_comm n (m : ℤ) 1]
  exact D.isScalarFlag_lift_Z_expansionStep_infty hX hY hd n

end QPainleve.ToricQConnection.CyclicEndFlag
