/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Projective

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

local notation "α(" B ")" =>
  AlgHom.comp (Operators.lift B) (AlgEquiv.toAlgHom (coordinateEquiv o h q hb))
local notation "β" => o.intersectionForm w

/-- In a positive basis with `X = z ^ s`, each refined preimage is an
equivariant row for the oriented action. The index origin is arbitrary. -/
theorem isRayEquivariant_expansionStep {W : Type*} [AddCommMonoid W] [Module R W]
    {B : Operators q (Module.End R W)} {f : W →ₗ[R] M} (D : CyclicEndFlag p F m a t d L)
    {s : ℤ} (hp : p ^ s = q) (hx : b.repr w 0 = m * s) (hy : b.repr w 1 = a)
    (hf : f ∈ B.intertwiners (Operators.ofRescale D.semilinear hp))
    (l : ℤ) (j : Fin (r + 1)) :
    IsRayEquivariant α(B) w (fun k ↦ D.expansionStep f (k + l) j) := by
  rw [isRayEquivariant_def]
  intro χ k
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, coordinateEquiv_of,
    ← Operators.characterAction_toLinearMap, ← degree_characterCoordinates b w χ, hx, hy,
    degree_apply]
  obtain ⟨x, y⟩ := characterCoordinates b χ
  change B.characterAction (x, y) • D.expansionStep f (k + l) j =
    D.expansionStep f (k + (x * (m * s) + y * a) + l) j
  rw [D.characterAction_smul_expansionStep hp hf]
  congr 1
  ring

variable {W : Type*} [AddCommGroup W] [Module R W]
    {B : Operators q (Module.End R W)} {f : W →ₗ[R] M}

/-- The boundary character on the positive ray acts by the prescribed
graded scalars at every degree. No Bézout solution is needed as input. -/
theorem isScalarFlag_expansionStep_zero (D : CyclicEndFlag q F m a t d L)
    (hx : b.repr w 0 = m) (hy : b.repr w 1 = a)
    (hf : f ∈ B.intertwiners (Operators.ofRescale D.semilinear (zpow_one q)))
    (hsp : span R⸨X⸩ (Set.range f) = ⊤) (n : ℤ) :
    IsScalarFlag (α(B) (of (ofAdd β))) (fun i ↦ (↑(q ^ n) : R) * t i) d
      (D.expansionStep f (n + 1) (Fin.last r)) (D.expansionStep f n (Fin.last r))
      (D.expansionStep f n) := by
  obtain ⟨u, v, hc⟩ := D.flag
  have hp := (zpow_one q)
  have hi := (B.mem_intertwiners_iff _ f).mp hf
  have hX (w : W) : f (toLinearEquiv B.X • w) = (coordinate R M) • f w := by
    have e := Operators.toLinearEquiv_ofRescale_X D.semilinear hp
    rw [zpow_one] at e
    rw [← e]
    exact hi.2 w
  have hY (w : W) : f (toLinearEquiv B.F • w) = F • f w :=
    (hi.1 w).trans (Operators.ofRescale_F_apply D.semilinear hp _)
  have hz : coordinate R M • f.range = f.range := by
    apply f.coordinate_smul_range_eq_iff.mpr
    simpa only [neg_mul_neg, one_mul, zpow_one] using
      Operators.unitX_zpow_smul_range_of_mem_intertwiners hf 1
  have hd := hc.cyclic.step_sup_range_eq_top D.m_pos (mul_coordinate D.semilinear)
    L.span_eq_top hz hsp
  have he := (zeroEquiv t d D.m_pos D.semilinear hc.cyclic hX hY
    (le_top.trans_eq hd.symm) n D).property
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, coordinateEquiv_of,
    characterCoordinates_boundary hb, hx, hy]
  rw [funext (zeroEquiv_apply t d D.m_pos D.semilinear hc.cyclic hX hY
    (le_top.trans_eq hd.symm) n D)] at he
  rw [D.expansionStep_last f hc.cyclic.bezout, D.expansionStep_last f hc.cyclic.bezout]
  exact he

/-- On a negative ray the extra period cancels the scalar discrepancy of
the inverse boundary character. Thus the original labels reappear. -/
theorem isScalarFlag_expansionStep_infty {t : Fin r → Rˣ}
    (D : CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L)
    (hx : b.repr w 0 = -(m : ℤ)) (hy : b.repr w 1 = a)
    (hf : f ∈ B.intertwiners
      (Operators.ofRescale D.semilinear (Eq.trans (zpow_neg_one q⁻¹) (inv_inv q))))
    (hsp : span R⸨X⸩ (Set.range f) = ⊤) (n : ℤ) :
    IsScalarFlag (α(B) (of (ofAdd β))) (fun i ↦ (↑(q ^ n) : R) * ↑(t i)) d
      (D.expansionStep f (n + m + 1) (Fin.last r)) (D.expansionStep f (n + m) (Fin.last r))
      (D.expansionStep f (n + m)) := by
  obtain ⟨u, v, hc⟩ := D.flag
  have hp := (Eq.trans (zpow_neg_one q⁻¹) (inv_inv q))
  have hi := (B.mem_intertwiners_iff _ f).mp hf
  have hX (w : W) : f (toLinearEquiv B.X • w) = (coordinate R M)⁻¹ • f w := by
    have e := Operators.toLinearEquiv_ofRescale_X D.semilinear hp
    rw [zpow_neg_one] at e
    rw [← e]
    exact hi.2 w
  have hY (w : W) : f (toLinearEquiv B.F • w) = F • f w :=
    (hi.1 w).trans (Operators.ofRescale_F_apply D.semilinear hp _)
  have hz : coordinate R M • f.range = f.range := by
    apply f.coordinate_smul_range_eq_iff.mpr
    simpa only [neg_mul_neg, one_mul, zpow_one] using
      Operators.unitX_zpow_smul_range_of_mem_intertwiners hf (-1)
  have hd := hc.cyclic.step_sup_range_eq_top D.m_pos (mul_coordinate D.semilinear)
    L.span_eq_top hz hsp
  have he := (inftyEquiv t d D.m_pos D.semilinear hc.cyclic hX hY
    (le_top.trans_eq hd.symm) n D).property
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, coordinateEquiv_of,
    characterCoordinates_boundary hb, hx, hy]
  rw [funext (inftyEquiv_apply t d D.m_pos D.semilinear hc.cyclic hX hY
    (le_top.trans_eq hd.symm) n D)] at he
  rw [D.expansionStep_last f hc.cyclic.bezout, D.expansionStep_last f hc.cyclic.bezout]
  exact he

end QPainleve.ToricQConnection.CyclicEndFlag
