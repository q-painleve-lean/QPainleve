/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Descent
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Refinement

/-!
# Recovering cyclic end flags from a faithfully flat cover of the row

The punctured factor, lattice and spanning expansion are fixed over the
base ring. The ordered refinement is given on the algebraic row over a
cover. Test each intermediate position at any chosen global degree. At
infinity the local lattice test is one period higher.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise TensorProduct
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule
open QPainleve.IntegralTorus Module Module.Basis

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

open Operators

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {b : Basis (Fin 2) ℤ N} {hb : b.orientation = o} {w : N}
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {q : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    {W : Type*} [AddCommGroup W] [Module R W]
    {B : Operators q (Module.End R W)} {f : W →ₗ[R] M} {P : ℤ → Submodule R W}
    (hw : IsPrimitive w) (hm : 0 < m) (hy : b.repr w 1 = a)
    (hsp : span R⸨X⸩ (Set.range f) = ⊤)

local notation "α" => AlgHom.comp (Operators.lift B) (AlgEquiv.toAlgHom (coordinateEquiv o h q hb))

variable {S : Type*} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    {C : ℤ → Fin (r + 1) → Submodule S (S ⊗[R] W)}

include hw hm hy hsp

section Zero

variable (hx : b.repr w 0 = m)
    (hF : ∀ b : R⸨X⸩, ∀ x, F (b • x) = rescale q b • F x)
    (hf : f ∈ B.intertwiners (ofRescale hF (zpow_one q)))
    (he : (L.toSubmodule.restrictScalars R).comap f = P 0)
    (t : Fin r → R) (d : Fin r → ℕ)

include hx hF hf he in
/-- At zero, descent of the intermediate positions is equivalent to
unique cyclic realization of the indicated cuts on the original lattice. -/
theorem existsUnique_zero_expansionStep_baseChange_iff
    (H : IsRayScalarFlag (baseChangeAction α S) w (fun k ↦ (P k).baseChange S)
      (fun i ↦ algebraMap R S (t i)) d C) (n : Fin (r + 1) → ℤ) :
    (∃! D : CyclicEndFlag q F m a t d L,
      ∀ j, j ≠ 0 → j ≠ Fin.last r →
        (D.expansionStep f (n j) j).baseChange S = C (n j) j) ↔
      ∀ j, j ≠ 0 → j ≠ Fin.last r → (ModuleDescent.baseChange R S W).Stable (C (n j) j) := by
  have hP := (isRayEquivariant_baseChange_iff S
    (fun _ _ ↦ Submodule.baseChange_injective)).mp H.row_equivariant
  have ha : P 1 ≤ P 0 := Submodule.baseChange_le_iff.mp (H.antitone zero_le_one)
  rw [← H.existsUnique_baseChange_iff hw n]
  apply (zeroRayEquiv hw hm hy hP ha hsp hx hF hf he t d).existsUnique_congr
  intro D
  rw [zeroRayEquiv_apply]

end Zero

section Infinity

variable (hx : b.repr w 0 = -(m : ℤ))
    (hF : ∀ b : R⸨X⸩, ∀ x, F (b • x) = rescale q⁻¹ b • F x)
    (hf : f ∈ B.intertwiners (ofRescale hF (Eq.trans (zpow_neg_one q⁻¹) (inv_inv q))))
    (he : (coordinate R M • L.toSubmodule.restrictScalars R).comap f = P 0)
    (t : Fin r → Rˣ) (d : Fin r → ℕ)

include hx hF hf he in
/-- At infinity, descent uses the global labels on the row, their
inverses on the punctured factor and the shift by the full period. -/
theorem existsUnique_infty_expansionStep_baseChange_iff
    (H : IsRayScalarFlag (baseChangeAction α S) w (fun k ↦ (P k).baseChange S)
      (fun i ↦ algebraMap R S ↑(t i)) d C) (n : Fin (r + 1) → ℤ) :
    (∃! D : CyclicEndFlag q⁻¹ F m a (fun i ↦ ↑(t i)⁻¹) d L,
      ∀ j, j ≠ 0 → j ≠ Fin.last r →
        (D.expansionStep f (n j + m) j).baseChange S = C (n j) j) ↔
      ∀ j, j ≠ 0 → j ≠ Fin.last r → (ModuleDescent.baseChange R S W).Stable (C (n j) j) := by
  have hP := (isRayEquivariant_baseChange_iff S
    (fun _ _ ↦ Submodule.baseChange_injective)).mp H.row_equivariant
  have ha : P 1 ≤ P 0 := Submodule.baseChange_le_iff.mp (H.antitone zero_le_one)
  rw [← H.existsUnique_baseChange_iff hw n]
  apply (inftyRayEquiv hw hm hy hP ha hsp hx hF hf he t d).existsUnique_congr
  intro D
  rw [inftyRayEquiv_apply]

end Infinity

end QPainleve.ToricQConnection.CyclicEndFlag
