/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Flag.Scalar
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Subquotient

/-!
# Lifting equality from flag jets to ambient stages

Represent the finite jets by subquotients of two pairs of bounds. A
nonzero geometric solution is only required to act injectively on the
source jet. The Fitting ideal with the jet inclusion equations then
enforces equality of the lifted stages modulo the lower target bound.
To obtain equality of the actual stages one must also cover the lower
bound, which is already necessary for the first stage.
-/

public section

open Function Module Submodule Submodule.Subquotient TauCeti TensorProduct

universe u

namespace LinearMap

variable {R M N V W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (d : M →ₗ[R] N) (b : M →ₗ[R] V →ₗ[R] W) (S : Type u) [CommRing S] [Algebra R S]
    {P Q : Submodule R V} {P' Q' : Submodule R W}
    (hp : ∀ x, P ≤ P'.comap (b x))
    (hq : ∀ x, P ⊓ Q ≤ Q'.comap (b x))
    {n : ℕ} {T : Module.End R (P.Subquotient Q)} {T' : Module.End R (P'.Subquotient Q')}
    {c c' : Fin n → R} {r : Fin n → ℕ}
    {F : Fin (n + 1) → Submodule R (P.Subquotient Q)}
    {G : Fin (n + 1) → Submodule R (P'.Subquotient Q')}
    (H : IsScalarFlag T c r ⊥ ⊤ F) (H' : IsScalarFlag T' c' r ⊥ ⊤ G)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x ∈ ker (d.baseChange K), x ≠ 0 →
        Injective ((b.subquotient₂ hp hq).baseChange₂ K x))

local notation "L" => ker (d.baseChange S)
local notation "D" => (Dual R M ⧸ (range d.dualMap ⊔
  ⨆ j, inclusionRelations (subquotient₂ b hp hq) (F j) (G j)))

include H H' hd hb

/-- On the closed locus of the augmented system, evaluation by the whole
solution line identifies the lifted stages modulo the target denominator.
No embedding of either extended numerator is needed. -/
theorem map₂_ker_baseChange_intermediate_sup_eq
    (h : fittingIdeal R D 0 ≤ RingHom.ker (algebraMap R S)) (j : Fin (n + 1)) :
    map₂ (b.baseChange₂ S) L ((intermediate P Q (F j)).baseChange S) ⊔
      (P' ⊓ Q').baseChange S = (intermediate P' Q' (G j)).baseChange S := by
  obtain ⟨-, he⟩ := (d.fittingIdeal_sup_inclusionRelations_le_ker_iff_of_isScalarFlag
    (b.subquotient₂ hp hq) S H H' hd hb).mp h
  exact b.map₂_baseChange₂_intermediate_sup_eq hp hq _ _ _ (he j)

/-- If the kernel of the extended target inclusion vanishes in the target
jet, the equations on the finite jets together with matching the lower stages
are necessary and sufficient to match all the ambient stages on the
original solution locus. For nested bounds the two intersections in the
statement are simply the lower bounds. -/
theorem fittingIdeal_sup_inclusionRelations_le_ker_and_map₂_inf_eq_iff
    (hi : ker (P'.subtype.baseChange S) ≤ ker ((Q'.comap P'.subtype).mkQ.baseChange S)) :
    fittingIdeal R D 0 ≤ RingHom.ker (algebraMap R S) ∧
      map₂ (b.baseChange₂ S) L ((P ⊓ Q).baseChange S) = (P' ⊓ Q').baseChange S ↔
    fittingIdeal R (Dual R M ⧸ range d.dualMap) 0 ≤ RingHom.ker (algebraMap R S) ∧
      ∀ j, map₂ (b.baseChange₂ S) L ((intermediate P Q (F j)).baseChange S) =
        (intermediate P' Q' (G j)).baseChange S := by
  rw [d.fittingIdeal_sup_inclusionRelations_le_ker_iff_of_isScalarFlag
    (b.subquotient₂ hp hq) S H H' hd hb, and_assoc]
  refine and_congr_right fun _ ↦ ?_
  simp_rw [b.map₂_subquotient₂_baseChange_eq_iff hp hq _ _ _ hi]
  have hle (j) : P ⊓ Q ≤ intermediate P Q (F j) := by
    rw [← intermediate_bot, intermediate_le_intermediate_iff]
    exact bot_le
  constructor
  · rintro ⟨he, h⟩ j
    have hu := map₂_le_map₂_right (f := b.baseChange₂ S) (p := L) (baseChange_mono S (hle j))
    rw [h] at hu
    exact (sup_eq_left.mpr hu).symm.trans (he j)
  · intro he
    have h := he 0
    rw [H.first, H'.first, intermediate_bot, intermediate_bot] at h
    refine ⟨fun j ↦ ?_, h⟩
    rw [he, sup_eq_left]
    apply baseChange_mono
    rw [← intermediate_bot, intermediate_le_intermediate_iff]
    exact bot_le

end LinearMap
