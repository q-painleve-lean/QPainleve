/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Change.Lattice
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage

/-!
# Comparing expansion rows after a change of coordinates

Allow a monomial discrepancy between the two expansions. This includes
the shift by one period in passing between the two degree conventions at
infinity. When the old expansion spans, one arbitrary degree per flag
position determines the new flag.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open QPainleve.LaurentSeries TauCeti.LaurentSeries TauCeti Submodule

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module R N] [Module R⟦X⟧ N]
    [Module R⸨X⸩ N] [IsScalarTower R R⟦X⟧ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {p b c : Rˣ} {F : M ≃ₗ[R] M} {F' : N ≃ₗ[R] N} {m r : ℕ} {a a' k : ℤ}
    {t t' : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    {L' : ProjectiveLattice R⟦X⟧ R⸨X⸩ N} {e : M ≃ₗ[R] N}
    (h : IsCyclicCoordinateChange e k b c (coordinate R M) F (coordinate R N) F' m a a' t t'
      (L.toSubmodule.restrictScalars R) (L'.toSubmodule.restrictScalars R))
    (D : CyclicEndFlag p F m a t d L)

variable {W V : Type*} [AddCommMonoid W] [Module R W] [AddCommMonoid V] [Module R V]
    {f : W →ₗ[R] M} {g : V →ₗ[R] N} {T : W →ₗ[R] V} {l : ℤ}

/-- The entire algebraic row is unchanged when the expansion is carried
along by the comparison of the punctured factors. -/
@[simp] theorem expansionStep_change (f : W →ₗ[R] M) :
    (D.change h).expansionStep (e.toLinearMap.comp f) = D.expansionStep f := by
  funext n j
  ext w
  simp only [mem_expansionStep, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    mem_lattice_change]

/-- Jointly change the comparison of punctured spaces and the map of
sections. The monomial in the target shifts degrees by entire periods. -/
theorem comap_expansionStep_change
    (hg : ∀ w, g (T w) = (unitX : R⸨X⸩ˣ) ^ l • e (f w)) (n : ℤ) (j : Fin (r + 1)) :
    ((D.change h).expansionStep g (n + m * l) j).comap T = D.expansionStep f n j := by
  rw [(D.change h).comap_expansionStep (f := e.toLinearMap.comp f) hg, expansionStep_change]

theorem map_expansionStep_change
    (hg : ∀ w, g (T w) = (unitX : R⸨X⸩ˣ) ^ l • e (f w))
    (hT : Function.Surjective T) (n : ℤ) (j : Fin (r + 1)) :
    (D.expansionStep f n j).map T = (D.change h).expansionStep g (n + m * l) j := by
  rw [← D.comap_expansionStep_change h hg n j, map_comap_eq_of_surjective hT]

/-- Recognition of the transported flag using only the source spanning
condition. In particular the map of sections need not be surjective. -/
theorem change_eq_iff_comap_expansionStep_eq (E : CyclicEndFlag p F' m a' t' d L')
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    (hg : ∀ w, g (T w) = (unitX : R⸨X⸩ˣ) ^ l • e (f w)) (n : Fin (r + 1) → ℤ) :
    D.change h = E ↔
      ∀ j, j ≠ 0 → j ≠ Fin.last r →
        D.expansionStep f (n j) j = (E.expansionStep g (n j + m * l) j).comap T := by
  have H := (changeEquiv h p d).eq_symm_apply (x := E) (y := D) |>.symm
  rw [changeEquiv_apply, changeEquiv_symm_apply, D.eq_iff_expansionStep_eq _ hz hf n] at H
  rw [H]
  refine forall_congr' fun j ↦ ?_
  rw [← (E.change h.symm).comap_expansionStep_change h hg (n j) j]
  rw [change_change_symm]

end QPainleve.ToricQConnection.CyclicEndFlag
