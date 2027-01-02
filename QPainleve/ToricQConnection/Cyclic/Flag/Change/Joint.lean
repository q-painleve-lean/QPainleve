/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Change.Expansion
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint.Basic
import QPainleve.LinearAlgebra.Pi.Basic

/-!
# Comparing simultaneous bounds under changes of end coordinates

A common space of sections may test many rays at once. Neither their
periods nor their cutoffs need to agree. A collection of simultaneous
tests meeting every intermediate position characterizes the comparison
on all factors.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open QPainleve.LaurentSeries TauCeti.LaurentSeries TauCeti Submodule

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module R⟦X⟧ (N i)] [∀ i, Module R⸨X⸩ (N i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (N i)] [∀ i, IsScalarTower R R⟦X⟧ (N i)]
    {F' : ∀ i, N i ≃ₗ[R] N i} {a' : ι → ℤ} {t' : ∀ i, Fin (r i) → R}
    {L' : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (N i)}
    {e : ∀ i, M i ≃ₗ[R] N i} {k : ι → ℤ} {b c : ι → Rˣ}
    (h : ∀ i, IsCyclicCoordinateChange (e i) (k i) (b i) (c i)
      (coordinate R (M i)) (F i) (coordinate R (N i)) (F' i) (m i) (a i) (a' i) (t i) (t' i)
      ((L i).toSubmodule.restrictScalars R) ((L' i).toSubmodule.restrictScalars R))
    {W V : Type*} [AddCommMonoid W] [Module R W] [AddCommMonoid V] [Module R V]
    {f : W →ₗ[R] ∀ i, M i} {g : V →ₗ[R] ∀ i, N i} {T : W →ₗ[R] V} {l : ι → ℤ}
    (hg : ∀ w i, g (T w) i = (unitX : R⸨X⸩ˣ) ^ l i • e i (f w i))

include hg

/-- Pulling a joint bound back through the map of sections compensates
for the prescribed monomial on each factor, even for infinite families. -/
theorem comap_jointPreimage_change (n : ι → ℤ) (j : ∀ i, Fin (r i + 1)) :
    (jointPreimage (fun i ↦ (D i).change (h i)) g (fun i ↦ n i + m i * l i) j).comap T =
      jointPreimage D f n j := by
  rw [jointPreimage_def, jointPreimage_def, Submodule.comap_pi_eq_iInf,
    Submodule.comap_pi_eq_iInf, Submodule.comap_iInf]
  refine iInf_congr fun i ↦ ?_
  simpa only [expansionStep_eq_comap] using
    (D i).comap_expansionStep_change (h i) (g := (LinearMap.proj i).comp g)
      (f := (LinearMap.proj i).comp f) (T := T) (l := l i) (fun w ↦ hg w i) (n i) (j i)

/-- A spanning source determines the transformed family uniquely. One may
test each intermediate position while keeping all other bounds fixed,
or vary the other bounds from one test to the next. -/
theorem change_eq_iff_comap_jointPreimage_eq [Finite ι]
    (E : ∀ i, CyclicEndFlag (p i) (F' i) (m i) (a' i) (t' i) (d i) (L' i))
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    {A : Type*} (n : A → ι → ℤ) (j : A → ∀ i, Fin (r i + 1))
    (hc : ∀ i s, s ≠ 0 → s ≠ Fin.last (r i) → ∃ u, j u i = s) :
    (fun i ↦ (D i).change (h i)) = E ↔ ∀ u,
      (jointPreimage E g (fun i ↦ n u i + m i * l i) (j u)).comap T =
        jointPreimage D f (n u) (j u) := by
  constructor
  · rintro rfl u
    exact comap_jointPreimage_change D h hg _ _
  · intro H
    let B := fun i ↦ (E i).change (h i).symm
    have he : (fun i ↦ (B i).change (h i)) = E := by
      funext i
      exact (E i).change_change_symm (h i)
    have hB : B = D := by
      apply ext_of_jointPreimage_of_cover B hz hf n j hc
      intro u
      rw [← comap_jointPreimage_change B h hg, he, H]
    rw [← hB, he]

end QPainleve.ToricQConnection.CyclicEndFlag
