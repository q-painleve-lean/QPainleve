/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
import QPainleve.LinearAlgebra.Pi.Semiconj
import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Decomposition

/-!
# Testing periodic flags by simultaneous bounds

At each ray one may place each flag position in any degree. The tests on
different rays may be combined arbitrarily, as long as all positions are
represented. The first position is redundant since it is the last one in
the next degree. Separation of slopes is what allows us to test several
rays at once.
-/

public section

open scoped PowerSeries LaurentSeries
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Function LinearMap

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R S ι : Type*} [CommRing R] [CommRing S] [Finite ι]
    {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (M i)] [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R R⟦X⟧ (M i)] [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    [∀ i, Module S (N i)] [∀ i, Module S⸨X⸩ (N i)]
    [∀ i, Module R⸨X⸩ (N i)] [∀ i, Module S⟦X⟧ (N i)]
    [∀ i, IsScalarTower S S⟦X⟧ (N i)]
    [∀ i, IsScalarTower S⟦X⟧ S⸨X⸩ (N i)]
    {p : ι → Rˣ} {q : ι → Sˣ} {F : ∀ i, M i ≃ₗ[R] M i} {G : ∀ i, N i ≃ₗ[S] N i}
    {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {t' : ∀ i, Fin (r i) → S} {d' : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    {L' : ∀ i, ProjectiveLattice S⟦X⟧ S⸨X⸩ (N i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    (E : ∀ i, CyclicEndFlag (q i) (G i) (m i) (a i) (t' i) (d' i) (L' i))
    {φ : R⟦X⟧ →+* S⟦X⟧} (hx : φ PowerSeries.X = PowerSeries.X)
    (hl : ∀ i c x, algebraMap R⟦X⟧ R⸨X⸩ c • x = φ c • (x : N i))
    (hs : Injective fun i ↦ (a i : ℚ) / m i)
    {B : (∀ i, M i) →ₗ[R⸨X⸩] (∀ i, N i)}
    (hb : Semiconj B (fun x i ↦ F i (x i)) (fun y i ↦ G i (y i)))

include hx hl hs hb

/-- A family of simultaneous tests detects each individual bound, with
no bijectivity or flatness assumption on the horizontal map. The tests
may be made across a change of coefficients preserving the parameter. -/
theorem forall_mem_lattice_imp_iff_of_injective_slope
    {T : Type*} (k : T → ι → ℤ) (s : T → ∀ i, Fin (r i + 1))
    (cover : ∀ i j, j ≠ 0 ∨ j = Fin.last (r i) → ∃ t, s t i = j) :
    (∀ t x, (∀ i, x i ∈ (D i).lattice (k t i) (s t i)) →
      ∀ i, B x i ∈ (E i).lattice (k t i) (s t i)) ↔
      ∀ i n j x, x i ∈ (D i).lattice n j → B x i ∈ (E i).lattice n j := by
  classical
  refine ⟨fun h ↦ ?_, fun h t x hx i ↦ h i _ _ x (hx i)⟩
  let b (i : ι) := proj i ∘ₗ B ∘ₗ single R⸨X⸩ M i
  have hf (i : ι) := map_zero (F i)
  have he : B = piMap b :=
    HasLatticeSlope.eq_piMap (fun i ↦ (D i).hasLatticeSlope) hf hx
      (fun i ↦ (E i).hasLatticeSlope) (fun i ↦ (G i).injective)
      (fun _ _ hij ↦ hs.ne hij) hb hl
  intro i
  have hz (x : M i) : b i ((unitX : R⸨X⸩ˣ) • x) = (unitX : S⸨X⸩ˣ) • b i x := by
    rw [Units.smul_def, Units.smul_def, ← algebraMap_isUnit_X_unit_eq_unitX,
      ← algebraMap_isUnit_X_unit_eq_unitX, IsUnit.unit_spec, IsUnit.unit_spec,
      map_smul, hl, hx, algebraMap_smul]
  have hF : Semiconj (b i) (F i) (G i) := hb.block hf i i
  have htest (n : ℤ) (j : Fin (r i + 1)) (hj : j ≠ 0 ∨ j = Fin.last (r i)) :
      Set.MapsTo (b i) ((D i).lattice n j) ((E i).lattice n j) := by
    obtain ⟨t, rfl⟩ := cover i j hj
    rw [(D i).mapsTo_lattice_iff (E i) hz hF,
      ← (D i).mapsTo_lattice_iff (E i) hz hF (k t i)]
    intro x hmem
    let P (l : ι) := ((D l).lattice (k t l) (s t l)).toSubmodule
    exact h t (single R⸨X⸩ M i x) (fun l ↦ Submodule.mem_pi.mp
      (Submodule.le_comap_single_pi P (I := Set.univ) (i := i) hmem) l (Set.mem_univ l)) i
  intro n j x hx
  rw [he]
  change b i (x i) ∈ _
  by_cases hj : j = 0
  · subst j
    rw [lattice_first] at hx ⊢
    exact htest _ _ (.inr rfl) hx
  · exact htest _ _ (.inl hj) hx

omit hx hl hb in
/-- For an isomorphism of punctured modules, equality of the simultaneous
bounds detects equality of every individual bound. Neither flag is
required to have strictly increasing ranks. -/
theorem forall_mem_lattice_iff_of_injective_slope
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module R⟦X⟧ (P i)] [∀ i, Module R⸨X⸩ (P i)]
    [∀ i, IsScalarTower R R⟦X⟧ (P i)] [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (P i)]
    {u : ι → Rˣ} {H : ∀ i, P i ≃ₗ[R] P i} {v : ∀ i, Fin (r i) → R}
    {K : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (P i)}
    (E : ∀ i, CyclicEndFlag (u i) (H i) (m i) (a i) (v i) (d' i) (K i))
    (e : (∀ i, M i) ≃ₗ[R⸨X⸩] (∀ i, P i))
    (he : Semiconj e (fun x i ↦ F i (x i)) (fun y i ↦ H i (y i)))
    {T : Type*} (k : T → ι → ℤ) (s : T → ∀ i, Fin (r i + 1))
    (cover : ∀ i j, j ≠ 0 ∨ j = Fin.last (r i) → ∃ t, s t i = j) :
    (∀ t x, (∀ i, x i ∈ (D i).lattice (k t i) (s t i)) ↔
      ∀ i, e x i ∈ (E i).lattice (k t i) (s t i)) ↔
      ∀ i n j x, x i ∈ (D i).lattice n j ↔ e x i ∈ (E i).lattice n j := by
  refine ⟨fun h ↦ ?_, fun h t x ↦ forall_congr' fun i ↦ h i _ _ x⟩
  have hf := (forall_mem_lattice_imp_iff_of_injective_slope D E
    (φ := RingHom.id R⟦X⟧) rfl (fun _ _ _ ↦ algebraMap_smul _ _ _) hs
    (B := e.toLinearMap) he k s cover).mp fun t x ↦ (h t x).mp
  have hr := (forall_mem_lattice_imp_iff_of_injective_slope E D
    (φ := RingHom.id R⟦X⟧) rfl (fun _ _ _ ↦ algebraMap_smul _ _ _) hs
    (B := e.symm.toLinearMap) (he.inverse_left e.symm_apply_apply e.apply_symm_apply)
    k s cover).mp fun t y ↦ by simpa using (h t (e.symm y)).mpr
  exact fun i n j x ↦ ⟨hf i n j x, by simpa using hr i n j (e x)⟩

end QPainleve.ToricQConnection.CyclicEndFlag
