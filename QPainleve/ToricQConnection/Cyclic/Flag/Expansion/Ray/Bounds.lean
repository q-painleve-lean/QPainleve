/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage
import QPainleve.Algebra.Module.Submodule.Directed.Basic

/-!
# Joint separation and common pole bounds for ray filtrations

The initial degree may vary independently with the ray, allowing the
period shift at infinity. The intersection tests injectivity of the
combined expansion, without requiring any individual factor to detect
all sections. For a finite family a single integer suffices to bound the
poles of any given section.
-/

public section

open scoped PowerSeries LaurentSeries
open TauCeti Submodule

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    {W : Type*} [AddCommMonoid W] [Module R W] (f : W →ₗ[R] ∀ i, M i)
    (k : ι → ℤ) (j : ∀ i, Fin (r i + 1))

local notation "π(" i ")" => (LinearMap.proj i ∘ₗ f)

/-- Simultaneous lattice bounds are exactly intersections of the ray steps. -/
theorem jointPreimage_eq_iInf_expansionStep :
    jointPreimage D f k j = ⨅ i, (D i).expansionStep π(i) (k i) (j i) := by
  ext w
  simp only [mem_jointPreimage, mem_iInf, mem_expansionStep,
    LinearMap.comp_apply, LinearMap.proj_apply]

/-- Joint separation can be checked on the combined expansion. -/
@[simp↓] theorem iInf₂_expansionStep :
    (⨅ i, ⨅ n : ℤ, (D i).expansionStep π(i) (n + k i) (j i)) = LinearMap.ker f := by
  have he (i : ι) : (⨅ n : ℤ, (D i).expansionStep π(i) (n + k i) (j i)) = LinearMap.ker π(i) :=
    (Equiv.iInf_comp (g := fun n ↦ (D i).expansionStep π(i) n (j i)) (Equiv.addRight (k i))).trans
      ((D i).iInf_expansionStep π(i) (j i))
  simp only [he]
  exact (LinearMap.ker_pi (fun i ↦ π(i))).symm

/-- It suffices to raise all degrees simultaneously. -/
@[simp↓] theorem iInf_jointPreimage :
    (⨅ n : ℤ, jointPreimage D f (fun i ↦ n + k i) j) = LinearMap.ker f := by
  simp only [jointPreimage_eq_iInf_expansionStep]
  rw [iInf_comm]
  exact iInf₂_expansionStep D f k j

theorem iInf_jointPreimage_eq_bot_iff :
    (⨅ n : ℤ, jointPreimage D f (fun i ↦ n + k i) j) = ⊥ ↔ Function.Injective f := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup R
  rw [iInf_jointPreimage, LinearMap.ker_eq_bot]

/-- For finitely many rays, lowering all bounds together exhausts the source,
including when some bounds cut out intermediate steps of a flag. -/
@[simp↓] theorem iSup_jointPreimage [Finite ι] :
    (⨆ n : ℤ, jointPreimage D f (fun i ↦ n + k i) j) = ⊤ := by
  let P (n : ℤᵒᵈ) (i : ι) := (D i).expansionStep π(i) (OrderDual.ofDual n + k i) (j i)
  have ha : Monotone P :=
    fun _ _ h i ↦ (D i).expansionStep_antitone π(i) (j i) (add_le_add_left h _)
  have he (i : ι) : (⨆ n, P n i) = ⊤ :=
    (Equiv.iSup_comp (g := fun n ↦ (D i).expansionStep π(i) n (j i)) (Equiv.addRight (k i))).trans
      ((D i).iSup_expansionStep π(i) (j i))
  simp only [jointPreimage_eq_iInf_expansionStep]
  change (⨆ n, ⨅ i, P n i) = ⊤
  rw [iSup_iInf_eq_iInf_iSup_of_monotone ha]
  simp [he]

/-- Raising all cuts together shrinks the space of bounded sections. -/
theorem antitone_jointPreimage_add :
    Antitone fun n : ℤ ↦ jointPreimage D f (fun i ↦ n + k i) j := by
  intro n m h
  simp only [jointPreimage_eq_iInf_expansionStep]
  exact iInf_mono fun i ↦ (D i).expansionStep_antitone π(i) (j i) (add_le_add_left h _)

/-- A single degree shift suffices to bound the poles of a section. -/
theorem exists_mem_jointPreimage_add [Finite ι] (w : W) :
    ∃ n : ℤ, w ∈ jointPreimage D f (fun i ↦ n + k i) j :=
  (mem_iSup_of_directed _ (antitone_jointPreimage_add D f k j).directed_le).mp
    (by rw [iSup_jointPreimage]; exact mem_top)

end QPainleve.ToricQConnection.CyclicEndFlag
