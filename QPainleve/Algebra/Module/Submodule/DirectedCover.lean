/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.Algebra.Module.Submodule.Finite

/-! # Covering a module by opposite filtrations

When one step of an exhaustive shift has finite quotient, its generators
occur in a bounded part of any other exhaustive filtration. If that part
is preserved by the shift, all later steps are covered as well.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A directed cover supplies representatives of every class of a finite
subquotient in a single member of the cover. -/
theorem exists_le_sup_of_finite_subquotient {ι : Type*} [Nonempty ι]
    {A : ι → Submodule R M} (ha : Directed (· ≤ ·) A)
    {P Q : Submodule R M} (hp : P ≤ (⨆ i, A i) ⊔ Q)
    [Module.Finite R (P.Subquotient Q)] : ∃ i, P ≤ A i ⊔ Q := by
  have hf : (P.map Q.mkQ).FG := by
    have hg : P ⊓ Q ≤ LinearMap.ker Q.mkQ := by rw [ker_mkQ]; exact inf_le_right
    have hm : P ≤ (P.map Q.mkQ).comap Q.mkQ := le_comap_map _ _
    exact Module.Finite.iff_fg.mp (Module.Finite.of_surjective
      (Subquotient.lift Q.mkQ hm hg) (Subquotient.lift_surjective_iff.mpr le_rfl))
  have hd : Directed (· ≤ ·) (fun i ↦ (A i).map Q.mkQ) :=
    ha.mono_comp (· ≤ ·) (g := map Q.mkQ) (fun _ _ h ↦ map_mono h)
  obtain ⟨i, hi⟩ := hf.exists_le_of_le_iSup hd (by
    rw [← map_iSup, LinearMap.map_le_map_iff, ker_mkQ]
    exact hp)
  rw [LinearMap.map_le_map_iff, ker_mkQ] at hi
  exact ⟨i, hi⟩

/-- A shift preserving each member of a directed cover and generating
successive steps from an initial submodule gives a two-term cover. Only
the first step modulo the initial one needs to be finite. -/
theorem exists_sup_eq_top_of_shift {ι : Type*} [Nonempty ι]
    {A : ι → Submodule R M} {B : ℕ → Submodule R M} {T : Module.End R M}
    (ha : Directed (· ≤ ·) A) (hea : (⨆ i, A i) = ⊤) (heb : (⨆ n, B n) = ⊤)
    (hta : ∀ i, (A i).map T ≤ A i) (htb : ∀ n, (B n).map T = B (n + 1))
    [Module.Finite R ((B 1).Subquotient (B 0))] :
    ∃ i, A i ⊔ B 0 = ⊤ := by
  obtain ⟨i, hi⟩ := exists_le_sup_of_finite_subquotient ha
    (show B 1 ≤ (⨆ i, A i) ⊔ B 0 by rw [hea, top_sup_eq]; exact le_top)
  refine ⟨i, top_unique ?_⟩
  rw [← heb]
  refine iSup_le fun n ↦ ?_
  induction n with
  | zero => exact le_sup_right
  | succ k ih =>
    rw [← htb]
    refine (map_mono ih).trans ?_
    rw [map_sup, htb]
    exact sup_le ((hta i).trans le_sup_left) hi

end Submodule
