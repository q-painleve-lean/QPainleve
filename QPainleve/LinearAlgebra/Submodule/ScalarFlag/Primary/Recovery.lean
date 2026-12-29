/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Primary.Restriction
public import QPainleve.RingTheory.Nilpotent.Units

/-! # Recovery of every stage from primary components -/

public section

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {P Q : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}
    {a : ι → R} {b : Fin n → ι}
    (hn : ∀ i, d i ≠ 0 → IsNilpotent (c i - a (b i)))

namespace IsScalarFlag

variable (H : IsScalarFlag T c d Q P F)

include H

include hn in
/-- Keep the steps assigned to one primary component with their
original scalars and ranks. All other steps are stationary. -/
theorem primary [DecidableEq ι] (j : ι)
    (hu : ∀ i, d i ≠ 0 → b i ≠ j → IsUnit (a (b i) - a j))
    (hQ : (∃ i, b i = j ∧ d i ≠ 0) →
      Q ≤ Q.map (T - a j • (1 : Module.End R M)) ⊔ T.maxGenEigenspace (a j)) :
    IsScalarFlag T c (fun i ↦ if b i = j then d i else 0)
      (Q ⊓ T.maxGenEigenspace (a j)) (P ⊓ T.maxGenEigenspace (a j))
      (fun k ↦ F k ⊓ T.maxGenEigenspace (a j)) := by
  refine H.inf_maxGenEigenspace (fun i ↦ b i = j) hQ ?_
    (fun i hi h ↦ (hn i hi).isUnit_sub_of_isUnit_sub (hu i hi h))
  rintro i hi rfl
  exact hn i hi

end IsScalarFlag

variable (hm : Monotone F) (h₀ : F 0 = Q)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)

include hm h₀ hs

omit hs

/-- At each step the new vectors can be lifted from the indicated
primary component. -/
theorem _root_.Monotone.le_sup_primary (i : Fin n)
    (hs' : F i.succ ≠ F i.castSucc →
      ∀ (k : Fin n) (x : M), x ∈ F k.succ → T x - c k • x ∈ F k.castSucc)
    (hn : F i.succ ≠ F i.castSucc →
      ∀ t : Fin n, t ≤ i → F t.succ ≠ F t.castSucc → IsNilpotent (c t - a (b t)))
    (hu : F i.succ ≠ F i.castSucc →
      ∀ k : Fin n, k < i → F k.succ ≠ F k.castSucc → b k ≠ b i → IsUnit (a (b k) - a (b i)))
    (hQ : F i.succ ≠ F i.castSucc →
      Q ≤ Q.map (T - a (b i) • (1 : Module.End R M)) ⊔ T.maxGenEigenspace (a (b i))) :
    F i.succ ≤ F i.castSucc ⊔ T.maxGenEigenspace (a (b i)) := by
  by_cases hi : F i.succ = F i.castSucc
  · exact hi.le.trans le_sup_left
  apply (F i.succ).le_sup_maxGenEigenspace_of_scalar (hm (Fin.castSucc_le_succ i)) (hs' hi i)
    (hm.le_map_sup_maxGenEigenspace h₀ (hs' hi) (hQ hi) i.castSucc _) (hn hi i le_rfl hi)
  intro k hki hkne
  have hlt := Fin.succ_le_castSucc_iff.mp hki
  have hk' := hn hi k hlt.le hkne
  by_cases hk : b k = b i
  · rw [← hk]
    exact .inl hk'
  · exact .inr (hk'.isUnit_sub_of_isUnit_sub (hu hi k hlt hkne hk))

include hs

/-- Recover every stage of a scalar flag from the intersections with
its primary components, together with the original bottom submodule. -/
theorem _root_.Monotone.eq_sup_iSup_inf_maxGenEigenspace (k : Fin (n + 1))
    (hn : ∀ i : Fin n, i.succ ≤ k → F i.succ ≠ F i.castSucc → IsNilpotent (c i - a (b i)))
    (hu : ∀ i : Fin n, i.succ ≤ k → F i.succ ≠ F i.castSucc →
      ∀ t : Fin n, t < i → F t.succ ≠ F t.castSucc → b t ≠ b i → IsUnit (a (b t) - a (b i)))
    (hQ : ∀ i : Fin n, i.succ ≤ k → F i.succ ≠ F i.castSucc →
      Q ≤ Q.map (T - a (b i) • (1 : Module.End R M)) ⊔ T.maxGenEigenspace (a (b i))) :
    F k = Q ⊔ ⨆ j, F k ⊓ T.maxGenEigenspace (a j) := by
  refine le_antisymm ?_ (sup_le (h₀ ▸ hm (Fin.zero_le k)) (iSup_le fun _ ↦ inf_le_left))
  induction k using Fin.induction with
  | zero => rw [h₀]; exact le_sup_left
  | succ i ih =>
    have h := hm (Fin.castSucc_le_succ i)
    have ih' := ih (fun t ht ↦ hn t (ht.trans (Fin.castSucc_le_succ i)))
      (fun t ht ↦ hu t (ht.trans (Fin.castSucc_le_succ i)))
      (fun t ht ↦ hQ t (ht.trans (Fin.castSucc_le_succ i)))
    by_cases hi : F i.succ = F i.castSucc
    · rwa [hi]
    have he := hm.le_sup_primary h₀ i (fun _ ↦ hs)
      (fun _ t ht ↦ hn t (Fin.succ_le_succ_iff.mpr ht))
      (hu i le_rfl) (hQ i le_rfl)
    have hh : F i.succ = F i.castSucc ⊔ (F i.succ ⊓ T.maxGenEigenspace (a (b i))) := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ h, inf_eq_right.mpr he]
    refine hh.le.trans (sup_le (ih'.trans (sup_le_sup le_rfl
      (iSup_mono fun j ↦ inf_le_inf_right _ h))) ?_)
    exact le_sup_of_le_right (le_iSup (fun j ↦ F i.succ ⊓ T.maxGenEigenspace (a j)) (b i))

end Submodule
