/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
import QPainleve.Order.DescendingInterval
import QPainleve.Order.Sequence
import Mathlib.Order.SuccPred.Int

/-! # Properties of finite intervals over a base ring -/

public section

open Module

namespace Submodule

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {F : ℤ → Submodule A M}

/-- On a finite band, consecutive inclusions imply the endpoint inclusion. -/
theorem filtrationInterval_le_of_steps {l r : ℤ}
    (ha : ∀ j, l ≤ j → j < r → F (j + 1) ≤ F j) (h : l ≤ r) : F r ≤ F l := by
  have hm : AntitoneOn F (Set.Icc l r) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro i _ hi hj
    have h' : i + 1 ≤ r := hj.2
    exact ha i hi.1 (by omega)
  exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

/-- If the endpoints of a decreasing band coincide, all its grades vanish.
No condition on the filtration outside the band is needed. -/
theorem subsingleton_grade_of_le {c l j : ℤ} (ha : AntitoneOn F (Set.Icc c l))
    (h : F c ≤ F l) (hj : j ∈ Set.Ico c l) :
    Subsingleton ((F j).Subquotient (F (j + 1))) := by
  have hcl := hj.1.trans hj.2.le
  have hj' := Int.add_one_le_of_lt hj.2
  have h₁ := ha (Set.left_mem_Icc.mpr hcl) ⟨hj.1, hj.2.le⟩ hj.1
  have h₂ := ha ⟨Int.le_add_one hj.1, hj'⟩ (Set.right_mem_Icc.mpr hcl) hj'
  exact Subquotient.subsingleton_iff.mpr (h₁.trans (h.trans h₂))

/-- Finite generation over a coefficient ring on a finite band only requires
the adjacent inclusions and finite grades inside that band. -/
theorem finite_filtrationInterval {R : Type*} [Ring R] [SMul R A]
    [Module R M] [IsScalarTower R A M] {l r : ℤ}
    (ha : ∀ j, l ≤ j → j < r → F (j + 1) ≤ F j) (h : l ≤ r)
    (hf : ∀ j, l ≤ j → j < r → Module.Finite R ((F j).Subquotient (F (j + 1)))) :
    Module.Finite R ((F l).Subquotient (F r)) :=
  QPainleve.interval_of_descending_flag
    (T := fun P Q : Submodule A M ↦ Module.Finite R (P.Subquotient Q))
    (finite_subquotient_flag (R := R)) ha h hf

/-- Noetherian grades give a Noetherian interval over the coefficient ring. -/
theorem isNoetherian_filtrationInterval {R : Type*} [Ring R] [SMul R A]
    [Module R M] [IsScalarTower R A M] {l r : ℤ}
    (ha : ∀ j, l ≤ j → j < r → F (j + 1) ≤ F j) (h : l ≤ r)
    (hn : ∀ j, l ≤ j → j < r → IsNoetherian R ((F j).Subquotient (F (j + 1)))) :
    IsNoetherian R ((F l).Subquotient (F r)) := by
  let T (P Q : Submodule A M) := IsNoetherian R (P.Subquotient Q)
  refine QPainleve.interval_of_descending_flag (T := T) ?_ ha h hn
  refine QPainleve.descending_flag_induction (P := T) (fun U ↦ ?_) ?_
  · change IsNoetherian R (U ⧸ U.comap U.subtype)
    rw [comap_subtype_self]
    infer_instance
  · intro U L N hu hl h₁ h₂
    dsimp only [T] at h₁ h₂ ⊢
    obtain ⟨he, -, -⟩ := Subquotient.shortExact_restrictScalars R hu hl
    exact isNoetherian_of_range_eq_ker _ _ (LinearMap.exact_iff.mp he).symm

/-- An interval of projective grades is projective, also for a
filtration which is not exhaustive. -/
theorem projective_filtrationInterval {R : Type*} [Semiring R] [SMul R A]
    [Module R M] [IsScalarTower R A M] {l r : ℤ}
    (ha : ∀ j, l ≤ j → j < r → F (j + 1) ≤ F j) (h : l ≤ r)
    (hp : ∀ j, l ≤ j → j < r → Projective R ((F j).Subquotient (F (j + 1)))) :
    Projective R ((F l).Subquotient (F r)) :=
  QPainleve.interval_of_descending_flag
    (T := fun P Q : Submodule A M ↦ Projective R (P.Subquotient Q))
    (projective_subquotient_flag (R := R)) ha h hp

/-- An interval of flat grades is flat. Only the grades inside the
interval matter. -/
theorem flat_filtrationInterval {R : Type*} [CommRing R] [SMul R A]
    [Module R M] [IsScalarTower R A M] {l r : ℤ}
    (ha : ∀ j, l ≤ j → j < r → F (j + 1) ≤ F j) (h : l ≤ r)
    (hp : ∀ j, l ≤ j → j < r → Module.Flat R ((F j).Subquotient (F (j + 1)))) :
    Module.Flat R ((F l).Subquotient (F r)) :=
  QPainleve.interval_of_descending_flag
    (T := fun P Q : Submodule A M ↦ Module.Flat R (P.Subquotient Q))
    (flat_subquotient_flag (R := R)) ha h hp

/-- An interval with reversed endpoints contributes a zero subquotient
provided the endpoint inclusion holds in that direction. -/
theorem filtrationInterval_cases {c l : ℤ} (hr : l ≤ c → F c ≤ F l) {T : Prop}
    (inc : c ≤ l → T) (rev : l ≤ c → Subsingleton ((F c).Subquotient (F l)) → T) : T := by
  rcases le_total c l with h | h
  · exact inc h
  · exact rev h (Subquotient.subsingleton_iff.mpr (hr h))

/-- For unordered cuts, only increasing intervals need finite grades. -/
theorem finite_filtrationInterval_of_reverse_le {R : Type*} [Ring R] [SMul R A]
    [Module R M] [IsScalarTower R A M] {c l : ℤ}
    (ha : ∀ j, c ≤ j → j < l → F (j + 1) ≤ F j) (hr : l ≤ c → F c ≤ F l)
    (hf : ∀ j ∈ Set.Ico c l, Module.Finite R ((F j).Subquotient (F (j + 1)))) :
    Module.Finite R ((F c).Subquotient (F l)) :=
  filtrationInterval_cases hr
    (fun h ↦ finite_filtrationInterval ha h fun j hj hj' ↦ hf j ⟨hj, hj'⟩)
    (fun _ _ ↦ inferInstance)

end Submodule
