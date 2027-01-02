/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace
public import QPainleve.Algebra.Module.Filtration.Diagonal.Projective
public import QPainleve.Algebra.Module.Filtration.Diagonal.Rank
import QPainleve.Algebra.Module.Filtration.Grade.Lattice

/-! # Intervals of simultaneous bounds on rays positive on a character -/

public section

open Function Module Submodule TauCeti

namespace QPainleve.IntegralTorus

universe u

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R : Type*} {M : Type u} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (hD : Surjective (filtrationDiagonal P d))

variable {κ : Type*} [Finite κ] {e : κ → ι} (hi : Injective e) {w : κ → N}
    (heq : ∀ i, IsRayEquivariant a (w i) (P (e i)))
    (hanti : ∀ i, Antitone (P (e i)))
    (m : Dual ℤ N) (hm : ∀ i, 0 < m (w i))

include heq hanti in
omit [Finite κ] in
private theorem property_increasing_grade {c l : κ → ℤ}
    (Q : ∀ X : Type u, [AddCommGroup X] → [Module R X] → Prop)
    (hzero : ∀ X : Type u, [AddCommGroup X] → [Module R X] → [Subsingleton X] → Q X)
    (hcongr : ∀ {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y],
      (X ≃ₗ[R] Y) → Q X → Q Y)
    (hu : ∀ i, ¬ P (e i) (c i) ≤ P (e i) (l i) → ∃ t : Dual ℤ N, t (w i) = 1)
    (hQ : ∀ i, ¬ P (e i) (c i) ≤ P (e i) (l i) →
      Q ((P (e i) 0).Subquotient (P (e i) 1)))
    (i : κ) (j : ℤ) (hj : j ∈ Set.Ico (c i) (l i)) :
    Q ((P (e i) j).Subquotient (P (e i) (j + 1))) := by
  by_cases hij : P (e i) (c i) ≤ P (e i) (l i)
  · have := subsingleton_grade_of_le ((hanti i).antitoneOn _) hij hj
    exact hzero _
  obtain ⟨E⟩ := nonempty_gradeEquiv_of_lattice_shifts (F := P (e i))
    (fun t ↦ (exists_ray_shift (F := fun i ↦ P (e i)) heq t).imp fun _ h ↦ h.1 i)
    (hu i hij) j
  exact hcongr E (hQ i hij)

include hD hi heq hanti hm in
/-- Finiteness only requires the corresponding property on nonzero row intervals. -/
theorem finite_intersectionStep_subquotient_of_positive_character
    (c l : κ → ℤ)
    (hu : ∀ i, ¬ P (e i) (c i) ≤ P (e i) (l i) → ∃ t : Dual ℤ N, t (w i) = 1)
    (hfin : ∀ i, ¬ P (e i) (c i) ≤ P (e i) (l i) →
      Module.Finite R ((P (e i) 0).Subquotient (P (e i) 1))) :
    let F i := P (e i)
    Module.Finite R ((intersectionStep F c).Subquotient (intersectionStep F l)) := by
  exact finite_intersectionStep_subquotient
    (fun i _ _ _ ↦ hanti i (Int.le_add_one le_rfl)) (fun i h ↦ hanti i h)
    (independentLifts_of_positive_character hD hi heq hanti m hm c l)
    (property_increasing_grade heq hanti (fun X ↦ Module.Finite R X)
      (fun _ ↦ inferInstance) (fun E h ↦ Module.Finite.equiv E) hu hfin)

include hD hi heq hanti hm in
/-- Projectivity only requires the corresponding property on nonzero row intervals. -/
theorem projective_intersectionStep_subquotient_of_positive_character
    (c l : κ → ℤ)
    (hu : ∀ i, ¬ P (e i) (c i) ≤ P (e i) (l i) → ∃ t : Dual ℤ N, t (w i) = 1)
    (hproj : ∀ i, ¬ P (e i) (c i) ≤ P (e i) (l i) →
      Projective R ((P (e i) 0).Subquotient (P (e i) 1))) :
    let F i := P (e i)
    Projective R ((intersectionStep F c).Subquotient (intersectionStep F l)) := by
  exact projective_intersectionStep_subquotient
    (fun i _ _ _ ↦ hanti i (Int.le_add_one le_rfl)) (fun i h ↦ hanti i h)
    (independentLifts_of_positive_character hD hi heq hanti m hm c l)
    (property_increasing_grade heq hanti (fun X ↦ Projective R X)
      (fun _ ↦ inferInstance) (fun E h ↦ Projective.of_equiv E) hu hproj)

include hD hi heq hanti hm in
/-- The rank counts increasing steps. Primitivity identifies each crossed grade
with the initial grade, even when both endpoint submodules coincide. -/
theorem rankAtStalk_intersectionStep_subquotient_of_positive_character
    (c l : κ → ℤ)
    (hu : ∀ i, c i < l i → ∃ t : Dual ℤ N, t (w i) = 1)
    (hfin : ∀ i, ¬ P (e i) (c i) ≤ P (e i) (l i) →
      Module.Finite R ((P (e i) 0).Subquotient (P (e i) 1)))
    (hflat : ∀ i, ¬ P (e i) (c i) ≤ P (e i) (l i) →
      Module.Flat R ((P (e i) 0).Subquotient (P (e i) 1)))
    (p : PrimeSpectrum R) :
    let F i := P (e i)
    rankAtStalk ((intersectionStep F c).Subquotient (intersectionStep F l)) p =
      ∑ᶠ i, (l i - c i).toNat * rankAtStalk ((F i 0).Subquotient (F i 1)) p := by
  let F i := P (e i)
  have hl := independentLifts_of_positive_character hD hi heq hanti m hm c l
  have hstep (i : κ) (j : ℤ) (_ : c i ≤ j) (_ : j < l i) :
      F i (j + 1) ≤ F i j := hanti i (Int.le_add_one le_rfl)
  have ht i (t : Dual ℤ N) := (exists_ray_shift (F := F) heq t).imp fun _ h ↦ h.1 i
  have hu' (i : κ) (h : ¬ F i (c i) ≤ F i (l i)) :=
    hu i (lt_of_not_ge fun h' ↦ h (hanti i h'))
  refine (rankAtStalk_intersectionStep_subquotient hstep (fun i h ↦ hanti i h) hl
    (property_increasing_grade heq hanti (fun X ↦ Module.Finite R X)
      (fun _ ↦ inferInstance) (fun E h ↦ Module.Finite.equiv E) hu' hfin)
    (property_increasing_grade heq hanti (fun X ↦ Module.Flat R X)
      (fun _ ↦ inferInstance) (fun E h ↦ Module.Flat.of_linearEquiv E.symm) hu' hflat) p).trans ?_
  refine finsum_congr fun i ↦ ?_
  dsimp only [F]
  by_cases hlt : c i < l i
  · simp [rankAtStalk_grade_of_lattice_shifts (F := P (e i)) (ht i) (hu i hlt), Int.card_Ico]
  · rw [Int.toNat_eq_zero.mpr (sub_nonpos.mpr (not_lt.mp hlt)), zero_mul]
    exact Finset.sum_eq_zero fun j _ ↦ (hlt (j.property.1.trans_lt j.property.2)).elim

end QPainleve.IntegralTorus
