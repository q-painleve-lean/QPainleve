/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Primary.Equivalence
public import QPainleve.LinearAlgebra.Eigenspace.BaseChange
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange
import QPainleve.LinearAlgebra.TensorProduct.Submodule

/-! # Primary flags after extension of scalars -/

public section

open Module.End

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {P Q : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}

variable (S : Type*) [CommRing S] [Algebra R S] (μ : R)
    (he : (Q ⊓ T.maxGenEigenspace μ).baseChange S =
      Q.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S μ))

include he

/-- Restriction to one primary component commutes with scalar extension at a cut.
For a nonstationary step the scalar minus the centre must be nilpotent or a unit.
Only a nonstationary step with nonunit difference requires bottom lifting. -/
theorem _root_.QPainleve.baseChange_inf_primary (h₀ : F 0 = Q) (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)
    (k : Fin (n + 1))
    (hd : ∀ i : Fin n, i.succ ≤ k → F i.succ ≠ F i.castSucc →
      IsNilpotent (c i - μ) ∨ IsUnit (c i - μ))
    (hl : (∃ i : Fin n, i.succ ≤ k ∧ F i.succ ≠ F i.castSucc ∧ ¬ IsUnit (c i - μ)) →
      Q ≤ Q.map (T - μ • (1 : Module.End R M)) ⊔ T.maxGenEigenspace μ) :
    (F k ⊓ T.maxGenEigenspace μ).baseChange S =
      (F k).baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S μ) := by
  induction k using Fin.induction with
  | zero =>
    rw [h₀]
    exact he
  | succ i ih =>
    have h := hm (Fin.castSucc_le_succ i)
    have hp (t : Fin n) (ht : t.succ ≤ i.castSucc) := hd t (ht.trans (Fin.castSucc_le_succ i))
    specialize ih hp (by
      rintro ⟨t, ht, ht'⟩
      exact hl ⟨t, ht.trans (Fin.castSucc_le_succ i), ht'⟩)
    by_cases heq : F i.succ = F i.castSucc
    · rwa [heq]
    by_cases hunit : IsUnit (c i - μ)
    · rw [(F i.succ).inf_genEigenspace_eq_of_scalar h (hs i) ⊤ hunit, ih]
      exact (((F i.succ).baseChange S).inf_genEigenspace_eq_of_scalar (baseChange_mono S h)
        (fun _ hx ↦ baseChange_apply_sub_smul_mem S (c i) (hs i) hx)
        ⊤ (by rw [← map_sub]; exact hunit.map _)).symm
    have hnil := (hd i le_rfl heq).resolve_right hunit
    have hQ := hl ⟨i, le_rfl, heq, hunit⟩
    have hlift := (F i.succ).le_sup_maxGenEigenspace_of_scalar h (hs i)
      (hm.le_map_sup_maxGenEigenspace h₀ hs hQ i.castSucc hp) hnil
    have he : F i.succ = F i.castSucc ⊔ F i.succ ⊓ T.maxGenEigenspace μ := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ h, inf_eq_right.mpr hlift]
    have hle := (baseChange_mono S (inf_le_right (a := F i.succ))).trans
      (T.baseChange_genEigenspace_le S μ ⊤)
    refine le_antisymm (le_inf (baseChange_mono S inf_le_left) hle) ?_
    conv_lhs => lhs; rw [he, baseChange_sup, sup_comm]
    rw [sup_inf_assoc_of_le _ hle]
    exact sup_le le_rfl (ih.ge.trans (baseChange_mono S (inf_le_inf_right _ h)))

omit he

/-- A single chosen primary flag retains its expected ranks after scalar extension
when the bottom intersection is preserved. This condition, bottom lifting and
injectivity on the upper component are needed only if a retained rank is nonzero. -/
theorem IsScalarFlag.primary_baseChange (H : IsScalarFlag T c d Q P F)
    (p : Fin n → Prop) [DecidablePred p]
    (he : (∃ i, p i ∧ d i ≠ 0) → (Q ⊓ T.maxGenEigenspace μ).baseChange S =
      Q.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S μ))
    (hn : ∀ i, d i ≠ 0 → p i → IsNilpotent (c i - μ))
    (hu : ∀ i, d i ≠ 0 → ¬ p i → IsUnit (c i - μ))
    (hl : (∃ i, p i ∧ d i ≠ 0) → Q ≤ Q.map (T - μ • (1 : Module.End R M)) ⊔ T.maxGenEigenspace μ)
    (hp : (∃ i, p i ∧ d i ≠ 0) →
      Function.Injective ((P ⊓ T.maxGenEigenspace μ).subtype.lTensor S)) :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i))
      (fun i ↦ if p i then d i else 0)
      (Q.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S μ))
      (P.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S μ))
      (fun k ↦ (F k).baseChange S ⊓
        maxGenEigenspace (T.baseChange S) (algebraMap R S μ)) := by
  by_cases ha : ∃ i, p i ∧ d i ≠ 0
  case neg =>
    refine isScalarFlag_iff_forall_step.mpr ⟨by rw [H.first], by rw [H.last], fun i ↦ ?_⟩
    have h := baseChange_mono S (H.monotone (Fin.castSucc_le_succ i))
    have hs := fun x hx ↦ baseChange_apply_sub_smul_mem S (c i) (H.scalar i) (x := x) hx
    let E := maxGenEigenspace (T.baseChange S) (algebraMap R S μ)
    have heq : (F i.succ).baseChange S ⊓ E = (F i.castSucc).baseChange S ⊓ E := by
      by_cases hz : d i = 0
      · rw [H.eq_of_rank_eq_zero hz]
      exact ((F i.succ).baseChange S).inf_genEigenspace_eq_of_scalar h hs ⊤
        (by rw [← map_sub]; exact (hu i hz (fun hi ↦ ha ⟨i, hi, hz⟩)).map _)
    have := Subquotient.subsingleton_iff.mpr heq.le
    refine ⟨heq.ge, inferInstance, inferInstance, ?_, fun x hx ↦ ?_⟩
    · intro x
      rw [Module.rankAtStalk_eq_zero_of_subsingleton]
      split
      · exact (not_not.mp fun hz ↦ ha ⟨i, by assumption, hz⟩).symm
      · rfl
    · exact ⟨hs x hx.1, E.sub_mem
        (mapsTo_maxGenEigenspace_of_comm (Commute.refl _) _ hx.2) (E.smul_mem _ hx.2)⟩
  have A := H.inf_maxGenEigenspace p hl hn hu
  have H' := A.baseChange S (by
    rintro ⟨i, hi⟩
    split at hi
    · exact hp ⟨i, by assumption, hi⟩
    · exact (hi rfl).elim)
  have hd (i : Fin n) (hi : F i.succ ≠ F i.castSucc) :
      IsNilpotent (c i - μ) ∨ IsUnit (c i - μ) := by
    have h : d i ≠ 0 := mt H.eq_of_rank_eq_zero hi
    exact (em (p i)).imp (hn i h) (hu i h)
  have hbc (k : Fin (n + 1)) := QPainleve.baseChange_inf_primary S μ (he ha) H.first H.monotone
    H.scalar k (fun t _ ↦ hd t) (by
      rintro ⟨i, -, hei, hui⟩
      have h : d i ≠ 0 := mt H.eq_of_rank_eq_zero hei
      exact hl ⟨i, not_not.mp (fun h' ↦ hui (hu i h h')), h⟩)
  simpa only [← H.first, ← H.last, hbc] using H'


variable {a : ι → R} (hQ : (⨆ i, Q ⊓ T.maxGenEigenspace (a i)) = Q)

include hQ

/-- A split bottom supplies the intersection identity and the lifting condition
for one centre separated from the rest. -/
theorem _root_.QPainleve.baseChange_inf_primary_of_split (h₀ : F 0 = Q) (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)
    (j : ι) (hu : ∀ i, i ≠ j → IsUnit (a i - a j)) (k : Fin (n + 1))
    (hd : ∀ i : Fin n, i.succ ≤ k → F i.succ ≠ F i.castSucc →
      IsNilpotent (c i - a j) ∨ IsUnit (c i - a j)) :
    (F k ⊓ T.maxGenEigenspace (a j)).baseChange S =
      (F k).baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)) := by
  have hb := Q.baseChange_inf_maxGenEigenspace_of_split S hQ j hu
  refine QPainleve.baseChange_inf_primary S (a j) hb h₀ hm hs k hd ?_
  rintro ⟨i, -⟩
  exact hm.first_le_map_sup_of_split h₀ hs (m := fun _ ↦ ⊤) hQ j hu (Nat.zero_lt_of_lt i.isLt)

/-- The expected ranks hold after extension if the upper primary
component remains embedded whenever a retained rank is nonzero. -/
theorem IsScalarFlag.primary_baseChange_of_split (H : IsScalarFlag T c d Q P F)
    (j : ι) (hs : ∀ i, i ≠ j → IsUnit (a i - a j)) (p : Fin n → Prop) [DecidablePred p]
    (hn : ∀ i, d i ≠ 0 → p i → IsNilpotent (c i - a j))
    (hu : ∀ i, d i ≠ 0 → ¬ p i → IsUnit (c i - a j))
    (hp : (∃ i, p i ∧ d i ≠ 0) →
      Function.Injective ((P ⊓ T.maxGenEigenspace (a j)).subtype.lTensor S)) :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i))
      (fun i ↦ if p i then d i else 0)
      (Q.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)))
      (P.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)))
      (fun k ↦ (F k).baseChange S ⊓
        maxGenEigenspace (T.baseChange S) (algebraMap R S (a j))) := by
  have hb := Q.baseChange_inf_maxGenEigenspace_of_split S hQ j hs
  refine H.primary_baseChange S (a j) p (fun _ ↦ hb) hn hu ?_ hp
  rintro ⟨i, -⟩
  exact H.monotone.first_le_map_sup_of_split H.first H.scalar (m := fun _ ↦ ⊤) hQ j hs
    (Nat.zero_lt_of_lt i.isLt)

end Submodule
