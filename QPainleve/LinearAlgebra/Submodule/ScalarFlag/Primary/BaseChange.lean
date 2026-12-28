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
    {a : ι → R} {b : Fin n → ι}
    (hn : ∀ i, IsNilpotent (c i - a (b i)))

include hn
variable (hQ : (⨆ i, Q ⊓ T.maxGenEigenspace (a i)) = Q)

include hQ

variable (S : Type*) [CommRing S] [Algebra R S]

omit hn in
/-- Restriction to one primary component commutes with scalar extension at a cut.
Each step through the cut may have a nilpotent or unit difference from the centre. -/
theorem baseChange_inf_primary (h₀ : F 0 = Q) (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)
    (j : ι) (hu : ∀ i, i ≠ j → IsUnit (a i - a j)) (k : Fin (n + 1))
    (hd : ∀ i : Fin n, i.succ ≤ k → IsNilpotent (c i - a j) ∨ IsUnit (c i - a j)) :
    (F k ⊓ T.maxGenEigenspace (a j)).baseChange S =
      (F k).baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)) := by
  have hu' (i) (h : i ≠ j) : IsUnit (algebraMap R S (a i) - algebraMap R S (a j)) := by
    rw [← map_sub]
    exact (hu i h).map _
  induction k using Fin.induction with
  | zero =>
    rw [h₀]
    exact baseChange_inf_maxGenEigenspace S hQ j hu'
  | succ i ih =>
    have h := hm (Fin.castSucc_le_succ i)
    specialize ih fun t ht ↦ hd t (ht.trans (Fin.castSucc_le_succ i))
    rcases hd i le_rfl with hnil | hunit
    · have hbot := le_map_sup_of_iSup_inf_maxGenEigenspace j hu
        (first_le_comap_of_scalar h₀ hm hs (Nat.zero_lt_of_lt i.isLt)) hQ
      have hl := le_sup_maxGenEigenspace_of_scalar h (hs i)
        (le_map_sup_maxGenEigenspace h₀ hm hs hbot i.castSucc
          (fun t ht ↦ hd t (ht.trans (Fin.castSucc_le_succ i)))) hnil
      have he : F i.succ = F i.castSucc ⊔ F i.succ ⊓ T.maxGenEigenspace (a j) := by
        rw [inf_comm, ← sup_inf_assoc_of_le _ h, inf_eq_right.mpr hl]
      have hle := (baseChange_mono S (inf_le_right (a := F i.succ))).trans
        (T.baseChange_genEigenspace_le S (a j) ⊤)
      refine le_antisymm (le_inf (baseChange_mono S inf_le_left) hle) ?_
      conv_lhs => lhs; rw [he, baseChange_sup, sup_comm]
      rw [sup_inf_assoc_of_le _ hle]
      exact sup_le le_rfl (ih.ge.trans (baseChange_mono S (inf_le_inf_right _ h)))
    · rw [inf_maxGenEigenspace_eq_of_scalar h (hs i) hunit, ih]
      exact (inf_maxGenEigenspace_eq_of_scalar (baseChange_mono S h)
        (fun _ hx ↦ baseChange_apply_sub_smul_mem S (c i) (hs i) hx)
        (by rw [← map_sub]; exact hunit.map _)).symm

/-- The expected ranks hold after extension if the upper primary
component remains embedded. Other components need not stay embedded. -/
theorem IsScalarFlag.primary_baseChange [DecidableEq ι] (H : IsScalarFlag T c d Q P F)
    (j : ι) (hu : ∀ i, i ≠ j → IsUnit (a i - a j))
    (hp : Function.Injective ((P ⊓ T.maxGenEigenspace (a j)).subtype.lTensor S)) :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i))
      (fun i ↦ if b i = j then d i else 0)
      (Q.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)))
      (P.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)))
      (fun k ↦ (F k).baseChange S ⊓
        maxGenEigenspace (T.baseChange S) (algebraMap R S (a j))) := by
  have hd (i : Fin n) : IsNilpotent (c i - a j) ∨ IsUnit (c i - a j) := by
    by_cases h : b i = j
    · exact .inl (h ▸ hn i)
    · exact .inr ((hn i).isUnit_sub_of_isUnit_sub (hu _ h))
  have H' := H.primary_of_split hn hQ j hu
  have H'' := H'.baseChange S hp
  simpa only [← H.first, ← H.last,
    baseChange_inf_primary hQ S H.first H.monotone H.scalar j hu (hd := fun t _ ↦ hd t)] using H''

end Submodule
