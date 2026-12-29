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
    (hl : Q ≤ Q.map (T - μ • (1 : Module.End R M)) ⊔ T.maxGenEigenspace μ)
    (he : (Q ⊓ T.maxGenEigenspace μ).baseChange S =
      Q.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S μ))

include hl he

/-- Restriction to one primary component commutes with scalar extension at a cut.
Each step through the cut may have a nilpotent or unit difference from the centre. -/
theorem baseChange_inf_primary (h₀ : F 0 = Q) (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)
    (k : Fin (n + 1))
    (hd : ∀ i : Fin n, i.succ ≤ k → IsNilpotent (c i - μ) ∨ IsUnit (c i - μ)) :
    (F k ⊓ T.maxGenEigenspace μ).baseChange S =
      (F k).baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S μ) := by
  induction k using Fin.induction with
  | zero =>
    rw [h₀]
    exact he
  | succ i ih =>
    have h := hm (Fin.castSucc_le_succ i)
    have hp (t : Fin n) (ht : t.succ ≤ i.castSucc) := hd t (ht.trans (Fin.castSucc_le_succ i))
    specialize ih hp
    rcases hd i le_rfl with hnil | hunit
    · have hlift := le_sup_maxGenEigenspace_of_scalar h (hs i)
        (le_map_sup_maxGenEigenspace h₀ hm hs hl i.castSucc hp) hnil
      have he : F i.succ = F i.castSucc ⊔ F i.succ ⊓ T.maxGenEigenspace μ := by
        rw [inf_comm, ← sup_inf_assoc_of_le _ h, inf_eq_right.mpr hlift]
      have hle := (baseChange_mono S (inf_le_right (a := F i.succ))).trans
        (T.baseChange_genEigenspace_le S μ ⊤)
      refine le_antisymm (le_inf (baseChange_mono S inf_le_left) hle) ?_
      conv_lhs => lhs; rw [he, baseChange_sup, sup_comm]
      rw [sup_inf_assoc_of_le _ hle]
      exact sup_le le_rfl (ih.ge.trans (baseChange_mono S (inf_le_inf_right _ h)))
    · rw [inf_maxGenEigenspace_eq_of_scalar h (hs i) hunit, ih]
      exact (inf_maxGenEigenspace_eq_of_scalar (baseChange_mono S h)
        (fun _ hx ↦ baseChange_apply_sub_smul_mem S (c i) (hs i) hx)
        (by rw [← map_sub]; exact hunit.map _)).symm

/-- A single chosen primary flag retains its expected ranks after scalar extension
if the upper primary component stays embedded and the bottom intersection is preserved. -/
theorem IsScalarFlag.primary_baseChange (H : IsScalarFlag T c d Q P F)
    (p : Fin n → Prop) [DecidablePred p]
    (hn : ∀ i, p i → IsNilpotent (c i - μ)) (hu : ∀ i, ¬ p i → IsUnit (c i - μ))
    (hp : Function.Injective ((P ⊓ T.maxGenEigenspace μ).subtype.lTensor S)) :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i))
      (fun i ↦ if p i then d i else 0)
      (Q.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S μ))
      (P.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S μ))
      (fun k ↦ (F k).baseChange S ⊓
        maxGenEigenspace (T.baseChange S) (algebraMap R S μ)) := by
  have H' := (H.inf_maxGenEigenspace hl p hn hu).baseChange S hp
  have hd (i : Fin n) := (em (p i)).imp (hn i) (hu i)
  simpa only [← H.first, ← H.last, baseChange_inf_primary S μ hl he H.first H.monotone
    H.scalar (hd := fun t _ ↦ hd t)] using H'

omit hl he

variable {a : ι → R} (hQ : (⨆ i, Q ⊓ T.maxGenEigenspace (a i)) = Q)

include hQ

/-- A split bottom supplies the intersection identity and the lifting condition
for one centre separated from the rest. -/
theorem baseChange_inf_primary_of_split (h₀ : F 0 = Q) (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)
    (j : ι) (hu : ∀ i, i ≠ j → IsUnit (a i - a j)) (k : Fin (n + 1))
    (hd : ∀ i : Fin n, i.succ ≤ k → IsNilpotent (c i - a j) ∨ IsUnit (c i - a j)) :
    (F k ⊓ T.maxGenEigenspace (a j)).baseChange S =
      (F k).baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)) := by
  have hb := baseChange_inf_genEigenspace S ⊤ hQ j (fun i hi ↦ by
    rw [← map_sub]
    exact (hu i hi).map _)
  cases n with
  | zero =>
    have hk : k = 0 := by omega
    rwa [hk, h₀]
  | succ n =>
    exact baseChange_inf_primary S (a j) (le_map_sup_of_iSup_inf_maxGenEigenspace j hu
      (first_le_comap_of_scalar h₀ hm hs (Nat.succ_pos n)) hQ) hb h₀ hm hs k hd

/-- The expected ranks hold after extension if the upper primary
component remains embedded. Other components need not stay embedded. -/
theorem IsScalarFlag.primary_baseChange_of_split (H : IsScalarFlag T c d Q P F)
    (j : ι) (hs : ∀ i, i ≠ j → IsUnit (a i - a j)) (p : Fin n → Prop) [DecidablePred p]
    (hn : ∀ i, p i → IsNilpotent (c i - a j)) (hu : ∀ i, ¬ p i → IsUnit (c i - a j))
    (hp : Function.Injective ((P ⊓ T.maxGenEigenspace (a j)).subtype.lTensor S)) :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i))
      (fun i ↦ if p i then d i else 0)
      (Q.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)))
      (P.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)))
      (fun k ↦ (F k).baseChange S ⊓
        maxGenEigenspace (T.baseChange S) (algebraMap R S (a j))) := by
  cases n with
  | zero =>
    refine ⟨by rw [H.first], by rw [H.last], fun _ _ h ↦ inf_le_inf_right _
      (baseChange_mono S (H.monotone h)), ?_, ?_, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i
  | succ n =>
    exact H.primary_baseChange S (a j) (le_map_sup_of_iSup_inf_maxGenEigenspace j hs
      (first_le_comap_of_scalar H.first H.monotone H.scalar (Nat.succ_pos n)) hQ)
      (baseChange_inf_genEigenspace S ⊤ hQ j (fun i hi ↦ by
        rw [← map_sub]
        exact (hs i hi).map _)) p hn hu hp

end Submodule
