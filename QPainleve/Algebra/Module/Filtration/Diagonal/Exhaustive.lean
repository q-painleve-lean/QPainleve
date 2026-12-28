/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Pi
import TauCeti.Algebra.Module.Submodule.Finite
import Mathlib.Data.Fintype.Order

/-!
# Killing a finitely generated diagonal cokernel

The diagonal for a finite collection of exhaustive filtrations is
surjective sufficiently far down if its cokernel at any one tuple of
bounds is finitely generated.
-/

public section

namespace Submodule

open LinearMap

variable {ι R M : Type*} [Finite ι] [Ring R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} (ha : ∀ i, Antitone (F i))
    (hex : ∀ i, ⨆ j, F i j = ⊤)

include ha hex in
/-- Tuples of sections admit a common lower bound in the respective
filtrations, including when the indexing type is empty. -/
theorem iSup_pi_neg_nat_eq_top :
    (⨆ n : ℕ, Submodule.pi Set.univ fun i ↦ F i (-(n : ℤ))) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have h (i : ι) : ∃ k, x i ∈ F i k :=
    (mem_iSup_of_directed _ (ha i).directed_le).mp (by rw [hex]; exact mem_top)
  choose k hk using h
  obtain ⟨l, hl⟩ := Finite.bddBelow_range k
  refine (le_iSup (fun n : ℕ ↦ Submodule.pi Set.univ (fun i ↦ F i (-(n : ℤ))))
    (-l).toNat) ?_
  exact mem_pi.mpr fun i _ ↦ ha i (le_trans (by omega : -↑(-l).toNat ≤ l)
    (hl (Set.mem_range_self i))) (hk i)

include ha hex in
/-- Finite generation of the cokernel at one tuple of bounds suffices
for surjectivity at a common lower bound. -/
theorem exists_surjective_pi_mkQ (c : ι → ℤ)
    [Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸
      LinearMap.range (LinearMap.pi fun i ↦ (F i (c i)).mkQ))] :
    ∃ n : ℕ, Function.Surjective (LinearMap.pi fun i ↦ (F i (-(n : ℤ))).mkQ) := by
  let Q i := F i (c i)
  let D := LinearMap.pi fun i ↦ (Q i).mkQ
  let f := (LinearMap.range D).mkQ ∘ₗ LinearMap.piMap fun i ↦ (Q i).mkQ
  have hf : Function.Surjective f := by
    refine (mkQ_surjective _).comp ?_
    intro y
    choose z hz using fun i ↦ (Q i).mkQ_surjective (y i)
    exact ⟨z, funext hz⟩
  let A (n : ℕ) := Submodule.pi Set.univ (fun i ↦ F i (-(n : ℤ)))
  have hm : Monotone A := fun _ _ hab ↦ pi_mono fun i _ ↦ ha i (by omega)
  have he : (⨆ n, (A n).map f) = ⊤ := by
    rw [← Submodule.map_iSup, show ⨆ n, A n = ⊤ from iSup_pi_neg_nat_eq_top ha hex, map_top,
      range_eq_top.mpr hf]
  have hfg : (⊤ : Submodule R ((∀ i, M ⧸ Q i) ⧸ LinearMap.range D)).FG := Module.Finite.fg_top
  obtain ⟨n, hn⟩ := hfg.exists_le_of_le_iSup
    (show Monotone (fun n ↦ (A n).map f) from fun _ _ h ↦ map_mono (hm h)).directed_le he.ge
  obtain ⟨l, hl⟩ := Finite.bddBelow_range c
  let m := max n (-l).toNat
  have hle (i : ι) : Q i ≤ F i (-(m : ℤ)) :=
    ha i ((show -(m : ℤ) ≤ l by dsimp [m]; omega).trans (hl (Set.mem_range_self i)))
  refine ⟨m, fun y ↦ ?_⟩
  choose z hz using fun i ↦ Quotient.mk_surjective _ (y i)
  obtain ⟨w, hw, hwe⟩ := hn (mem_top (x := f z))
  have hd : (fun i ↦ (Q i).mkQ (z i)) - (fun i ↦ (Q i).mkQ (w i)) ∈ LinearMap.range D :=
    (Quotient.eq _).mp hwe.symm
  obtain ⟨x, hx⟩ := hd
  refine ⟨x, funext fun i ↦ ?_⟩
  have hxi : x - (z i - w i) ∈ Q i := by
    apply (Quotient.eq _).mp
    rw [Quotient.mk_sub]
    exact congrFun hx i
  rw [← hz, pi_apply, mkQ_apply, Quotient.eq]
  have hwi := mem_pi.mp (hm (le_max_left n (-l).toNat) hw) i (Set.mem_univ _)
  rw [sub_sub_eq_add_sub, add_sub_right_comm] at hxi
  exact ((F i (-(m : ℤ))).add_mem_iff_left hwi).mp (hle i hxi)

end Submodule
