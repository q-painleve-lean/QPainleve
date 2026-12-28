/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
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

variable {ι R M : Type*} [Finite ι]

section

variable [Semiring R] [AddCommMonoid M] [Module R M]
    {F : ι → ℤ → Submodule R M} (ha : ∀ i, Antitone (F i))
    (hex : ∀ i, ⨆ j, F i j = ⊤)

/-- Finite products commute with increasing unions of submodules, including
the empty product. -/
theorem iSup_pi_of_monotone {J : Type*} [LinearOrder J] [Nonempty J]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (G : ∀ i, J → Submodule R (V i)) (hm : ∀ i, Monotone (G i)) :
    (⨆ j, Submodule.pi Set.univ fun i ↦ G i j) =
      Submodule.pi Set.univ fun i ↦ ⨆ j, G i j := by
  have hd : Monotone fun j ↦ Submodule.pi Set.univ fun i ↦ G i j :=
    fun _ _ h ↦ pi_mono fun i _ ↦ hm i h
  apply SetLike.coe_injective
  rw [coe_iSup_of_directed _ hd.directed_le]
  change (⋃ j, Set.univ.pi fun i ↦ (G i j : Set (V i))) =
    Set.univ.pi fun i ↦ (↑(⨆ j, G i j) : Set (V i))
  rw [Set.iUnion_univ_pi_of_monotone (s := fun i j ↦ (G i j : Set (V i)))
    fun i a b h ↦ hm i h]
  simp only [coe_iSup_of_directed _ (hm _).directed_le]

include ha hex in
/-- Tuples of sections admit a common lower bound in the respective
filtrations, including when the indexing type is empty. -/
theorem iSup_pi_neg_nat_eq_top :
    (⨆ n : ℕ, Submodule.pi Set.univ fun i ↦ F i (-(n : ℤ))) = ⊤ := by
  have hm (i : ι) : Monotone fun n : ℕ ↦ F i (-(n : ℤ)) :=
    fun _ _ h ↦ ha i (by omega)
  have he (i : ι) : (⨆ n : ℕ, F i (-(n : ℤ))) = ⊤ := by
    have hi : (⨆ n : ℕ, F i (-(n : ℤ))) = ⨆ j : ℤᵒᵈ, F i (OrderDual.ofDual j) :=
      (show Monotone (fun j : ℤᵒᵈ ↦ F i (OrderDual.ofDual j)) from
        fun _ _ h ↦ ha i h).iSup_comp_eq
        (s := fun n : ℕ ↦ OrderDual.toDual (-(n : ℤ))) fun j ↦
          ⟨(-OrderDual.ofDual j).toNat, show -↑(-OrderDual.ofDual j).toNat ≤ OrderDual.ofDual j by
            omega⟩
    rw [hi]
    exact hex i
  rw [iSup_pi_of_monotone _ hm]
  simp only [he]
  exact pi_top Set.univ

end

variable [Ring R] [AddCommGroup M] [Module R M] {F : ι → ℤ → Submodule R M}
    (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ j, F i j = ⊤)

include ha hex in
/-- Finite generation of the cokernel at one tuple of bounds suffices
for surjectivity at a common lower bound. -/
theorem exists_surjective_pi_mkQ (c : ι → ℤ)
    [Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸
      LinearMap.range (filtrationDiagonal F c))] :
    ∃ n : ℕ, Function.Surjective (filtrationDiagonal F (fun _ ↦ -(n : ℤ))) := by
  simp only [filtrationDiagonal_def] at *
  let Q i := F i (c i)
  let D := filtrationDiagonal F c
  let f := (LinearMap.range D).mkQ ∘ₗ LinearMap.piMap fun i ↦ (Q i).mkQ
  have hf : Function.Surjective f :=
    (mkQ_surjective _).comp (Function.Surjective.piMap fun i ↦ (Q i).mkQ_surjective)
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
    exact (filtrationDiagonal_apply F c x i).symm.trans (congrFun hx i)
  rw [← hz, pi_apply, mkQ_apply, Quotient.eq]
  have hwi := mem_pi.mp (hm (le_max_left n (-l).toNat) hw) i (Set.mem_univ _)
  rw [sub_sub_eq_add_sub, add_sub_right_comm] at hxi
  exact ((F i (-(m : ℤ))).add_mem_iff_left hwi).mp (hle i hxi)

end Submodule
