/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.LinearAlgebra.Quotient.Pi
import QPainleve.LinearAlgebra.Pi.Basic
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Surjectivity of an increasing family of quotient diagonals

A finite cokernel at one bound allows simultaneous lifting at the limit to be
tested at one finite stage. Some of the quotient conditions can stay fixed.
-/

public section

namespace Submodule

open LinearMap Function

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Simultaneous lifting amounts to spanning the product by constant tuples
and tuples satisfying the individual conditions. -/
theorem surjective_pi_mkQ_iff_range_const_sup (P : ι → Submodule R M) :
    Surjective (LinearMap.pi fun i ↦ (P i).mkQ) ↔
      LinearMap.range (LinearMap.const : M →ₗ[R] ι → M) ⊔ pi Set.univ P = ⊤ := by
  let f := LinearMap.piMap fun i ↦ (P i).mkQ
  have hf : Surjective f := Surjective.piMap fun i ↦ (P i).mkQ_surjective
  change Surjective (f ∘ₗ LinearMap.const) ↔ _
  rw [← range_eq_top, range_comp, LinearMap.map_eq_top_iff (range_eq_top.mpr hf)]
  simp only [f, ker_piMap, ker_mkQ]

/-- For increasing conditions, a finite cokernel at a common tighter
bound implies that the diagonal is onto at the union exactly when it is
onto at some stage past the given bound. No finite generation of the
individual quotients is needed. -/
theorem exists_surjective_pi_mkQ_iff_iSup [Finite ι] {J : Type*} [Preorder J]
    [IsDirectedOrder J]
    {P : J → ι → Submodule R M} (hm : Monotone P) {C : ι → Submodule R M} {j : J}
    (hj : C ≤ P j)
    [hfin : Module.Finite R ((∀ i, M ⧸ C i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (C i).mkQ))] :
    (∃ k, j ≤ k ∧ Surjective (LinearMap.pi fun i ↦ (P k i).mkQ)) ↔
      Surjective (LinearMap.pi fun i ↦ (⨆ k, P k i).mkQ) := by
  have : Nonempty J := ⟨j⟩
  let D : M →ₗ[R] ι → M := LinearMap.const
  let g := LinearMap.piMap fun i ↦ (C i).mkQ
  let f := (LinearMap.range (g ∘ₗ D)).mkQ ∘ₗ g
  have hf : Surjective f := (mkQ_surjective _).comp (Surjective.piMap fun i ↦ (C i).mkQ_surjective)
  have he : ker f = LinearMap.range D ⊔ pi Set.univ C := by
    rw [ker_comp, ker_mkQ, range_comp, comap_map_eq]
    simp only [g, ker_piMap, ker_mkQ]
  let A k := pi Set.univ (P k)
  have ha : Monotone A := fun _ _ h ↦ pi_mono fun i _ ↦ hm h i
  simp only [surjective_pi_mkQ_iff_range_const_sup]
  rw [← iSup_pi_of_monotone (fun i k ↦ P k i) (fun i _ _ h ↦ hm h i)]
  constructor
  · rintro ⟨k, _, hk⟩
    exact top_unique (hk.ge.trans (sup_le_sup_left (le_iSup A k) _))
  intro hs
  have htop : (⨆ k, (A k).map f) = ⊤ := by
    rw [← Submodule.map_iSup, LinearMap.map_eq_top_iff (range_eq_top.mpr hf), he,
      sup_comm, sup_right_comm, hs, top_sup_eq]
  have hfg : (⊤ : Submodule R ((∀ i, M ⧸ C i) ⧸ LinearMap.range
      (LinearMap.pi fun i ↦ (C i).mkQ))).FG := Module.Finite.fg_top
  obtain ⟨k, hk⟩ := hfg.exists_le_of_le_iSup
    (show Monotone (fun k ↦ (A k).map f) from fun _ _ h ↦ map_mono (ha h)).directed_le htop.ge
  have ht := (LinearMap.map_eq_top_iff (range_eq_top.mpr hf)).mp (top_unique hk)
  rw [he, sup_comm, sup_right_comm] at ht
  obtain ⟨m, hkm, hjm⟩ := exists_ge_ge k j
  refine ⟨m, hjm, top_unique (ht.ge.trans ?_)⟩
  exact sup_le (sup_le_sup_left (ha hkm) _)
    (le_sup_of_le_right (pi_mono fun i _ ↦ (hj i).trans (hm hjm i)))

end Submodule
