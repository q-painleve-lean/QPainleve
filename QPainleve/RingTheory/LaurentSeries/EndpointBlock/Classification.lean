/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Simple
public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Hom
import TauCeti.LinearAlgebra.Pi.Blocks

/-!
# Multiplicities in finite sums of primitive blocks

Different labels may have different slopes, ranks and Bézout data.
-/

public section

open scoped LaurentSeries

namespace QPainleve.EndpointBlock

variable {α R : Type*} [Finite α] [CommRing R] {ι : α → Type*} [∀ t, Fintype (ι t)]
  {m : α → ℕ} [∀ t, NeZero (m t)] {p : Rˣ} {v : α → Rˣ} {a ℓ n : α → ℤ}
  (h : ∀ t, (m t : ℤ) * ℓ t + a t * n t = 1)
  (hp : ∀ k : ℤ, k ≠ 0 → IsLeftRegular ((↑(p ^ k) : R) - 1))
  (hs : ∀ t u, t ≠ u → (a t : ℚ) / m t = (a u : ℚ) / m u →
    ∀ k : ℤ, IsLeftRegular (↑(p ^ k) * (v t : R) - v u))

include h hp hs in
/-- Each horizontal endomorphism acts by a constant matrix on the copies
of each label, independently of the residue and Laurent degree. -/
theorem exists_matrix_of_commute
    (P : Module.End R⸨X⸩ (∀ t, ι t → ZMod (m t) → R⸨X⸩))
    (hP : Function.Commute P (AddMonoidHom.piMap fun t ↦ AddMonoidHom.piMap fun _ : ι t ↦
      (frobenius (m t) p (v t) (a t) (ℓ t) (n t)).toLinearMap.toAddMonoidHom)) :
    ∃ D : ∀ t, Matrix (ι t) (ι t) R, ∀ x t i, P x t i = ∑ j, D t i j • x t j := by
  classical
  let := Fintype.ofFinite α
  let F t := (frobenius (m t) p (v t) (a t) (ℓ t) (n t)).toLinearMap.toAddMonoidHom
  let G t := AddMonoidHom.piMap (fun _ : ι t ↦ F t)
  let B (u t : α) := LinearMap.proj t ∘ₗ P ∘ₗ LinearMap.single _ _ u
  have hb (u t : α) : Function.Semiconj (B u t) (G u) (G t) := by
    intro x
    have he := Pi.single_op (fun t ↦ ⇑(G t)) (fun _ ↦ map_zero _) u x
    exact congrFun ((congrArg P he).trans (hP (Pi.single u x))) t
  have hz (u t : α) (hne : t ≠ u) : B u t = 0 := by
    rw [← LinearMap.ofBlocks_proj_comp_comp_single (B u t)]
    have he (j : ι u) (i : ι t) :
        LinearMap.proj i ∘ₗ B u t ∘ₗ LinearMap.single _ _ j = 0 := by
      apply eq_zero_of_distinct_labels (h t) (h u) (hs t u hne)
      intro x
      have he := Pi.single_op (fun _ : ι u ↦ ⇑(F u)) (fun _ ↦ map_zero _) j x
      exact congrFun ((congrArg (B u t) he).trans (hb u t (Pi.single j x))) i
    apply LinearMap.ext
    intro x
    funext i
    simp [LinearMap.ofBlocks_apply, he]
  have hd (t : α) : ∃ D : Matrix (ι t) (ι t) R,
      ∀ x i, B t t x i = ∑ j, D i j • x j := by
    obtain ⟨D, ⟨-, hD⟩, -⟩ := (semiconj_iff_existsUnique_matrix (h t) hp
      (fun _ ↦ v t) (fun _ ↦ v t) (B t t) (by simp)).mp (hb t t)
    exact ⟨D, hD⟩
  choose D hD using hd
  refine ⟨D, fun x t i ↦ ?_⟩
  have he : LinearMap.ofBlocks B = P := LinearMap.ofBlocks_proj_comp_comp_single P
  rw [← he, LinearMap.ofBlocks_apply, Finset.sum_eq_single t, hD]
  · exact fun u _ hne ↦ by rw [hz u t hne.symm, LinearMap.zero_apply]
  · simp

/-- Stable subspaces over a Laurent field correspond, in both inclusion
orders, to subspaces of the multiplicity spaces over the constant field. -/
noncomputable def stableOrderIso {K : Type*} [Field K] {q : Kˣ} {w : α → Kˣ}
    (ι : α → Type*) [∀ t, Fintype (ι t)]
    (h : ∀ t, (m t : ℤ) * ℓ t + a t * n t = 1)
    (hq : ∀ k : ℤ, k ≠ 0 → IsLeftRegular ((↑(q ^ k) : K) - 1))
    (hw : ∀ t u, t ≠ u → (a t : ℚ) / m t = (a u : ℚ) / m u →
      ∀ k : ℤ, IsLeftRegular (↑(q ^ k) * (w t : K) - w u)) :
    (∀ t, Submodule K (ι t → K)) ≃o
      {W : Submodule K⸨X⸩ (∀ t, ι t → ZMod (m t) → K⸨X⸩) //
        Set.MapsTo (AddMonoidHom.piMap fun t ↦ AddMonoidHom.piMap fun _ : ι t ↦
          (frobenius (m t) q (w t) (a t) (ℓ t) (n t)).toLinearMap.toAddMonoidHom) W W} :=
  multiplicityOrderIso (fun t _ ↦
    (frobenius (m t) q (w t) (a t) (ℓ t) (n t)).toLinearMap.toAddMonoidHom)
    (fun t _ _ ↦ eq_bot_or_eq_top_of_stable (p := q) (τ := w t) (h t))
    (exists_matrix_of_commute h hq hw)
    (fun V ↦ stable_of_multiplicity q w a ℓ n (hasMultiplicity_multiplicitySubmodule _ V))

end QPainleve.EndpointBlock
