/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.EigenOrbit.Index
public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Basic
import QPainleve.LinearAlgebra.Quotient.Diagonal.PairFinite

/-!
# Opposite sums up to the diagonal index

For a stable toric module over an algebraically closed field with
infinite-order parameter, the index controls how far both opposite cuts
can be raised while still spanning the module.
-/

public section

open scoped Pointwise
open Module Submodule Function LinearMap Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] [IsAlgClosed K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    {x : Dual ℤ N} {w : N} (hw : x w = 1) (hq : ¬ IsOfFinOrder q)
    (hs : IsIndexStable (fun c ↦ a c) (fun k ↦ P k 0))

local notation "u" => o.transverse h x
local notation "p" => rayOperatorEquiv o h q hw a

include hw hq hs

/-- Only the two chosen rows need to be equivariant, antitone and
exhaustive when the ambient diagonal and the cut quotient are finite
in the required degrees. -/
theorem sup_eq_top_of_opposite_of_le_index {i j : ι}
    (hi : IsRayEquivariant a u (P i)) (hj : IsRayEquivariant a (-u) (P j))
    (ai : Antitone (P i)) (aj : Antitone (P j))
    (ei : ⨆ n, P i n = ⊤) (ej : ⨆ n, P j n = ⊤)
    [hk : FiniteDimensional K (ker (filtrationDiagonal P 0))]
    [hc : FiniteDimensional K ((∀ k, M ⧸ P k 0) ⧸ LinearMap.range (filtrationDiagonal P 0))]
    {s t : ℤ} [FiniteDimensional K (M ⧸ (P i s ⊔ P j t))]
    (hij : i ≠ j) (hle : s + t ≤ (filtrationDiagonal P 0).index) :
    P i s ⊔ P j t = ⊤ := by
  rw [filtrationDiagonal_def] at hk hc hle
  have hp (n : ℤ) (z : M) : (p).F • z ∈ P i (n + 1) ↔ z ∈ P i n := by
    change (p).F.val z ∈ _ ↔ _
    rw [rayOperatorEquiv_F]
    simpa only [o.intersectionForm_transverse, hw, Module.End.smul_def] using
      hi.smul_mem_iff (o.intersectionForm w) n z
  have hn (n : ℤ) (z : M) : (p).F • z ∈ P j (n + -1) ↔ z ∈ P j n := by
    change (p).F.val z ∈ _ ↔ _
    rw [rayOperatorEquiv_F]
    simpa only [map_neg, o.intersectionForm_transverse, hw, Module.End.smul_def] using
      hj.smul_mem_iff (o.intersectionForm w) n z
  have hx : P i s ⊔ P j t ≤ (P i s ⊔ P j t).comap (p).X.val := by
    rw [rayOperatorEquiv_X, ← map_le_iff_le_comap, Submodule.map_smul _ _ _ q.ne_zero,
      Submodule.map_sup]
    have hi' := (isRayEquivariant_def _ _ _).mp hi x s
    have hj' := (isRayEquivariant_def _ _ _).mp hj x t
    rw [o.apply_transverse, add_zero] at hi'
    rw [map_neg, o.apply_transverse, neg_zero, add_zero] at hj'
    exact sup_le_sup hi'.le hj'.le
  have hstable : IsIndexStable (fun z ↦ (p).lift z) (fun k ↦ P k 0) := by
    rw [isIndexStable_iff] at hs ⊢
    intro S h₀ h₁ hS
    refine hs S h₀ h₁ fun c ↦ ?_
    have he := hS (coordinateEquiv o h q (o.rayBasis_orientation h hw) c)
    rwa [← rayOperatorEquiv_symm_apply, Equiv.symm_apply_apply] at he
  exact eigenOrbit.sup_eq_top_of_le_index hij hq ai aj ei ej hp hn hx hstable hle

local notation "F" => Function.extend v P (fun _ ↦ ⊤)

/-- For finite initial grades on distinct primitive rays, one finite
intersection suffices for all cuts whose sum is at most the index.
A missing ray contributes the full space. -/
theorem sup_opposite_eq_top_of_le_index [Finite ι] (hv : Injective v)
    (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (hr : ∀ i, IsRayEquivariant a (v i) (P i))
    (hf : ∀ i, Module.Finite K ((P i 0).Subquotient (P i 1)))
    {b : ι → ℤ} (hb : Module.Finite K (intersectionStep P b))
    {s t : ℤ} (hle : s + t ≤ (filtrationDiagonal P 0).index) :
    F u s ⊔ F (-u) t = ⊤ := by
  classical
  by_cases hu : ∃ i, v i = u
  · obtain ⟨i, hi⟩ := hu
    by_cases hn : ∃ j, v j = -u
    · obtain ⟨j, hj⟩ := hn
      have hij : i ≠ j := by
        intro heq
        have h₁ : o.intersectionForm w (v i) = 1 := by rw [hi]; simp [hw]
        rw [heq, hj, map_neg, o.intersectionForm_transverse, hw] at h₁
        omega
      have hk := isNoetherian_ker_filtrationDiagonal_of_rayEquivariant hr ha
        (fun i ↦ by have := hf i; infer_instance) hprim (b := b) inferInstance 0
      have hc := finite_cokernel_filtrationDiagonal_of_rayEquivariant hr ha he hf hv hprim 0
      let c : ι → ℤ := fun k ↦ if k = i then s else t
      have hcut := finite_cokernel_filtrationDiagonal_of_rayEquivariant hr ha he hf hv hprim c
      rw [filtrationDiagonal_def] at hcut
      have hpair := finite_quotient_sup_of_finite_cokernel_pi_mkQ
        (fun k ↦ P k (c k)) hcut hij
      rw [show c i = s by simp [c], show c j = t by simp [c, hij.symm]] at hpair
      rw [← hj, ← hi, hv.extend_apply, hv.extend_apply]
      exact sup_eq_top_of_opposite_of_le_index hw hq hs (hi ▸ hr i) (hj ▸ hr j)
        (ha i) (ha j) (he i) (he j) hij hle
    · rw [extend_apply' _ _ _ hn, Pi.top_apply, sup_top_eq]
  · rw [extend_apply' _ _ _ hu, Pi.top_apply, top_sup_eq]

end QPainleve.IntegralTorus
