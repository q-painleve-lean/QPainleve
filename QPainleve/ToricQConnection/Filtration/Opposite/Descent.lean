/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Sum
public import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Pair.Finite
public import QPainleve.Algebra.QuantumTorus.Ray.PrincipalParts
public import QPainleve.LinearAlgebra.TensorProduct.Intersection.Pair
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intersection
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import TauCeti.RingTheory.Ideal.Operations

/-! # Descent of the sum of opposite cuts from stable fibres -/

public section

open Module Function Submodule TensorProduct TauCeti Multiplicative TwistedMonoidAlgebra

universe u

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [Finite ι] [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M}
    (hv : Injective v) (ha : ∀ i, Antitone (P i)) (hx : ∀ i, (⨆ n, P i n) = ⊤)
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hm : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hs : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type u) (_ : Field K) (_ : Algebra R K),
      letI : AddCommGroup (K ⊗[R] M) := TensorProduct.addCommGroup
      m ≤ RingHom.ker (algebraMap R K) ∧
      IsIndexStable (fun c ↦ baseChangeAction a K c) (fun i ↦ (P i 0).baseChange K) ∧
      0 < (filtrationDiagonal (fun i n ↦ (P i n).baseChange K) 0).index)

local notation "F" => Function.extend v P (fun _ ↦ ⊤)

include hv ha hx he hf hm hs

/-- For an equivariant family, it suffices to test positive index and
stability once over each closed point. Every pair of opposite cuts of
sum at most one then spans over the original ring. -/
theorem sup_opposite_eq_top_of_fiber (u : N) {r s : ℤ} (hle : r + s ≤ 1) :
    F u r ⊔ F (-u) s = ⊤ := by
  classical
  by_cases hu : ∃ i, v i = u
  · obtain ⟨i, rfl⟩ := hu
    rw [hv.extend_apply]
    by_cases hw : ∃ j, v j = -v i
    · obtain ⟨j, hj⟩ := hw
      rw [← hj, hv.extend_apply]
      have hij : i ≠ j := by
        rintro rfl
        obtain ⟨d, hd⟩ := hm i
        have h := congrArg d hj
        rw [map_neg, hd] at h
        omega
      let c : ι → ℤ := Function.update (fun _ ↦ s) i r
      have hc := finite_cokernel_filtrationDiagonal_of_rayEquivariant he ha hx hf hv hm c
      rw [filtrationDiagonal_def] at hc
      have hu : P i (c i) ⊔ P j (c j) = ⊤ := by
        rw [← surjective_prod_mkQ_iff]
        refine surjective_prod_mkQ_of_finite_cokernel_pi_mkQ (fun i ↦ P i (c i)) hc hij ?_
        intro m hmax
        obtain ⟨K, _, _, hK, hst, hi⟩ := hs m hmax
        refine ⟨K, inferInstance, inferInstance, Ideal.smul_top_ne_top_of_le_ker_algebraMap hK, ?_⟩
        have h0 := finite_cokernel_filtrationDiagonal_of_rayEquivariant he ha hx hf hv hm 0
        rw [filtrationDiagonal_def] at h0
        let : AddCommGroup (K ⊗[R] M) := TensorProduct.addCommGroup
        have hK0 : Module.Finite K ((∀ i, (K ⊗[R] M) ⧸ (P i 0).baseChange K) ⧸
            LinearMap.range (filtrationDiagonal (fun i n ↦ (P i n).baseChange K) 0)) := by
          rw [filtrationDiagonal_def]
          exact Module.Finite.equiv (piMkQCokernelBaseChange K (fun i ↦ P i 0))
        have hsum := sup_opposite_eq_top hv
          (fun i _ _ h ↦ baseChange_mono K (ha i h))
          (fun i ↦ (he i).baseChange a K) hst hi (v i) hle
        rw [hv.extend_apply, ← hj, hv.extend_apply] at hsum
        simpa [c, hij.symm] using hsum
      simpa [c, hij.symm] using hu
    · rw [extend_apply' _ _ _ hw, Pi.top_apply, sup_top_eq]
  · rw [extend_apply' _ _ _ hu, Pi.top_apply, top_sup_eq]

local notation "B" m => a (of (ofAdd m))

variable {u : N} {r s : ℤ} (hle : r + s ≤ 1)
    (hflat : ∀ i, v i = u ∨ v i = -u → Module.Flat R ((P i 0).Subquotient (P i 1)))
    (S : Type*) [CommRing S] [Algebra R S]

omit [Finite ι] hv hf hs in
include hflat in
private theorem injective_lTensor_and_flat_quotient_opposite (t : ℤ) :
    Injective ((F u t).subtype.lTensor S) ∧ Module.Flat R (M ⧸ F (-u) s) := by
  have ht (w : N) (hw : w = u ∨ w = -u) (n : ℤ) : Module.Flat R (M ⧸ F w n) :=
    flat_quotient_extend_of_rayEquivariant (v := v) w
      (fun i hi ↦ hi ▸ he i) (fun i _ ↦ ha i) (fun i _ ↦ hx i) (fun i hi ↦ hi ▸ hm i)
      (fun i hi ↦ hflat i (hi.symm ▸ hw)) n
  have := ht u (.inl rfl) t
  exact ⟨(F u t).mkQ.lTensor_injective_of_exact_of_flat (F u t).mkQ_surjective _
    (F u t).subtype_injective (LinearMap.exact_subtype_mkQ _) S, ht (-u) (.inr rfl) s⟩

include hle hflat

/-- At every complementary or looser cut, tensoring the intersection
recovers the intersection of the images. The flatness test concerns
only the initial grades of the two relevant rays. -/
theorem isBaseChange_inf_opposite_of_fiber :
    IsBaseChange S (toBaseChangeInf S (F u r) (F (-u) s)) := by
  obtain ⟨hi, hq⟩ := injective_lTensor_and_flat_quotient_opposite ha hx he hm (s := s) hflat S r
  exact isBaseChange_toBaseChangeInf (sup_opposite_eq_top_of_fiber hv ha hx he hf hm hs u hle) hi

/-- Restrict a scalar flag on one row to the opposite cut. Even after an
arbitrary scalar extension, all recomputed stages are pullbacks and the
specified scalars and multiplicities are retained. The upper endpoint
may be any step of the first row. -/
theorem isScalarFlag_baseChange_inf_opposite_of_fiber {n : ℕ} {c : Fin n → R}
    {d : Fin n → ℕ} {G : Fin (n + 1) → Submodule R M} {m : Dual ℤ N}
    (hmu : m u = 0) {t : ℤ} (hg : IsScalarFlag (B m) c d (F u r) (F u t) G) :
    IsScalarFlag (baseChangeAction a S (of (ofAdd m))) (fun i ↦ algebraMap R S (c i)) d
      ((F u r).baseChange S ⊓ (F (-u) s).baseChange S)
      ((F u t).baseChange S ⊓ (F (-u) s).baseChange S)
      (fun i ↦ (G i).baseChange S ⊓ (F (-u) s).baseChange S) ∧
    ∀ i, IsBaseChange S (toBaseChangeInf S (G i) (F (-u) s)) := by
  obtain ⟨hi, hq⟩ := injective_lTensor_and_flat_quotient_opposite ha hx he hm (s := s) hflat S t
  have htop := sup_opposite_eq_top_of_fiber hv ha hx he hf hm hs u hle
  refine ⟨?_, fun i ↦ isBaseChange_toBaseChangeInf (top_unique
    (htop.ge.trans (sup_le_sup_right (hg.mem_Icc i).1 _))) (hg.injective_lTensor_subtype hi i)⟩
  rw [baseChangeAction_of]
  apply (hg.baseChange S (fun _ ↦ hi)).inf
  · intro x hx'
    apply baseChange_apply_mem_baseChange _ hx'
    intro y hy
    simpa only [map_neg, hmu, neg_zero, add_zero, Module.End.smul_def] using
      ((isRayEquivariant_extend he (-u)).smul_mem_iff m s y).mpr hy
  · rw [← baseChange_sup, htop, baseChange_top]
    exact le_top

end QPainleve.IntegralTorus
