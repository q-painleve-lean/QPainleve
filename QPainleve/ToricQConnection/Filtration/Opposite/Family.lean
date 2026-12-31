/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Band
public import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed.Restriction
import QPainleve.ToricQConnection.Filtration.Opposite.Jets
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Elimination
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import TauCeti.RingTheory.Flat.Pi
import QPainleve.Algebra.Module.Filtration.Diagonal.FiberIndex
import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed.Bounds
import TauCeti.RingTheory.Ideal.Operations

/-! # Prescribed opposite bounds in a geometrically stable family -/

public section

open Function LinearMap Module Submodule

universe u

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R : Type u} [CommRing R] {M : Type*} {q : Rˣ}
    [AddCommGroup M] [Module R M] {A : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} [Fintype ι]
    (hv : Injective v) (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant A (v i) (P i))
    (hx : ∀ i, ⨆ j, P i j = ⊤)
    (hu : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))
    {d : ι → ℕ} (hd : ∀ i, ∀ p : PrimeSpectrum R,
      rankAtStalk ((P i 0).Subquotient (P i 1)) p = d i)
    {c : ι → ℤ} {t : ℕ} (H : HasDiagonalRank (fun i ↦ P i (c i)) t)
    {e : ℤ} (hr : (t : ℤ) = e - ∑ i, c i * (d i : ℤ)) (hi : 0 < e)
    (hs : ∀ m : Ideal R, ∀ [m.IsMaximal],
      let K := AlgebraicClosure m.ResidueField
      IsIndexStable (fun z ↦ baseChangeAction A K z) (fun i ↦ (P i 0).baseChange K))
    {u : N} {r s : ℤ} (hle : r + s ≤ 1) {l : ι → ℤ} {b : ι → ℕ}
    (hb : ∀ i, b i = 0 → (v i = u ∧ l i ≤ r) ∨ (v i = -u ∧ l i ≤ s))

local notation "I" => {i // b i = 0}
local notation "J" => {i // b i ≠ 0}

attribute [local instance] Submodule.extendedGroup

local notation "U" S:arg =>
  (⨅ i : I, Submodule.baseChange S (P (Subtype.val i) (l (Subtype.val i))))

omit [Fintype ι] in
include ha he hx hu hf hp hd in
private theorem grade_data :
    (∀ i j, Module.Finite R ((P i j).Subquotient (P i (j + 1)))) ∧
    (∀ i j, Projective R ((P i j).Subquotient (P i (j + 1)))) ∧
    (∀ i j, ∀ p : PrimeSpectrum R,
      rankAtStalk ((P i j).Subquotient (P i (j + 1))) p = d i) ∧
    ∀ i j, Module.Flat R (M ⧸ P i j) := by
  have E i j := (nonempty_gradeEquiv_of_lattice_shifts (F := P i)
    (fun m ↦ (exists_ray_shift he m).imp fun _ h ↦ h.1 i) (hu i) j).some
  have Hf i j := Module.Finite.equiv (E i j)
  have Hp i j := Projective.of_equiv (E i j)
  have Hd i j (p : PrimeSpectrum R) : rankAtStalk ((P i j).Subquotient (P i (j + 1))) p = d i := by
    rw [← rankAtStalk_eq_of_equiv (E i j), hd]
  have hflat (i j) : Module.Flat R (M ⧸ P i j) :=
    flat_quotient_of_flat_grades (ha i) (hx i) fun k _ ↦ by
      have := Hp i k
      infer_instance
  exact ⟨Hf, Hp, Hd, hflat⟩

include hv ha he hx hu hf hp hd H hr hi hs hle hb

/-- For a family of positive index, geometric stability over the closed
points suffices to impose the two opposite bounds at once. There is a
common threshold beyond which every independent relaxation of the other
rows has a surjective diagonal with the predicted finite projective kernel.
Inside the fixed intersection this rank and simultaneous lifting for all
further relaxations persist under arbitrary base change. -/
theorem exists_forall_hasDiagonalRank_of_geometrically_stable [Nontrivial R] :
    ∃ n : ℕ, ∀ a : ι → ℤ, (∀ i, b i = 0 → a i = l i) →
      (∀ i, b i ≠ 0 → a i ≤ c i - (n : ℤ) * b i) →
        ∃ w : ℕ, HasDiagonalRank (fun i ↦ P i (a i)) w ∧
          (w : ℤ) = e - (∑ i, a i * (d i : ℤ)) ∧
          ∀ (S : Type*) [CommRing S] [Algebra R S],
            let G (i : J) j := ((P i j).baseChange S).comap (U S).subtype
            HasDiagonalRank (fun i : J ↦ G i (a i)) w ∧
              ∀ z : J → ℤ, (∀ i : J, z i ≤ a i) →
                Bijective (Subquotient.simultaneous (R := S) (M := ↥(U S))
                  (fun i : J ↦ G i (z i)) (fun i ↦ G i (a i))) := by
  obtain ⟨Hf, Hp, Hd, hflat⟩ := grade_data ha he hx hu hf hp hd
  suffices hh : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type u) (_ : Ring K) (_ : Algebra R K),
      m • (⊤ : Submodule R K) ≠ ⊤ ∧
        Surjective (LinearMap.pi fun i : I ↦ ((P i (l i)).baseChange K).mkQ) by
    obtain ⟨n, hn⟩ := H.exists_forall_of_fixed_fibers ha (fun i _ ↦ hx i) (l := l) (b := b)
      (fun i j _ _ ↦ Hf i j) (fun i j _ _ ↦ Hp i j) (fun i j _ _ ↦ Hd i j) hr hh
    refine ⟨n, fun a h₀ h₁ ↦ ?_⟩
    obtain ⟨w, hw, hw'⟩ := hn a h₀ h₁
    have hf' i := hflat i (a i)
    exact ⟨w, hw, hw', fun S _ _ ↦ hw.baseChange_moving_of_fixed (p := fun i ↦ b i = 0)
      (fun i _ ↦ ha i) h₀ S ((isPure_iInf_of_surjective_pi_mkQ hw.surjective).lTensor_injective S)⟩
  intro m hm
  let K := AlgebraicClosure m.ResidueField
  refine ⟨K, inferInstance, inferInstance, ?_, ?_⟩
  · apply Ideal.smul_top_ne_top_of_le_ker_algebraMap
    rw [IsScalarTower.algebraMap_eq R m.ResidueField K, RingHom.ker_comp_of_injective _
      (algebraMap m.ResidueField K).injective, Ideal.ker_algebraMap_residueField]
  let G (i : ι) (j : ℤ) := (P i j).baseChange K
  obtain ⟨-, hq, hidx⟩ := H.finite_and_index_filtrationDiagonal_baseChange ha 0
    (fun i ↦ hflat i _) (fun i j _ ↦ Hf i j) (fun i j _ ↦ Hp i j) (fun i j _ ↦ Hd i j) hr K
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hidx
  have hk := hi.trans_eq hidx.symm
  have hG (i) : Antitone (G i) := fun _ _ h ↦ baseChange_mono K (ha i h)
  exact (surjective_pi_mkQ_ite_top_iff (fun i ↦ G i (l i)) (fun i ↦ b i = 0)).mp
    (surjective_pi_mkQ_fixed_of_isIndexStable hv hG (fun i ↦ (he i).baseChange A K)
      (hs m) hk hle hb)

open scoped TensorProduct

local notation "L" => (⨅ i : I, P (Subtype.val i) (l (Subtype.val i)))

/-- Restrict the moving rows to the fixed kernel over the original
ring, then pass to any field-valued point. The diagonal has finite
defects and the index of the full system at the given bounds, even
when the moving rows are too tight for simultaneous lifting. -/
theorem finite_and_index_comap_fixed_of_geometrically_stable
    {x : Dual ℤ N} (hxu : x u = 0) (hm : ∀ i, b i ≠ 0 → x (v i) ≠ 0)
    (K : Type*) [Field K] [Algebra R K] :
    letI : AddCommGroup (K ⊗[R] ↥L) := TensorProduct.addCommGroup
    let Q (i : J) := ((P i (l i)).comap (L).subtype).baseChange K
    let D := LinearMap.pi fun i ↦ (Q i).mkQ
    Module.Finite K (ker D) ∧
      Module.Finite K ((∀ i, (K ⊗[R] ↥L) ⧸ Q i) ⧸ LinearMap.range D) ∧
      D.index = e - ∑ i, l i * (d i : ℤ) := by
  have := Module.nontrivial R K
  obtain ⟨n, hn⟩ := exists_forall_hasDiagonalRank_of_geometrically_stable.{u, _, _, _, u}
    hv ha he hx hu hf hp hd H hr hi hs hle hb
  let a i := if b i = 0 then l i else c i - (n : ℤ) * b i
  obtain ⟨w, hw, -⟩ := hn a (fun _ h ↦ ite_eq_left h) (fun _ h ↦ (ite_eq_right h).le)
  have hs' : Surjective (LinearMap.pi fun i : I ↦ (P i (l i)).mkQ) := by
    have hg := ((surjective_pi_mkQ_iff_subtype _ (fun i ↦ b i = 0)).mp hw.surjective).1
    have hz : (fun i : I ↦ a i) = fun i : I ↦ l i := funext fun i ↦ ite_eq_left i.property
    exact (congrArg (fun z : I → ℤ ↦
      Surjective (LinearMap.pi fun i : I ↦ (P i (z i)).mkQ)) hz).mp hg
  let B := Function.extend v P (fun _ ↦ ⊤)
  have hL : B u r ⊓ B (-u) s ≤ L := by
    refine le_iInf fun i ↦ ?_
    rcases hb i i.property with ⟨hi, h⟩ | ⟨hi, h⟩
    · exact inf_le_left.trans (by unfold B; rw [← hi, hv.extend_apply]; exact ha i h)
    · exact inf_le_right.trans (by unfold B; rw [← hi, hv.extend_apply]; exact ha i h)
  have ht (i : J) : (L) ⊔ P i (l i) = ⊤ := by
    rw [sup_comm, eq_top_iff]
    refine le_trans ?_ (sup_le_sup_left hL (P i (l i)))
    exact (sup_inf_opposite_eq_top he
      (fun j _ ↦ ⟨ha j, hx j, hu j, hf j⟩) (he i) (ha i) (hx i)
      hxu (hm i i.property) r s (l i)).ge
  obtain ⟨Hf, Hp, Hd, hflat⟩ := grade_data ha he hx hu hf hp hd
  have hfi (i : I) := hflat i (l i)
  obtain ⟨hfin, hidx⟩ := finite_iff_and_index_pi_mkQ_baseChange_comap_subtype
    (fun i ↦ P i (l i)) (fun i ↦ b i = 0) K hs' ht
  obtain ⟨hk, hq, hd'⟩ := H.finite_and_index_filtrationDiagonal_baseChange ha l
    (fun i ↦ hflat i _) (fun i j _ ↦ Hf i j) (fun i j _ ↦ Hp i j) (fun i j _ ↦ Hd i j) hr K
  rw [← ker_filtrationDiagonal] at hk
  rw [filtrationDiagonal_def] at hk hq hd'
  obtain ⟨hk', hq'⟩ := hfin.mp ⟨hk, hq⟩
  exact ⟨hk', hq', hidx.symm.trans hd'⟩

end QPainleve.IntegralTorus
