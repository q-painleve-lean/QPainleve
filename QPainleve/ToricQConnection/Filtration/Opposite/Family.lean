/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Band
public import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Subtype.Rank
import QPainleve.ToricQConnection.Filtration.Opposite.Jets
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Elimination
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import TauCeti.RingTheory.Flat.Pi
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Fiber
import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed.Bounds
import QPainleve.Algebra.BigOperators.Finset.Int

/-! # Prescribed opposite bounds in a geometrically stable family -/

public section

open Function LinearMap Module Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R : Type*} [CommRing R] {M : Type*} {q : Rˣ}
    [AddCommGroup M] [Module R M] {A : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} [Fintype ι]
    (hv : Injective v) (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant A (v i) (P i))
    (hx : ∀ i, ⨆ j, P i j = ⊤)
    (hu : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))
    {d : ι → ℕ} (hd : ∀ i, ∀ z : PrimeSpectrum R,
      rankAtStalk ((P i 0).Subquotient (P i 1)) z = d i)
    {c : ι → ℤ} {t : ℕ} (H : HasDiagonalRank (fun i ↦ P i (c i)) t)
    {e : ℤ} (hr : (t : ℤ) = e - ∑ i, c i * (d i : ℤ)) (hi : 0 < e)
    (hs : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type*) (_ : Field K) (_ : Algebra R K),
      m • (⊤ : Submodule R K) ≠ ⊤ ∧
      IsIndexStable (fun z ↦ baseChangeAction A K z) (fun i ↦ (P i 0).baseChange K))
    {u : N} {r s : ℤ} (hle : r + s ≤ 1) {l : ι → ℤ} {p : ι → Prop}
    (hb : ∀ i, p i → (v i = u ∧ l i ≤ r) ∨ (v i = -u ∧ l i ≤ s))

local notation "I" => Subtype p
local notation "J" => {i // ¬p i}

attribute [local instance] Submodule.extendedGroup

local notation "U" S:arg =>
  (⨅ i : I, Submodule.baseChange S (P (Subtype.val i) (l (Subtype.val i))))

local notation "B(" K ")" => Function.extend v
  (fun i j ↦ Submodule.baseChange K (P i j)) (fun _ ↦ ⊤)

include hv ha he hx hu hf hp hd H hr

/-- At prescribed opposite cuts, it suffices to test spanning on a
field above each closed point. No positivity or stability is required.
The moving bounds can be relaxed independently and the restricted
diagonal remains split after base change. -/
theorem exists_forall_hasDiagonalRank_of_sup_opposite [Nontrivial R]
    (hsum : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type*) (_ : Field K) (_ : Algebra R K),
      m • (⊤ : Submodule R K) ≠ ⊤ ∧ B(K) u r ⊔ B(K) (-u) s = ⊤)
    (hb : ∀ i, p i → (v i = u ∧ l i ≤ r) ∨ (v i = -u ∧ l i ≤ s)) :
    ∃ n : ℕ, ∀ a : ι → ℤ, (∀ i, p i → a i = l i) →
      (∀ i, ¬p i → a i ≤ c i - (n : ℤ)) →
        ∃ w : ℕ, HasDiagonalRank (fun i ↦ P i (a i)) w ∧
          (w : ℤ) = e - (∑ i, a i * (d i : ℤ)) ∧
          ∀ (S : Type*) [CommRing S] [Algebra R S],
            let G (i : J) := ((P i (a i)).baseChange S).comap (U S).subtype
            HasDiagonalRank G w ∧
              ∀ V : J → Submodule S ↥(U S), G ≤ V →
                Bijective (Subquotient.simultaneous V G) := by
  classical
  have hshift i (m : Dual ℤ N) := (exists_ray_shift he m).imp fun _ h ↦ h.1 i
  have hfg i := finite_grade_of_lattice_shifts (F := P i) (hshift i) (hu i)
  have hproj i := projective_grade_of_lattice_shifts (F := P i) (hshift i) (hu i)
  have hrank i := rankAtStalk_grade_of_lattice_shifts (F := P i) (hshift i) (hu i)
  have hflat (i j) : Module.Flat R (M ⧸ P i j) :=
    flat_quotient_of_lattice_shifts (ha i) (hx i) (hshift i) (hu i)
  suffices hh : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type _) (_ : Ring K) (_ : Algebra R K),
      m • (⊤ : Submodule R K) ≠ ⊤ ∧
        Surjective (LinearMap.pi fun i : I ↦ ((P i (l i)).baseChange K).mkQ) by
    obtain ⟨n, hn⟩ := H.exists_forall_of_fixed_fibers (l := l) (p := p)
      (d := fun i _ ↦ d i) (fun i j _ _ ↦ ha i (by omega))
      (fun i _ ↦ top_unique <| (hx i).ge.trans <|
        iSup_le fun j ↦ le_iSup₂_of_le (min j (c i)) (min_le_right _ _) (ha i (min_le_left _ _)))
      (fun i j _ _ ↦ hfg i j) (fun i j _ _ ↦ hproj i j)
      (fun i j _ _ ↦ by rw [hrank i j]; exact hd i) hh
    refine ⟨n, fun a h₀ h₁ ↦ ?_⟩
    obtain ⟨w, hw, hw'⟩ := hn a h₀ h₁
    have hf' i := hflat i (a i)
    refine ⟨w, hw, hw'.trans (Finset.interval_index_min
      (c := c) (d := d) hr a), fun S _ _ ↦ ?_⟩
    have heq : U S = ⨅ i : I, (P i (a i)).baseChange S := by
      refine iInf_congr fun i ↦ ?_
      rw [h₀ i i.property]
    rw [heq]
    exact hw.baseChange_comap_subtype_of_injective (p := p) S
      ((isPure_iInf_of_surjective_pi_mkQ hw.surjective).lTensor_injective S)
  intro m hm
  obtain ⟨K, _, _, hK, hspan⟩ := hsum m hm
  refine ⟨K, inferInstance, inferInstance, hK, ?_⟩
  let G (i : ι) (j : ℤ) := (P i j).baseChange K
  have hG (i) : Antitone (G i) := fun _ _ h ↦ baseChange_mono K (ha i h)
  exact (surjective_pi_mkQ_ite_top_iff (fun i ↦ G i (l i)) p).mp
    (surjective_pi_mkQ_ite_top_of_sup_opposite_eq_top hv hG hb hspan)

include hi hle in
/-- Each stable fibre of a positive-index family spans at every
complementary or looser pair of bounds. -/
theorem sup_opposite_baseChange_eq_top_of_isIndexStable (u : N)
    (K : Type*) [Field K] [Algebra R K]
    (hstable : IsIndexStable (fun z ↦ baseChangeAction A K z)
      (fun i ↦ (P i 0).baseChange K)) :
    B(K) u r ⊔ B(K) (-u) s = ⊤ := by
  let G (i : ι) (j : ℤ) := (P i j).baseChange K
  obtain ⟨-, hq, hidx⟩ := finite_and_index_filtrationDiagonal_baseChange_of_isRayEquivariant
    ha he hx hu hf (fun i ↦ by have := hp i; infer_instance) hd H hr 0 K
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hidx
  have hk := hi.trans_eq hidx.symm
  have hG (i) : Antitone (G i) := fun _ _ h ↦ baseChange_mono K (ha i h)
  exact sup_opposite_eq_top hv hG (fun i ↦ (he i).baseChange A K) hstable hk u hle

include hi hs hle hb

/-- For a family of positive index, stability at one field-valued point
above each maximal ideal suffices to impose both opposite bounds. There is a
common threshold beyond which every independent relaxation of the other
rows has a surjective diagonal with the predicted finite projective kernel.
Inside the fixed intersection this rank and simultaneous lifting for all
further relaxations persist under arbitrary base change. -/
theorem exists_forall_hasDiagonalRank_of_geometrically_stable [Nontrivial R] :
    ∃ n : ℕ, ∀ a : ι → ℤ, (∀ i, p i → a i = l i) →
      (∀ i, ¬p i → a i ≤ c i - (n : ℤ)) →
        ∃ w : ℕ, HasDiagonalRank (fun i ↦ P i (a i)) w ∧
          (w : ℤ) = e - (∑ i, a i * (d i : ℤ)) ∧
          ∀ (S : Type*) [CommRing S] [Algebra R S],
            let G (i : J) := ((P i (a i)).baseChange S).comap (U S).subtype
            HasDiagonalRank G w ∧
              ∀ V : J → Submodule S ↥(U S), G ≤ V →
                Bijective (Subquotient.simultaneous V G) := by
  refine exists_forall_hasDiagonalRank_of_sup_opposite hv ha he hx hu hf hp hd H hr ?_ hb
  intro m hm
  obtain ⟨K, _, _, hK, hstable⟩ := hs m hm
  exact ⟨K, inferInstance, inferInstance, hK,
    sup_opposite_baseChange_eq_top_of_isIndexStable hv ha he hx hu hf hp hd H hr hi hle u K hstable⟩

open scoped TensorProduct

local notation "L" => (⨅ i : I, P (Subtype.val i) (l (Subtype.val i)))

/-- Restrict the moving rows to the fixed kernel over the original
ring, then pass to any field-valued point. The diagonal has finite
defects and the index of the full system at the given bounds, even
when the moving rows are too tight for simultaneous lifting. -/
theorem finite_and_index_comap_fixed_of_geometrically_stable
    {x : Dual ℤ N} (hxu : x u = 0) (hm : ∀ i, ¬p i → x (v i) ≠ 0)
    (K : Type*) [Field K] [Algebra R K] :
    letI : AddCommGroup (K ⊗[R] ↥L) := TensorProduct.addCommGroup
    let Q (i : J) := ((P i (l i)).comap (L).subtype).baseChange K
    let D := LinearMap.pi fun i ↦ (Q i).mkQ
    Module.Finite K (ker D) ∧
      Module.Finite K ((∀ i, (K ⊗[R] ↥L) ⧸ Q i) ⧸ LinearMap.range D) ∧
      D.index = e - ∑ i, l i * (d i : ℤ) := by
  classical
  have := Module.nontrivial R K
  obtain ⟨n, hn⟩ := exists_forall_hasDiagonalRank_of_geometrically_stable.{_, _, _, _, _, 0}
    hv ha he hx hu hf hp hd H hr hi hs hle hb
  let a i := if p i then l i else c i - (n : ℤ)
  obtain ⟨w, hw, -⟩ := hn a (fun _ h ↦ ite_eq_left h) (fun _ h ↦ (ite_eq_right h).le)
  have hs' : Surjective (LinearMap.pi fun i : I ↦ (P i (l i)).mkQ) := by
    have hg := ((surjective_pi_mkQ_iff_subtype _ p).mp hw.surjective).1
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
  have hshift i (m : Dual ℤ N) := (exists_ray_shift he m).imp fun _ h ↦ h.1 i
  have hflat (i j) : Module.Flat R (M ⧸ P i j) :=
    flat_quotient_of_lattice_shifts (ha i) (hx i) (hshift i) (hu i)
  have hfi (i : I) := hflat i (l i)
  obtain ⟨hfin, hidx⟩ := finite_iff_and_index_pi_mkQ_baseChange_comap_subtype
    (fun i ↦ P i (l i)) p K hs' ht
  obtain ⟨hk, hq, hd'⟩ := finite_and_index_filtrationDiagonal_baseChange_of_isRayEquivariant
    ha he hx hu hf (fun i ↦ by have := hp i; infer_instance) hd H hr l K
  rw [← ker_filtrationDiagonal] at hk
  rw [filtrationDiagonal_def] at hk hq hd'
  obtain ⟨hk', hq'⟩ := hfin.mp ⟨hk, hq⟩
  exact ⟨hk', hq', hidx.symm.trans hd'⟩

end QPainleve.IntegralTorus
