/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Subtype.Rank
import QPainleve.LinearAlgebra.Quotient.Diagonal.Pair.Basic
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed.Bounds
import QPainleve.Algebra.BigOperators.Finset.Int
import TauCeti.RingTheory.Flat.Pi

/-! # Relaxing moving bounds when opposite cuts span on closed fibres -/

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
    {e : ℤ} (hr : (t : ℤ) = e - ∑ i, c i * (d i : ℤ))
    {u : N} {r s : ℤ} {l : ι → ℤ} {p : ι → Prop}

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

end QPainleve.IntegralTorus
