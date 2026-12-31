/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Matching
public import QPainleve.ToricQConnection.Filtration.Opposite.Rational
import QPainleve.Order.MatchingIntersections
import Mathlib.Order.SuccPred.Int
import TauCeti.Logic.Function.Extend

/-! # The invariant witness at a fixed rational subspace

Inside the preimage of a rational subspace, generate from the intersection
of the two vertical zero steps. The resulting submodule has the prescribed
rational span and realizes the full intersection. Its two induced zero
steps sum to the submodule. These are the two zero-loss conditions in
the index comparison.
-/

public section

open scoped nonZeroDivisors
open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule LaurentPolynomial

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [CommRing K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, IsRayEquivariant a (v i) (P i))
    {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    {L : Type*} [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsLocalization K[T;T⁻¹]⁰ L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    {u : N} (hu : x u = 0)
    (hex : ∀ i, v i = u ∨ v i = -u → ⨆ n, P i n = ⊤)
    (hf : ∀ i n, v i = u ∨ v i = -u → n < 0 →
      Module.Finite K ((P i n).Subquotient (P i (n + 1))))
    (V : Submodule L W)

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "H" => F u 0 ⊓ F (-u) 0
local notation "D" => Submodule.restrictScalars K
  (Submodule.comap f (Submodule.restrictScalars K[T;T⁻¹] V))
local notation "J" => matchingIntersections (F u) (F (-u)) (D)

include ha he hx hu hex

/-- Every intermediate coefficient submodule between the representatives at
two opposite cuts and the full preimage has the desired rational span. -/
theorem span_image_eq_of_inf_opposite_le (r s : ℤ)
    (hfin : ∀ i n, (v i = u ∧ n < r) ∨ (v i = -u ∧ n < s) →
      Module.Finite K ((P i n).Subquotient (P i (n + 1))))
    {S : Submodule K M} (hle : (F u r ⊓ F (-u) s) ⊓ (D) ≤ S) (hle' : S ≤ (D)) :
    span L (f '' S) = V := by
  have hh := span_image_inf_opposite_inter_preimage ha he hx f hu r s hex hfin V
  refine le_antisymm (span_le.mpr (Set.image_subset_iff.mpr hle')) ?_
  exact hh.ge.trans (span_mono (Set.image_mono hle))

variable (ht : ∀ l, ((V.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K ∈
      (a l).invtSubmodule)
    {m : Dual ℤ N} (hm : m u = 1)

include hf ht hm in
/-- The submodule generated at the central vertical intersection is the
least invariant representative with both losses zero. The only stability
required of the rational subspace is invariance of its full preimage. -/
theorem isLeast_matchingIntersections_with_span_image_eq :
    IsLeast {S : Submodule K M | (∀ l, S ∈ (a l).invtSubmodule) ∧ span L (f '' S) = V ∧
      (H) ⊓ S = (H) ⊓ (D) ∧ (F u 0 ⊓ S) ⊔ (F (-u) 0 ⊓ S) = S} (J) := by
  have hmin := isLeast_matchingIntersections (isRayEquivariant_extend he u)
    (isRayEquivariant_extend he (-u)) ht hm
  have hle : (J) ≤ (D) := matchingIntersections_le
  refine ⟨⟨hmin.1.1, span_image_eq_of_inf_opposite_le ha he hx f hu hex V 0 0 ?_ hmin.1.2 hle,
    le_antisymm (inf_le_inf_left _ hle) (le_inf inf_le_left hmin.1.2), ?_⟩, ?_⟩
  · rintro i n (⟨hi, hn⟩ | ⟨hi, hn⟩)
    · exact hf i n (.inl hi) hn
    · exact hf i n (.inr hi) hn
  · have ha' (w : N) : Antitone (F w) :=
      Function.extend_mem v (u := P) (v := fun _ ↦ ⊤) (S := fun _ ↦ {p | Antitone p})
        ha (fun _ ↦ show Antitone (⊤ : ℤ → Submodule K M) from fun _ _ _ ↦ le_rfl) w
    have hb : Monotone fun j ↦ F (-u) (-j) := fun _ _ h ↦ ha' _ (neg_le_neg h)
    have hcov := (ha' u).inf_sup_inf_iSup_eq hb (D) 0
    rw [neg_zero, ← matchingIntersections_def] at hcov
    exact le_antisymm (sup_le inf_le_right inf_le_right)
      (hcov.ge.trans (sup_le_sup (inf_le_inf_right _ (ha' u (Order.le_succ 0))) le_rfl))
  · rintro S ⟨hs, -, heq, -⟩
    exact hmin.2 ⟨hs, heq.ge.trans inf_le_right⟩

end QPainleve.IntegralTorus
