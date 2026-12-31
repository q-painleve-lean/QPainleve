/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Opposite
public import QPainleve.Algebra.Module.Filtration.Jet.BaseChange
import QPainleve.Algebra.Module.Filtration.Denominator.UnitConstant
import QPainleve.Algebra.Module.Filtration.Grade.Lattice

/-!
# Nonvertical jets on opposite intersections

Choose the horizontal monomial or the one of opposite exponent to have
positive degree on a nonvertical row. It preserves every vertical cut.
Finite vertical grades then give denominators invertible at zero, even
when the two vertical supports meet.
-/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule Polynomial
open scoped TensorProduct

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} {u : N} {x : Dual ℤ N}
    (he : ∀ i, IsRayEquivariant a (v i) (P i))

local notation "E" => Function.extend v P (fun _ ↦ ⊤)

include he

private theorem hasPolynomialDenominators_extend (hx : x u = 0)
    (hv : ∀ i, v i = u → Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R ((P i 0).Subquotient (P i 1)))
    (r : ℤ) : (E u r).HasPolynomialDenominators (a (of (ofAdd x))) := by
  classical
  by_cases hu : ∃ i, v i = u
  · rw [Function.extend_def, dite_eq_left hu]
    obtain ⟨ha, hex, hd, hf⟩ := hv _ hu.choose_spec
    refine hasPolynomialDenominators_of_finite_grades ha hex (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have hm : (P hu.choose j).map (a (of (ofAdd x))) = P hu.choose j :=
        ((isRayEquivariant_def _ _ _).mp (he hu.choose) x j).trans
          (by rw [hu.choose_spec, hx, add_zero])
      exact ⟨hm.le, hm.ge.trans le_sup_left⟩
    · obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts (F := P hu.choose)
        (fun m ↦ (exists_ray_shift he m).imp fun _ h ↦ h.1 hu.choose) hd j
      exact Module.Finite.equiv e
  · simp only [Function.extend_apply' _ _ _ hu, Pi.top_apply, hasPolynomialDenominators_top]

variable (hv : ∀ i, v i = u ∨ v i = -u → Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
    (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R ((P i 0).Subquotient (P i 1)))

include hv

/-- Denominators for the two cuts can be chosen simultaneously. Only
the initial grades of the present vertical rays need to be finite.
No independence or surjectivity of the pair is assumed. -/
theorem hasPolynomialDenominators_inf_opposite (hx : x u = 0) (r s : ℤ) :
    (E u r ⊓ E (-u) s).HasPolynomialDenominators (a (of (ofAdd x))) := by
  refine (hasPolynomialDenominators_extend he hx (fun i hi ↦ hv i (.inl hi)) r).inf
    (hasPolynomialDenominators_extend he (u := -u) (by rw [map_neg, hx, neg_zero])
      (fun i hi ↦ hv i (.inr hi)) s) ?_
  apply map_le_iff_le_comap.mp
  exact ((isRayEquivariant_def _ _ _).mp (isRayEquivariant_extend he u) x r).le.trans
    (by rw [hx, add_zero])

variable {w : N} {G : ℤ → Submodule R M} (hg : IsRayEquivariant a w G)
    (ha : Antitone G) (hex : ⨆ j, G j = ⊤) (hx : x u = 0) (hw : x w ≠ 0)

local notation "m" => ite (0 < x w) x (-x)
local notation "D" => a (of (ofAdd m))

include hg ha hx hw

private theorem opposite_denominators_shift (r s : ℤ) :
    (E u r ⊓ E (-u) s).HasPolynomialDenominators D ∧
      (∀ j, (G j).map D ≤ G (j + 1)) ∧
      E u r ⊓ E (-u) s ≤ (E u r ⊓ E (-u) s).comap D := by
  have hm : m u = 0 := by split <;> simp [hx]
  have hp : 0 < m w := by
    split
    · assumption
    · rw [LinearMap.neg_apply]
      omega
  refine ⟨hasPolynomialDenominators_inf_opposite he hv hm r s, fun j ↦ ?_, ?_⟩
  · exact ((isRayEquivariant_def _ _ _).mp hg m j).le.trans (ha (by omega))
  · apply map_le_iff_le_comap.mp
    exact (smul_inf_opposite he u m r s).le.trans (by rw [hm, add_zero, sub_zero])

/-- Every nonvertical principal part of an invariant submodule already
comes from its intersection with the two vertical cuts, hence also from
any intermediate submodule. Only invariance under the horizontal monomial
of positive weight on this row is needed. -/
theorem map_mkQ_eq_of_inf_opposite_le {S Y : Submodule R M}
    (hs : S ∈ (D).invtSubmodule) (hs' : S ≤ ⨆ j, G j) (r s n : ℤ)
    (hy : (E u r ⊓ E (-u) s) ⊓ S ≤ Y) (hle : Y ≤ S) :
    S.map (G n).mkQ = Y.map (G n).mkQ := by
  obtain ⟨hd, ht, _⟩ := opposite_denominators_shift he hv hg ha hx hw r s
  refine le_antisymm (map_le_iff_le_comap.mpr ?_) (map_mono hle)
  rw [comap_map_mkQ]
  rw [inf_comm] at hy
  exact (hd.inf_sup_inf_eq_of_mem_invtSubmodule ha ht hs hs' n).ge.trans
    (sup_le_sup inf_le_right hy)

include hex

/-- At every nonvertical cut, jets on the intersection of vertical cuts
exhaust the ambient jets. This also applies when either vertical ray is
absent, and at arbitrary vertical lower bounds. -/
theorem sup_inf_opposite_eq_top (r s n : ℤ) :
    G n ⊔ (E u r ⊓ E (-u) s) = ⊤ := by
  obtain ⟨hd, ht, _⟩ := opposite_denominators_shift he hv hg ha hx hw r s
  exact hd.sup_eq_top ha hex ht n

/-- Recover any nonvertical step after arbitrary base change from its
original intersection with the vertical cuts. Use the horizontal exponent
of positive degree at this ray. The denominator is over the base ring
even for a jet tested over a nonflat algebra. -/
theorem mem_baseChange_iff_exists_aeval_mem_inf_opposite
    {A : Type*} [Ring A] [Algebra R A] (r s n : ℤ) (z : A ⊗[R] M) :
    z ∈ (G n).baseChange A ↔ ∃ p : R[X], IsUnit (p.eval 0) ∧
      (aeval D p).baseChange A z ∈ (G n ⊓ (E u r ⊓ E (-u) s)).baseChange A := by
  obtain ⟨hd, ht, hh⟩ := opposite_denominators_shift he hv hg ha hx hw r s
  exact hd.mem_baseChange_iff_exists_aeval_mem hh ha hex ht z n

end QPainleve.IntegralTorus
