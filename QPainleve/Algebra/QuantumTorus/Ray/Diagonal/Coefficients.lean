/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace
public import QPainleve.LinearAlgebra.TensorProduct.Subquotient.Span
import QPainleve.Algebra.QuantumTorus.Ray.PrincipalParts.Flat
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Span
import QPainleve.RingTheory.Pure.Basic

/-! # Half-space bounds and their jets under a change of coefficients -/

public section

open Function Module Submodule TauCeti

namespace QPainleve.IntegralTorus

universe u

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R : Type*} {M : Type u} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (hD : Surjective (filtrationDiagonal P d))

variable {S W : Type*} [CommRing S] [Algebra R S] [AddCommMonoid W]
    [Module R W] [Module S W] [IsScalarTower R S W]
    {f : M →ₗ[R] W} (hf : IsBaseChange S f)

variable {κ : Type*} [Finite κ] {e : κ → ι} (hi : Injective e) {w : κ → N}
    (heq : ∀ i, IsRayEquivariant a (w i) (P (e i)))
    (hanti : ∀ i, Antitone (P (e i)))
    (m : Dual ℤ N) (hm : ∀ i, 0 < m (w i))

include hD hf hi heq hanti hm in
/-- Simultaneous bounds on any finite selection of rays positive on one
character commute with scalar extension. No other rays need to be equivariant. -/
theorem span_image_intersectionStep_of_positive_character (c : κ → ℤ) :
    span S (f '' (intersectionStep (fun i ↦ P (e i)) c : Set M)) =
      intersectionStep (fun i n ↦ span S (f '' P (e i) n)) c := by
  rw [intersectionStep_def, intersectionStep_def]
  have hs := surjective_pi_mkQ_of_positive_character hD hi heq hanti m hm c
  refine hf.span_image_iInf_of_injective_lTensor_range_pi_mkQ _ ?_
  rw [LinearMap.range_eq_top.mpr hs]
  exact (isPure_subtype_restrictScalars_of_flat_quotient (R := R) _).lTensor_injective S

include hD hf in
/-- Simultaneous bounds on any open half-space commute with arbitrary
coefficient change. Only the rays in the open half-space need be finite. -/
theorem mem_span_image_halfSpace_iff (m : Dual ℤ N) [Finite {i // 0 < m (v i)}]
    (he : ∀ i, 0 < m (v i) → IsRayEquivariant a (v i) (P i))
    (ha : ∀ i, 0 < m (v i) → Antitone (P i))
    (c : ι → ℤ) (y : W) :
    y ∈ span S (f '' {z | ∀ i, 0 < m (v i) → z ∈ P i (c i)}) ↔
      ∀ i, 0 < m (v i) → y ∈ span S (f '' P i (c i)) := by
  let I := {i // 0 < m (v i)}
  let F : I → ℤ → Submodule R M := fun i ↦ P i
  let b : I → ℤ := fun i ↦ c i
  have eq : {z | ∀ i, 0 < m (v i) → z ∈ P i (c i)} = (intersectionStep F b : Set M) := by
    ext z
    simp [intersectionStep_def, I, F, b]
  rw [eq, span_image_intersectionStep_of_positive_character hD hf
    (e := fun i : I ↦ i.val) Subtype.val_injective
    (fun i ↦ he i i.property) (fun i ↦ ha i i.property) m (fun i ↦ i.property) b]
  simp [intersectionStep_def, I, b]

include hD hi heq hanti hm in
/-- On any finite selection in an open half-space, all simultaneous jet
subquotients extend, even when some bounds move in opposite directions.
Only nonzero row intervals require primitivity, exhaustivity and flat grades. -/
theorem isBaseChange_toSpanSubquotient_of_positive_character
    {W : Type*} [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]
    {f : M →ₗ[R] W} (c l : κ → ℤ)
    (hu : ∀ i, ¬ P (e i) (c i) ≤ P (e i) (l i) → ∃ t : Dual ℤ N, t (w i) = 1)
    (hex : ∀ i, ¬ P (e i) (c i) ≤ P (e i) (l i) → ⨆ j, P (e i) j = ⊤)
    (hp : ∀ i, ¬ P (e i) (c i) ≤ P (e i) (l i) →
      Module.Flat R ((P (e i) 0).Subquotient (P (e i) 1)))
    (hsc : IsBaseChange S f) :
    let F i := P (e i)
    IsBaseChange S (toSpanSubquotient S f (intersectionStep F c) (intersectionStep F l)) := by
  intro F
  rw [intersectionStep_def, intersectionStep_def]
  apply IsBaseChange.toSpanSubquotient_iInf
    (independentLifts_of_positive_character hD hi heq hanti m hm c l)
  · intro i h
    have := hp i h
    exact (heq i).flat_quotient (hanti i) (hex i h) (hu i h) (c i)
  · exact fun _ _ ↦ hsc.1.injOn
  · intro i h k
    exact ((le_total (c i) (l i)).elim (fun t ↦ k (hanti i t)) (fun t ↦ h (hanti i t))).elim

end QPainleve.IntegralTorus
