/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace
public import QPainleve.Algebra.Module.Filtration.Diagonal.ScalarExtension
public import QPainleve.Algebra.Module.Filtration.Diagonal.Interval
import QPainleve.Algebra.QuantumTorus.Ray.PrincipalParts.Flat
import TauCeti.RingTheory.Flat.Pi

/-! # Half-space bounds and their jets under a change of coefficients -/

public section

open Function Module Submodule TauCeti

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (hD : Surjective (filtrationDiagonal P d))
    {S W : Type*} [CommRing S] [Algebra R S] [AddCommGroup W]
    [Module R W] [Module S W] [IsScalarTower R S W]
    {f : M →ₗ[R] W} (hf : IsBaseChange S f)

variable {κ : Type*} [Finite κ] {e : κ → ι} (hi : Injective e) {w : κ → N}
    (heq : ∀ i, IsRayEquivariant a (w i) (P (e i)))
    (hanti : ∀ i, Antitone (P (e i)))
    (hu : ∀ i, ∃ t : Dual ℤ N, t (w i) = 1)
    (m : Dual ℤ N) (hm : ∀ i, 0 < m (w i))

include hD hf hi heq hanti hm in
/-- Simultaneous bounds on any finite selection of rays positive on one
character commute with scalar extension. No other rays need to be equivariant. -/
theorem span_image_intersectionStep_of_positive_character (c : κ → ℤ) :
    span S (f '' (intersectionStep (fun i ↦ P (e i)) c : Set M)) =
      intersectionStep (fun i n ↦ span S (f '' P (e i) n)) c := by
  apply hf.span_image_intersectionStep
  rw [filtrationDiagonal_def]
  exact surjective_pi_mkQ_of_positive_character hD hi heq hanti m hm c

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

include hD hi heq hanti hu hm

/-- On any finite selection in an open half-space, all simultaneous jet
subquotients extend, even when some bounds move in opposite directions.
Exhaustivity and flat grades are required only on the selected rays. -/
theorem isBaseChange_toSpanSubquotient_of_positive_character
    (hex : ∀ i, ⨆ j, P (e i) j = ⊤)
    (hp : ∀ i, Module.Flat R ((P (e i) 0).Subquotient (P (e i) 1)))
    (hsc : IsBaseChange S f) (c l : κ → ℤ) :
    let F i := P (e i)
    IsBaseChange S (toSpanSubquotient S f (intersectionStep F c) (intersectionStep F l)) := by
  have hflat i := (heq i).flat_quotient (hanti i) (hex i) (hu i) (c i)
  apply hsc.toSpanSubquotient_intersectionStep (fun i ↦ (hanti i).map_sup _ _)
  rw [filtrationDiagonal_def]
  exact surjective_pi_mkQ_of_positive_character hD hi heq hanti m hm (c ⊔ l)

/-- With finite projective initial grades, the jets are finite projective.
Only increases contribute to the rank. Neither exhaustivity nor finiteness
of the reference kernel is needed. -/
theorem finite_projective_rankAtStalk_intersectionStep_subquotient_of_positive_character
    (hfin : ∀ i, Module.Finite R ((P (e i) 0).Subquotient (P (e i) 1)))
    (hproj : ∀ i, Projective R ((P (e i) 0).Subquotient (P (e i) 1)))
    (c l : κ → ℤ) :
    let F i := P (e i)
    let J := (intersectionStep F c).Subquotient (intersectionStep F l)
    Module.Finite R J ∧ Projective R J ∧ ∀ p : PrimeSpectrum R,
      rankAtStalk J p =
        ∑ᶠ i, (l i - c i).toNat * rankAtStalk ((F i 0).Subquotient (F i 1)) p := by
  let F i := P (e i)
  have hs : Surjective (filtrationDiagonal F (c ⊔ l)) := by
    rw [filtrationDiagonal_def]
    exact surjective_pi_mkQ_of_positive_character hD hi heq hanti m hm (c ⊔ l)
  have hsup (i : κ) : F i ((c ⊔ l) i) = F i (c i) ⊓ F i (l i) := (hanti i).map_sup _ _
  rw [filtrationDiagonal_def] at hs
  have hs' := Subquotient.surjective_pi_mkQ_of_le (fun i ↦ F i (c i) ⊓ F i (l i))
    (fun i ↦ F i ((c ⊔ l) i)) (fun i ↦ (hsup i).le) hs
  have hl := Subquotient.independentLifts_of_surjective_pi_mkQ_inf
    (fun i ↦ F i (c i)) (fun i ↦ F i (l i)) hs'
  have hstep (i : κ) (j : ℤ) (_ : min (c i) (l i) ≤ j) (_ : j < max (c i) (l i)) :
      F i (j + 1) ≤ F i j := hanti i (Int.le_add_one le_rfl)
  have ht i (t : Dual ℤ N) := (exists_ray_shift (F := F) heq t).imp fun _ h ↦ h.1 i
  have hfi i := finite_grade_of_lattice_shifts (ht i) (hu i)
  have hpr i := projective_grade_of_lattice_shifts (ht i) (hu i)
  refine ⟨finite_intersectionStep_subquotient hstep hl (fun i j _ ↦ hfi i j),
    projective_intersectionStep_subquotient hstep hl (fun i j _ ↦ hpr i j), fun p ↦ ?_⟩
  rw [rankAtStalk_intersectionStep_subquotient hstep hl (fun i j _ ↦ hfi i j)
    (fun i j _ ↦ by have := hpr i j; infer_instance)]
  refine finsum_congr fun i ↦ ?_
  dsimp only [F]
  simp [rankAtStalk_grade_of_lattice_shifts (F := P (e i)) (ht i) (hu i), Int.card_Ico]

end QPainleve.IntegralTorus
