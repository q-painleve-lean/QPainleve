/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Punctured
import QPainleve.LinearAlgebra.Quotient.Diagonal.Basic
import QPainleve.LinearAlgebra.Quotient.Diagonal.Subtype.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Map
import QPainleve.Algebra.Module.Submodule.Directed.Basic

/-! # Punctured modules after imposing fixed rows -/

public section

open Polynomial Module Submodule Function QPainleve

namespace LinearMap

variable {R : Type u} [CommRing R] {M L ι : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]
    [Module R[X] L] [IsScalarTower R R[X] L]
    {F : ι → ℤ → Submodule R M} {d : ι → ℤ} {p : ι → Prop}
    (f : L →ₗ[R] M) (hi : Injective f)
    (hr : LinearMap.range f = ⨅ i : Subtype p, F i.val (d i.val))
    (hD : Surjective (filtrationDiagonal F d))
    [Module.Finite R (intersectionStep F d)] [Projective R (intersectionStep F d)]

local notation "J" => {i // ¬p i}

variable [Finite {i // ¬p i}] {b : {i // ¬p i} → ℤ}
    (ha : ∀ i : {i // ¬p i}, Antitone (F i.val))
    (hex : ∀ i : {i // ¬p i}, ⨆ j, F i.val j = ⊤)
    (hb : ∀ i, b i ≠ 0)
    (hs : ∀ i n y, f ((X : R[X]) • y) ∈ F i.val (n + b i) ↔ f y ∈ F i.val n)
    (hf : ∀ i, 0 < b i → ∀ j, d i.val - b i ≤ j → j < d i.val →
      Module.Finite R ((F i.val j).Subquotient (F i.val (j + 1))))
    (hp : ∀ i, 0 < b i → ∀ j, d i.val - b i ≤ j → j < d i.val →
      Projective R ((F i.val j).Subquotient (F i.val (j + 1))))
    (B : Type*) [CommRing B] [Algebra R[X] B] [IsLocalization.Away (X : R[X]) B]
    [Module B L] [IsScalarTower R[X] B L]

include hi hr hD ha hex hb hs hf hp in
/-- Fixing some rows of a surjective diagonal gives a finitely presented
module over the punctured line. Only the remaining rows have to shift,
and only a single interval of positive grades needs finiteness and
projectivity. The fixed rows may even form an infinite family. -/
theorem finitePresentation_and_flat_of_fixed_diagonal :
    FinitePresentation B L ∧ Flat R L := by
  let G (i : J) (n : ℤ) := (F i.val n).comap f
  let H := ⨅ i : Subtype p, F i.val (d i.val)
  let e : L ≃ₗ[R] ↥H := (LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ hr)
  rw [filtrationDiagonal_def] at hD
  obtain ⟨-, hu, hsub⟩ := (surjective_pi_mkQ_iff_subtype (fun i ↦ F i (d i)) p).mp hD
  have hsur : Surjective (filtrationDiagonal G (fun i ↦ d i.val)) := by
    rw [filtrationDiagonal_def, surjective_pi_mkQ_iff_exists_sub_mem]
    intro z
    obtain ⟨y, hy⟩ := (surjective_pi_mkQ_iff_exists_sub_mem _).mp hsub (fun i ↦ e (z i))
    refine ⟨e.symm y, fun i ↦ ?_⟩
    have hval : f (z i - e.symm y) = (e (z i) - y).val := by
      simp [e]
    simpa only [G, mem_comap, hval, coe_subtype] using hy i
  have hkerEq : intersectionStep G (fun i ↦ d i.val) =
      (ker (LinearMap.pi fun i : J ↦ ((F i.val (d i.val)).comap H.subtype).mkQ)).comap
        e.toLinearMap := by
    rw [intersectionStep_def, ker_pi, comap_iInf]
    refine iInf_congr fun i ↦ ?_
    ext x
    simp [G, e]
  let eKer : intersectionStep G (fun i ↦ d i.val) ≃ₗ[R] intersectionStep F d :=
    (LinearEquiv.ofEq _ _ hkerEq) ≪≫ₗ
      (Submodule.equivMapOfInjective e.toLinearMap e.injective _) ≪≫ₗ
      (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self
        (by rw [LinearEquiv.range]; exact le_top))) ≪≫ₗ
      (kerPiMkQEquivSubtype (fun i ↦ F i (d i)) p) ≪≫ₗ
      (LinearEquiv.ofEq _ _ (by
        rw [ker_pi, intersectionStep_def]
        exact iInf_congr fun i ↦ ker_mkQ _))
  have : Module.Finite R (intersectionStep G (fun i ↦ d i.val)) :=
    Module.Finite.equiv eKer.symm
  have : Projective R (intersectionStep G (fun i ↦ d i.val)) :=
    Projective.of_equiv eKer.symm
  rw [← hr] at hu
  have he (i : J) (j : ℤ) (hj : j < d i.val) :
      Nonempty ((G i j).Subquotient (G i (j + 1)) ≃ₗ[R]
        (F i.val j).Subquotient (F i.val (j + 1))) := by
    refine ⟨Subquotient.comapEquivOfLeSup f (ha i (by omega)) ?_⟩
    rw [sup_comm]
    exact le_trans le_top ((hu i).ge.trans
      (sup_le_sup le_rfl (ha i (Order.add_one_le_of_lt hj))))
  refine finitePresentation_and_flat_of_diagonal (F := G) (d := fun i ↦ d i.val)
    (fun i _ _ h ↦ comap_mono (ha i h)) hs hb hsur ?_ ?_ ?_ B
  · intro i h j hl hj
    have := hf i h j hl hj
    exact Module.Finite.equiv (he i j hj).some.symm
  · intro i h j hl hj
    have := hp i h j hl hj
    exact Projective.of_equiv (he i j hj).some.symm
  · intro i
    unfold G
    rw [← comap_iSup_of_directed f (ha i).directed_le, hex, comap_top]

end LinearMap
