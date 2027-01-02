/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.Algebra.Module.Filtration.Polynomial.Punctured
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Subtype.Rank
import QPainleve.LinearAlgebra.Quotient.Subquotient.Map
import QPainleve.Algebra.Module.Submodule.Directed.Basic

/-! # Punctured modules after imposing fixed rows -/

public section

open Polynomial Module Submodule Function

namespace QPainleve

variable {R : Type u} [CommRing R] {M L ι : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]
    [Module R[X] L] [IsScalarTower R R[X] L]
    {F : ι → ℤ → Submodule R M} {d : ι → ℤ} {p : ι → Prop}
    (f : L →ₗ[R] M) (hi : Injective f)
    (hr : LinearMap.range f = ⨅ i : Subtype p, F i.val (d i.val))
    {r : ℕ} (H : HasDiagonalRank (fun i ↦ F i (d i)) r)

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

include hi hr H ha hex hb hs hf hp in
/-- Fixing some rows of a surjective diagonal gives a finitely presented
module over the punctured line. Only the remaining rows have to shift,
and only a single interval of positive grades needs finiteness and
projectivity. The fixed rows may even form an infinite family. -/
theorem finitePresentation_and_flat_of_fixed_diagonal :
    FinitePresentation B L ∧ Flat R L := by
  let G (i : J) (n : ℤ) := (F i.val n).comap f
  obtain ⟨-, hu, hd⟩ := (hasDiagonalRank_iff_subtype _ p r).mp H
  rw [← hr] at hu hd
  have hd' : HasDiagonalRank (fun i : J ↦ G i (d i.val)) r :=
    hd.comap_equiv (LinearEquiv.ofInjective f hi)
  have he (i : J) (j : ℤ) (hj : j < d i.val) :
      Nonempty ((G i j).Subquotient (G i (j + 1)) ≃ₗ[R]
        (F i.val j).Subquotient (F i.val (j + 1))) := by
    refine ⟨Subquotient.comapEquivOfLeSup f (ha i (by omega)) ?_⟩
    rw [sup_comm]
    exact le_trans le_top ((hu i).ge.trans
      (sup_le_sup le_rfl (ha i (Order.add_one_le_of_lt hj))))
  rw [hasDiagonalRank_iff, ← intersectionStep_def G (fun i ↦ d i.val),
    ← filtrationDiagonal_def G (fun i ↦ d i.val)] at hd'
  obtain ⟨hsur, _, _, -⟩ := hd'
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

end QPainleve
