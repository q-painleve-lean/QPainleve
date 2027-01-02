/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Complex
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic

/-! # Universal two-term bundle presentations of the diagonal

Flat principal parts at an auxiliary cut make the comparison with the
ambient complex a quasi-isomorphism after arbitrary pullback. Neither the
kernel nor the cokernel at the requested cut needs to be flat.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject HomologicalComplex
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*}

namespace Filtration

variable [Fintype I] {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

local notation "cut" c:arg => fun i ↦ P i (c i)
local notation "inc" a:arg b:arg p:arg =>
  ((fun i ↦ ha i (p i)) : (cut b) ≤ (cut a))

include ha he hg in
/-- One bound works simultaneously for every cut and every base change.
The interval complex is a two-term complex of bundles of ranks `r` and `s`,
and its canonical map to the diagonal is a universal quasi-isomorphism. -/
theorem HasDiagonalIndex.exists_quasiIso_intervalToDiagonal (h : HasDiagonalIndex P d e) :
    ∃ n : ℕ, ∀ (c l : I → ℤ) (hl : l ≤ c), l ≤ (fun _ ↦ -(n : ℤ)) → ∃ r s : ℕ,
      HasDiagonalRank (cut l) r ∧
      isVectorBundleOfRank Y s (∏ᶜ fun i ↦ cokernel (ofLE _ _ (ha i (hl i)))) ∧
      (r : ℤ) - s = e - ∑ i, c i * (d i : ℤ) ∧
      QuasiIso (intervalToDiagonal (inc l c hl)) ∧
      ∀ {T : Scheme.{u}} (g : T ⟶ Y),
        QuasiIso (((Modules.pullback g).mapHomologicalComplex (.up ℤ)).map
          (intervalToDiagonal (inc l c hl))) := by
  obtain ⟨n, hn⟩ := h.exists_uniform_interval ha hg
  refine ⟨n, fun c l hl hlow ↦ ?_⟩
  obtain ⟨r, s, hr, hs, hdiff⟩ := hn c l hl hlow
  have := hr.epi
  refine ⟨r, s, hr, hs, hdiff, quasiIso_intervalToDiagonal _, fun {T} g ↦ ?_⟩
  have hf : IsFlatOver (∏ᶜ fun i ↦ cokernel (P i (l i)).arrow) (𝟙 Y) :=
    (flatOver _).prop_product fun i ↦
      isFlatOver_cokernel_of_grade_rank (r := fun _ ↦ d i) (ha i) (he i) (l i)
        (fun j _ ↦ hg i j)
  exact quasiIso_map_intervalToDiagonal _ g fun x ↦ isFlatOver_id_iff.mp hf (g x)

include ha he hg in
/-- On each quasi-compact test scheme, the diagonal complex at any cut
admits a universal two-term presentation by bundles. Their rank difference
is the index corrected by the weighted bound. -/
theorem HasLocalDiagonalIndex.exists_quasiIso_double (h : HasLocalDiagonalIndex P d e)
    (c : I → ℤ) [CompactSpace T] (f : T ⟶ Y) :
    ∃ (r s : ℕ) (E F : T.Modules) (δ : E ⟶ F)
      (α : double δ ComplexShape.up_rel_zero_one ⟶
        ((Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj
          (double (quotientDiagonal (cut c)) ComplexShape.up_rel_zero_one)),
      isVectorBundleOfRank T r E ∧ isVectorBundleOfRank T s F ∧
      (r : ℤ) - s = e - ∑ i, c i * (d i : ℤ) ∧ QuasiIso α ∧
      ∀ {S : Scheme.{u}} (g : S ⟶ T),
        QuasiIso (((Modules.pullback g).mapHomologicalComplex (.up ℤ)).map α) := by
  let a := pulledDiagonalComplexIso (cut c) f
  cases isEmpty_or_nonempty T with
  | inl h₀ =>
    -- The empty test has no index witness in general, but admits arbitrary ranks.
    let z := e - ∑ i, c i * (d i : ℤ)
    exact ⟨z.toNat, (-z).toNat, _, _, _, a.inv, isVectorBundleOfRank_of_isEmpty,
      isVectorBundleOfRank_of_isEmpty, by change (z.toNat : ℤ) - (-z).toNat = z; omega,
      inferInstance, fun _ ↦ inferInstance⟩
  | inr h₁ =>
    obtain ⟨ha', hg', he'⟩ := pulled_filtration_of_grade_rank (d := fun i _ ↦ d i) ha hg he f
    obtain ⟨n, hn⟩ :=
      ((h.baseChange f).global ha' (fun i n _ ↦ hg' i n)).exists_quasiIso_intervalToDiagonal
        ha' he' hg'
    obtain ⟨r, s, hr, hs, hd, hα, hbc⟩ :=
      hn c (c ⊓ fun _ ↦ -(n : ℤ)) inf_le_left inf_le_right
    refine ⟨r, s, _, _, _, _ ≫ a.inv, hr.rank, hs, hd, quasiIso_comp _ a.inv (hφ := hα), ?_⟩
    intro S g
    rw [Functor.map_comp]
    have := hbc g
    infer_instance

include ha he hg in
/-- The diagonal cochain complex is perfect at every cut on an arbitrary
base, even when there is no global bound for the index. -/
theorem HasLocalDiagonalIndex.isPerfectComplex_double (h : HasLocalDiagonalIndex P d e)
    (c : I → ℤ) :
    isPerfectComplex Y (double (quotientDiagonal (cut c)) ComplexShape.up_rel_zero_one) := by
  refine (isPerfectComplex_iff _).mpr fun x ↦ ?_
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  have : IsAffine U.toScheme := hU
  obtain ⟨_, _, _, _, _, _, hr, hs, -, hα, -⟩ :=
    h.exists_quasiIso_double ha he hg c U.ι
  let a := (NatIso.mapHomologicalComplex (restrictFunctorIsoPullback U.ι) (.up ℤ)).symm.app
    (double (quotientDiagonal (cut c)) ComplexShape.up_rel_zero_one)
  exact ⟨U, hx, _, isStrictlyPerfect_double _ _ (isVectorBundleOfRank_iff.mp hr).choose
    (isVectorBundleOfRank_iff.mp hs).choose, _, quasiIso_comp _ a.hom (hφ := hα)⟩

end Filtration

end AlgebraicGeometry.Scheme.Modules
