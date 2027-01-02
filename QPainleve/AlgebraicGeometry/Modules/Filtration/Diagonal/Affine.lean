/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Family
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Spec
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images

/-!
# Affine tests for the filtration index

On an affine chart the test uses the actual images of the filtration steps
on sections. A covering family may require different bounds on different
charts, and the empty charts impose no numerical condition.
-/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {I : Type*} [Fintype I] {d : I → ℕ} {e : ℤ}

local notation "S" U:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map moduleSpecΓFunctor
    (Subobject.arrow U)))

/-- The witness on an affine base agrees, cut by cut, with the witness
on the module of sections. Only nonpositive steps need be quasi-coherent. -/
theorem hasDiagonalIndex_iff_moduleSpecΓ {R : CommRingCat.{u}} {M : (Spec R).Modules}
    [M.IsQuasicoherent] {P : I → ℤ → Subobject M}
    (hP : ∀ i n, n ≤ 0 → (P i n : (Spec R).Modules).IsQuasicoherent) :
    HasDiagonalIndex P d e ↔ Submodule.HasDiagonalIndex (fun i n ↦ S (P i n)) d e := by
  rw [hasDiagonalIndex_iff, Submodule.hasDiagonalIndex_iff]
  exact exists_congr fun n ↦ exists_congr fun r ↦ and_congr_left fun _ ↦
    hasDiagonalRank_iff_moduleSpecΓ _ (fun i ↦ hP i _ (by omega)) r

/-- On a nonempty affine chart, flatness of nonpositive principal parts promotes the
linear index test to the index on every nonempty affine test scheme. -/
theorem hasLocalDiagonalIndex_iff_moduleSpecΓ {R : CommRingCat.{u}} [Nonempty (Spec R)]
    {M : (Spec R).Modules} [M.IsQuasicoherent] {P : I → ℤ → Subobject M}
    (hP : ∀ i n, n ≤ 0 → (P i n : (Spec R).Modules).IsQuasicoherent)
    (hf : ∀ i n, n ≤ 0 → IsFlatOver (cokernel (P i n).arrow) (𝟙 (Spec R))) :
    HasLocalDiagonalIndex P d e ↔ Submodule.HasDiagonalIndex (fun i n ↦ S (P i n)) d e := by
  rw [← hasDiagonalIndex_iff_moduleSpecΓ hP]
  refine ⟨fun h ↦ hasDiagonalIndex_pulled_id.mp (hasLocalDiagonalIndex_iff.mp h (𝟙 _)),
    fun h ↦ ?_⟩
  obtain ⟨n, r, hr, hnr⟩ := hasDiagonalIndex_iff.mp h
  exact hasLocalDiagonalIndex_of_isFlatOver hr hnr fun i ↦ hf i _ (by omega)

/-- For a natural index the affine criterion holds without assuming the spectrum is nonempty,
since an empty spectrum admits a witness at cut zero. -/
theorem hasLocalDiagonalIndex_natCast_iff_moduleSpecΓ {R : CommRingCat.{u}} {M : (Spec R).Modules}
    [M.IsQuasicoherent] {P : I → ℤ → Subobject M}
    (hP : ∀ i n, n ≤ 0 → (P i n : (Spec R).Modules).IsQuasicoherent)
    (hf : ∀ i n, n ≤ 0 → IsFlatOver (cokernel (P i n).arrow) (𝟙 (Spec R))) (k : ℕ) :
    HasLocalDiagonalIndex P d k ↔
      ∃ n : ℕ, Submodule.HasDiagonalRank (fun i ↦ S (P i (-(n : ℤ)))) (k + n * ∑ i, d i) := by
  refine Iff.trans ?_ (Submodule.hasDiagonalIndex_natCast_iff (F := fun i n ↦ S (P i n)) (d := d) k)
  cases isEmpty_or_nonempty (Spec R) with
  | inl h₀ =>
    rw [← hasDiagonalIndex_iff_moduleSpecΓ hP, hasDiagonalIndex_iff_of_isEmpty,
      iff_of_true hasLocalDiagonalIndex_of_isEmpty]
    exact ⟨0, by simp⟩
  | inr h₁ => exact hasLocalDiagonalIndex_iff_moduleSpecΓ hP hf

/-- The index can be checked in linear coordinates on any fpqc covering
family of spectra. Neither a uniform bound nor flatness of each arrow
of the family is required. -/
theorem hasLocalDiagonalIndex_iff_forall_moduleSpecΓ {Y : Scheme.{u}} {M : Y.Modules}
    [M.IsQuasicoherent] {P : I → ℤ → Subobject M}
    (hP : ∀ i n, n ≤ 0 → (P i n : Y.Modules).IsQuasicoherent)
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (hg : ∀ i n, n < 0 → isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))
    {J : Type*} {R : J → CommRingCat.{u}} (p : ∀ j, Spec (R j) ⟶ Y)
    (hp : Sieve.ofArrows (fun j ↦ Spec (R j)) p ∈ Scheme.fpqcTopology Y) :
    HasLocalDiagonalIndex P d e ↔ ∀ j, Nonempty (Spec (R j)) →
      Submodule.HasDiagonalIndex (fun i n ↦ S (pulled (p j) (P i n))) d e := by
  rw [hasLocalDiagonalIndex_iff_forall_of_compactSpace ha he hg p hp]
  refine forall_congr' fun j ↦ forall_congr' fun _ ↦ hasDiagonalIndex_iff_moduleSpecΓ ?_
  intro i n hn
  have := hP i n hn
  have := isQuasicoherent_pullback (p j) (P i n : Y.Modules)
  have := isQuasicoherent_pullback (p j) M
  exact isQuasicoherent_of_epi_of_mono (pulledEpi (p j) (P i n)) (pulled (p j) (P i n)).arrow

end AlgebraicGeometry.Scheme.Modules.Filtration
