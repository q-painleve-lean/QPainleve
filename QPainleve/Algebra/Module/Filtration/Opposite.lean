/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Order.SuccPred.Archimedean
import QPainleve.LinearAlgebra.Submodule.IntervalGluing
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Group.Action.Pow

/-!
# Maps on opposite filtrations

The increasing row is indexed in the direction of the shift. Thus for two
decreasing filtrations one takes the second row at the negative index.
The adjacent covering condition suffices to extend maps on the matching
intersections. No condition on the spectra of the two rows is used.
-/

public section

open scoped Pointwise

namespace Submodule

variable {R S M N : Type*}

section Matching

variable [Semiring R] [AddCommMonoid M] [Module R M]
    {P Q : ℤ → Submodule R M} {T : Submodule R M}

/-- The submodule generated inside `T` by intersections at matching opposite cuts. -/
noncomputable def matchingIntersections (P Q : ℤ → Submodule R M) (T : Submodule R M) :
    Submodule R M :=
  ⨆ j : ℤ, (P j ⊓ Q (-j)) ⊓ T

theorem matchingIntersections_def (P Q : ℤ → Submodule R M) (T : Submodule R M) :
    matchingIntersections P Q T = ⨆ j : ℤ, (P j ⊓ Q (-j)) ⊓ T := (rfl)

local notation "J" => matchingIntersections P Q T

/-- Each matching cut contributes to the generated submodule. -/
theorem inf_le_matchingIntersections (j : ℤ) : (P j ⊓ Q (-j)) ⊓ T ≤ (J) :=
  le_iSup (fun i ↦ (P i ⊓ Q (-i)) ⊓ T) j

/-- Containment can be checked separately at each matching cut. -/
theorem matchingIntersections_le_iff {U : Submodule R M} :
    (J) ≤ U ↔ ∀ j, (P j ⊓ Q (-j)) ⊓ T ≤ U :=
  iSup_le_iff

/-- Each element of the generated submodule comes from finitely many matching cuts. -/
theorem mem_matchingIntersections_iff {x : M} :
    x ∈ (J) ↔ ∃ s : Finset ℤ, x ∈ ⨆ j ∈ s, (P j ⊓ Q (-j)) ⊓ T :=
  mem_iSup_iff_exists_finset

/-- The generated submodule lies inside the ambient submodule. -/
theorem matchingIntersections_le : (J) ≤ T :=
  matchingIntersections_le_iff.mpr fun _ ↦ inf_le_right

/-- Enlarging the ambient submodule enlarges the generated submodule. -/
theorem matchingIntersections_mono {T' : Submodule R M} (h : T ≤ T') :
    (J) ≤ matchingIntersections P Q T' :=
  iSup_mono fun _ ↦ inf_le_inf_left _ h

end Matching

section Shift

variable [Semiring R] [AddCommMonoid M] [Module R M] {F : M ≃ₗ[R] M}
    {P Q : ℤ → Submodule R M} (hP : ∀ i, F • P i = P (i + 1))
    (hQ : ∀ i, F • Q i = Q (i + 1))

include hP hQ in
/-- Each matching intersection is the corresponding translate of the one at zero. -/
theorem zpow_smul_inf_of_shift (i : ℤ) :
    F ^ i • (P 0 ⊓ Q 0) = P i ⊓ Q i := by
  have h (j : ℤ) : F • (P j ⊓ Q j) = P (j + 1) ⊓ Q (j + 1) := by
    rw [← hP, ← hQ]
    exact map_inf F.toLinearMap F.injective
  simpa using TauCeti.zpow_smul_eq_add_zsmul (c := fun j ↦ P j ⊓ Q j) h i 0

include hP hQ in
/-- Covering by two steps is preserved when the two indices move together.
No monotonicity of either row is required. -/
theorem sup_eq_top_of_shift {a b : ℤ} (hs : P a ⊔ Q b = ⊤) (i : ℤ) :
    P (a + i) ⊔ Q (b + i) = ⊤ := by
  have ht (j : ℤ) : F • (P (a + j) ⊔ Q (b + j)) = P (a + (j + 1)) ⊔ Q (b + (j + 1)) := by
    rw [← add_assoc, ← add_assoc, ← hP (a + j), ← hQ (b + j)]
    exact Submodule.smul_sup' F _ _
  simpa [hs, _root_.smul_top] using
    (TauCeti.zpow_smul_eq_add_zsmul (c := fun j ↦ P (a + j) ⊔ Q (b + j)) ht i 0).symm

end Shift

section

variable [Ring R] [Ring S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] {σ : R →+* S}

open Order in
/-- Maps on matching intersections extend uniquely if they agree at each
adjacent overlap. The two chains need only be exhaustive and cover across
each adjacent cut. -/
theorem existsUnique_extension_of_opposite {ι : Type*} [LinearOrder ι]
    [SuccOrder ι] [IsSuccArchimedean ι] {P Q : ι → Submodule R M}
    (hp : Antitone P) (hq : Monotone Q)
    (hs : ∀ i, P (succ i) ⊔ Q i = ⊤)
    (he : ⨆ i, P i = ⊤) (he' : ⨆ i, Q i = ⊤)
    (f : ∀ i, ↥(P i ⊓ Q i) →ₛₗ[σ] N)
    (hf : ∀ i (x : ↥(P i ⊓ Q i)) (y : ↥(P (succ i) ⊓ Q (succ i))),
      x.val = y.val → f i x = f (succ i) y) :
    ∃! g : M →ₛₗ[σ] N, ∀ i (x : ↥(P i ⊓ Q i)), g x.val = f i x := by
  apply existsUnique_extension_of_biSup_Icc_inf_le (fun i ↦ P i ⊓ Q i)
    (hp.iSup_inf_eq_top hq hs he he') _ f hf
  intro a i _
  exact hp.biSup_inf_le_of_mem_upperBounds hq (fun _ hk ↦ hk.2) (le_succ i)

variable {P Q : ℤ → Submodule R M} (hp : Antitone P) (hq : Monotone Q)
    (hs : ∀ i, P (i + 1) ⊔ Q i = ⊤)
    (he : ⨆ i, P i = ⊤) (he' : ⨆ i, Q i = ⊤)
    {F : M ≃ₗ[R] M} (hP : ∀ i, F • P i = P (i + 1))
    (hQ : ∀ i, F • Q i = Q (i + 1))

include hp hq hs he he' hP hQ in
/-- Agreement at the overlap of the zeroth and first translates is the only
obstruction to extending a map at zero to an intertwiner. -/
theorem existsUnique_semiconj_of_opposite_iff (G : N ≃ₗ[S] N)
    (f : ↥(P 0 ⊓ Q 0) →ₛₗ[σ] N) :
    (∃! g : M →ₛₗ[σ] N, (∀ x : ↥(P 0 ⊓ Q 0), g x.val = f x) ∧ Function.Semiconj g F G) ↔
      ∀ x y : ↥(P 0 ⊓ Q 0), F x = y.val → f y = G (f x) := by
  constructor
  · rintro ⟨g, ⟨hg, hc⟩, -⟩ x y h
    rw [← hg, ← hg, ← h, hc x.val]
  · intro hf
    apply existsUnique_semiconj_of_zpow_of_biSup_Icc_inf_le _ F G _ _ f hf
    · simp_rw [zpow_smul_inf_of_shift hP hQ]
      exact hp.iSup_inf_eq_top hq hs he he'
    · intro a i _
      simp_rw [zpow_smul_inf_of_shift hP hQ]
      exact hp.biSup_inf_le_of_mem_upperBounds hq (fun _ hk ↦ hk.2) (Order.le_succ i)

end

variable [Ring R] [Semiring S] [AddCommGroup M] [Module R M]
    [AddCommMonoid N] [Module S N] {σ : R →+* S}
    {P Q : ℤ → Submodule R M} (hp : Antitone P) (hq : Monotone Q)
    (hs : ∀ i, P (i + 1) ⊔ Q i = ⊤)
    (he : ⨆ i, P i = ⊤) (he' : ⨆ i, Q i = ⊤)
    {F : M ≃ₗ[R] M} (hP : ∀ i, F • P i = P (i + 1))
    (hQ : ∀ i, F • Q i = Q (i + 1))

include hp hq hs he he' hP hQ in
/-- An intertwiner preserves both filtrations precisely when it preserves the
intersection at zero. No surjectivity of the scalar map is needed. -/
theorem le_comap_and_le_comap_iff_inf_zero_le_comap {P' Q' : ℤ → Submodule S N}
    (hp' : Antitone P') (hq' : Monotone Q') {G : N ≃ₗ[S] N}
    (hP' : ∀ i, G • P' i = P' (i + 1)) (hQ' : ∀ i, G • Q' i = Q' (i + 1))
    {g : M →ₛₗ[σ] N} (hg : Function.Semiconj g F G) :
    (P ≤ fun i ↦ (P' i).comap g) ∧ (Q ≤ fun i ↦ (Q' i).comap g) ↔
      P 0 ⊓ Q 0 ≤ (P' 0 ⊓ Q' 0).comap g := by
  have ha : Antitone fun i ↦ (P' i).comap g := fun _ _ h ↦ comap_mono (hp' h)
  have hb : Monotone fun i ↦ (Q' i).comap g := fun _ _ h ↦ comap_mono (hq' h)
  rw [hp.le_and_le_iff_inf_le_inf hq hs he he' ha hb]
  refine ⟨fun h ↦ h 0, fun h i ↦ ?_⟩
  change P i ⊓ Q i ≤ (P' i ⊓ Q' i).comap g
  rw [← zpow_smul_inf_of_shift hP hQ, ← zpow_smul_inf_of_shift hP' hQ']
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨g x, h hx, (TauCeti.apply_zpow_smul (a := F) (b := G) (f := g) hg i x).symm⟩

end Submodule
