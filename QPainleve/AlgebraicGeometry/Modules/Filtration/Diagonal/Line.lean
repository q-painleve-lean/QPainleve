/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Bounds
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Window

/-! # The common line at an index-one cut

Surjectivity at the specified cut is a geometric input. It upgrades the
intersection to a bundle commuting with arbitrary base change. No such
comparison is imposed on the complement of the epimorphism locus.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*}

/-- A surjective diagonal with flat principal parts makes its bundle
kernel a universal window, with the usual identity and composition comparisons. -/
theorem HasDiagonalRank.window [Finite I] {U : I → Subobject M} {r : ℕ}
    (h : HasDiagonalRank U r) (hf : ∀ i, IsFlatOver (cokernel (U i).arrow) (𝟙 Y)) :
    Filtration.Window (r : ℤ) U where
  fixedRank _ := by simpa using h.rank
  injective _ _ g := by
    have := h.epi
    exact mono_pullback_iInf_of_epi U hf g
  comparison _ _ g := by
    have := h.epi
    simp only [pulled_eq_imageSubobject]
    exact (preservesIntersection_iff U).mp
      (preservesIntersection_of_epi_quotientDiagonal U) g
  vanish hn := by omega

namespace Filtration

variable [Fintype I] {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

variable (he : ∀ i, ⨆ n, P i n = ⊤)

include ha hg he

/-- Epimorphy at a single cut gives the universal window there. -/
theorem HasLocalDiagonalIndex.window_of_epi (h : HasLocalDiagonalIndex P d e)
    (c : I → ℤ) (hp : Epi (quotientDiagonal (fun i ↦ P i (c i)))) :
    Window (e - ∑ i, c i * (d i : ℤ)) (fun i ↦ P i (c i)) := by
  by_cases hc : 0 ≤ e - ∑ i, c i * (d i : ℤ)
  case neg =>
    refine ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ ?_⟩
    intro S g
    have : IsEmpty S := ⟨fun x ↦ by
      have : Nonempty Y := ⟨g x⟩
      exact hc (h.nonneg_of_epi ha hg c hp)⟩
    exact (Subobject.subsingleton_of_isZero (isZero_of_isEmpty _)).elim _ _
  have hr := h.rank_of_epi ha hg c hp
  rw [← Int.toNat_of_nonneg hc]
  exact hr.window fun i ↦ isFlatOver_cokernel_of_grade_rank (r := fun _ ↦ d i)
    (ha i) (he i) (c i) (fun n _ ↦ hg i n)

/-- At index one, the geometric test at zero gives a line and
surjectivity on every test scheme, including nonreduced ones. -/
theorem HasLocalDiagonalIndex.line_of_geometric_epi (h : HasLocalDiagonalIndex P d 1)
    (hf : ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      Epi (quotientDiagonal (fun i ↦ pulled x (P i 0)))) :
    Window 1 (fun i ↦ P i 0) ∧
      ∀ {S : Scheme.{u}} (g : S ⟶ Y),
        Epi (quotientDiagonal (fun i ↦ pulled g (P i 0))) ∧
          TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S
            (⨅ i, pulled g (P i 0) : Subobject _) := by
  have hp := (h.epi_iff_forall_geometric ha hg 0).mpr hf
  have hw : Window 1 (fun i ↦ P i 0) := by
    simpa using h.window_of_epi ha hg he 0 hp
  refine ⟨hw, fun {S} g ↦ ⟨epi_quotientDiagonal_pulled (fun i ↦ P i 0) g, ?_⟩⟩
  rw [← isVectorBundleOfRank_one]
  exact (hw.baseChange g).fixedRank (by decide)

end Filtration
end AlgebraicGeometry.Scheme.Modules
