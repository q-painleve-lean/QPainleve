/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Picard
import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Euler
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.SumCohomology
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology

/-! # Binary exceptional coefficients and cohomology on total transforms

A line bundle with exceptional coefficients in `{0,1}` has no higher cohomology on
a chain of exceptional curves. At a descent from one to zero, its restriction to
the first component is acyclic. Removing that component changes the next coefficient
to one. Otherwise, restrict to the remaining tail and compute the kernel on the
first component. This only uses the two orders of the divisor sum sequence.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules CategoryTheory.MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag

variable {X Y : Scheme.{u}} {n m : ℕ} {T : BlowupTower X n Y}
    {σ : Fin (m + 1) ↪o Fin n} {E : Fin (m + 1) → Y.IdealSheafData}
    (h : T.IsExceptionalFlag σ E) (k : Type u) [Field k]
    [Y.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [T.toBase.IsOver (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (ht : IsRegularPointTower X T)

local notation "D " l:arg => residualFactors E l
local notation "P" => Additive (LineBundleClass X) × (Fin n → ℤ)
local notation "C " l:arg => ((0, Pi.single (σ l) (1 : ℤ)) : P)

private theorem of_tensorProduct_ideal {I J : Y.IdealSheafData} (hJ : J.IsEffectiveCartier)
    {L : InvertibleSheaf Y} {d : ℕ}
    (hi : HasCohomologyInDegreeZero k
      ((L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme) d) :
    HasCohomologyInDegreeZero k (L.obj ⊗ (J.sheaf ⊗ I.pushforwardSubscheme)) d :=
  hi.of_equiv fun n ↦ ⟨cohomologyBaseLinearEquivOfIso k
    ((α_ L.obj J.sheaf I.pushforwardSubscheme).symm ≪≫
      whiskerRightIso (whiskerLeftIso L.obj (eqToIso hJ.toInvertibleSheaf_obj.symm) ≪≫
        (L.tensorProductObjIso hJ.toInvertibleSheaf).symm) _) n⟩

include h ht

/-- For binary coefficients on a suffix, the first coefficient decides whether
there is one independent section or none. All higher cohomology vanishes. -/
theorem hasCohomologyInDegreeZero_of_binary (i : Fin (m + 1))
    (he : ∀ j, i ≤ j → ∃ e : projectiveLine k ≅ (D j).subscheme, e.hom.IsOver (Spec (.of k)))
    (a : P) (ha : ∀ j, i ≤ j → a.2 (σ j) = 0 ∨ a.2 (σ j) = 1)
    (L : InvertibleSheaf Y) (hL : LineBundleClass.mk L = (T.picardHom a).toMul) :
    HasCohomologyInDegreeZero k (L.obj ⊗ (E i).pushforwardSubscheme)
      (if a.2 (σ i) = 0 then 1 else 0) := by
  have hd (j) (e : projectiveLine k ≅ (D j).subscheme) :
      topologicalKrullDim (D j).subscheme ≤ 1 := by
    rw [← e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
      Scheme.IsCurveOver.topologicalKrullDim_eq_one k]
  have hr (j) (hj : i ≤ j) : ht.centreResidueDegree k (σ j) = 1 := by
    obtain ⟨e, he⟩ := he j hj
    rw [← Nat.cast_eq_one (R := ℤ), ← h.eulerCharBelow_residual_one k ht j (hd j e),
      ← eulerCharBelow_pullback_of_isIso e.hom, pullback_one]
    simp
  induction i using Fin.reverseInduction generalizing a L with
  | last =>
    obtain ⟨e, he⟩ := he _ le_rfl
    rw [← residualFactors_last E]
    apply hasCohomologyInDegreeZero_of_projectiveLine L e
    rw [hL, h.intersectionNumber_residual_picardHom k ht _ ((hd _ e).trans_lt (by norm_num)),
      Fin.lastCases_last, hr _ le_rfl]
    rcases ha _ le_rfl with h | h <;> simp [h]
  | cast j ih =>
    have hle := j.castSucc_le_succ
    obtain ⟨e, he₀⟩ := he _ le_rfl
    have H (a : P) := h.intersectionNumber_residual_picardHom k ht _
      ((hd _ e).trans_lt (by norm_num)) a
    simp only [Fin.lastCases_castSucc, hr _ le_rfl, hr _ hle, Nat.cast_one, one_mul] at H
    have hrs := fun l hl ↦ hr l (hle.trans hl)
    have hes := fun l hl ↦ he l (hle.trans hl)
    have hmul : E j.castSucc = D j.castSucc * E j.succ := by
      rw [residualFactors_castSucc]
      exact eq_colon_mul _ _ (h.cartier _).locallyPrincipal (h.mono hle)
    have has := fun l hl ↦ ha l (hle.trans hl)
    rw [hmul]
    by_cases hdesc : a.2 (σ j.castSucc) = 1 ∧ a.2 (σ j.succ) = 0
    · let b := a - (C j.castSucc - C j.succ)
      have hb (l : Fin (m + 1)) (hl : j.succ ≤ l) :
          b.2 (σ l) = a.2 (σ l) + if l = j.succ then 1 else 0 := by
        have hn := (j.castSucc_lt_succ.trans_le hl).ne'
        simp [b, Pi.single_apply, hn]
      have hbin (l) (hl : j.succ ≤ l) : b.2 (σ l) = 0 ∨ b.2 (σ l) = 1 := by
        rw [hb l hl]
        by_cases he : l = j.succ
        · simp [he, hdesc.2]
        · simpa [he] using has l hl
      rw [mul_comm]
      refine .mul_of_acyclic_quotient
        (of_tensorProduct_ideal k
          (isEffectiveCartier_residualFactors h.cartier h.mono j.castSucc) ?_) ?_
      · simpa [hb _ le_rfl, hdesc.1, hdesc.2] using
          ih hes b hbin _ (h.mk_tensorProduct_residual hL j) hrs
      · apply hasCohomologyInDegreeZero_of_projectiveLine L e
        rw [hL, H, hdesc.1, hdesc.2]
        simp
    · have htail := ih hes a has L hL hrs
      have hk := h.mk_tensorProduct_total hL j.succ
      by_cases he : a.2 (σ j.castSucc) = a.2 (σ j.succ)
      · rw [he]
        refine .mul_of_acyclic_kernel (of_tensorProduct_ideal k (h.cartier j.succ) ?_) htail
        apply hasCohomologyInDegreeZero_of_projectiveLine _ e
        rw [hk, H]
        simp [j.castSucc_lt_succ.ne, he]
      · have h₀ := ha _ le_rfl
        have h₁ := ha _ hle
        have hlt : a.2 (σ j.castSucc) = 0 ∧ a.2 (σ j.succ) = 1 := by omega
        refine .mul_of_acyclic_quotient (of_tensorProduct_ideal k (h.cartier j.succ) ?_)
          (by simpa [hlt.2] using htail)
        apply hasCohomologyInDegreeZero_of_projectiveLine _ e
        rw [hk, H]
        simp [j.castSucc_lt_succ.ne, hlt.1, hlt.2]

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
