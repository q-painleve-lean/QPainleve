/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Rank

/-! # The whole interval of a scalar flag

With at least one factor, the lowering equations induce an endomorphism on the entire interval.
In particular its rank can be read from its ordered factors even when
the respective eigenvalues coincide.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject CategoryTheory.Limits
open TauCeti SubquotientPresentation
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.IsScalarFlag

variable {Y : Scheme.{u}} {M : Y.Modules} {n : ℕ} [NeZero n]
    {b : M ⟶ M} {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ}
    {U V : Subobject M} {L : Fin (n + 1) → Subobject M}

/-- The operator respects both endpoints of the interval. -/
theorem stable (h : IsScalarFlag b t d U V L) :
    (Subobject.exists b).obj U ≤ U ∧ (Subobject.exists b).obj V ≤ V := by
  constructor
  · apply (existsPullbackAdj b).gc.le_iff_le.mpr
    rw [← h.first]
    exact (h.graded_action 0).B_le_pullback
  · apply (existsPullbackAdj b).gc.le_iff_le.mpr
    rw [← h.last]
    obtain ⟨i, e⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.last_pos' (n := n)).ne'
    rw [← e]
    exact (h.graded_action i).Z_le_pullback

variable {E : Y.Modules} (P : SubquotientPresentation M E)
    (h : IsScalarFlag b t d P.B P.Z L)

include h

omit [NeZero n] in
/-- An empty flag presents the zero object. -/
theorem isZero_interval (hn : n = 0) : IsZero E := by
  subst n
  exact P.isZero_iff_B_eq_Z.mpr (h.first.symm.trans h.last)

omit [NeZero n] in
/-- The action induced on the presented interval, uniquely zero for an empty flag. -/
def intervalOperator (P : SubquotientPresentation M E)
    (h : IsScalarFlag b t d P.B P.Z L) : E ⟶ E :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    P.mapInduced P b h.stable.2 h.stable.1

omit [NeZero n] in
@[simp] theorem intervalOperator_eq_zero (hn : n = 0) : h.intervalOperator P = 0 := by
  rw [intervalOperator, dite_eq_left hn]

theorem intervalOperator_eq_mapInduced :
    h.intervalOperator P = P.mapInduced P b h.stable.2 h.stable.1 := by
  rw [intervalOperator, dite_eq_right (NeZero.ne n)]

theorem mapsTo_intervalOperator : P.MapsTo P b (h.intervalOperator P) := by
  rw [h.intervalOperator_eq_mapInduced]
  exact mapsTo_mapInduced P P b h.stable.2 h.stable.1

omit [NeZero n] in
/-- A map of presentations intertwines the interval actions whenever the
ambient map intertwines the original operators. The two flags can have different lengths. -/
theorem intervalOperator_comp {M' E' : Y.Modules} {n' : ℕ} {b' : M' ⟶ M'}
    {t' : Fin n' → Γ(Y, ⊤)} {d' : Fin n' → ℕ} {L' : Fin (n' + 1) → Subobject M'}
    {Q : SubquotientPresentation M' E'} (h' : IsScalarFlag b' t' d' Q.B Q.Z L')
    {φ : M ⟶ M'} {ψ : E ⟶ E'} (hPQ : P.MapsTo Q φ ψ) (hb : b ≫ φ = φ ≫ b') :
    h.intervalOperator P ≫ ψ = ψ ≫ h'.intervalOperator Q := by
  by_cases hn : n = 0
  · exact (h.isZero_interval P hn).eq_of_src _ _
  by_cases hn' : n' = 0
  · exact (h'.isZero_interval Q hn').eq_of_tgt _ _
  have : NeZero n := ⟨hn⟩
  have : NeZero n' := ⟨hn'⟩
  have he := (h.mapsTo_intervalOperator P).comp hPQ
  rw [hb] at he
  exact he.unique (hPQ.comp (h'.mapsTo_intervalOperator Q))

omit [NeZero n] in
/-- The actual flag on the presented quotient. -/
theorem on_quotient :
    IsScalarFlag (h.intervalOperator P) t d ⊥ ⊤ (P.image ∘ L) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨P.preimage_eq_B_iff.mp ?_, P.preimage_eq_Z_iff.mp ?_, ?_,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · exact (P.preimage_image (h.mem_Icc 0).1 (h.mem_Icc 0).2).trans h.first
    · exact (P.preimage_image (h.mem_Icc _).1 (h.mem_Icc _).2).trans h.last
    · have h₀ : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact Subsingleton.monotone (P.image ∘ L)
  have : NeZero n := ⟨hn⟩
  have hf := (((h.mapsTo_intervalOperator P).scalarFlagEquiv t d).symm ⟨L, h⟩).property
  convert hf using 1
  exact funext fun i ↦ ((h.mapsTo_intervalOperator P).scalarFlagEquiv_symm_apply t d ⟨L, h⟩ i).symm

omit [NeZero n] in
/-- The rank of the full quotient is the sum of the factor ranks, even for an empty flag. -/
theorem interval_rank : isVectorBundleOfRank Y (∑ i, d i) E :=
  (h.on_quotient P).total_rank

end AlgebraicGeometry.Scheme.Modules.Filtration.IsScalarFlag
