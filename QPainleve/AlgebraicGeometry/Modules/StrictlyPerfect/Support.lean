/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.CartierDivisor.Excision
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Complex
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Perfect
public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Pullback

/-! # Rank and determinant away from the cohomology support -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open DerivedCategory Order

namespace AlgebraicGeometry.Scheme.Modules

universe w

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : CochainComplex X.Modules ℤ}

namespace isStrictlyPerfect

/-- The virtual rank is zero at each point outside the cohomology support. -/
theorem virtualRank_apply_eq_zero_of_notMem_cohomologySupport
    (h : isStrictlyPerfect X K) {x : X} (hx : x ∉ cohomologySupport (Q.obj K)) :
    h.virtualRank x = 0 := by
  let U : X.Opens := ⟨_, (isClosed_cohomologySupport
    (isPerfect_Q_obj_of_isStrictlyPerfect h)).isOpen_compl⟩
  have he := (K.acyclic_map_pullback_iff U.ι).mpr (by rw [U.range_ι]; exact disjoint_compl_right)
  exact (h.virtualRank_map_pullback U.ι ⟨x, hx⟩).symm.trans
    (congrFun ((h.map_pullback U.ι).virtualRank_eq_zero_of_acyclic he) _)

/-- Virtual rank vanishes on a connected scheme if the complex is exact at even
one point. -/
theorem virtualRank_eq_zero_of_notMem_cohomologySupport [PreconnectedSpace X]
    (h : isStrictlyPerfect X K) {x : X} (hx : x ∉ cohomologySupport (Q.obj K)) :
    h.virtualRank = 0 := by
  funext y
  exact (h.isLocallyConstant_virtualRank.apply_eq_of_preconnectedSpace y x).trans
    (h.virtualRank_apply_eq_zero_of_notMem_cohomologySupport hx)

variable [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- Cohomology supported away from codimension one contributes no determinant
class, even when the boundaries are not locally free on the whole scheme. -/
theorem determinantClass_eq_one_of_forall_notMem_cohomologySupport
    (h : isStrictlyPerfect X K)
    (hs : ∀ p : CodimensionOnePoint X, (p : X) ∉ cohomologySupport (Q.obj K)) :
    h.determinantClass = 1 := by
  let U : X.Opens := ⟨_, (isClosed_cohomologySupport
    (isPerfect_Q_obj_of_isStrictlyPerfect h)).isOpen_compl⟩
  have hj (p : CodimensionOnePoint X) : (p : X) ∈ Set.range U.ι := by
    rw [U.range_ι]
    exact hs p
  apply (LineBundleClass.pullback_bijective_of_forall_mem_range U.ι hj).1
  rw [← h.determinantClass_map_pullback, LineBundleClass.pullback_one]
  exact (h.map_pullback U.ι).determinantClass_eq_one_of_acyclic
    ((K.acyclic_map_pullback_iff U.ι).mpr (by rw [U.range_ι]; exact disjoint_compl_right))

/-- The virtual rank and determinant class both vanish for a complex supported
in codimension at least two. -/
theorem virtualRank_eq_zero_and_determinantClass_eq_one_of_two_le_coheight
    (h : isStrictlyPerfect X K)
    (hs : ∀ x ∈ cohomologySupport (Q.obj K), 2 ≤ coheight x) :
    h.virtualRank = 0 ∧ h.determinantClass = 1 := by
  constructor
  · apply h.virtualRank_eq_zero_of_notMem_cohomologySupport (x := genericPoint X)
    intro hx
    have he := hs _ hx
    rw [coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint] at he
    exact (by decide : ¬(2 : ℕ∞) ≤ 0) he
  · apply h.determinantClass_eq_one_of_forall_notMem_cohomologySupport
    exact fun p hp ↦ (by decide : ¬(2 : ℕ∞) ≤ 1) ((hs _ hp).trans p.property.le)

end isStrictlyPerfect

end AlgebraicGeometry.Scheme.Modules
