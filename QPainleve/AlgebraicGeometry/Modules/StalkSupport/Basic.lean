/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! # Support of a finite type quasi-coherent module under arbitrary base change -/

public noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S T : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]

/-- The points where the stalk of a module is nonzero. -/
def stalkSupport (N : Y.Modules) : Set Y := {y | Nontrivial (N.presheaf.stalk y)}

@[simp] theorem mem_stalkSupport {N : Y.Modules} {y : Y} :
    y ∈ N.stalkSupport ↔ Nontrivial (N.presheaf.stalk y) := Iff.rfl

/-- Restriction to an open immersion pulls back the stalk support. -/
@[simp] theorem stalkSupport_restrictFunctor (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) :
    ((restrictFunctor j).obj M).stalkSupport = j ⁻¹' M.stalkSupport := by
  ext y
  rw [Set.mem_preimage, mem_stalkSupport, mem_stalkSupport]
  exact (restrictStalkAddEquiv j M y).toEquiv.nontrivial_congr

@[simp] theorem stalkSupport_eq_empty_iff (M : X.Modules) :
    M.stalkSupport = ∅ ↔ Limits.IsZero M := by
  rw [Set.eq_empty_iff_forall_notMem, isZero_iff_forall_subsingleton_stalk]
  simp only [mem_stalkSupport, not_nontrivial_iff_subsingleton]

theorem _root_.AlgebraicGeometry.Scheme.Hom.isZero_restrict_iff_disjoint_stalkSupport
    (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) :
    Limits.IsZero (M.restrict j) ↔ Disjoint (Set.range j) M.stalkSupport := by
  rw [← stalkSupport_eq_empty_iff]
  change ((Scheme.Modules.restrictFunctor j).obj M).stalkSupport = ∅ ↔ _
  rw [stalkSupport_restrictFunctor, Set.preimage_eq_empty_iff, disjoint_comm]

/-- The stalk support of a finite type quasi-coherent module is closed. -/
theorem isClosed_stalkSupport : IsClosed M.stalkSupport :=
  M.isClosed_setOf_nontrivial_stalk (fun U ↦ M.finite_sections_of_isAffineOpen _ U.property)

/-- Isomorphic modules have the same stalk support. -/
theorem stalkSupport_eq_of_iso {M N : X.Modules} (e : M ≅ N) :
    M.stalkSupport = N.stalkSupport :=
  Set.ext fun _ ↦ mem_stalkSupport.trans <|
    (Iff.intro (fun h ↦ e.hom.setOf_nontrivial_stalk_subset_of_mono h)
      (fun h ↦ e.hom.setOf_nontrivial_stalk_subset_of_epi h)).trans mem_stalkSupport.symm

omit [M.IsFiniteType] in
/-- The underlying set of the scheme-theoretic support is the stalk support. -/
theorem range_subschemeι_annihilator
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val)) :
    Set.range (M.annihilator hM).subschemeι = M.stalkSupport := by
  rw [IdealSheafData.range_subschemeι]
  exact Set.ext fun _ ↦ M.mem_support_annihilator_iff_nontrivial_stalk hM

/-- The zeroth Fitting ideal cuts out the stalk support as a set. -/
theorem stalkSupport_eq_fittingIdeal :
    M.stalkSupport = (M.fittingIdeal
      (fun U ↦ M.finite_sections_of_isAffineOpen _ U.property) 0).support := by
  rw [← M.support_annihilator, ← IdealSheafData.range_subschemeι, M.range_subschemeι_annihilator]

/-- The underlying support pulls back even when the annihilator ideal
itself fails to commute with base change. -/
@[simp] theorem stalkSupport_pullback (p : Y ⟶ X) :
    ((pullback p).obj M).stalkSupport = p ⁻¹' M.stalkSupport := by
  rw [stalkSupport_eq_fittingIdeal, fittingIdeal_pullback, IdealSheafData.support_comap,
    stalkSupport_eq_fittingIdeal]
  rfl

variable (f : X ⟶ S)

/-- Projection from an arbitrary extension of the base recovers exactly the
part of the support over the image. -/
theorem image_stalkSupport_of_isPullback {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g) :
    p '' ((pullback p).obj M).stalkSupport = f ⁻¹' Set.range g ∩ M.stalkSupport := by
  rw [stalkSupport_pullback, Set.image_preimage_eq_range_inter,
    Scheme.Pullback.range_fst_of_isPullback H]

end AlgebraicGeometry.Scheme.Modules
