/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.Algebra.Module.Submodule.Range
import QPainleve.LinearAlgebra.Dual.FinitePresentation
import TauCeti.LinearAlgebra.Prod.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Bilinear
public import TauCeti.Algebra.Module.FinitePresentation

/-!
# Linear forms imposing inclusions of submodules

The relation module is intrinsic to the source and target stages.
Any generating family of the source computes it. For finitely many
finitely generated stages this gives a single stacked system.
-/

public noncomputable section

open Module Submodule

namespace LinearMap

variable {R M V W : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid V] [Module R V] [AddCommGroup W] [Module R W]
    (b : M →ₗ[R] V →ₗ[R] W) (P : Submodule R V) (Q : Submodule R W)

/-- The linear equations on a parameter `x` obtained by evaluating
`b x` on `P`, reducing modulo `Q` and applying all linear forms. -/
def inclusionRelations : Submodule R (Dual R M) :=
  map₂ (Dual.transpose.comp (b.flip.compr₂ Q.mkQ)) P ⊤

/-- The relation module is the bilinear image of the source stage
and the dual of the target quotient. -/
theorem inclusionRelations_def :
    b.inclusionRelations P Q = map₂ (Dual.transpose.comp (b.flip.compr₂ Q.mkQ)) P ⊤ := by rfl

/-- Relations for a sum of source stages are the sum of their relations. -/
theorem inclusionRelations_sup_left (P' : Submodule R V) :
    b.inclusionRelations (P ⊔ P') Q = b.inclusionRelations P Q ⊔ b.inclusionRelations P' Q :=
  map₂_sup_left _ _ _ _

/-- Relations commute with arbitrary suprema of source stages. -/
theorem inclusionRelations_iSup_left {ι : Sort*} (U : ι → Submodule R V) :
    b.inclusionRelations (⨆ i, U i) Q = ⨆ i, b.inclusionRelations (U i) Q :=
  map₂_iSup_left _ _ _

/-- Computing the relation module requires only generators of the source stage. -/
theorem inclusionRelations_span_range {κ : Type*} (v : κ → V) :
    b.inclusionRelations (span R (Set.range v)) Q =
      ⨆ j, range (Q.mkQ.comp (b.flip (v j))).dualMap := by
  rw [span_range_eq_iSup, inclusionRelations_iSup_left]
  simp only [inclusionRelations, map₂_span_singleton_eq_map, Submodule.map_top]
  rfl

/-- A relation is a finite sum of evaluations on elements of `P`
followed by linear forms on the quotient by `Q`. -/
theorem mem_inclusionRelations_iff {ψ : Dual R M} :
    ψ ∈ b.inclusionRelations P Q ↔
      ∃ (s : Finset P) (φ : P → Dual R (W ⧸ Q)),
        ∑ x ∈ s, (φ x).comp (Q.mkQ.comp (b.flip x)) = ψ := by
  have h := b.inclusionRelations_span_range Q P.subtype
  rw [← LinearMap.coe_range, Submodule.range_subtype, span_eq] at h
  rw [h]
  simpa only [subtype_apply, iSup_true, implies_true, true_and, dualMap_apply'] using
    Submodule.mem_biSup_range_iff (fun x : P ↦ (Q.mkQ.comp (b.flip x)).dualMap) (fun _ ↦ True) ψ

/-- To test containment of the relations it suffices to evaluate pairs
of sections and forms, without choosing generators. -/
theorem inclusionRelations_le_iff (U : Submodule R (Dual R M)) :
    b.inclusionRelations P Q ≤ U ↔
      ∀ x ∈ P, ∀ φ : Dual R (W ⧸ Q), φ.comp (Q.mkQ.comp (b.flip x)) ∈ U := by
  simp only [inclusionRelations, map₂_le, mem_top, forall_true_left]
  rfl

/-- When the dual of the target quotient separates points, the relations
lie in the kernel of evaluation at exactly the parameters carrying `P` into `Q`. -/
theorem inclusionRelations_le_ker_eval_iff (x : M)
    (hQ : Function.Injective (Dual.eval R (W ⧸ Q))) :
    b.inclusionRelations P Q ≤ ker (Dual.eval R M x) ↔ P.map (b x) ≤ Q := by
  rw [inclusionRelations_le_iff, Submodule.map_le_iff_le_comap]
  constructor
  · intro h y hy
    rw [mem_comap, ← Quotient.mk_eq_zero Q]
    apply hQ
    rw [map_zero]
    exact LinearMap.ext (fun φ ↦ h y hy φ)
  · intro h y hy φ
    change φ (Submodule.Quotient.mk (b x y)) = 0
    rw [(Quotient.mk_eq_zero Q).mpr (h hy), map_zero]

/-- For a projective target quotient the common zeros of the relations
are exactly the parameters satisfying the inclusion. -/
theorem forall_mem_inclusionRelations_apply_eq_zero_iff [Projective R (W ⧸ Q)] (x : M) :
    (∀ ψ ∈ b.inclusionRelations P Q, ψ x = 0) ↔ P.map (b x) ≤ Q := by
  simpa only [IsMemLE.le_iff_mem_imp_mem, mem_ker, Dual.eval_apply] using
    b.inclusionRelations_le_ker_eval_iff P Q x (Module.eval_apply_injective R)

section

variable {P Q}

/-- A single evaluation followed by a form on the target quotient is a relation. -/
theorem comp_mem_inclusionRelations {x : V} (hx : x ∈ P) (φ : Dual R (W ⧸ Q)) :
    φ.comp (Q.mkQ.comp (b.flip x)) ∈ b.inclusionRelations P Q :=
  (b.inclusionRelations_le_iff P Q _).mp le_rfl x hx φ

/-- Enlarging the source and shrinking the target can only add relations. -/
@[gcongr] theorem inclusionRelations_mono {P' : Submodule R V} {Q' : Submodule R W}
    (hP : P ≤ P') (hQ : Q' ≤ Q) :
    b.inclusionRelations P Q ≤ b.inclusionRelations P' Q' := by
  rw [inclusionRelations_le_iff]
  intro x hx φ
  rw [← Submodule.factor_comp_mk hQ]
  exact b.comp_mem_inclusionRelations (hP hx) (φ.comp (Submodule.factor hQ))

end

/-- A finite source stage and a finite dual of the target quotient give
a finitely generated module of relations. -/
theorem fg_inclusionRelations (hP : P.FG) [Module.Finite R (Dual R (W ⧸ Q))] :
    (b.inclusionRelations P Q).FG := by
  rw [inclusionRelations_def]
  exact FG.map₂ _ hP Module.Finite.fg_top

/-- The zero source stage imposes no relations. -/
@[simp] theorem inclusionRelations_bot_left : b.inclusionRelations ⊥ Q = ⊥ :=
  map₂_bot_left _ _

/-- The full target stage imposes no relations. -/
@[simp] theorem inclusionRelations_top_right : b.inclusionRelations P ⊤ = ⊥ := by
  rw [eq_bot_iff, inclusionRelations_le_iff]
  intro x _ φ
  rw [mem_bot]
  ext m
  rw [comp_apply, comp_apply, mkQ_apply, (Quotient.mk_eq_zero ⊤).mpr mem_top,
    map_zero]
  rfl

/-- The zero bilinear map satisfies every inclusion. -/
@[simp] theorem zero_inclusionRelations :
    (0 : M →ₗ[R] V →ₗ[R] W).inclusionRelations P Q = ⊥ := by
  rw [eq_bot_iff, inclusionRelations_le_iff]
  intro x _ φ
  rw [mem_bot]
  ext m
  simp

/-- For a projective target quotient, finite evaluation images on the
source stage suffice to impose the inclusion by finitely many forms. -/
theorem fg_inclusionRelations_of_projective [Projective R (W ⧸ Q)] (hP : P.FG)
    (h : ∀ x ∈ P, Module.Finite R (range (Q.mkQ.comp (b.flip x)))) :
    (b.inclusionRelations P Q).FG := by
  obtain ⟨n, v, rfl⟩ := fg_iff_exists_fin_generating_family.mp hP
  rw [inclusionRelations_span_range]
  refine fg_iSup _ fun i ↦ ?_
  have := h (v i) (subset_span (Set.mem_range_self i))
  exact fg_range_dualMap _

variable {N ι : Type*} [AddCommMonoid N] [Module R N]
    {A B κ : ι → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]

/-- Relations for a family of inclusions are the dual images of
the maps obtained by evaluating on the chosen generators. -/
theorem iSup_inclusionRelations_eq_iSup_range_dualMap
    (f : ∀ i, M →ₗ[R] A i →ₗ[R] B i)
    {U : ∀ i, Submodule R (A i)} (T : ∀ i, Submodule R (B i))
    (v : ∀ i, κ i → A i) (hv : ∀ i, span R (Set.range (v i)) = U i) :
    (⨆ i, (f i).inclusionRelations (U i) (T i)) =
      ⨆ j : Σ i, κ i, range ((T j.1).mkQ.comp ((f j.1).flip (v j.1 j.2))).dualMap := by
  rw [iSup_sigma]
  simp_rw [← hv, inclusionRelations_span_range]

/-- Stacking the equations on finite generating families presents exactly
the intrinsic sum of the old and new relations. -/
theorem range_dualMap_prod_pi_eq_sup_inclusionRelations [Finite (Σ i, κ i)]
    (d : M →ₗ[R] N) (f : ∀ i, M →ₗ[R] A i →ₗ[R] B i)
    {U : ∀ i, Submodule R (A i)} (T : ∀ i, Submodule R (B i))
    (v : ∀ i, κ i → A i) (hv : ∀ i, span R (Set.range (v i)) = U i) :
    range (d.prod (pi fun j : Σ i, κ i ↦
      (T j.1).mkQ.comp ((f j.1).flip (v j.1 j.2)))).dualMap =
        range d.dualMap ⊔ ⨆ i, (f i).inclusionRelations (U i) (T i) := by
  rw [range_dualMap_prod_pi, iSup_inclusionRelations_eq_iSup_range_dualMap f T v hv]

/-- A finite family of inclusions preserves finite presentation of
the original quotient of the parameter dual when each source stage
and the dual of each target quotient are finite. -/
theorem finitePresentation_quotient_sup_inclusionRelations [Finite ι]
    (D : Submodule R (Dual R M)) [FinitePresentation R (Dual R M ⧸ D)]
    (f : ∀ i, M →ₗ[R] A i →ₗ[R] B i)
    (U : ∀ i, Submodule R (A i)) (T : ∀ i, Submodule R (B i))
    (hu : ∀ i, (U i).FG) [∀ i, Module.Finite R (Dual R (B i ⧸ T i))] :
    FinitePresentation R (Dual R M ⧸ (D ⊔ ⨆ i, (f i).inclusionRelations (U i) (T i))) := by
  have h : (⨆ i, (f i).inclusionRelations (U i) (T i)).FG :=
    fg_iSup _ fun i ↦ (f i).fg_inclusionRelations (U i) (T i) (hu i)
  have := FinitePresentation.quotient (h.map D.mkQ)
  exact FinitePresentation.of_equiv (quotientQuotientEquivQuotientSup D _)

end LinearMap
