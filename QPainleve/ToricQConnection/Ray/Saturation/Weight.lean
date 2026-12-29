/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.Saturation.Basic
public import QPainleve.ToricQConnection.Ray.Additivity

/-!
# Strict degree bounds for saturated invariant subrays

Positive weights detect both ends of a saturated sequence provided
finite subrepresentations and quotients vanish.
-/

public section

open LinearMap Module Submodule Function

namespace QPainleve.ToricQConnection.LocalizedRay

variable {ι K R W : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] {S : Submodule K W}

variable [Fintype ι] (B : ι → LocalizedRay K R W)
    (hS : ∀ i, (B i).IsSaturated S)
    (hf : ∀ i, (B i).FiniteEdges)
    (w : ι → ℤ) (hw : ∀ i, 0 < w i)

include hf hw in
/-- The subray has strictly intermediate weighted multiplicity precisely
on nonzero proper subspaces, assuming finite sections at both ends and
vanishing of finite representations there. -/
theorem sum_mul_multiplicity_subray_mem_Ioo_iff
    [Module.Finite K (ker (gluingDifference (fun i ↦ (hS i).subray.toTorus)))]
    [Module.Finite K (ker (gluingDifference (fun i ↦ (hS i).quotientRay.toTorus)))]
    (hv : Module.Finite K S → Subsingleton S)
    (hx : Module.Finite K (W ⧸ S) → Subsingleton (W ⧸ S)) :
    ∑ i, w i * (hS i).subray.multiplicity ∈ Set.Ioo 0 (∑ i, w i * (B i).multiplicity) ↔
      S ≠ ⊥ ∧ S ≠ ⊤ := by
  have he (i : ι) := (B i).restrictQuotientShortExact (hS i).submodule (hS i).of_parameter
  have hfin (i : ι) :=
    (B i).finiteEdges_and_index_eq_add (hS i).submodule (hS i).of_parameter (hf i)
  simpa only [range_subtype] using
    sum_mul_multiplicity_mem_Ioo_iff_range
      (A := fun i ↦ (hS i).subray) (B := B) (C := fun i ↦ (hS i).quotientRay)
      he (fun i ↦ (hfin i).1) hf (fun i ↦ (hfin i).2.1) w hw
      S.injective_subtype (exact_subtype_mkQ S) S.mkQ_surjective hv hx

end QPainleve.ToricQConnection.LocalizedRay
