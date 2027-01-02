/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Basic
import QPainleve.Algebra.Module.Filtration.Diagonal.Isomorphism
import QPainleve.Algebra.QuantumTorus.Ray.Scalar.BaseChange
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank.Restriction
import QPainleve.LinearAlgebra.TensorProduct.Preimage

/-!
# Ordered flag conditions on simultaneous sections

Each condition has a finite projective quotient of known rank. The
condition on the tensor product of the sections is the preimage of
the extended stage even for nonflat changes of coefficients.
-/

public noncomputable section

open Module Submodule Function

namespace QPainleve.IntegralTorus.FlaggedRayModule

universe u w

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {v : ι → L}
    {r : ι → ℕ} {a : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    (X : FlaggedRayModule.{u, w} o h q v a d)

local notation "H(" c ")" => intersectionStep X.underlying.step c

/-- The submodule of simultaneous sections satisfying one flag condition. -/
def cutStage (c : ι → ℤ) (i : ι) (j : Fin (r i + 1)) : Submodule R H(c) :=
  (X.stage i (c i) j).comap H(c).subtype

theorem cutStage_eq_comap (c : ι → ℤ) (i : ι) (j : Fin (r i + 1)) :
    X.cutStage c i j = (X.stage i (c i) j).comap H(c).subtype := by rfl

@[simp] theorem mem_cutStage {c : ι → ℤ} {i : ι} {j : Fin (r i + 1)} {x : H(c)} :
    x ∈ X.cutStage c i j ↔ x.val ∈ X.stage i (c i) j := by rfl

theorem map_subtype_cutStage (c : ι → ℤ) (i : ι) (j : Fin (r i + 1)) :
    (X.cutStage c i j).map H(c).subtype = H(c) ⊓ X.stage i (c i) j := by
  rw [cutStage, map_comap_eq, range_subtype, inf_comm]

variable {c : ι → ℤ} (hx : Surjective (filtrationDiagonal X.underlying.step (c + 1)))

include hx

/-- At every position, adding the flag stage to the simultaneous
sections recovers the full integral step of that row. -/
theorem intersectionStep_sup_stage (i : ι) (j : Fin (r i + 1)) :
    H(c) ⊔ X.stage i (c i) j = X.underlying.step i (c i) := by
  have he := ((X.flag i).flag (c i)).mem_Icc j
  refine le_antisymm (sup_le (intersectionStep_le _ _) he.2) ?_
  exact (intersectionStep_sup_eq_of_surjective_filtrationDiagonal (c := c)
    (fun l ↦ X.underlying.antitone l (Int.le_add_one le_rfl)) hx i).ge.trans
    (sup_le_sup_left he.1 _)

/-- The codimension is the sum of all remaining multiplicities. This
holds even when the simultaneous sections are not finitely generated. -/
theorem finite_projective_rankAtStalk_quotient_cutStage (i : ι) (j : Fin (r i + 1)) :
    Module.Finite R (H(c) ⧸ X.cutStage c i j) ∧ Projective R (H(c) ⧸ X.cutStage c i j) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk (H(c) ⧸ X.cutStage c i j) p =
        ∑ k : Fin (r i) with j ≤ k.castSucc, d i k :=
  ((X.flag i).flag (c i)).finite_projective_rankAtStalk_quotient_comap_subtype
    j (X.intersectionStep_sup_stage hx i j)

/-- The submodule satisfying a flag condition is finitely generated
when the sections are finite, even over a non-Noetherian ring. -/
theorem fg_cutStage [Module.Finite R H(c)] (i : ι) (j : Fin (r i + 1)) :
    (X.cutStage c i j).FG := by
  obtain ⟨_, _, _⟩ := X.finite_projective_rankAtStalk_quotient_cutStage hx i j
  let P := X.cutStage c i j
  have := Module.finitePresentation_of_projective R (H(c) ⧸ P)
  simpa only [ker_mkQ] using Module.FinitePresentation.fg_ker P.mkQ P.mkQ_surjective

/-- A tensor of simultaneous sections satisfies the extended stage
condition exactly when it lies in the extension of the cut stage. -/
theorem baseChange_cutStage (S : Type*) [CommRing S] [Algebra R S]
    (i : ι) (j : Fin (r i + 1)) :
    (X.cutStage c i j).baseChange S =
      ((X.stage i (c i) j).baseChange S).comap (H(c).subtype.baseChange S) := by
  have : Module.Flat R (X.underlying.carrier ⧸ (X.stage i (c i) j ⊔
      LinearMap.range H(c).subtype)) := by
    rw [range_subtype, sup_comm, X.intersectionStep_sup_stage hx]
    exact (X.flag i).flat_quotient (X.underlying.exhaustive i) (c i)
  exact baseChange_comap_of_flat_quotient_sup_range S _ _

end QPainleve.IntegralTorus.FlaggedRayModule
