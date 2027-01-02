/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Basic
import QPainleve.Algebra.QuantumTorus.Ray.Scalar.BaseChange
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank.Restriction
import QPainleve.LinearAlgebra.TensorProduct.Preimage

/-!
# Ordered flag conditions on simultaneous sections

Each condition has a finite projective quotient of known rank. The
condition on the tensor product of the sections is the preimage of
the extended stage even for nonflat changes of coefficients, and
forward flag preservation is detected on the cut stages.
-/

public noncomputable section

open CategoryTheory Module Submodule TauCeti Function

namespace QPainleve.IntegralTorus.FlaggedRayModule

universe u w

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {v : ι → L}
    {r : ι → ℕ} {a : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
section

variable (X : FlaggedRayModule.{u, w} o h q v a d)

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
  have hl := independentLifts_of_surjective_filtrationDiagonal
    (fun l ↦ le_inf (X.underlying.antitone l (Int.le_add_one le_rfl)) le_rfl) hx
  exact (intersectionStep_sup_eq_of_independentLifts
    (X.underlying.antitone i (Int.le_add_one le_rfl)) hl).ge.trans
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
theorem baseChange_cutStage (S : Type*) [Ring S] [Algebra R S]
    (i : ι) (j : Fin (r i + 1)) :
    (X.cutStage c i j).baseChange S =
      ((X.stage i (c i) j).baseChange S).comap (H(c).subtype.baseChange S) := by
  have : Module.Flat R (X.underlying.carrier ⧸ (X.stage i (c i) j ⊔
      LinearMap.range H(c).subtype)) := by
    rw [range_subtype, sup_comm, X.intersectionStep_sup_stage hx]
    exact (X.flag i).flat_quotient (X.underlying.exhaustive i) (c i)
  exact baseChange_comap_of_flat_quotient_sup_range S _ _

end

/-- Test the forward flag conditions entirely inside one simultaneous
cut. The target needs no lifting hypothesis. Only rows with interior
stages need be primitive. -/
theorem mem_homSpace_iff_mapsTo_cutStage
    {X Y : FlaggedRayModule.{u, w} o h q v a d}
    (f : X.underlying ⟶ Y.underlying) (hu : ∀ i, 1 < r i → IsPrimitive (v i))
    {c : ι → ℤ} (hx : Surjective (filtrationDiagonal X.underlying.step (c + 1))) :
    f ∈ X.homSpace Y ↔ ∀ i j, j ≠ 0 → j ≠ Fin.last (r i) →
      Set.MapsTo (f.linear ∘ (intersectionStep X.underlying.step c).subtype)
        (X.cutStage c i j) (Y.stage i (c i) j) := by
  rw [mem_homSpace_iff_mapsTo hu f (fun i _ ↦ c i)]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hX := ((X.flag i).flag (c i)).mem_Icc j
  have hY := ((Y.flag i).flag (c i)).mem_Icc j
  have he := X.intersectionStep_sup_stage hx i 0
  rw [((X.flag i).flag (c i)).first, sup_comm] at he
  rw [← Set.mapsTo_image_iff, ← Submodule.map_coe, map_subtype_cutStage]
  change X.stage i (c i) j ≤ (Y.stage i (c i) j).comap f.linear ↔
    intersectionStep X.underlying.step c ⊓ X.stage i (c i) j ≤ (Y.stage i (c i) j).comap f.linear
  refine ⟨fun h ↦ inf_le_right.trans h, fun h ↦ ?_⟩
  have hl : X.underlying.step i (c i + 1) ≤ (Y.stage i (c i) j).comap f.linear :=
    (show _ ≤ (Y.underlying.step i (c i + 1)).comap f.linear from
      f.mapsTo i _).trans (comap_mono hY.1)
  have := sup_le hl h
  rwa [← sup_inf_assoc_of_le _ hX.1, he, inf_eq_right.mpr hX.2] at this

end QPainleve.IntegralTorus.FlaggedRayModule
