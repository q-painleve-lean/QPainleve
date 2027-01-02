/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Basic
import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Regular

/-!
# Detecting morphisms at the positions where scalar separation fails

A stage separating two groups of scalars with regular cross differences
is automatic for any integral intertwiner. This leaves only positions
crossed by a pair of positive ranks whose difference of scalars is a
zero divisor. The category itself imposes no separation hypothesis.
-/

public noncomputable section

open CategoryTheory Module Submodule TauCeti

namespace QPainleve.IntegralTorus

universe u w

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {R : Type u} [CommRing R]

namespace FlaggedRayModule

variable {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    {r : ι → ℕ} {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {X Y : FlaggedRayModule.{u, w} o h q v t d}

local notation "U" => forget (o := o) (h := h) (q := q) (v := v) (t := t) (d := d)

/-- No condition on the boundary scalars on the same side of the
position is needed to deduce preservation of this stage. -/
theorem mapsTo_stage_of_isRegular (f : X.underlying ⟶ Y.underlying) (i : ι) (n : ℤ)
    (j : Fin (r i + 1)) (hreg : ∀ a b : Fin (r i), a.succ ≤ j → j ≤ b.castSucc →
      d i a ≠ 0 → d i b ≠ 0 → IsRegular (t i b - t i a)) :
    Set.MapsTo f.linear (X.stage i n j) (Y.stage i n j) := by
  apply ((X.flag i).flag n).mapsTo_of_isRegular ((Y.flag i).flag n)
    f.linear (f.intertwine _) (f.mapsTo i (n + 1)) (f.mapsTo i n)
  intro a b ha hb hda hdb
  rw [← mul_sub]
  exact (q ^ n).isUnit.isRegular.mul (hreg a b ha hb hda hdb)

/-- Only positions across which regular separation fails need to be
tested, each at one freely chosen degree; primitivity is needed only on
rays where such a position occurs. -/
theorem mem_homSpace_iff_forall_exists_not_isRegular_imp_mapsTo
    (hv : ∀ i j, (∃ a b : Fin (r i), a.succ ≤ j ∧ j ≤ b.castSucc ∧
        d i a ≠ 0 ∧ d i b ≠ 0 ∧ ¬ IsRegular (t i b - t i a)) → IsPrimitive (v i))
    (f : X.underlying ⟶ Y.underlying) (k : ∀ i, Fin (r i + 1) → ℤ) :
    f ∈ X.homSpace Y ↔ ∀ i j, (∃ a b : Fin (r i), a.succ ≤ j ∧ j ≤ b.castSucc ∧
        d i a ≠ 0 ∧ d i b ≠ 0 ∧ ¬ IsRegular (t i b - t i a)) →
      Set.MapsTo f.linear (X.stage i (k i j) j) (Y.stage i (k i j) j) := by
  rw [mem_homSpace_iff]
  refine ⟨fun hf i j _ ↦ hf i _ j, fun H i n j ↦ ?_⟩
  by_cases hnr : ∃ a b : Fin (r i), a.succ ≤ j ∧ j ≤ b.castSucc ∧
      d i a ≠ 0 ∧ d i b ≠ 0 ∧ ¬ IsRegular (t i b - t i a)
  · have hm := (((X.flag i).equivariant j).mapsTo_add_iff ((Y.flag i).equivariant j)
      f.intertwine (hv i j hnr) (k i j) (k i j) (n - k i j)).mpr (H i j hnr)
    simpa only [add_sub_cancel] using hm
  · apply mapsTo_stage_of_isRegular
    intro a b ha hb hda hdb
    exact of_not_not fun h ↦ hnr ⟨a, b, ha, hb, hda, hdb, h⟩

/-- Integral morphisms lift uniquely when the boundary scalars have
pairwise regular differences on positive ranks. This works even when
the directions are not primitive. -/
def fullyFaithfulForgetOfIsRegular (hreg : ∀ i, {a | d i a ≠ 0}.Pairwise
    fun a b ↦ IsRegular (t i a - t i b)) :
    (U).FullyFaithful where
  preimage {X Y} f := ⟨f, (mem_homSpace_iff _).mpr fun i n j ↦
    mapsTo_stage_of_isRegular f i n j fun a b ha hb hda hdb ↦
      hreg i hdb hda (by
        rintro rfl
        exact Fin.castSucc_lt_succ.not_ge (ha.trans hb))⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

end FlaggedRayModule

end QPainleve.IntegralTorus
