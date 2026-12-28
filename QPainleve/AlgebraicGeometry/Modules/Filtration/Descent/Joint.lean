/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Joint
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Descent
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-! # Joint separation is local for jointly surjective families -/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}} (f : ∀ j, T j ⟶ Y)
    {M : Y.Modules} {I : Type*}

/-- A geometric point lifts to one member of a jointly surjective family
after possibly extending the algebraically closed field. Zero intersection
descends along that field extension by containment, with no assertion that
an arbitrary intersection commutes with pullback. -/
theorem jointlySeparated_iff_forall_pulled (hf : ∀ y : Y, ∃ j, y ∈ Set.range (f j))
    (P : I → ℤ → Subobject M) :
    JointlySeparated P ↔ ∀ j, JointlySeparated (fun i n ↦ pulled (f j) (P i n)) := by
  refine ⟨fun h j ↦ h.baseChange (f j), fun h ↦ jointlySeparated_iff.mpr ?_⟩
  intro K _ _ x
  obtain ⟨u⟩ := (inferInstance : Nonempty (Spec (.of K)))
  obtain ⟨j, v, hv⟩ := hf (x u)
  obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback u v hv.symm
  let Z := Limits.pullback x (f j)
  let L := AlgebraicClosure (Z.residueField z)
  let a : Spec (.of L) ⟶ Z :=
    Spec.map (CommRingCat.ofHom (algebraMap (Z.residueField z) L)) ≫ Z.fromSpecResidueField z
  let p := a ≫ pullback.fst x (f j)
  let q := a ≫ pullback.snd x (f j)
  have sq : CommSq p q x (f j) :=
    ⟨by simp only [p, q, Category.assoc, pullback.condition]⟩
  apply bot_unique
  apply le_of_pulled_le _ p.ofArrows_mem_fpqcTopology
  intro _
  simp only [← pulled_eq_imageSubobject, pulled_bot]
  apply (Subobject.mapIsoToOrderIso ((pullbackCompIsoOfCommSq sq).app M)).le_iff_le.mp
  rw [OrderIso.map_bot, ← jointlySeparated_iff.mp (h j) q]
  refine le_iInf fun i ↦ le_iInf fun n ↦ ?_
  rw [← pulled_commSq (P i n) sq]
  exact OrderIso.monotone _ (pulled_mono p (iInf_le_of_le i (iInf_le _ n)))

end AlgebraicGeometry.Scheme.Modules.Filtration
