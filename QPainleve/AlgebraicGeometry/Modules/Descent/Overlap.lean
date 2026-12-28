/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.HomGluing

/-!
# Agreement of sheaf maps on fpqc overlaps
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Limits hiding pullback

namespace AlgebraicGeometry.Scheme.Modules

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y)

/-- Agreement of maps between the restrictions of two sheaves on pairwise overlaps. -/
abbrev MapsAgreeOnOverlaps {M N : Y.Modules}
    (b : ∀ j, (pullback (f j)).obj M ⟶ (pullback (f j)).obj N) : Prop :=
  ∀ i j, (pullback (pullback.fst (f i) (f j))).map (b i) ≫
      (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app N =
    (pullbackCompIsoOfCommSq ⟨pullback.condition⟩).hom.app M ≫
      (pullback (pullback.snd (f i) (f j))).map (b j)

/-- Restrictions of a single map agree on every overlap. -/
theorem mapsAgreeOnOverlaps_map {M N : Y.Modules} (b : M ⟶ N) :
    MapsAgreeOnOverlaps f (fun j ↦ (pullback (f j)).map b) :=
  fun i j ↦ (pullbackCompIsoOfCommSq
    (IsPullback.of_hasPullback (f i) (f j)).toCommSq).hom.naturality b

variable {M N : Y.Modules} {b : ∀ j, (pullback (f j)).obj M ⟶ (pullback (f j)).obj N}

/-- The overlap equation is necessary and sufficient for unique gluing. -/
theorem mapsAgreeOnOverlaps_iff_existsUnique [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y) :
    MapsAgreeOnOverlaps f b ↔ ∃! c : M ⟶ N, ∀ j, (pullback (f j)).map c = b j := by
  refine ⟨?_, ?_⟩
  · exact existsUnique_pullback_map_eq_of_ofArrows_mem_fpqcTopology
      f hf b
  rintro ⟨c, hc, _⟩
  rw [← funext hc]
  exact mapsAgreeOnOverlaps_map f c

end AlgebraicGeometry.Scheme.Modules
