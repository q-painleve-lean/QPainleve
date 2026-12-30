/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Determinant
public import QPainleve.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Specialization
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Flat
import TauCeti.CategoryTheory.ObjectProperty.Homology
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre

/-!
# Pullback of the determinant class and virtual rank

Under arbitrary termwise pullback the determinant class pulls back and
the virtual rank composes with the map of schemes.
-/

public section

open CategoryTheory CochainComplex
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y : Scheme.{u}} {K : CochainComplex X.Modules ℤ}

namespace isStrictlyPerfect

/-- Pullback of a strictly perfect complex pulls back the determinant class. -/
@[simp]
theorem determinantClass_map_pullback (h : isStrictlyPerfect X K) (f : Y ⟶ X) :
    (h.map_pullback f).determinantClass = LineBundleClass.pullback f h.determinantClass := by
  obtain ⟨s, hs⟩ := h.support
  rw [h.determinantClass_eq_prod hs, (h.map_pullback f).determinantClass_eq_prod
    (s := s) (fun n hn ↦ (pullback f).map_isZero (hs n hn)),
    ← LineBundleClass.pullbackHom_apply, map_prod]
  exact Finset.prod_congr rfl fun n _ ↦ by
    rw [term_map_pullback, map_zpow, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_mk_det]

/-- Virtual rank commutes with arbitrary pullback. -/
@[simp]
theorem virtualRank_map_pullback (h : isStrictlyPerfect X K) (f : Y ⟶ X) (y : Y) :
    (h.map_pullback f).virtualRank y = h.virtualRank (f y) := by
  obtain ⟨s, hs⟩ := h.support
  rw [h.virtualRank_eq_sum hs, (h.map_pullback f).virtualRank_eq_sum
    (s := s) (fun n hn ↦ (pullback f).map_isZero (hs n hn))]
  simp only [h.term_map_pullback f, FiniteLocallyFreeSheaf.rank_pullback_apply]

/-- On a connected component meeting an acyclic restriction the virtual rank vanishes. -/
theorem virtualRank_eq_zero_of_acyclic_pullback [PreconnectedSpace X] [Nonempty Y]
    (h : isStrictlyPerfect X K) (j : Y ⟶ X)
    (hj : (((pullback j).mapHomologicalComplex (.up ℤ)).obj K).Acyclic) :
    h.virtualRank = 0 := by
  obtain ⟨b⟩ : Nonempty Y := inferInstance
  funext x
  rw [h.isLocallyConstant_virtualRank.apply_eq_of_preconnectedSpace x (j b),
    ← virtualRank_map_pullback, (h.map_pullback j).virtualRank_eq_zero_of_acyclic hj]
  rfl

open CategoryTheory.Limits

/-- The virtual rank vanishes outside the supports of the cohomology sheaves. -/
theorem virtualRank_eq_zero_of_notMem_stalkSupport
    (h : isStrictlyPerfect X K) (x : X) (ht : ∀ i, x ∉ (K.homology i).stalkSupport) :
    h.virtualRank x = 0 := by
  let f := X.fromSpecStalk x
  have hex : (((pullback f).mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
    intro i
    have hq (j : ℤ) := (K.X j).isQuasicoherent_of_isFiniteLocallyFree
      (((isStrictlyPerfect_iff K).mp h).2 j)
    have : (K.homology i).IsQuasicoherent :=
      (isQuasicoherent X).prop_homology_of_prop_X_prev_X_next K i (hq _) (hq _) (hq _)
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    apply IsZero.of_iso _ ((K.sc i).mapHomologyIso (pullback f))
    change IsZero ((pullback f).obj (K.homology i))
    rw [← stalkSupport_eq_empty_iff, stalkSupport_pullback_of_flat, Set.preimage_eq_empty_iff,
      Scheme.range_fromSpecStalk]
    exact Set.disjoint_left.mpr fun _ hy hs ↦
      ht i ((K.homology i).stableUnderSpecialization_stalkSupport hs hy)
  have he := h.virtualRank_map_pullback f (IsLocalRing.closedPoint (X.presheaf.stalk x))
  rw [(h.map_pullback f).virtualRank_eq_zero_of_acyclic hex, Scheme.fromSpecStalk_closedPoint] at he
  exact he.symm

end isStrictlyPerfect

end AlgebraicGeometry.Scheme.Modules
