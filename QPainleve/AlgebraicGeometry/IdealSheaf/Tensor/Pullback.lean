/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.HasZeroIdeal.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! # Ideal twists of maps given after pullback -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open Functor.OplaxMonoidal Functor.LaxMonoidal

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y : Scheme.{u}} {p : Y ⟶ X} {M N : X.Modules}

/-- Twisting a map on the new base by a pulled-back ideal commutes with
the inclusions of the twists. The map need not descend to the original base. -/
@[reassoc]
theorem δ_comp_whiskerRight_comp_μ_comp_pullback_map_tensorSheafι (I : X.IdealSheafData)
    (g : (pullback p).obj M ⟶ (pullback p).obj N) :
    (δ (pullback p) M I.sheaf ≫ (g ▷ (pullback p).obj I.sheaf) ≫
      μ (pullback p) N I.sheaf) ≫ (pullback p).map (I.tensorSheafι N) =
    (pullback p).map (I.tensorSheafι M) ≫ g := by
  apply (cancel_epi (μ (pullback p) M I.sheaf)).mp
  rw [Category.assoc, Functor.Monoidal.μ_δ_assoc, Category.assoc,
    I.μ_pullback_map_tensorSheafι, I.μ_pullback_map_tensorSheafι_assoc,
    ← whisker_exchange_assoc, Scheme.IdealSheafData.tensorSheafι_naturality]

/-- The pullback of the twist inclusion is invertible when the ideal
pulls back to the unit ideal, since the map factors through the complement of its support. -/
theorem isIso_pullback_map_tensorSheafι_of_comap_eq_top (I : X.IdealSheafData)
    (h : I.comap p = ⊤) (M : X.Modules) :
    IsIso ((pullback p).map (I.tensorSheafι M)) := by
  let U : X.Opens := I.support.compl
  have : IsIso ((pullback U.ι).map (I.tensorSheafι M)) := by
    apply (Hom.hasZeroIdeal_top_iff _).mp
    rw [← (I.comap_eq_top_iff U.ι).mpr U.ι_preimage_self]
    exact (I.hasZeroIdeal_tensorSheafι M).pullback_map U.ι
  have hp : Set.range p ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι, Set.range_subset_iff]
    exact fun y ↦ ((I.comap_eq_top_iff p).mp h).ge (Set.mem_univ y)
  rw [← IsOpenImmersion.lift_fac U.ι p hp, ← NatIso.isIso_map_iff (pullbackComp _ U.ι),
    Functor.comp_map]
  infer_instance

/-- If the ideal becomes the unit ideal along one side of a square, the
twist inclusion is invertible along the other path as well. -/
theorem isIso_pullback_map_pullback_map_tensorSheafι_of_comap_eq_top
    (I : X.IdealSheafData) {U V : Scheme.{u}} {j : U ⟶ X} {k : V ⟶ Y} {t : V ⟶ U}
    (sq : CommSq t k j p) (h : I.comap j = ⊤) (M : X.Modules) :
    IsIso ((pullback k).map ((pullback p).map (I.tensorSheafι M))) := by
  have := I.isIso_pullback_map_tensorSheafι_of_comap_eq_top h M
  exact (NatIso.isIso_map_iff (pullbackCompIsoOfCommSq sq)
    (I.tensorSheafι M)).mp (by dsimp only [Functor.comp_map]; infer_instance)

/-- After arbitrary base change the inclusion of any power twist becomes
invertible off the pulled-back support. This includes the zeroth power. -/
theorem isIso_pullback_map_pullback_map_tensorSheafι_pow (I : X.IdealSheafData)
    (n : ℕ) (p : Y ⟶ X) (M : X.Modules) :
    IsIso ((pullback (Scheme.Opens.ι (I.comap p).support.compl)).map
      ((pullback p).map ((I ^ n).tensorSheafι M))) := by
  refine (I ^ n).isIso_pullback_map_pullback_map_tensorSheafι_of_comap_eq_top
    ⟨Scheme.Hom.resLE_comp_ι p (I.compl_support_comap p).le⟩ ?_ M
  rw [comap_pow, (I.comap_eq_top_iff _).mpr (Scheme.Opens.ι_preimage_self _),
    ← one_eq_top, one_pow]

end AlgebraicGeometry.Scheme.IdealSheafData
