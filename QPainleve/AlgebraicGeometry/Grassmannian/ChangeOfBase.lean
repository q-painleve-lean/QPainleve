/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Grassmannian.AffineQuotient
public import QPainleve.AlgebraicGeometry.Modules.Sections.BaseChange
public import TauCeti.RingTheory.Grassmannian.BaseChange

/-! # Base change for Grassmannian points of affine quotients -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.CommSq

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    {g : Y ⟶ X}
    (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {M N : X.Modules} (f : M ⟶ N)

variable [IsAffine X] [M.IsQuasicoherent] [N.IsQuasicoherent] {k : ℕ}

/-- The transported Grassmannian point represents the range on the receiving
scheme. The source comparison need only be surjective. -/
theorem toSubmodule_grassmannianCongr_baseChange_rangeGrassmannian
    (hM : Function.Surjective (cohomologyBaseChange H M 0))
    (hN : Function.Bijective (cohomologyBaseChange H N 0))
    (h : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (Limits.cokernel f))) :
    ((globalSectionsBaseChangeLinearEquiv H N hN).grassmannianCongr
      ((f.rangeGrassmannian R h).baseChange S)).toSubmodule =
        LinearMap.range (((pullback g).map f).globalSectionsMap S) := by
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, Module.Grassmannian.toSubmodule_baseChange,
    Hom.rangeGrassmannian_toSubmodule,
    show (globalSectionsBaseChangeLinearEquiv H N hN).toLinearMap =
      H.globalSectionsBaseChangeLinearMap N from
        LinearMap.ext (H.globalSectionsBaseChangeLinearEquiv_apply N hN),
    H.map_globalSectionsBaseChangeLinearMap_range f hM]

/-- Over a second affine scheme the direct image of the new cokernel has the same
rank, even for a non-cartesian square satisfying the two comparison conditions. -/
theorem isVectorBundleOfRank_pushforward_cokernel_pullback [IsAffine Y]
    (hM : Function.Surjective (cohomologyBaseChange H M 0))
    (hN : Function.Bijective (cohomologyBaseChange H N 0))
    (h : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (Limits.cokernel f))) :
    isVectorBundleOfRank (Spec (.of S)) k
      ((pushforward (Y ↘ Spec (.of S))).obj (Limits.cokernel ((pullback g).map f))) := by
  rw [Hom.isVectorBundleOfRank_pushforward_cokernel_iff_exists_grassmannian]
  exact ⟨_, H.toSubmodule_grassmannianCongr_baseChange_rangeGrassmannian f hM hN h⟩

/-- The Grassmannian point itself commutes with the canonical comparison,
independently of the chosen proof of the rank after pullback. -/
theorem grassmannianCongr_baseChange_rangeGrassmannian [IsAffine Y]
    (hM : Function.Surjective (cohomologyBaseChange H M 0))
    (hN : Function.Bijective (cohomologyBaseChange H N 0))
    (h : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (Limits.cokernel f)))
    (h' : isVectorBundleOfRank (Spec (.of S)) k
      ((pushforward (Y ↘ Spec (.of S))).obj (Limits.cokernel ((pullback g).map f)))) :
    (globalSectionsBaseChangeLinearEquiv H N hN).grassmannianCongr
      ((f.rangeGrassmannian R h).baseChange S) =
        ((pullback g).map f).rangeGrassmannian S h' := by
  rw [Module.Grassmannian.ext_iff, Hom.rangeGrassmannian_toSubmodule]
  exact H.toSubmodule_grassmannianCongr_baseChange_rangeGrassmannian f hM hN h

end CategoryTheory.CommSq
