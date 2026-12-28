/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Map
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Quotient
public import QPainleve.CategoryTheory.Subobject.Diagonal.Naturality
import QPainleve.CategoryTheory.Subobject.Diagonal.Transition

/-! # Recomputing transitions and their kernels under pullback -/

public noncomputable section

open CategoryTheory
open CategoryTheory.Subobject hiding pullback
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} (g : T ⟶ Y)

variable {I : Type*} [Finite I] {U V U' V' : I → Subobject M}
    (h : U ≤ V) (h' : U' ≤ V') (u : U ≤ U') (v : V ≤ V')
    (he : pulled g (⨅ i, V i : Subobject M) = ⨅ i, pulled g (V i))
    (he' : pulled g (⨅ i, V' i : Subobject M) = ⨅ i, pulled g (V' i))
    (hm : Mono ((pullback g).map (⨅ i, V i : Subobject M).arrow))
    (hm' : Mono ((pullback g).map (⨅ i, V' i : Subobject M).arrow))
    (hv : ∀ i, Mono ((pullback g).map (V i).arrow))
    (hv' : ∀ i, Mono ((pullback g).map (V' i).arrow))

local notation "incl" a:arg S:arg L:arg =>
  ((fun i ↦ pulled_mono g (a i)) : (fun i ↦ pulled g (S i)) ≤ (fun i ↦ pulled g (L i)))

/-- The transition on kernels of the pulled differentials is precisely the
inclusion of the *recomputed* intersections. No hypothesis on the pullbacks
of the original kernels is required. -/
@[reassoc]
theorem pulledIntervalKernelIso_hom_map :
    (pulledIntervalKernelIso g he hm h hv).hom ≫
        kernel.map _ _ _ _
          ((pullback g).map_commSq ⟨intervalRestriction_naturality h h' u v⟩).w.symm =
      ofLE _ _ (iInf_mono (incl u U U')) ≫ (pulledIntervalKernelIso g he' hm' h' hv').hom := by
  rw [← cancel_mono (kernel.ι _ ≫ (pulledInfIso g he' hm').hom)]
  simp [map_ofLE_pulledInfIso_hom g v he he' hm' hm]

include he he' hm hm' hv hv' in
/-- Recomputing the four edges proves preservation of the pullback square
even away from epic cuts. Only the two auxiliary families and their
intersections have to commute with the given base change. -/
theorem isPullback_map_intervalRestriction :
    IsPullback ((pullback g).map (ofLE _ _ (iInf_mono v)))
      ((pullback g).map (intervalRestriction h))
      ((pullback g).map (intervalRestriction (h.trans v)))
      ((pullback g).map (intervalProductMap h (h.trans v) le_rfl v)) := by
  exact (isPullback_intervalRestriction (incl h U V) (incl v V V')).of_iso'
    (pulledInfIso g he hm) (pulledInfIso g he' hm')
    (pulledIntervalProductIso g h hv) (pulledIntervalProductIso g (h.trans v) hv')
    (map_ofLE_pulledInfIso_hom g v he he' hm' hm).symm
    (map_intervalRestriction g he hm h hv).symm
    (map_intervalRestriction g he' hm' (h.trans v) hv').symm
    (map_intervalProductMap g h (h.trans v) le_rfl v hv hv').symm

end AlgebraicGeometry.Scheme.Modules
