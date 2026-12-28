/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Subquotient
public import QPainleve.CategoryTheory.Subobject.Diagonal.Restriction

/-! # Pullback of the finite interval computation

Both ends of the interval map are compared to the recomputed ones. This
identifies the kernel of the pulled map even if pullback of its original
kernel fails to be injective. No injectivity is required at the smaller
subobjects `U`.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Subobject hiding pullback
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*} (g : T ⟶ Y)
    {U V : I → Subobject M}

variable (he : pulled g (⨅ i, V i : Subobject M) = ⨅ i, pulled g (V i))
    (hm : Mono ((pullback g).map (⨅ i, V i : Subobject M).arrow))

/-- The comparison for an intersection whose inclusion pulls back to a
monomorphism with image the recomputed intersection. -/
def pulledInfIso :
    (pullback g).obj (⨅ i, V i : Subobject M) ≅ (⨅ i, pulled g (V i) : Subobject _) :=
  pulledIso g _ hm ≪≫ Subobject.isoOfEq _ _ he

@[reassoc (attr := simp)]
theorem pulledInfIso_hom_arrow :
    (pulledInfIso g he hm).hom ≫ (⨅ i, pulled g (V i)).arrow =
      (pullback g).map (⨅ i, V i : Subobject M).arrow := by
  simp only [pulledInfIso, Iso.trans_hom, Category.assoc, Subobject.isoOfEq, ofLE_arrow,
    pulledIso_hom_arrow]

variable [Finite I] (h : U ≤ V) (hv : ∀ i, Mono ((pullback g).map (V i).arrow))

local notation "incl" =>
  ((fun i ↦ pulled_mono g (h i)) : (fun i ↦ pulled g (U i)) ≤ (fun i ↦ pulled g (V i)))

/-- Pullback of the product of interval quotients. -/
def pulledIntervalProductIso :
    (pullback g).obj (∏ᶜ fun i ↦ cokernel (ofLE _ _ (h i))) ≅
      ∏ᶜ fun i ↦ cokernel (ofLE _ _ ((incl) i)) :=
  PreservesProduct.iso (pullback g) _ ≪≫ Pi.mapIso fun i ↦ pulledCokernelIso g (h i) (hv i)

@[reassoc (attr := simp)]
theorem pulledIntervalProductIso_hom_π (i : I) :
    (pulledIntervalProductIso g h hv).hom ≫ Pi.π _ i =
      (pullback g).map (Pi.π (fun j ↦ cokernel (ofLE _ _ (h j))) i) ≫
        (pulledCokernelIso g (h i) (hv i)).hom := by
  rw [pulledIntervalProductIso, Iso.trans_hom, Category.assoc, Pi.mapIso_hom_π,
    PreservesProduct.iso_hom, ← Category.assoc, piComparison_comp_π]

/-- Pulling back the actual interval differential agrees with recomputing it
between the pulled subobjects. -/
@[reassoc]
theorem map_intervalRestriction :
    (pullback g).map (intervalRestriction h) ≫ (pulledIntervalProductIso g h hv).hom =
      (pulledInfIso g he hm).hom ≫ intervalRestriction (incl) := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, pulledIntervalProductIso_hom_π, ← Category.assoc, ← Functor.map_comp,
    intervalRestriction_π, Functor.map_comp, Category.assoc, map_π_pulledCokernelIso_hom,
    Category.assoc, intervalRestriction_π, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono (pulled g (V i)).arrow).mp
  rw [Category.assoc, pulledIso_hom_arrow, ← Functor.map_comp, ofLE_arrow,
    Category.assoc, ofLE_arrow, pulledInfIso_hom_arrow]

/-- After arbitrary base change the kernel of the pulled interval differential
is the intersection at the desired cut. -/
def pulledIntervalKernelIso :
    Subobject.underlying.obj (⨅ i, pulled g (U i)) ≅
      kernel ((pullback g).map (intervalRestriction h)) :=
  intervalRestrictionKernelIso (incl) ≪≫
    (kernel.mapIso _ _ (pulledInfIso g he hm) (pulledIntervalProductIso g h hv)
      (map_intervalRestriction g he hm h hv)).symm

@[reassoc (attr := simp)]
theorem pulledIntervalKernelIso_hom_ι :
    (pulledIntervalKernelIso g he hm h hv).hom ≫ kernel.ι _ ≫ (pulledInfIso g he hm).hom =
      ofLE _ _ (iInf_mono (incl)) := by
  simp [pulledIntervalKernelIso, kernel.mapIso]

section Cokernel

variable [Epi (quotientDiagonal V)]

local notation "img" =>
  fun i ↦ imageSubobject (CategoryTheory.Functor.map (pullback g) (Subobject.arrow (U i)))

/-- The cokernel of the pulled differential computes the obstruction to
surjectivity at the requested cut. No monicity is required on either side. -/
def pulledIntervalCokernelIso :
    cokernel ((pullback g).map (intervalRestriction h)) ≅ cokernel (quotientDiagonal (img)) :=
  (PreservesCokernel.iso (pullback g) _).symm ≪≫
    (pullback g).mapIso (intervalRestrictionCokernelIso h) ≪≫ (pullback g).mapDiagonalCokernelIso U

/-- Compatibility with the projection onto the obstruction. -/
@[reassoc (attr := simp)]
theorem π_pulledIntervalCokernelIso_hom :
    cokernel.π _ ≫ (pulledIntervalCokernelIso g h).hom =
      (pullback g).map ((intervalProductIso h).hom ≫ kernel.ι (quotientProductProjection h)) ≫
        ((pullback g).mapQuotientProductIso U).hom ≫ cokernel.π (quotientDiagonal (img)) := by
  rw [pulledIntervalCokernelIso, Iso.trans_hom, Iso.symm_hom,
    ← PreservesCokernel.π_iso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc, ← Functor.map_comp, π_intervalRestrictionCokernelIso_hom,
    ← Category.assoc (intervalProductIso h).hom, Functor.map_comp, Category.assoc,
    Functor.map_π_mapDiagonalCokernelIso_hom]

end Cokernel

end AlgebraicGeometry.Scheme.Modules
