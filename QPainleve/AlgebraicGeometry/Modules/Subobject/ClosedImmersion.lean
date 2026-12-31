/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Quotient.Correspondence
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.ClosedEmbedding
public import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-!
# Recovering subobjects from a closed subscheme

Restriction means taking the image of the pulled back inclusion. Two subobjects
can be compared on the closed subscheme as soon as the larger candidate contains
the kernel of restriction. In particular this applies to a lattice bounded below
by the ideal of a finite jet times its ambient module.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j] {M N : X.Modules}

local notation "η" => Adjunction.unit (pullbackPushforwardAdjunction j)

/-- The restriction kernel is the image of multiplication by the defining ideal. -/
theorem kernelSubobject_unit_eq_imageSubobject_tensorSheafι (M : X.Modules) :
    kernelSubobject ((η).app M) = imageSubobject (j.ker.tensorSheafι M) :=
  ((ShortComplex.exact_iff_image_eq_kernel _).mp (j.exact_tensorSheafι_unit_app M)).symm

/-- The kernel lies in the stage if and only if its quotient is already a module
on the closed subscheme. No finiteness or quasi-coherence is needed here. -/
theorem kernelSubobject_unit_le_iff_isIso_unit_cokernel (V : Subobject M) :
    kernelSubobject ((η).app M) ≤ V ↔ IsIso ((η).app (cokernel V.arrow)) := by
  have : Epi (cokernel.π V.arrow ▷ j.ker.sheaf) :=
    inferInstanceAs (Epi ((tensorRight j.ker.sheaf).map (cokernel.π V.arrow)))
  have he : kernelSubobject (cokernel.π V.arrow) = V := by
    rw [kernelSubobject_cokernel_π_of_isNormalMonoCategory, Subobject.mk_arrow]
  rw [j.kernelSubobject_unit_eq_imageSubobject_tensorSheafι, imageSubobject_le_iff_factors,
    j.isIso_unit_app_iff_tensorSheafι_eq_zero, ← cancel_epi (cokernel.π V.arrow ▷ j.ker.sheaf),
    IdealSheafData.tensorSheafι_naturality, comp_zero, ← kernelSubobject_factors_iff, he]

/-- Restriction to a closed subscheme orders subobjects modulo the kernel of restriction. -/
theorem pulled_le_pulled_iff (U V : Subobject M) :
    pulled j U ≤ pulled j V ↔ U ≤ kernelSubobject ((η).app M) ⊔ V := by
  rw [pulled_eq_imageSubobject, pulled_eq_imageSubobject]
  exact (η).imageSubobject_map_arrow_le_iff U V

/-- Only the target needs to contain the kernel in order to detect inclusion. -/
theorem pulled_le_pulled_iff_of_kernelSubobject_le (U V : Subobject M)
    (hV : kernelSubobject ((η).app M) ≤ V) :
    pulled j U ≤ pulled j V ↔ U ≤ V := by
  rw [pulled_le_pulled_iff, sup_eq_right.mpr hV]

/-- Equality on the closed subscheme detects equality after adjoining the kernel. -/
theorem pulled_eq_pulled_iff (U V : Subobject M) :
    pulled j U = pulled j V ↔
      kernelSubobject ((η).app M) ⊔ U = kernelSubobject ((η).app M) ⊔ V := by
  rw [le_antisymm_iff, le_antisymm_iff (a := _ ⊔ _)]
  simp only [pulled_le_pulled_iff, sup_le_iff, le_sup_left, true_and]

/-- A subobject restricts to zero exactly when it lies in the kernel of restriction. -/
theorem pulled_eq_bot_iff (U : Subobject M) :
    pulled j U = ⊥ ↔ U ≤ kernelSubobject ((η).app M) := by
  simpa using pulled_le_pulled_iff j U ⊥

/-- Test preservation of subobjects on a closed subscheme, including for maps
whose pullbacks on the subobjects cease to be monic. -/
theorem pulled_factors_iff_of_kernelSubobject_le (a : M ⟶ N) (U : Subobject M)
    (V : Subobject N) (hV : kernelSubobject ((η).app N) ≤ V) :
    (pulled j V).Factors ((pulled j U).arrow ≫ (pullback j).map a) ↔
      V.Factors (U.arrow ≫ a) := by
  refine ⟨fun h ↦ Subobject.factors_of_exists_le ?_, pulled_factors j⟩
  rw [← pulled_le_pulled_iff_of_kernelSubobject_le j _ _ hV, pulled_exists]
  exact Subobject.exists_le_of_factors h

/-- An ambient isomorphism identifies two subobjects containing the kernel
exactly when its restriction identifies their images. -/
theorem pulled_mapIso_eq_iff_of_kernelSubobject_le (e : M ≅ N)
    (U : Subobject M) (V : Subobject N)
    (hU : kernelSubobject ((η).app M) ≤ U) (hV : kernelSubobject ((η).app N) ≤ V) :
    Subobject.mapIsoToOrderIso ((pullback j).mapIso e) (pulled j U) = pulled j V ↔
      Subobject.mapIsoToOrderIso e U = V := by
  rw [Subobject.mapIso_eq_iff, Subobject.mapIso_eq_iff, Functor.mapIso_hom,
    Functor.mapIso_inv, ← pulled_exists, ← pulled_exists,
    pulled_le_pulled_iff_of_kernelSubobject_le j _ _ hV,
    pulled_le_pulled_iff_of_kernelSubobject_le j _ _ hU]

/-- Restriction identifies subobjects containing the kernel with all subobjects
on the closed subscheme. The inverse takes the preimage of the direct image. -/
def pulledOrderIso (M : X.Modules) :
    Set.Ici (kernelSubobject ((η).app M)) ≃o Subobject ((pullback j).obj M) :=
  (η).quotientSubobjectOrderIso M

@[simp] theorem pulledOrderIso_apply (U : Set.Ici (kernelSubobject ((η).app M))) :
    pulledOrderIso j M U = pulled j U.val := by
  rw [pulledOrderIso, NatTrans.quotientSubobjectOrderIso_apply, pulled_eq_imageSubobject]

theorem pulledOrderIso_symm_apply_val (V : Subobject ((pullback j).obj M)) :
    ((pulledOrderIso j M).symm V).val =
      (Subobject.pullback ((η).app M)).obj ((pushforward j).mapSubobject _ V) := by
  rw [pulledOrderIso, NatTrans.quotientSubobjectOrderIso_symm_apply_val]

/-- Restricting the recovered subobject gives back the prescribed image. -/
@[simp] theorem pulled_pulledOrderIso_symm_val (V : Subobject ((pullback j).obj M)) :
    pulled j ((j.pulledOrderIso M).symm V).val = V := by
  rw [← pulledOrderIso_apply, OrderIso.apply_symm_apply]

/-- Recovering an arbitrary restricted subobject adjoins exactly the kernel. -/
@[simp] theorem pulledOrderIso_symm_pulled_val (U : Subobject M) :
    ((pulledOrderIso j M).symm (pulled j U)).val = kernelSubobject ((η).app M) ⊔ U := by
  let V : Set.Ici (kernelSubobject ((η).app M)) :=
    ⟨kernelSubobject ((η).app M) ⊔ U, Set.mem_Ici.mpr le_sup_left⟩
  apply congrArg Subtype.val (a₂ := V)
  rw [OrderIso.symm_apply_eq, pulledOrderIso_apply, pulled_eq_pulled_iff]
  exact (sup_eq_right.mpr V.property).symm

end AlgebraicGeometry.Scheme.Hom
