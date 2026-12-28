/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Inf
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import QPainleve.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.Subobject.Limits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre

/-!
# Finite intersections of filtration steps under flat base change

A pullback-preserving functor carries finite intersections of subobjects to
intersections of their images. For sheaves of modules this applies to any flat base
change, including at a window of Euler characteristic zero.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

local notation "img" f:arg U:arg =>
  imageSubobject (CategoryTheory.Functor.map (pullback f) (Subobject.arrow U))

section Quasicoherent

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type v}

/-- A finite intersection of quasi-coherent submodules of a quasi-coherent module is
quasi-coherent. It is the kernel of the map to the product of the quotients. -/
theorem isQuasicoherent_iInf_subobject [M.IsQuasicoherent] [Finite I]
    (U : I → Subobject M) (h : ∀ i, (U i : Y.Modules).IsQuasicoherent) :
    ((⨅ i, U i : Subobject M) : Y.Modules).IsQuasicoherent := by
  let Q := fun i ↦ cokernel (U i).arrow
  have hQ : ∀ i, (Q i).IsQuasicoherent := fun i ↦ isQuasicoherent_cokernel (U i).arrow
  have hp : (∏ᶜ Q).IsQuasicoherent :=
    (Scheme.Modules.isQuasicoherent Y).prop_product (f := Q) hQ
  rw [isGLB_iInf.unique (Subobject.isGLB_kernelSubobject_piLift_of_isNormalMonoCategory U)]
  let φ := Pi.lift fun i ↦ cokernel.π (U i).arrow
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (kernelSubobjectIso φ).symm (isQuasicoherent_kernel φ)

/-- The rank of a quasi-coherent subobject is detected on its images on an fpqc
cover when the covering maps preserve the inclusion as a monomorphism. -/
theorem isVectorBundleOfRank_iff_forall_imageSubobject {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    (V : Subobject M) [(V : Y.Modules).IsQuasicoherent]
    [∀ j, Mono ((pullback (f j)).map V.arrow)] (n : ℕ) :
    isVectorBundleOfRank Y n V ↔ ∀ j, isVectorBundleOfRank (T j) n (img (f j) V : Subobject _) := by
  rw [isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology f hf]
  refine forall_congr' fun j ↦ ?_
  rw [imageSubobject_mono]
  exact (isVectorBundleOfRank (T j) n).prop_iff_of_iso
    (Subobject.underlyingIso ((pullback (f j)).map V.arrow)).symm

end Quasicoherent

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type v} [Finite I]
    (U : I → Subobject M) {ι : Type w} {S : ι → Scheme.{u}} (p : ∀ i, S i ⟶ Y)
    [∀ i, Flat (p i)] (hp : Sieve.ofArrows S p ∈ Scheme.fpqcTopology Y)

include hp

/-- Finite local freeness of a quasi-coherent intersection is detected on the
recomputed intersections over a flat fpqc covering family. -/
theorem isFiniteLocallyFree_iInf_iff [((⨅ i, U i : Subobject M) : Y.Modules).IsQuasicoherent] :
    isFiniteLocallyFree Y (⨅ i, U i : Subobject M) ↔
      ∀ j, isFiniteLocallyFree (S j) (⨅ i, img (p j) (U i) : Subobject _) := by
  rw [isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology p hp]
  simp only [imageSubobject_mono]
  exact forall_congr' fun j ↦
    (isFiniteLocallyFree (S j)).prop_iff_of_iso ((pullback (p j)).mapInfIso U)

/-- The fixed-rank condition for a quasi-coherent intersection is detected on
the recomputed intersections over a flat fpqc covering family. -/
theorem isVectorBundleOfRank_iInf_iff [((⨅ i, U i : Subobject M) : Y.Modules).IsQuasicoherent]
    (n : ℕ) :
    isVectorBundleOfRank Y n (⨅ i, U i : Subobject M) ↔
      ∀ j, isVectorBundleOfRank (S j) n (⨅ i, img (p j) (U i) : Subobject _) := by
  rw [isVectorBundleOfRank_iff_forall_imageSubobject p hp]
  exact forall_congr' fun j ↦ by rw [Functor.imageSubobject_map_iInf_arrow]

end AlgebraicGeometry.Scheme.Modules
