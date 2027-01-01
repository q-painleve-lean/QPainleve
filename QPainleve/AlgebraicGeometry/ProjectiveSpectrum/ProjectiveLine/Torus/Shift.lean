/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.CoordinateChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Sections
public import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import QPainleve.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-! # Semilinear pullback on the torus of the projective line -/

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable (q : Rˣ) (M : (projectiveLine R).Modules)
local notation "shift" => Iso.hom (qShift R q)
local notation "hshift" => Eq.ge (qShift_preimage_inf_basicOpen_coord R q)
local notation "τ" => (rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])
local notation "σM" => Functor.obj (pullback shift) M

/-- The canonical semilinear map from Laurent sections to sections of the pullback.
No choice of a frame is involved. -/
def qShiftTorusSections : Γ(M, U) →ₛₗ[τ] Γ(σM, U) where
  toFun := (shift).pullbackSectionsLE M U U hshift
  map_add' := map_add _
  map_smul' p x := by
    rw [laurentModuleAt_smul R _ 0, map_smulₛₗ, laurentModuleAt_smul R _ 0]
    change _ = torusCoordinateAlgEquiv R 0 (rescaleEquiv q p) • _
    rw [rescaleEquiv_apply]
    exact congrArg (· • (shift).pullbackSectionsLE M U U hshift x)
      (qShift_appLE_torusCoordinateAlgEquiv_zero R q p)

theorem qShiftTorusSections_apply (x : Γ(M, U)) :
    qShiftTorusSections R q M x = (shift).pullbackSectionsLE M U U hshift x := by rfl

/-- Pullback is bijective on Laurent sections for every sheaf of modules. -/
theorem bijective_qShiftTorusSections : Function.Bijective (qShiftTorusSections R q M) :=
  (shift).bijective_pullbackSectionsLE_of_le_opensRange M
    (by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top) (qShift_preimage_inf_basicOpen_coord R q)

/-- Pulling back a section regular on a chart then restricting gives the shift of its
Laurent expansion. -/
theorem qShiftTorusSections_restrict (i : Fin 2) (x : Γ(M, D(i))) :
    qShiftTorusSections R q M (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op x) =
      (σM).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op
        ((shift).pullbackSectionsLE M D(i) D(i) (qShift_preimage_basicOpen_coord R q i).ge x) := by
  rw [qShiftTorusSections_apply, Scheme.Hom.presheaf_map_pullbackSectionsLE,
    Scheme.Hom.pullbackSectionsLE_map]

/-- Pullback carries each lattice onto the lattice of the pullback. This statement
about images also applies when restriction from a chart has a kernel. -/
theorem qShiftTorusSections_image_chartRange (i : Fin 2) :
    qShiftTorusSections R q M '' chartRange R M i = chartRange R σM i := by
  have hs := ((shift).bijective_pullbackSectionsLE_of_le_opensRange M
    (by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top)
    (qShift_preimage_basicOpen_coord R q i)).surjective
  rw [chartRange, ← Set.range_comp, Function.comp_def,
    funext (qShiftTorusSections_restrict R q M i)]
  exact hs.range_comp _

/-- Injectivity of a chart restriction passes to the pullback along the shift. -/
theorem injective_restrict_qShift (i : Fin 2)
    (hi : Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op)) :
    Function.Injective ((σM).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op) := by
  have hs := ((shift).bijective_pullbackSectionsLE_of_le_opensRange M
    (by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top)
    (qShift_preimage_basicOpen_coord R q i)).surjective
  intro x y he
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  rw [← qShiftTorusSections_restrict, ← qShiftTorusSections_restrict] at he
  rw [hi ((bijective_qShiftTorusSections R q M).injective he)]

variable {M} {N : (projectiveLine R).Modules}

/-- The shift is natural in the sheaf. -/
theorem qShiftTorusSections_naturality (f : M ⟶ N) (x : Γ(M, U)) :
    ((pullback shift).map f).app U (qShiftTorusSections R q M x) =
      qShiftTorusSections R q N (f.app U x) := by
  rw [qShiftTorusSections_apply, qShiftTorusSections_apply,
    Scheme.Hom.pullbackSectionsLE_naturality]

/-- Linearization of a Laurent semilinear map on the shifted sheaf. It is characterized
by its composite with pullback, without a trivialization of either bundle. -/
def qShiftTorusLinearization :
    (Γ(M, U) →ₛₗ[τ] Γ(N, U)) ≃+
      (Γ(σM, U) →ₗ[Γ(P, U)] Γ(N, U)) := by
  let a := (rescaleEquiv q).toRingEquiv
  have : RingHomInvPair τ a.symm.toRingHom := RingHomInvPair.of_ringEquiv a
  have : RingHomInvPair a.symm.toRingHom τ := RingHomInvPair.of_ringEquiv_symm a
  let e := LinearEquiv.ofBijective (qShiftTorusSections R q M)
    (bijective_qShiftTorusSections R q M)
  let l : (Γ(M, U) →ₛₗ[τ] Γ(N, U)) ≃+
      (Γ(σM, U) →ₗ[R[T;T⁻¹]] Γ(N, U)) :=
    (e.arrowCongrAddEquiv (LinearEquiv.refl R[T;T⁻¹] Γ(N, U)))
  have hsmul (g : Γ(σM, U) →ₗ[R[T;T⁻¹]] Γ(N, U)) (c : Γ(P, U)) (x : Γ(σM, U)) :
      g (c • x) = c • g x := by
    obtain ⟨p, rfl⟩ := (torusCoordinateAlgEquiv R 0).surjective c
    rw [← laurentModuleAt_smul R _ 0, ← laurentModuleAt_smul R _ 0, g.map_smul]
  have := compatibleSMul_laurentModuleAt R σM N 0
  exact l.trans (LinearMap.restrictScalarsEquivOfMapSmul ℕ hsmul).symm.toAddEquiv

@[simp] theorem qShiftTorusLinearization_symm_apply
    (g : Γ(σM, U) →ₗ[Γ(P, U)] Γ(N, U)) (x : Γ(M, U)) :
    (qShiftTorusLinearization R q).symm g x = g (qShiftTorusSections R q M x) := by
  simp [qShiftTorusLinearization]
  rfl

@[simp] theorem qShiftTorusLinearization_apply
    (f : Γ(M, U) →ₛₗ[τ] Γ(N, U)) (x : Γ(M, U)) :
    qShiftTorusLinearization R q f (qShiftTorusSections R q M x) = f x := by
  simpa only [qShiftTorusLinearization_symm_apply] using
    DFunLike.congr_fun ((qShiftTorusLinearization R q).symm_apply_apply f) x

/-- Commutation with the linearizations on the shifted sheaves is equivalent
to intertwining the two semilinear operators on ordinary Laurent sections. -/
theorem comp_qShiftTorusLinearization_eq_iff
    {M' N' : (projectiveLine R).Modules}
    (f : Γ(M, U) →ₛₗ[τ] Γ(N, U)) (g : Γ(M', U) →ₛₗ[τ] Γ(N', U))
    (φ : M ⟶ M') (v : Γ(N, U) →ₗ[Γ(P, U)] Γ(N', U)) :
    v.comp (qShiftTorusLinearization R q f) =
        (qShiftTorusLinearization R q g).comp (((pullback shift).map φ).appₗ U) ↔
      ∀ x, v (f x) = g (φ.appₗ U x) := by
  rw [LinearMap.ext_iff, (bijective_qShiftTorusSections R q M).surjective.forall]
  simp only [LinearMap.comp_apply, qShiftTorusLinearization_apply, Hom.appₗ_apply,
    qShiftTorusSections_naturality]

variable (i : Fin 2)

local notation "pᵢ" => ite (i = 0) q q⁻¹

/-- View the same section map as semilinear for the local Laurent action. -/
def semilinearTorusMapAt (f : Γ(M, U) →ₛₗ[τ] Γ(N, U)) :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt R N i
    Γ(M, U) →ₛₗ[((rescaleEquiv pᵢ).toRingEquiv : R[T;T⁻¹] →+* R[T;T⁻¹])] Γ(N, U) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  let := laurentModuleAt R σM i
  letI := (torusCoordinateAlgEquiv R i).toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower R[T;T⁻¹] Γ(P, U) Γ(M, U) :=
    IsScalarTower.of_algebraMap_smul fun a x ↦ (laurentModuleAt_smul R M i a x).symm
  have : IsScalarTower R[T;T⁻¹] Γ(P, U) Γ(σM, U) :=
    IsScalarTower.of_algebraMap_smul fun a x ↦ (laurentModuleAt_smul R σM i a x).symm
  have := compatibleSMul_laurentModuleAt R σM N i
  refine ((qShiftTorusLinearization R q f).restrictScalars R[T;T⁻¹]).comp
    (LinearMap.restrictScalarsₛₗ («τ» := (rescaleEquiv pᵢ).toRingEquiv.toRingHom) ?_
      ((shift).pullbackSectionsLE M U U hshift))
  intro a
  change _ = torusCoordinateAlgEquiv R i (rescaleEquiv pᵢ a)
  rw [rescaleEquiv_apply]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact qShift_appLE_torusCoordinateAlgEquiv_zero R q a
  · exact qShift_appLE_torusCoordinateAlgEquiv_one R q a

@[simp] theorem semilinearTorusMapAt_apply (f : Γ(M, U) →ₛₗ[τ] Γ(N, U)) (x : Γ(M, U)) :
    semilinearTorusMapAt R q i f x = f x := by
  dsimp only [semilinearTorusMapAt]
  erw [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  simp only [LinearMap.restrictScalarsₛₗ_apply, ← qShiftTorusSections_apply,
    qShiftTorusLinearization_apply]

end TauCeti.AlgebraicGeometry.projectiveLine
