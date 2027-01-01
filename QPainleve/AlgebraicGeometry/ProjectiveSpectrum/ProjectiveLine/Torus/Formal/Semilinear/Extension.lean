/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Semilinear.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.SemilinearExtension

/-!
# Extension from a semilinear map on the torus using formal lattices

The local exponent of the source twist `a[0] + b[∞]` is `-a` or `-b` in the
respective parameter. An isomorphism requires bijectivity on the common
torus as well as equality of the two pairs of formal lattices.
-/

public noncomputable section

open scoped LaurentSeries
open AlgebraicGeometry CategoryTheory MonoidalCategory LaurentPolynomial
open TauCeti.LaurentSeries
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

variable (q : Rˣ) {M N : (projectiveLine R).Modules}

local notation "τ₀" => (rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])
local notation "σM" => Functor.obj (pullback (Iso.hom (qShift R q))) M
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "z" => (unitX : R⸨X⸩ˣ)

variable (a b : ℤ)
local notation "e" => untwistOnTorus R σM a b

variable [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- The order bounds at zero and infinity are necessary and sufficient for
unique extension to a morphism out of the twisted pullback. -/
theorem existsUnique_app_qShiftTorusSections_iff_mapsTo_formalChart
    (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op)) :
    (∃! φ : σM ⊗ 𝒪(a + b) ⟶ N, ∀ x, φ.app U ((e).symm (qShiftTorusSections R q M x)) = f x) ↔
      ∀ i, Set.MapsTo
        (fun x ↦ z ^ (if i = 0 then -a else -b) • semilinearTorusExpansion R q i f x)
        (formalChart R M i) (formalChart R N i) := by
  rw [existsUnique_app_qShiftTorusSections_iff R q a b f hn]
  simp only [mapsTo_formalChart_unitX_zpow_smul_iff, Fin.forall_fin_two, ite_true, one_ne_zero,
    ite_false, laurentModuleAt_smul R _ 0, torusCoordinateAlgEquiv_one, invert_T, neg_neg]

/-- A semilinear torus map extends to an isomorphism precisely when it is
bijective on the torus and its two expansions, weighted *after* applying
the map, carry the formal lattices onto the target formal lattices. -/
theorem existsUnique_iso_app_qShiftTorusSections_iff_image_formalChart_eq
    (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U))
    (hm : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op)) :
    (∃! φ : σM ⊗ 𝒪(a + b) ≅ N, ∀ x, φ.hom.app U ((e).symm (qShiftTorusSections R q M x)) = f x) ↔
      Function.Bijective f ∧ ∀ i,
        (fun x ↦ z ^ (if i = 0 then -a else -b) • semilinearTorusExpansion R q i f x) ''
          (formalChart R M i : Set _) = (formalChart R N i : Set _) := by
  refine (and_iff_right_of_imp (a := Function.Bijective f) ?_).symm.trans ?_
  · rintro ⟨φ, hφ, _⟩
    rw [← funext hφ]
    exact (ConcreteCategory.bijective_of_isIso (φ.hom.app U)).comp
      ((e).symm.bijective.comp (bijective_qShiftTorusSections R q M))
  apply and_congr_right
  intro hf
  rw [existsUnique_iso_app_qShiftTorusSections_iff R q a b f hm hn]
  simp only [image_formalChart_unitX_zpow_smul_eq_iff R q _ _ hf, Fin.forall_fin_two, ite_true,
    one_ne_zero, ite_false, laurentModuleAt_smul R _ 0,
    torusCoordinateAlgEquiv_one, invert_T, neg_neg]

end TauCeti.AlgebraicGeometry.projectiveLine
