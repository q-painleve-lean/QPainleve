/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Shift
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Twist
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Lattice
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# Extension of semilinear Laurent maps with prescribed orders at both ends

Fix the coordinate at zero. For a Laurent map semilinear for `X ↦ qX`, the tests at
zero and infinity involve `X^(-a)` and `X^b` respectively. The tests refer to the
images of sections of the original sheaves. Pullback and twisting enter only on
the geometric side of the equivalences.

Use `letI := laurentModuleAt R M 0` for Laurent scalars on the torus sections of `M`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

/-- Use the Laurent coordinate at zero for the extension criterion. -/
local instance extensionTorusModule (N : (projectiveLine R).Modules) : Module R[T;T⁻¹] Γ(N, U) :=
  laurentModuleAt R N 0

variable (q : Rˣ) {M N : (projectiveLine R).Modules}
local notation "σ" => Iso.hom (qShift R q)
local notation "τ" => (rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])
local notation "σM" => Functor.obj (pullback σ) M

variable (a b : ℤ)

local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "e" => untwistOnTorus R σM a b

private theorem app_eq_iff (f : Γ(M, U) →ₛₗ[τ] Γ(N, U))
    (φ : σM ⊗ 𝒪(a + b) ⟶ N) :
    (∀ x, φ.app U ((e).symm (qShiftTorusSections R q M x)) = f x) ↔
      φ.appₗ U = (qShiftTorusLinearization R q f) ∘ₗ (e).toLinearMap := by
  constructor
  · intro h
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := (e).symm.surjective z
    obtain ⟨x, rfl⟩ := (bijective_qShiftTorusSections R q M).surjective y
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      qShiftTorusLinearization_apply, Hom.coe_appₗ]
    exact h x
  · intro h x
    rw [← Hom.coe_appₗ, h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, qShiftTorusLinearization_apply]

variable [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- A semilinear Laurent map extends uniquely to the pullback twisted at zero and
infinity precisely when the two shifted images land in the respective target lattices.
Only the target must restrict injectively from the two charts. -/
theorem existsUnique_app_qShiftTorusSections_iff
    (f : Γ(M, U) →ₛₗ[τ] Γ(N, U))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op)) :
    (∃! φ : σM ⊗ 𝒪(a + b) ⟶ N, ∀ x, φ.app U ((e).symm (qShiftTorusSections R q M x)) = f x) ↔
      Set.MapsTo (fun x ↦ (T (-a) : R[T;T⁻¹]) • f x) (chartRange R M 0) (chartRange R N 0) ∧
      Set.MapsTo (fun x ↦ (T b : R[T;T⁻¹]) • f x) (chartRange R M 1) (chartRange R N 1) := by
  simp only [app_eq_iff R q a b f]
  rw [existsUnique_appₗ_eq_comp_untwistOnTorus_iff R a b (qShiftTorusLinearization R q f) hn,
    ← qShiftTorusSections_image_chartRange R q M 0, ← qShiftTorusSections_image_chartRange R q M 1]
  simp only [Set.mapsTo_image_iff, Function.comp_def, qShiftTorusLinearization_apply,
    laurentModule_T_smul]

/-- For an isomorphism the two tests are bijections of lattices. The weights on
the target side are applied after the semilinear map, so no rescaling of the
monomials occurs. -/
theorem existsUnique_iso_app_qShiftTorusSections_iff
    (f : Γ(M, U) →ₛₗ[τ] Γ(N, U))
    (hm : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op)) :
    (∃! φ : σM ⊗ 𝒪(a + b) ≅ N, ∀ x, φ.hom.app U ((e).symm (qShiftTorusSections R q M x)) = f x) ↔
      Set.BijOn (fun x ↦ (T (-a) : R[T;T⁻¹]) • f x) (chartRange R M 0) (chartRange R N 0) ∧
      Set.BijOn (fun x ↦ (T b : R[T;T⁻¹]) • f x) (chartRange R M 1) (chartRange R N 1) := by
  simp only [app_eq_iff R q a b f]
  rw [existsUnique_iso_appₗ_eq_comp_untwistOnTorus_iff R a b (qShiftTorusLinearization R q f)
    (fun i ↦ injective_restrict_qShift R q M i (hm i)) hn,
    ← qShiftTorusSections_image_chartRange R q M 0, ← qShiftTorusSections_image_chartRange R q M 1]
  simp only [← Set.bijOn_comp_iff (bijective_qShiftTorusSections R q M).injective.injOn,
    Function.comp_def, qShiftTorusLinearization_apply, laurentModule_T_smul]

open Filter in
/-- A semilinear map from a finite type source always extends after allowing
sufficiently large poles at both ends. The two orders grow independently. -/
theorem eventually_existsUnique_app_qShiftTorusSections [M.IsFiniteType]
    (f : Γ(M, U) →ₛₗ[τ] Γ(N, U))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op)) :
    ∀ᶠ mn : ℕ × ℕ in atTop ×ˢ atTop, ∃! φ : σM ⊗ 𝒪(-(mn.1 : ℤ) + -mn.2) ⟶ N,
      ∀ x, φ.app U ((untwistOnTorus R σM (-mn.1) (-mn.2)).symm
        (qShiftTorusSections R q M x)) = f x := by
  have : (σM).IsFiniteType := isFiniteType_pullback σ M
  have he (i : Fin 2) : ∀ᶠ n : ℕ in atTop,
      Set.MapsTo (fun x ↦ torusCoordinateAlgEquiv R i (T n) • f x)
        (chartRange R M i) (chartRange R N i) := by
    have := (σM).finite_sections_of_isAffineOpen _ (isAffineOpen_basicOpen_coord R i)
    filter_upwards [eventually_mapsTo_chartRange R N i (qShiftTorusLinearization R q f)]
      with n h
    rw [← qShiftTorusSections_image_chartRange R q M i, Set.mapsTo_image_iff] at h
    simpa only [Function.comp_def, qShiftTorusLinearization_apply] using h
  filter_upwards [(he 0).prod_mk (he 1)] with mn h
  obtain ⟨h₀, h₁⟩ := h
  rw [existsUnique_app_qShiftTorusSections_iff R q _ _ f hn, neg_neg]
  simp only [torusCoordinateAlgEquiv_one, invert_T] at h₁
  simpa only [laurentModuleAt_smul R _ 0] using And.intro h₀ h₁

end TauCeti.AlgebraicGeometry.projectiveLine
