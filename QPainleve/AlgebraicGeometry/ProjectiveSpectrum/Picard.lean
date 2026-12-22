/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Picard
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.SymmetricAlgebra
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Hyperplane
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

/-!
# The Picard group of projective space

We transfer Tau Ceti's hyperplanes and Picard group of `ℙ(V) = Proj (Sym V)` to polynomial
projective space over a field, along the isomorphism of the standard basis. The coordinate
hyperplanes are integral effective Cartier divisors of class `𝒪(1)`, and every line bundle is
a twist of the structure sheaf.

See Hartshorne, *Algebraic Geometry*, Proposition II.6.4 and Corollary II.6.17.
-/

public noncomputable section

open CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k : Type u} [Field k] {n : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
local notation "P" => Proj 𝒜
local notation "U[" i "]" => basicOpen 𝒜 (MvPolynomial.X i)
local notation "b" => Pi.basisFun k (Fin (n + 1))
local notation "φ" => Iso.hom (Module.Basis.polynomialProjIso b)

/-- The coordinate hyperplane `Xⱼ = 0`, the inverse image of the hyperplane of the `j`-th
linear form. -/
def coordinateHyperplaneIdeal (j : Fin (n + 1)) : (Proj 𝒜).IdealSheafData :=
  (hyperplaneIdeal k (b j)).comap φ

/-- The coordinate hyperplane is supported on the complement of the corresponding affine chart. -/
@[simp]
theorem coe_support_coordinateHyperplaneIdeal (j : Fin (n + 1)) :
    ((coordinateHyperplaneIdeal (k := k) j).support : Set P) = (U[j] : Set P)ᶜ := by
  rw [coordinateHyperplaneIdeal, Scheme.IdealSheafData.support_comap,
    TopologicalSpace.Closeds.coe_preimage, coe_support_hyperplaneIdeal, Set.preimage_compl,
    ← (b).polynomialProjIso_hom_preimage_basicOpen_ι j]
  rfl

/-- Each coordinate hyperplane is an effective Cartier divisor. -/
theorem isEffectiveCartier_coordinateHyperplaneIdeal (j : Fin (n + 1)) :
    (coordinateHyperplaneIdeal (k := k) j).IsEffectiveCartier :=
  (isEffectiveCartier_hyperplaneIdeal k ((b).ne_zero j)).comap _

private theorem span_ne_top [NeZero n] (j : Fin (n + 1)) : k ∙ (b j) ≠ ⊤ := fun h ↦ by
  have h1 := finrank_span_singleton (K := k) ((b).ne_zero j)
  rw [h, finrank_top, Module.finrank_fin_fun] at h1
  exact NeZero.ne n (by omega)

/-- A coordinate hyperplane in positive-dimensional projective space is integral. -/
theorem isIntegral_subscheme_coordinateHyperplaneIdeal [NeZero n] (j : Fin (n + 1)) :
    IsIntegral (coordinateHyperplaneIdeal (k := k) j).subscheme := by
  have := isIntegral_subscheme_hyperplaneIdeal k ((b).ne_zero j) (span_ne_top j)
  let e := @asIso _ _ _ _ _ (((hyperplaneIdeal k (b j)).isPullback_comap_subschemeι
    φ).flip.isIso_fst_of_isIso inferInstance)
  exact (.of_isIso e.inv : IsIntegral ((hyperplaneIdeal k (b j)).comap φ).subscheme)

/-- Two distinct coordinate hyperplanes meet properly. -/
theorem isEffectiveCartier_comap_coordinateHyperplaneIdeal {i j : Fin (n + 1)}
    (hij : i ≠ j) : ((coordinateHyperplaneIdeal (k := k) i).comap
      (coordinateHyperplaneIdeal (k := k) j).subschemeι).IsEffectiveCartier := by
  have h := isEffectiveCartier_comap_subschemeι_hyperplaneIdeal k
    (LinearIndependent.pair_iff.mpr fun s t hst ↦ by
      have hi := congrFun hst i
      have hj := congrFun hst j
      simpa [hij, hij.symm] using And.intro hi hj : LinearIndependent k ![b i, b j])
  have := ((hyperplaneIdeal k (b j)).isPullback_comap_subschemeι φ).flip.isIso_fst_of_isIso
    inferInstance
  have h' := h.comap (Scheme.IdealSheafData.subschemeMap ((hyperplaneIdeal k (b j)).comap φ)
    (hyperplaneIdeal k (b j)) φ ((hyperplaneIdeal k (b j)).le_map_comap φ))
  rwa [← Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.subschemeMap_subschemeι,
    Scheme.IdealSheafData.comap_comp] at h'

/-- The twisting line bundle `𝒪(m)` on polynomial projective space. -/
def polynomialTwistingBundle (m : ℤ) : InvertibleSheaf (Proj 𝒜) :=
  ⟨twistingSheaf 𝒜 m, (SheafOfModules.isInvertible P).prop_of_iso
    ((b).polynomialProjIsoPullbackTwistingSheafIso m)
    ((InvertibleSheaf.pullback φ).obj (symmetricAlgebraTwistingBundle k _ m)).property⟩

/-- The underlying sheaf of the bundled twist is the native twisting sheaf. -/
@[simp]
theorem polynomialTwistingBundle_obj (m : ℤ) :
    (polynomialTwistingBundle (k := k) (n := n) m).obj = twistingSheaf 𝒜 m :=
  (rfl)

private theorem pullback_mk_symmetricAlgebraTwistingBundle_eq (m : ℤ) : LineBundleClass.pullback φ
      (LineBundleClass.mk (symmetricAlgebraTwistingBundle k (Fin (n + 1) → k) m)) =
    LineBundleClass.mk (polynomialTwistingBundle (k := k) (n := n) m) :=
  (b).pullback_mk_symmetricAlgebraTwistingBundle m _ (polynomialTwistingBundle_obj m)

/-- The class of `𝒪(m)` is the `m`-th power of the hyperplane class. -/
theorem mk_polynomialTwistingBundle_eq_zpow (m : ℤ) :
    LineBundleClass.mk (polynomialTwistingBundle (k := k) (n := n) m) =
      LineBundleClass.mk (polynomialTwistingBundle (k := k) (n := n) 1) ^ m := by
  exact lineBundleClass_twistingSheaf_eq_zpow
    (fun i : ULift.{u} (Fin (n + 1)) ↦ (MvPolynomial.X i.down : MvPolynomial (Fin (n + 1)) k))
    (fun i ↦ (MvPolynomial.mem_homogeneousSubmodule ..).mpr (MvPolynomial.isHomogeneous_X k i.down))
    (by simpa only [iSup_ulift] using
      iSup_basicOpen_eq_top _ _ (MvPolynomial.irrelevant_eq_span_X _ _).le) m

/-- The divisor class of a coordinate hyperplane is the class of `𝒪(1)`. -/
@[simp]
theorem mk_dual_coordinateHyperplaneIdeal (j : Fin (n + 1)) :
    LineBundleClass.mk
      (isEffectiveCartier_coordinateHyperplaneIdeal (k := k) j).toInvertibleSheaf.dual =
      LineBundleClass.mk (polynomialTwistingBundle 1) := by
  have h := isEffectiveCartier_hyperplaneIdeal k ((b).ne_zero j)
  have h' := h.pullback_mk_toInvertibleSheaf (g := φ)
    (isEffectiveCartier_coordinateHyperplaneIdeal j)
  rw [← LineBundleClass.inv_mk, ← pullback_mk_symmetricAlgebraTwistingBundle_eq]
  refine (congrArg _ h'.symm).trans ?_
  rw [← LineBundleClass.pullback_inv]
  exact congrArg _ (inv_mk_toInvertibleSheaf_hyperplaneIdeal ((b).ne_zero j))

/-- Every line bundle on positive-dimensional polynomial projective space over a field
is isomorphic to a twist of the structure sheaf. -/
theorem exists_iso_polynomialTwistingBundle [NeZero n] (L : InvertibleSheaf (Proj 𝒜)) :
    ∃ m : ℤ, Nonempty (L.obj ≅ (polynomialTwistingBundle m).obj) := by
  obtain ⟨a, ha⟩ := (LineBundleClass.pullbackEquiv (b).polynomialProjIso).surjective
    (LineBundleClass.mk L)
  have hV : 2 ≤ Module.finrank k (Fin (n + 1) → k) := by
    rw [Module.finrank_fin_fun]; have := NeZero.ne n; omega
  refine ⟨TauCeti.SymmetricAlgebra.picardTwistEquiv hV (Additive.ofMul a),
    LineBundleClass.mk_eq_mk_iff.mp ?_⟩
  rw [← ha, ← pullback_mk_symmetricAlgebraTwistingBundle_eq]
  rw [LineBundleClass.pullbackEquiv_apply]
  exact congrArg _ (TauCeti.SymmetricAlgebra.mk_twistingSheaf_picardTwistEquiv hV a).symm

end AlgebraicGeometry.Proj

namespace Module.Basis

open AlgebraicGeometry AlgebraicGeometry.Proj LineBundleClass

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M] {n : ℕ}

local notation "𝒮" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k M

/-- The canonical Picard degree for a vector space equipped with a basis of size at least two. -/
abbrev picardTwistEquiv (b : Basis (Fin (n + 2)) k M) :
    Additive (LineBundleClass (Proj 𝒮)) ≃+ ℤ :=
  TauCeti.SymmetricAlgebra.picardTwistEquiv (k := k) (V := M)
    (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]; omega)

end Module.Basis

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry TauCeti.SymmetricAlgebra

variable (k : Type u) [Field k]

local notation "P" => Proj (homogeneousSubmodule k (Fin 3 → k))

/-- The Picard group of the projective plane is free over the integers. -/
instance instModuleFree_projectivePlane :
    Module.Free ℤ (Additive (LineBundleClass P)) :=
  moduleFree_picard_proj (by simp)

/-- The Picard group of the projective plane is finitely generated. -/
instance instModuleFinite_projectivePlane :
    Module.Finite ℤ (Additive (LineBundleClass P)) :=
  moduleFinite_picard_proj (by simp)

/-- The additive Picard group of the projective plane has rank one. -/
theorem finrank_projectivePlane :
    Module.finrank ℤ (Additive (LineBundleClass P)) = 1 :=
  finrank_picard_proj (by simp)

end TauCeti.AlgebraicGeometry.LineBundleClass
