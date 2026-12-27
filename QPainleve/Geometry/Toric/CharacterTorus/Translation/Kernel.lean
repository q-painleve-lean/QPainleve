/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import QPainleve.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Kernel
public import QPainleve.Geometry.Toric.CharacterTorus.Center.Alignment

import Mathlib.Algebra.CharP.Lemmas

/-!
# The translation stabilizer of a charge map

The kernel of the map of character tori induced by a charge homomorphism
represents the translations that preserve the center coordinates. Its rational
points act on the choices of an aligning translation. Choosing a reference
translation identifies the full fiber with the points of the kernel, with the
ratio to the reference giving the kernel point.

The group algebra of the quotient lattice detects nontrivial inertia in all
characteristics. For a p-primary quotient in characteristic p its translations
are congruent to one modulo nilpotents and invisible on reduced test rings.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Multiplicative
open TauCeti TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace QPainleve.CharacterTorus

universe u

section Detection

variable {A M : Type*} [AddGroup A] [AddCommGroup M] (v : A →+ M)
variable (R : Type*) [CommRing R]

local notation "Q" => Multiplicative M ⧸ v.range.toSubgroup

/-- The kernel of the center translations is detected by one test algebra:
the group algebra of the quotient lattice. Its tautological character separates
all classes, including torsion of order divisible by the characteristic. -/
theorem nontrivial_translationKernel_iff [Nontrivial R] :
    Nontrivial (v.toMultiplicative.compHom' (P := (MonoidAlgebra R Q)ˣ)).ker ↔
      ¬Function.Surjective v := by
  rw [translationKernel_eq, (MonoidHom.domRestrictHomKerEquiv
    (MonoidAlgebra R Q)ˣ v.range.toSubgroup).toEquiv.nontrivial_congr]
  change Nontrivial (Q →* (MonoidAlgebra R Q)ˣ) ↔ ¬Function.Surjective v.toMultiplicative
  rw [← MonoidHom.range_eq_top, ← ne_eq, ← QuotientGroup.nontrivial_iff]
  change Nontrivial (Q →* (MonoidAlgebra R Q)ˣ) ↔ Nontrivial Q
  constructor
  · intro hn
    by_contra ht
    have := not_nontrivial_iff_subsingleton.mp ht
    refine not_subsingleton_iff_nontrivial.mpr hn ⟨fun χ ψ ↦ MonoidHom.ext fun x ↦ ?_⟩
    rw [Subsingleton.elim x 1, map_one, map_one]
  · intro hn
    let ψ := (MonoidAlgebra.of R Q).toHomUnits
    refine ⟨ψ, 1, fun h ↦ not_subsingleton_iff_nontrivial.mpr hn ?_⟩
    refine ⟨fun x y ↦ MonoidAlgebra.of_injective (R := R) ?_⟩
    exact congrArg Units.val ((DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm)

variable {p : ℕ} [ExpChar R p]

/-- When the charge quotient is a `p`-group, every stabilizing translation
is congruent to the identity modulo nilpotents in exponential characteristic
`p`. This includes the index-two case in characteristic two. -/
theorem isNilpotent_sub_one_of_translationKernel (h : IsPGroup p Q)
    (χ : (v.toMultiplicative.compHom' (P := Rˣ)).ker) (m : Multiplicative M) :
    IsNilpotent ((χ.val m : R) - 1) := by
  obtain ⟨n, hn⟩ := h (QuotientGroup.mk' v.range.toSubgroup m)
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hn
  obtain ⟨a, ha⟩ := hn
  change v.toMultiplicative a = m ^ p ^ n at ha
  have he : χ.val (v.toMultiplicative a) = 1 :=
    DFunLike.congr_fun (MonoidHom.mem_ker.mp χ.property) a
  refine ⟨p ^ n, ?_⟩
  rw [sub_pow_expChar_pow _ _ n (p := p), one_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← ha,
    he, Units.val_one, sub_self]

/-- Stabilizer points of a `p`-primary charge quotient over a reduced test ring
of exponential characteristic `p` are trivial. -/
theorem subsingleton_translationKernel_of_isReduced [IsReduced R] (h : IsPGroup p Q) :
    Subsingleton (v.toMultiplicative.compHom' (P := Rˣ)).ker := by
  suffices hh : ∀ χ : (v.toMultiplicative.compHom' (P := Rˣ)).ker, χ = 1 from
    ⟨fun χ ψ ↦ (hh χ).trans (hh ψ).symm⟩
  intro χ
  exact Subtype.ext (MonoidHom.ext fun m ↦ Units.ext (sub_eq_zero.mp
    (isNilpotent_iff_eq_zero.mp (isNilpotent_sub_one_of_translationKernel v R h χ m))))

end Detection

variable (k : Type u) [CommRing k]
variable {A N : Type u} [AddCommGroup A] [AddCommGroup N] [IsAddFG A] [IsAddFG N]

local notation "T" => Scheme.asOver (Spec (CommRingCat.of k)) (Spec (CommRingCat.of k))
local notation "L" B => FGCommGrpCat.of (Multiplicative B)
local notation "chargeMap" v =>
  groupSchemeMap k (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative v))

/-- Points of the kernel of the charge morphism are exactly the translations fixing the
center coordinates. -/
def translationKernelPointsMulEquiv (v : A →+ N) :
    (T ⟶ (kernel (chargeMap v)).X) ≃* (v.toMultiplicative.compHom' (P := kˣ)).ker :=
  (kernelSchemePointsMulEquiv k (FGCommGrpCat.ofHom v.toMultiplicative) k).trans
    ((MonoidHom.domRestrictHomKerEquiv kˣ v.range.toSubgroup).symm.trans
      (MulEquiv.subgroupCongr (translationKernel_eq kˣ v).symm))

/-- The stabilizing character is the ambient torus point obtained by the kernel inclusion. -/
@[simp]
theorem coe_translationKernelPointsMulEquiv_apply (v : A →+ N)
    (z : T ⟶ (kernel (chargeMap v)).X) :
    (translationKernelPointsMulEquiv k v z : Multiplicative N →* kˣ) =
      schemePointsMulEquiv (R := k) (A := k) (L N) (z ≫ (kernel.ι (chargeMap v)).hom.hom) := by
  rw [schemePointsMulEquiv_comp_kernel_ι]
  rfl

/-- A reference translation identifies its charge fiber with the points of the
scheme-theoretic kernel. -/
def translationFiberKernelPointsEquiv (v : A →+ N) (z₀ : Multiplicative N →* kˣ) :
    {z : Multiplicative N →* kˣ // z.comp v.toMultiplicative = z₀.comp v.toMultiplicative} ≃
      (T ⟶ (kernel (chargeMap v)).X) :=
  (v.toMultiplicative.compHom' (P := kˣ)).fiberEquivKer z₀ |>.trans
    (translationKernelPointsMulEquiv k v).symm.toEquiv

/-- The point attached to a translation is its ratio to the reference translation,
viewed by the kernel inclusion as a character of the ambient lattice. -/
@[simp]
theorem schemePointsMulEquiv_comp_translationFiberKernelPointsEquiv
    (v : A →+ N) (z₀ : Multiplicative N →* kˣ)
    (z : {z : Multiplicative N →* kˣ // z.comp v.toMultiplicative = z₀.comp v.toMultiplicative}) :
    schemePointsMulEquiv (R := k) (A := k) (L N)
      (translationFiberKernelPointsEquiv k v z₀ z ≫ (kernel.ι (chargeMap v)).hom.hom) =
        z₀⁻¹ * z.val := by
  rw [← coe_translationKernelPointsMulEquiv_apply]
  exact congrArg Subtype.val ((translationKernelPointsMulEquiv k v).apply_symm_apply
    ((v.toMultiplicative.compHom' (P := kˣ)).fiberEquivKer z₀ z))

/-- Multiplying the reference translation by a kernel point gives the corresponding
translation in its fiber. -/
@[simp]
theorem coe_translationFiberKernelPointsEquiv_symm_apply
    (v : A →+ N) (z₀ : Multiplicative N →* kˣ) (z : T ⟶ (kernel (chargeMap v)).X) :
    ((translationFiberKernelPointsEquiv k v z₀).symm z).val =
      z₀ * schemePointsMulEquiv (R := k) (A := k) (L N)
        (z ≫ (kernel.ι (chargeMap v)).hom.hom) := by
  have h := schemePointsMulEquiv_comp_translationFiberKernelPointsEquiv k v z₀
    ((translationFiberKernelPointsEquiv k v z₀).symm z)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  exact (mul_inv_cancel_left z₀ _).symm

end QPainleve.CharacterTorus
