/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.CharacterTorus.PeriodLocalization
public import TauCeti.Algebra.Group.FreeAbelianCharacter
public import TauCeti.Geometry.Toric.Algebraic.Surface.Period.Map
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.Algebra.MonoidAlgebra.IntegrallyClosed
public import TauCeti.Algebra.MonoidAlgebra.Units
import Mathlib.RingTheory.Localization.Submodule
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic

/-!
# The admissible period and centre tori

Use the tautological character on the period torus and Tau Ceti's signed inverse period
map on the centre torus. In both cases localization represents condition (G) over arbitrary
test algebras. The signed universal period is injective even in positive characteristic:
the two Laurent monomials in each binomial have different exponents.
-/

public noncomputable section

namespace QPainleve.CharacterTorus

open TauCeti TauCeti.SplitTorus Multiplicative

section Characters

variable (k : Type*) [CommSemiring k] {A : Type*} [Semiring A] [Algebra k A]
    {K : Type*} [AddCommGroup K]

/-- Tau Ceti's point equivalence in the additive lattice convention. -/
def algHomCharEquiv (K : Type*) [AddCommGroup K] :
    (AddMonoidAlgebra k K →ₐ[k] A) ≃ (Multiplicative K →* Aˣ) :=
  (AlgEquiv.arrowCongr (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k K)
    (AlgEquiv.refl : A ≃ₐ[k] A)).trans DiagonalizableGroup.pointEquiv

@[simp]
theorem val_algHomCharEquiv (f : AddMonoidAlgebra k K →ₐ[k] A) (x : K) :
    ↑(algHomCharEquiv k K f (ofAdd x)) = f (AddMonoidAlgebra.single x 1) := by
  simp only [algHomCharEquiv, Equiv.trans_apply, AlgEquiv.arrowCongr_apply,
    AlgEquiv.refl_toAlgHom, AlgHom.id_comp, DiagonalizableGroup.pointEquiv_apply,
    DiagonalizableGroup.charOfPoint_apply_coe, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
    Function.comp_apply]
  exact congrArg f ((AlgEquiv.symm_apply_eq _).mpr
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv_single x 1).symm)

@[simp]
theorem algHomCharEquiv_symm_single (a : Multiplicative K →* Aˣ) (x : K) :
    (algHomCharEquiv k K).symm a (AddMonoidAlgebra.single x 1) = a (ofAdd x) := by
  rw [← val_algHomCharEquiv, Equiv.apply_symm_apply]

/-- The character of a point is specialization of the universal monomial. -/
theorem algHomCharEquiv_eq (f : AddMonoidAlgebra k K →ₐ[k] A) :
    algHomCharEquiv k K f =
      (Units.map f.toMonoidHom).comp (AddMonoidAlgebra.of k K).toHomUnits := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  rw [← ofAdd_toAdd x, val_algHomCharEquiv]
  rfl

end Characters

namespace Period

variable (k : Type*) [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    {K : Type*} [AddCommGroup K] (d : K) (roots : Set K)

/-- The coordinate ring of the admissible locus of the period torus. -/
abbrev PeriodRing := Coord d roots (AddMonoidAlgebra.of k K).toHomUnits

/-- The excluded periods give nonzero binomials in the universal character algebra. -/
theorem periodDenominators_le_nonZeroDivisors [IsDomain k] [Module.IsTorsionFree ℤ K]
    (h : 0 ∉ excluded d roots) :
    denominators d roots (AddMonoidAlgebra.of k K).toHomUnits ≤
      nonZeroDivisors (AddMonoidAlgebra k K) :=
  denominators_le_nonZeroDivisors (fun _ _ he ↦ AddMonoidAlgebra.of_injective
    (congrArg Units.val he)) h

/-- Admissible periods are represented on the relation lattice itself. -/
def periodPointsEquiv :
    (PeriodRing k d roots →ₐ[k] A) ≃
      {a : Multiplicative K →* Aˣ // Admissible d roots a} :=
  (algHomEquiv k d roots _).trans ((algHomCharEquiv k K).subtypeEquiv
    fun f ↦ by rw [algHomCharEquiv_eq]; rfl)

@[simp]
theorem val_periodPointsEquiv (f : PeriodRing k d roots →ₐ[k] A) (x : K) :
    ↑((periodPointsEquiv k d roots f).val (ofAdd x)) =
      f (algebraMap (AddMonoidAlgebra k K) _ (AddMonoidAlgebra.single x 1)) := by
  change Units.val (algHomCharEquiv k K (algHomEquiv k d roots _ f).val (ofAdd x)) = _
  rw [val_algHomCharEquiv, algHomEquiv_apply]

@[simp]
theorem periodPointsEquiv_symm_single
    (a : {a : Multiplicative K →* Aˣ // Admissible d roots a}) (x : K) :
    (periodPointsEquiv k d roots).symm a
      (algebraMap (AddMonoidAlgebra k K) _ (AddMonoidAlgebra.single x 1)) = a.val (ofAdd x) := by
  rw [← val_periodPointsEquiv, Equiv.apply_symm_apply]

section Centers

variable {ι N : Type*} [Fintype ι] [AddCommGroup N] (v : ι → N)

local notation "L" => LinearMap.ker (Fintype.linearCombination ℤ v)

/-- The universal tuple of labelled centres, with one coordinate for each label. -/
def centers (ι : Type*) [Finite ι] : ι → (AddMonoidAlgebra k (ι → ℤ))ˣ :=
  freeAbelianPiCharEquiv (AddMonoidAlgebra.of k (ι → ℤ)).toHomUnits

@[simp]
theorem centers_apply {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι) :
    centers k ι i = groupAlgebraUnit k (Pi.single i 1) :=
  by rw [centers, freeAbelianPiCharEquiv_apply, groupAlgebraUnit_def]

/-- Evaluation of the universal centre character on an arbitrary exponent vector. -/
@[simp]
theorem torusCharacter_centers (x : ι → ℤ) :
    torusCharacter (centers k ι) x = groupAlgebraUnit k x := by
  rw [torusCharacter_def, ← freeAbelianPiCharEquiv_symm_apply_ofAdd, centers,
    MulEquiv.symm_apply_apply, groupAlgebraUnit_def]

/-- Coordinate units at an algebra-valued point of the centre torus. -/
theorem map_centers {ι : Type*} [Finite ι] (f : AddMonoidAlgebra k (ι → ℤ) →ₐ[k] A) :
    (fun i ↦ Units.map f.toMonoidHom (centers k ι i)) =
      freeAbelianPiCharEquiv (algHomCharEquiv k (ι → ℤ) f) := by
  classical
  funext i
  rw [centers_apply, freeAbelianPiCharEquiv_apply]
  apply Units.ext
  rw [val_algHomCharEquiv, Units.coe_map, val_groupAlgebraUnit]
  rfl

/-- The universal signed period has the signed inverse Laurent monomial as its value. -/
theorem periodMap_centers_apply (x : Multiplicative L) :
    periodMap v (centers k ι) x =
      signChar v x * (groupAlgebraUnit k x.toAdd.val)⁻¹ := by
  simp [periodMap_eq_signChar_mul_inv]

/-- The universal signed periods of distinct relations are distinct, in all characteristics. -/
theorem periodMap_centers_injective [Nontrivial k] :
    Function.Injective (periodMap v (centers k ι)) := by
  classical
  intro x y he
  rw [periodMap_centers_apply, periodMap_centers_apply] at he
  apply toAdd.injective
  apply Subtype.ext
  by_contra hn
  have hc := congrArg (fun u ↦ (u : AddMonoidAlgebra k (ι → ℤ)).coeff (-x.toAdd.val))
    (congrArg Units.val he)
  have hsign (z : Multiplicative L) :
      (signChar v (A := AddMonoidAlgebra k (ι → ℤ)) z : AddMonoidAlgebra k (ι → ℤ)) =
        algebraMap k _ (signChar v (A := k) z : k) := by
    change _ = Units.val (Units.map (algebraMap k (AddMonoidAlgebra k (ι → ℤ))).toMonoidHom
      (signChar v (A := k) z))
    rw [signChar_apply, signChar_apply]
    apply congrArg Units.val
    exact (by simpa [Units.map_neg] using
      (map_torusCharacter (algebraMap k (AddMonoidAlgebra k (ι → ℤ)))
        (fun _ ↦ (-1 : kˣ)) z.toAdd.val).symm)
  simp only [Units.val_mul, hsign, val_inv_groupAlgebraUnit, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply, AddMonoidAlgebra.single_mul_single] at hc
  simp [hn] at hc

variable (d : LinearMap.ker (Fintype.linearCombination ℤ v))
    (roots : Set (LinearMap.ker (Fintype.linearCombination ℤ v)))

/-- Coordinate ring of the locus of centres satisfying the period conditions. -/
abbrev CenterRing := Coord d roots (periodMap v (centers k ι))

/-- The signed binomials on the centre torus all have distinct exponents. -/
theorem centerDenominators_le_nonZeroDivisors [IsDomain k] (h : 0 ∉ excluded d roots) :
    denominators d roots (periodMap v (centers k ι)) ≤
      nonZeroDivisors (AddMonoidAlgebra k (ι → ℤ)) :=
  denominators_le_nonZeroDivisors (periodMap_centers_injective k v) h

/-- Coordinates on the admissible centre torus over any coefficient algebra. -/
def centerPointsEquiv :
    (CenterRing k v d roots →ₐ[k] A) ≃ {t : ι → Aˣ // Admissible d roots (periodMap v t)} :=
  (algHomEquiv k d roots _).trans
    (((algHomCharEquiv k (ι → ℤ)).trans freeAbelianPiCharEquiv.toEquiv).subtypeEquiv
      fun f ↦ by
        change Admissible d roots _ ↔ Admissible d roots
          (periodMap v (freeAbelianPiCharEquiv (algHomCharEquiv k (ι → ℤ) f)))
        rw [← map_centers]
        refine iff_of_eq (congrArg (Admissible d roots) ?_)
        apply MonoidHom.ext
        intro x
        simp only [MonoidHom.comp_apply, periodMap_apply]
        refine (map_torusCharacter f.toRingHom _ _).trans ?_
        simp [Units.map_neg])

@[simp]
theorem centerPointsEquiv_apply (f : CenterRing k v d roots →ₐ[k] A) (i : ι) :
    (centerPointsEquiv k v d roots f).val i =
      Units.map (f : CenterRing k v d roots →* A) (Units.map
        (algebraMap (AddMonoidAlgebra k (ι → ℤ)) (CenterRing k v d roots) :
          AddMonoidAlgebra k (ι → ℤ) →* CenterRing k v d roots) (centers k ι i)) := by
  change freeAbelianPiCharEquiv
    (algHomCharEquiv k (ι → ℤ) (algHomEquiv k d roots _ f).val) i = _
  rw [← map_centers]
  apply Units.ext
  rw [Units.coe_map, Units.coe_map]
  rw [Units.coe_map]
  exact algHomEquiv_apply _ _

@[simp]
theorem centerPointsEquiv_symm_apply
    (t : {t : ι → Aˣ // Admissible d roots (periodMap v t)}) (i : ι) :
    Units.map ((centerPointsEquiv k v d roots).symm t : CenterRing k v d roots →* A)
      (Units.map (algebraMap (AddMonoidAlgebra k (ι → ℤ)) (CenterRing k v d roots) :
        AddMonoidAlgebra k (ι → ℤ) →* CenterRing k v d roots)
        (centers k ι i)) = t.val i := by
  rw [← centerPointsEquiv_apply, Equiv.apply_symm_apply]

end Centers

section Normality

variable [IsDomain k]

/-- The localization of a lattice algebra at period binomials is a domain as soon as the
denominators are regular. This applies to the two tori independently of the rank. -/
theorem coord_isDomain {M : Type*} [AddCommGroup M] [Module.IsTorsionFree ℤ M]
    {a : Multiplicative K →* (AddMonoidAlgebra k M)ˣ}
    (h : denominators d roots a ≤ nonZeroDivisors _) : IsDomain (Coord d roots a) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ h

/-- Integral closedness survives the infinite localization of either character algebra. -/
theorem coord_isIntegrallyClosed [IsIntegrallyClosed k]
    {M : Type*} [AddCommGroup M] [Module.IsTorsionFree ℤ M]
    {a : Multiplicative K →* (AddMonoidAlgebra k M)ˣ}
    (h : denominators d roots a ≤ nonZeroDivisors _) : IsIntegrallyClosed (Coord d roots a) :=
  isIntegrallyClosed_of_isLocalization _ _ h

end Normality

/-- Finite rank is enough for the ascending chain condition, even with infinitely many
excluded exponents. -/
theorem coord_isNoetherianRing [IsNoetherianRing k]
    {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    (a : Multiplicative K →* (AddMonoidAlgebra k M)ˣ) :
    IsNoetherianRing (Coord d roots a) := by
  let : IsAddFG M := Module.Finite.iff_addGroup_fg.mp inferInstance
  let := Algebra.FiniteType.isNoetherianRing k (AddMonoidAlgebra k M)
  infer_instance

end Period
end QPainleve.CharacterTorus
