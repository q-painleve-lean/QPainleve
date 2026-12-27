/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.CharacterTorus.Basic
public import QPainleve.Geometry.Toric.CharacterTorus.PeriodLocalization
public import TauCeti.Algebra.Group.FreeAbelianCharacter
public import QPainleve.Geometry.Toric.Period.Map
import TauCeti.Algebra.MonoidAlgebra.IntegrallyClosed
public import TauCeti.Algebra.MonoidAlgebra.Units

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

namespace Period

variable (k : Type*) [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    {K : Type*} [AddCommGroup K] (d : K) (roots : Set K)

/-- The coordinate ring of the admissible locus of the period torus. -/
abbrev PeriodRing := Coord d roots (AddMonoidAlgebra.of k K).toHomUnits

/-- The admissible period ring is a normal domain over every normal domain. -/
theorem periodRing_normal [IsDomain k] [IsIntegrallyClosed k] [Module.IsTorsionFree ℤ K]
    (h : 0 ∉ excluded d roots) :
    IsDomain (PeriodRing k d roots) ∧ IsIntegrallyClosed (PeriodRing k d roots) :=
  coord_normal (fun _ _ he ↦ AddMonoidAlgebra.of_injective (congrArg Units.val he)) h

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

/-- Composition transports an admissible period by applying the coefficient map. -/
theorem periodPointsEquiv_comp {R : Type*} [CommRing R] [Algebra k R]
    (g : A →ₐ[k] R) (f : PeriodRing k d roots →ₐ[k] A) :
    (periodPointsEquiv k d roots (g.comp f)).val =
      (Units.map g.toMonoidHom).comp (periodPointsEquiv k d roots f).val := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  obtain ⟨x, rfl⟩ := ofAdd.surjective x
  rw [val_periodPointsEquiv, MonoidHom.comp_apply, Units.coe_map, val_periodPointsEquiv]
  rfl

@[simp]
theorem periodPointsEquiv_symm_single
    (a : {a : Multiplicative K →* Aˣ // Admissible d roots a}) (x : K) :
    (periodPointsEquiv k d roots).symm a
      (algebraMap (AddMonoidAlgebra k K) _ (AddMonoidAlgebra.single x 1)) = a.val (ofAdd x) := by
  rw [← val_periodPointsEquiv, Equiv.apply_symm_apply]

section Centers

variable {ι N : Type*} [Fintype ι] [AddCommGroup N] (v : ι → N)

local notation "L" => LinearMap.ker (Fintype.linearCombination ℤ v)

section UniversalCenters

variable (k : Type*) [CommSemiring k] {A : Type*} [CommSemiring A] [Algebra k A]

/-- The universal tuple of labelled centres, with one coordinate for each label. -/
def centers (ι : Type*) [Finite ι] : ι → (AddMonoidAlgebra k (ι → ℤ))ˣ :=
  freeAbelianPiCharEquiv (AddMonoidAlgebra.of k (ι → ℤ)).toHomUnits

@[simp]
theorem centers_apply {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι) :
    centers k ι i = groupAlgebraUnit k (Pi.single i 1) :=
  by rw [centers, freeAbelianPiCharEquiv_apply, groupAlgebraUnit_def]

/-- Coordinate units at an algebra-valued point of the centre torus. -/
theorem map_centers {ι : Type*} [Finite ι] (f : AddMonoidAlgebra k (ι → ℤ) →ₐ[k] A) :
    (fun i ↦ Units.map f.toMonoidHom (centers k ι i)) =
      freeAbelianPiCharEquiv (algHomCharEquiv k (ι → ℤ) f) := by
  classical
  funext i
  rw [centers, algHomCharEquiv_eq, freeAbelianPiCharEquiv_apply, freeAbelianPiCharEquiv_apply]
  rfl

end UniversalCenters

/-- Evaluation of the universal centre character on an arbitrary exponent vector. -/
@[simp]
theorem torusCharacter_centers (x : ι → ℤ) :
    torusCharacter (centers k ι) x = groupAlgebraUnit k x := by
  rw [torusCharacter_def, ← freeAbelianPiCharEquiv_symm_apply_ofAdd, centers,
    MulEquiv.symm_apply_apply, groupAlgebraUnit_def]

/-- The signed universal period specializes to the period of the specified centres. -/
theorem periodMap_map_centers (f : AddMonoidAlgebra k (ι → ℤ) →ₐ[k] A) :
    (Units.map (f : AddMonoidAlgebra k (ι → ℤ) →* A)).comp (periodMap v (centers k ι)) =
      periodMap v (freeAbelianPiCharEquiv (algHomCharEquiv k (ι → ℤ) f)) := by
  rw [← map_centers]
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply, periodMap_apply]
  refine (map_torusCharacter f.toRingHom _ _).trans ?_
  simp [Units.map_neg]

/-- The universal signed period has the signed inverse Laurent monomial as its value. -/
@[simp high]
theorem periodMap_centers_apply (x : Multiplicative L) :
    periodMap v (centers k ι) x =
      signChar v x * (groupAlgebraUnit k x.toAdd.val)⁻¹ := by
  simp [periodMap_eq_signChar_mul_inv]

/-- The universal signed periods of distinct relations are distinct, in all characteristics. -/
theorem periodMap_centers_injective [Nontrivial k] :
    Function.Injective (periodMap v (centers k ι)) := by
  intro x y he
  rw [periodMap_centers_apply, periodMap_centers_apply] at he
  have hc := congrArg Units.val he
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
    Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
    Algebra.algebraMap_self_apply] at hc
  have hne := (signChar v (A := k) x).ne_zero
  have hxy := (AddMonoidAlgebra.single_inj.mp hc).resolve_right fun he ↦ hne he.1
  exact toAdd.injective (Subtype.ext (neg_injective hxy.1))

variable (d : LinearMap.ker (Fintype.linearCombination ℤ v))
    (roots : Set (LinearMap.ker (Fintype.linearCombination ℤ v)))

/-- Coordinate ring of the locus of centres satisfying the period conditions. -/
abbrev CenterRing := Coord d roots (periodMap v (centers k ι))

/-- The centre ring is a normal domain over every normal domain. -/
theorem centerRing_normal [IsDomain k] [IsIntegrallyClosed k] (h : 0 ∉ excluded d roots) :
    IsDomain (CenterRing k v d roots) ∧ IsIntegrallyClosed (CenterRing k v d roots) :=
  coord_normal (periodMap_centers_injective k v) h

/-- Coordinates on the admissible centre torus over any coefficient algebra. -/
def centerPointsEquiv :
    (CenterRing k v d roots →ₐ[k] A) ≃ {t : ι → Aˣ // Admissible d roots (periodMap v t)} :=
  (algHomEquiv k d roots _).trans
    (((algHomCharEquiv k (ι → ℤ)).trans freeAbelianPiCharEquiv.toEquiv).subtypeEquiv
      fun f ↦ by
        change Admissible d roots _ ↔ Admissible d roots
          (periodMap v (freeAbelianPiCharEquiv (algHomCharEquiv k (ι → ℤ) f)))
        rw [periodMap_map_centers])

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

@[simp↓]
theorem centerPointsEquiv_symm_apply
    (t : {t : ι → Aˣ // Admissible d roots (periodMap v t)}) (i : ι) :
    Units.map ((centerPointsEquiv k v d roots).symm t : CenterRing k v d roots →* A)
      (Units.map (algebraMap (AddMonoidAlgebra k (ι → ℤ)) (CenterRing k v d roots) :
        AddMonoidAlgebra k (ι → ℤ) →* CenterRing k v d roots)
        (centers k ι i)) = t.val i := by
  rw [← centerPointsEquiv_apply, Equiv.apply_symm_apply]

local notation "V" => Fintype.linearCombination ℤ v
local notation "P" => PeriodRing k d roots
local notation "C" => CenterRing k v d roots

/-- Pull an admissible period function back to the marked center torus. -/
def periodPullback : P →ₐ[k] C :=
  let c := centerPointsEquiv k v d roots (AlgHom.id k C)
  (periodPointsEquiv k d roots).symm ⟨periodMap v c.val, c.property⟩

/-- The pullback carries a tuple of centers to its signed inverse period character. -/
@[simp] theorem periodPointsEquiv_comp_periodPullback (f : C →ₐ[k] A) :
    (periodPointsEquiv k d roots (f.comp (periodPullback k v d roots))).val =
      periodMap v (centerPointsEquiv k v d roots f).val := by
  rw [periodPointsEquiv_comp, periodPullback, Equiv.apply_symm_apply]
  let c := centerPointsEquiv k v d roots (AlgHom.id k C)
  have hs : (centerPointsEquiv k v d roots f).val =
      fun i ↦ Units.map f.toMonoidHom (c.val i) := by
    funext j
    apply Units.ext
    simp [c]
  rw [hs]
  exact (periodMap_map v _ f.toRingHom).symm

/-- Pulling back a localized period monomial evaluates its signed inverse
character in the localized center ring. -/
@[simp] theorem periodPullback_single (x : L) :
    periodPullback k v d roots (algebraMap (AddMonoidAlgebra k L) P
      (AddMonoidAlgebra.single x 1)) =
      algebraMap (AddMonoidAlgebra k (ι → ℤ)) C (periodMap v (centers k ι) (ofAdd x)) := by
  let i := algebraMap (AddMonoidAlgebra k (ι → ℤ)) C
  have hc : (centerPointsEquiv k v d roots (AlgHom.id k C)).val =
      fun j ↦ Units.map i (centers k ι j) := by
    funext j
    apply Units.ext
    simp [i]
  have h := periodPointsEquiv_comp_periodPullback k v d roots (AlgHom.id k C)
  rw [AlgHom.id_comp, hc, periodMap_map] at h
  rw [← val_periodPointsEquiv, h]
  rfl

/-- Two admissible tuples lie over the same base point exactly when their periods agree. -/
theorem comp_periodPullback_eq_iff (x y : C →ₐ[k] A) :
    x.comp (periodPullback k v d roots) = y.comp (periodPullback k v d roots) ↔
      periodMap v (centerPointsEquiv k v d roots x).val =
        periodMap v (centerPointsEquiv k v d roots y).val := by
  rw [← (periodPointsEquiv k d roots).injective.eq_iff, Subtype.ext_iff,
    periodPointsEquiv_comp_periodPullback, periodPointsEquiv_comp_periodPullback]

/-- Every admissible period has a lift to centers, functorially in the test algebra. -/
theorem exists_section_periodPullback [Module.IsTorsionFree ℤ (V).range] :
    ∃ σ : C →ₐ[k] P, σ.comp (periodPullback k v d roots) = AlgHom.id k P := by
  let a := periodPointsEquiv k d roots (AlgHom.id k P)
  obtain ⟨s, hs⟩ := periodMap_surjective v a.val
  let c : {t : ι → Pˣ // Admissible d roots (periodMap v t)} :=
    ⟨s, by rw [hs]; exact a.property⟩
  refine ⟨(centerPointsEquiv k v d roots).symm c, ?_⟩
  apply (periodPointsEquiv k d roots).injective
  apply Subtype.ext
  rw [periodPointsEquiv_comp_periodPullback, Equiv.apply_symm_apply]
  exact hs

end Centers

end Period
end QPainleve.CharacterTorus
