/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import QPainleve.RingTheory.AdicCompletion.Coefficients
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.GroupTheory.Perm.Basic

/-!
# Completion of coefficient-linear maps

A map need only be linear over the common coefficient ring and preserve
the powers of the ideals of definition. In particular a change of
parameter by a unit is allowed.
-/

public noncomputable section

open Submodule

open AdicCompletion

variable {R S T M N : Type*} [Semiring R] [CommRing S] [CommRing T]
    [SMul R S] [SMul R T]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]
    {I : Ideal S} {J : Ideal T} (f : M →ₗ[R] N)
    (hf : ∀ n : ℕ, ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x ∈ (J ^ n • ⊤ : Submodule T N))

namespace LinearMap

local notation "red(" n ")" => LinearMap.comp
  (LinearMap.restrictScalars R (Submodule.mkQ (J ^ n • ⊤ : Submodule T N))) f

omit [SMul R S] [IsScalarTower R S M] in
include hf in
private theorem reduce_eq_zero (n : ℕ) :
    ∀ x ∈ (I ^ n • ⊤ : Submodule S M), red(n) x = 0 :=
  fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hf n x hx)

/-- Extend a filtration-preserving linear map by reducing at the
requested precision. -/
def mapFiltered
    (hf : ∀ n : ℕ, ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x ∈ (J ^ n • ⊤ : Submodule T N)) :
    AdicCompletion I M →ₗ[R] AdicCompletion J N := by
  let g := LinearMap.pi fun n ↦ coefficient red(n) n (reduce_eq_zero f hf n)
  refine g.codRestrict ((AdicCompletion.submodule J N).restrictScalars R) fun x ↦ ?_
  intro m n h
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  dsimp only [g, pi_apply]
  rw [coefficient_eq_of_eval_eq (reduce_eq_zero f hf n) le_rfl hy.symm,
    coefficient_eq_of_eval_eq (reduce_eq_zero f hf m) h hy.symm]
  rfl

@[simp] theorem mapFiltered_of (x : M) :
    mapFiltered f hf (of I M x) = of J N (f x) := by
  exact AdicCompletion.ext fun n ↦ coefficient_of red(n) n (reduce_eq_zero f hf n) x

/-- At every precision the extended map is computed on any representative. -/
theorem val_mapFiltered_of_eq {n : ℕ} {x : AdicCompletion I M} {y : M}
    (hy : x.val n = Submodule.Quotient.mk y) :
    (mapFiltered f hf x).val n = Submodule.Quotient.mk (f y) :=
  coefficient_eq_of_eval_eq (f := red(n)) (reduce_eq_zero f hf n) le_rfl hy

theorem val_mapFiltered_eq_of_eq {n : ℕ} {x y : AdicCompletion I M} (h : x.val n = y.val n) :
    (mapFiltered f hf x).val n = (mapFiltered f hf y).val n := by
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
  rw [val_mapFiltered_of_eq f hf (h.trans hz.symm), val_mapFiltered_of_eq f hf hz.symm]

section

variable {U P : Type*} [CommRing U] [SMul R U] [AddCommGroup P] [Module R P] [Module U P]
    [IsScalarTower R U P] {K : Ideal U}

@[simp] theorem mapFiltered_id :
    mapFiltered (LinearMap.id : M →ₗ[R] M) (I := I) (J := I) (fun _ _ h ↦ h) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply AdicCompletion.ext_of_val_mk x
  intro n y hy
  rw [val_mapFiltered_of_eq _ _ hy, id_apply, id_apply, hy]

/-- Completing filtered maps preserves composition as a linear map. -/
theorem mapFiltered_comp (g : N →ₗ[R] P)
    (hg : ∀ n : ℕ, ∀ x ∈ (J ^ n • ⊤ : Submodule T N), g x ∈ (K ^ n • ⊤ : Submodule U P)) :
    (g.mapFiltered hg).comp (f.mapFiltered hf) =
      mapFiltered (g.comp f) (fun n y hy ↦ hg n _ (hf n y hy)) := by
  apply LinearMap.ext
  intro x
  refine congrFun (AdicCompletion.ext_of_val_eq
    (g := fun y ↦ mapFiltered g hg (mapFiltered f hf y))
    (h := mapFiltered (g.comp f) (fun n y hy ↦ hg n _ (hf n y hy)))
    (fun _ _ _ h ↦ val_mapFiltered_eq_of_eq g hg (val_mapFiltered_eq_of_eq f hf h))
    (fun _ _ _ ↦ val_mapFiltered_eq_of_eq _ _) ?_) x
  intro y
  simp

theorem mapFiltered_comp_apply (g : N →ₗ[R] P)
    (hg : ∀ n : ℕ, ∀ x ∈ (J ^ n • ⊤ : Submodule T N), g x ∈ (K ^ n • ⊤ : Submodule U P))
    (x : AdicCompletion I M) :
    mapFiltered g hg (mapFiltered f hf x) =
      mapFiltered (g.comp f) (fun n y hy ↦ hg n _ (hf n y hy)) x :=
  LinearMap.congr_fun (mapFiltered_comp f hf g hg) x

/-- A filtered left inverse remains a left inverse after completion. -/
theorem mapFiltered_leftInverse (g : N →ₗ[R] M)
    (hg : ∀ n : ℕ, ∀ x ∈ (J ^ n • ⊤ : Submodule T N), g x ∈ (I ^ n • ⊤ : Submodule S M))
    (h : g.comp f = LinearMap.id) :
    Function.LeftInverse (g.mapFiltered hg) (f.mapFiltered hf) := by
  intro x
  rw [mapFiltered_comp_apply]
  simp only [h, mapFiltered_id, id_apply]

/-- Comparison with the ordinary completion functor when the map is
linear over the adic ring itself. -/
theorem mapFiltered_restrictScalars [Module S N] [IsScalarTower R S N] (g : M →ₗ[S] N)
    (x : AdicCompletion I M) :
    mapFiltered (g.restrictScalars R) (I := I) (J := I)
      (fun n _ hx ↦ smul_top_le_comap_smul_top (I ^ n) g hx) x = AdicCompletion.map I g x := by
  refine congrFun (AdicCompletion.ext_of_val_eq
    (g := mapFiltered (g.restrictScalars R) (I := I) (J := I)
      (fun n _ hx ↦ smul_top_le_comap_smul_top (I ^ n) g hx))
    (h := AdicCompletion.map I g) (fun _ _ _ ↦ val_mapFiltered_eq_of_eq _ _) ?_ ?_) x
  · intro n u v huv
    rw [map_val_apply, map_val_apply, huv]
  · intro y
    erw [mapFiltered_of, restrictScalars_apply, map_of]

end

section Relations

variable {c : R} {J : Ideal S} {f g : Module.End R M}
    (hf : ∀ n : ℕ, ∀ x ∈ (J ^ n • ⊤ : Submodule S M), f x ∈ (J ^ n • ⊤ : Submodule S M))
    (hg : ∀ n : ℕ, ∀ x ∈ (J ^ n • ⊤ : Submodule S M), g x ∈ (J ^ n • ⊤ : Submodule S M))

/-- The commutation factor is unchanged by completion. -/
theorem mapFiltered_comp_apply_eq_smul (h : ∀ x, f (g x) = c • g (f x))
    (x : AdicCompletion J M) :
    mapFiltered f hf (mapFiltered g hg x) = c • mapFiltered g hg (mapFiltered f hf x) := by
  refine congrFun (AdicCompletion.ext_of_val_eq
    (g := fun y ↦ mapFiltered f hf (mapFiltered g hg y))
    (h := fun y ↦ c • mapFiltered g hg (mapFiltered f hf y))
    (fun _ _ _ e ↦ val_mapFiltered_eq_of_eq f hf (val_mapFiltered_eq_of_eq g hg e)) ?_ ?_) x
  · intro n u v huv
    rw [val_smul_apply, val_smul_apply, val_mapFiltered_eq_of_eq g hg
      (val_mapFiltered_eq_of_eq f hf huv)]
  · intro y
    simp only [mapFiltered_of, h]
    exact (of J M).map_smul_of_tower c _

/-- Completing a filtered endomorphism commutes with its natural powers. -/
theorem mapFiltered_pow (m : ℕ) :
    mapFiltered f hf ^ m = mapFiltered (f ^ m) (I := J) (J := J) (by
      intro n x hx
      rw [FunLike.coe_pow_eq_iterate]
      have hm : Set.MapsTo f (J ^ n • ⊤ : Submodule S M) (J ^ n • ⊤ : Submodule S M) :=
        fun {y} ↦ hf n y
      exact hm.iterate m hx) := by
  induction m with
  | zero => exact (mapFiltered_id (R := R) (I := J) (M := M)).symm
  | succ m ih =>
    rw [pow_succ, ih]
    refine LinearMap.ext ?_
    intro x
    rw [mul_apply_eq_comp, mapFiltered_comp_apply]
    simp only [pow_succ]
    rfl

theorem val_mapFiltered_pow_of_eq (m : ℕ) {n : ℕ} {x : AdicCompletion J M} {y : M}
    (hy : x.val n = Submodule.Quotient.mk y) :
    ((mapFiltered f hf ^ m) x).val n = Submodule.Quotient.mk ((f ^ m) y) := by
  rw [mapFiltered_pow, val_mapFiltered_of_eq _ _ hy]

@[simp] theorem mapFiltered_pow_of (m : ℕ) (x : M) :
    (mapFiltered f hf ^ m) (of J M x) = of J M ((f ^ m) x) := by
  rw [mapFiltered_pow, mapFiltered_of]

end Relations

end LinearMap

open LinearMap

namespace LinearEquiv

/-- A filtered equivalence with filtered inverse extends in both directions. -/
def equivFiltered (e : M ≃ₗ[R] N)
    (h : ∀ (n : ℕ) x, e x ∈ (J ^ n • ⊤ : Submodule T N) ↔ x ∈ (I ^ n • ⊤ : Submodule S M)) :
    AdicCompletion I M ≃ₗ[R] AdicCompletion J N where
  __ := mapFiltered e.toLinearMap (I := I) (J := J) (fun n x ↦ (h n x).mpr)
  invFun := mapFiltered e.symm.toLinearMap (I := J) (J := I)
    fun n x hx ↦ (h n (e.symm x)).mp (by rwa [e.apply_symm_apply])
  left_inv := mapFiltered_leftInverse _ _ _ _ e.symm_comp
  right_inv := mapFiltered_leftInverse _ _ _ _ e.comp_symm

variable (e : M ≃ₗ[R] N)
    (h : ∀ (n : ℕ) x, e x ∈ (J ^ n • ⊤ : Submodule T N) ↔ x ∈ (I ^ n • ⊤ : Submodule S M))

theorem equivFiltered_apply (x : AdicCompletion I M) :
    equivFiltered e h x =
      mapFiltered e.toLinearMap (I := I) (J := J) (fun n y ↦ (h n y).mpr) x := by rfl

theorem equivFiltered_symm_apply (x : AdicCompletion J N) :
    (equivFiltered e h).symm x = mapFiltered e.symm.toLinearMap (I := J) (J := I)
      (fun n y hy ↦ (h n (e.symm y)).mp (by rwa [e.apply_symm_apply])) x := by rfl

@[simp] theorem equivFiltered_of (x : M) :
    equivFiltered e h (of I M x) = of J N (e x) := by
  rw [equivFiltered_apply, mapFiltered_of, LinearEquiv.coe_toLinearMap]

@[simp] theorem equivFiltered_symm_of (x : N) :
    (equivFiltered e h).symm (of J N x) = of I M (e.symm x) := by
  rw [equivFiltered_symm_apply, mapFiltered_of, LinearEquiv.coe_toLinearMap]

theorem equivFiltered_symm :
    (equivFiltered e h).symm = equivFiltered e.symm (I := J) (J := I)
      (fun n y ↦ by simpa only [e.apply_symm_apply] using (h n (e.symm y)).symm) := by
  ext x
  rw [equivFiltered_symm_apply, equivFiltered_apply]

variable {e : M ≃ₗ[R] M}
    (h : ∀ (n : ℕ) x, e x ∈ (I ^ n • ⊤ : Submodule S M) ↔ x ∈ (I ^ n • ⊤ : Submodule S M))

/-- Completing a filtered automorphism commutes with all integer powers. -/
theorem equivFiltered_zpow (k : ℤ) :
    equivFiltered e h ^ k = equivFiltered (e ^ k) (I := I) (J := I) (by
      intro n x
      have he := Equiv.Perm.zpow_apply_iff_of_apply_iff
        (MulAction.toPermHom (M ≃ₗ[R] M) M e)
        (P := fun y ↦ y ∈ (I ^ n • ⊤ : Submodule S M)) (h n) k x
      rw [← map_zpow] at he
      exact he) := by
  induction k using Int.induction_on with
  | zero =>
    simp only [zpow_zero]
    apply LinearEquiv.ext
    intro x
    rw [equivFiltered_apply]
    exact (LinearMap.congr_fun (mapFiltered_id (I := I) (R := R) (M := M)) x).symm
  | succ k ih =>
    simp only [zpow_add, zpow_one, ih]
    apply LinearEquiv.ext
    intro x
    rw [mul_apply_eq_comp, equivFiltered_apply, equivFiltered_apply, mapFiltered_comp_apply,
      equivFiltered_apply]
    rfl
  | pred k ih =>
    simp only [zpow_sub, zpow_one, ih]
    apply LinearEquiv.ext
    intro x
    rw [mul_apply_eq_comp, equivFiltered_apply, LinearEquiv.coe_inv, equivFiltered_symm,
      equivFiltered_apply, mapFiltered_comp_apply, equivFiltered_apply]
    rfl

/-- All integer iterates of a filtered automorphism descend at the same precision. -/
theorem val_equivFiltered_zpow_of_eq (k : ℤ) {n : ℕ} {x : AdicCompletion I M} {y : M}
    (hy : x.val n = Submodule.Quotient.mk y) :
    ((equivFiltered e h ^ k) x).val n = Submodule.Quotient.mk ((e ^ k) y) := by
  rw [equivFiltered_zpow, equivFiltered_apply, val_mapFiltered_of_eq _ _ hy, coe_toLinearMap]

@[simp] theorem equivFiltered_zpow_of (k : ℤ) (x : M) :
    (equivFiltered e h ^ k) (of I M x) = of I M ((e ^ k) x) := by
  rw [equivFiltered_zpow, equivFiltered_of]

end LinearEquiv
