/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.ToricQConnection.Cyclic.Flag.PeriodRank
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Subquotient
import QPainleve.Algebra.Module.LocalizedModule.Bilinear
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Projective
import QPainleve.RingTheory.Pure.Basic

/-!
# A uniform finite jet test for a family of candidate maps

A pole bound for the entire family is obtained before imposing
horizontality. The bound is common to all flag positions. On every
coefficient algebra the induced maps of finite projective jets vanish
exactly when the ordinary tensor inclusion tests hold.
-/

public section

open scoped PowerSeries LaurentSeries Pointwise TensorProduct
open TauCeti Submodule LinearMap

universe u

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R P M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {p : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ} {t : Fin r → R} {d : Fin r → ℕ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M} (D : CyclicEndFlag p F m a t d L)

local notation "X" => (PowerSeries.X : R⟦X⟧)

/-- Moving any number of full periods multiplies each lattice by
the matching power of the local parameter. -/
theorem lattice_add_mul_period (k : ℤ) (n : ℕ) (j : Fin (r + 1)) :
    (D.lattice (k + n * (m : ℤ)) j).toSubmodule = X ^ n • (D.lattice k j).toSubmodule := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, lattice_add_period, ih,
      pow_succ', mul_smul]

/-- A negative translate detects exactly the elements with the given pole bound. -/
theorem mem_lattice_sub_mul_period_iff (k : ℤ) (n : ℕ) (j : Fin (r + 1)) (x : M) :
    x ∈ D.lattice (k - n * (m : ℤ)) j ↔ X ^ n • x ∈ D.lattice k j := by
  have he := D.lattice_add_mul_period (k - n * (m : ℤ)) n j
  rw [sub_add_cancel] at he
  change x ∈ (D.lattice _ j).toSubmodule ↔ _ ∈ (D.lattice k j).toSubmodule
  rw [he, mem_smul_pointwise_iff_exists]
  refine ⟨fun h ↦ ⟨x, h, rfl⟩, ?_⟩
  rintro ⟨y, hy, hyx⟩
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := R⸨X⸩) X).pow n
  rw [← map_pow] at hu
  rw [← IsScalarTower.algebraMap_smul R⸨X⸩ (X ^ n),
    ← IsScalarTower.algebraMap_smul R⸨X⸩ (X ^ n) x, hu.smul_left_cancel] at hyx
  exact hyx ▸ hy

variable [AddCommGroup N] [Module R N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R R⟦X⟧ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {q : Rˣ} {G : N ≃ₗ[R] N} {m' r' : ℕ} {a' : ℤ} {t' : Fin r' → R} {d' : Fin r' → ℕ}
    {K : ProjectiveLattice R⟦X⟧ R⸨X⸩ N} (E : CyclicEndFlag q G m' a' t' d' K)
    [AddCommMonoid P] [Module R P] (b : P →ₗ[R] M →ₗ[R] N)

local notation "stage(" D "," j ")" =>
  Submodule.restrictScalars R (ProjectiveLattice.toSubmodule (stage D j))
local notation "lat(" D "," k "," j ")" =>
  Submodule.restrictScalars R (ProjectiveLattice.toSubmodule (lattice D k j))

/-- One pole bound works for the entire family and all stage pairs. -/
theorem exists_forall_le_comap_lattice_neg_mul_period
    [Module.Finite R b.range] (hb : ∀ p, ∀ c : R⟦X⟧, ∀ x ∈ L, b p (c • x) = c • b p x) :
    ∃ n : ℕ, ∀ j l p, stage(D,j) ≤ lat(E,-(n * (m' : ℤ)),l).comap (b p) ∧
      lat(D,n * (m : ℤ),j) ≤ stage(E,l).comap (b p) := by
  let i := L.toSubmodule.subtype.restrictScalars R
  let g := b.compl₂ i
  have : Module.Finite R g.range := by
    let a : (M →ₗ[R] N) →ₗ[R] L.toSubmodule →ₗ[R] N :=
      (LinearMap.id : (M →ₗ[R] N) →ₗ[R] M →ₗ[R] N).compl₂ i
    change Module.Finite R (a.comp b).range
    rw [range_comp]
    infer_instance
  let V := (E.stage 0).toSubmodule
  let T := Submonoid.powers X
  have := V.isLocalizedModule_subtype_of_span_eq_top T (E.stage 0).span_eq_top
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_forall_isInteger_smul_of_semilinear
    T V.subtype (f := g) (σ := id) (fun u c x ↦ hb u c x x.property)
  refine ⟨n, fun j l u ↦ ?_⟩
  have hj : D.stage j ≤ L := by
    simpa using D.lattice_right_monotone 0 (Fin.le_last j)
  have he (x : M) (hx : x ∈ D.stage j) : X ^ n • b u x ∈ E.stage l := by
    have hh : X ^ n • b u x ∈ V.subtype.range := hn u ⟨x, hj hx⟩
    rw [range_subtype] at hh
    exact (show E.stage 0 ≤ E.stage l by
      simpa using E.lattice_right_monotone 0 (Fin.zero_le l)) hh
  constructor
  · intro x hx
    change b u x ∈ E.lattice (-(n * (m' : ℤ))) l
    simpa only [zero_sub, lattice_zero] using
      (E.mem_lattice_sub_mul_period_iff 0 n l (b u x)).mpr (by simpa using he x hx)
  · intro x hx
    have hl := D.lattice_add_mul_period 0 n j
    rw [zero_add, lattice_zero] at hl
    change x ∈ (D.lattice (n * (m : ℤ)) j).toSubmodule at hx
    rw [hl, mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change b u (X ^ n • y) ∈ E.stage l
    rw [hb u _ y (hj hy)]
    exact he y hy

/-- A family with a common pole bound induces maps between finite
projective jet modules. After arbitrary coefficient extension, their
vanishing detects the inclusion of the original stages. -/
theorem subquotient₂_baseChange₂_apply_eq_zero_iff
    (n : ℕ) (j : Fin (r + 1)) (l : Fin (r' + 1))
    (h : ∀ p, stage(D,j) ≤ lat(E,-(n * (m' : ℤ)),l).comap (b p) ∧
      lat(D,n * (m : ℤ),j) ≤ stage(E,l).comap (b p))
    {S : Type*} [CommRing S] [Algebra R S] (z : S ⊗[R] P) :
    (b.subquotient₂ (fun p ↦ (h p).1)
      (fun p ↦ inf_le_right.trans (h p).2)).baseChange₂ S z = 0 ↔
      (stage(D,j).baseChange S).map (b.baseChange₂ S z) ≤ stage(E,l).baseChange S := by
  let V := (E.lattice (-(n * (m' : ℤ))) l).toSubmodule
  have : Module.Projective R (N ⧸ V) :=
    projective_quotient_restrictScalars (E.lattice _ l).span_eq_top
  have hi : Function.Injective ((V.restrictScalars R).subtype.baseChange S) :=
    (isPure_subtype_restrictScalars_of_flat_quotient V (R := R)).lTensor_injective S
  have hV : stage(E,l) ≤ V.restrictScalars R := by
    change (E.stage l).toSubmodule ≤ V
    rw [← E.lattice_zero]
    exact E.lattice_left_antitone l (neg_nonpos.mpr (by positivity))
  rw [b.subquotient₂_baseChange₂_apply_eq_zero_iff _ _ (by
    rw [ker_eq_bot.mpr hi]
    exact bot_le), inf_eq_right.mpr hV]

/-- A common jet depth for the entire family, with ranks of the two
jet modules and an explicit formula on representatives. Both jets are
taken before any coefficient extension, including for a nonflat test. -/
theorem exists_finite_projective_jet_iff_map_baseChange_le
    [Module.Finite R b.range] (hb : ∀ p, ∀ c : R⟦X⟧, ∀ x ∈ L, b p (c • x) = c • b p x) :
    ∃ n : ℕ, ∀ (j : Fin (r + 1)) (l : Fin (r' + 1)),
      let U := stage(D,j)
      let V := lat(E,-(n * (m' : ℤ)),l)
      let A := U.Subquotient lat(D,n * (m : ℤ),j)
      let B := V.Subquotient stage(E,l)
      Module.Finite R A ∧ Module.Projective R A ∧ Module.Finite R B ∧ Module.Projective R B ∧
      (∀ x : PrimeSpectrum R, Module.rankAtStalk A x = cyclicJetRank d (n * m) j j ∧
        Module.rankAtStalk B x = cyclicJetRank d' (n * m') l l) ∧
      ∃ J : P →ₗ[R] A →ₗ[R] B,
        (∀ p (x : U), ∃ h : b p x ∈ V,
          J p (Submodule.Quotient.mk x) = Submodule.Quotient.mk (⟨b p x, h⟩ : V)) ∧
        ∀ (S : Type u) [CommRing S] [Algebra R S] (z : S ⊗[R] P),
          J.baseChange₂ S z = 0 ↔
            (U.baseChange S).map (b.baseChange₂ S z) ≤ stage(E,l).baseChange S := by
  obtain ⟨n, hn⟩ := D.exists_forall_le_comap_lattice_neg_mul_period E b hb
  refine ⟨n, fun j l ↦ ?_⟩
  have hD := D.finite_projective_rankAtStalk_lattice_subquotient 0 (n * m) j j (fun _ ↦ le_rfl)
  have hE := E.finite_projective_rankAtStalk_lattice_subquotient (-(n * (m' : ℤ))) (n * m')
    l l (fun _ ↦ le_rfl)
  dsimp only at hD hE
  rw [Nat.cast_mul, zero_add, lattice_zero] at hD
  rw [Nat.cast_mul, neg_add_cancel, lattice_zero] at hE
  let J := b.subquotient₂ (fun p ↦ (hn j l p).1) (fun p ↦ inf_le_right.trans (hn j l p).2)
  refine ⟨hD.2.1, hD.2.2.1, hE.2.1, hE.2.2.1,
    fun x ↦ ⟨hD.2.2.2 x, hE.2.2.2 x⟩, J, fun p x ↦ ?_, fun S _ _ z ↦ ?_⟩
  · exact ⟨(hn j l p).1 x.property, b.subquotient₂_mk _ _ p x⟩
  · exact D.subquotient₂_baseChange₂_apply_eq_zero_iff E b n j l (hn j l) z

end QPainleve.ToricQConnection.CyclicEndFlag
