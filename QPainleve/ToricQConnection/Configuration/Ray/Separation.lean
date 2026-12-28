/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Ray.Evaluation
public import QPainleve.ToricQConnection.Configuration.Relaxation

/-! # Same-ray exclusions in the normalized coordinates of the flags

The relative coefficients are global functions, even if the torsor has
no global section. One can test disjointness of all translates directly
on these functions.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open TauCeti DiagonalizableGroup QPainleve.CharacterTorus.Period
open CategoryTheory.Sheaf.MulActionSheaf GrothendieckTopology

open QPainleve.Toric

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    {U : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U)

local notation "E" => rayEvaluation k o v d roots A
local notation "q" => normalPeriod k o v d roots A

/-- Excluding the differences of labels on a common ray amounts to
separating their relative coefficients from all powers of the normal period. -/
theorem admissible_sameRay_iff_relativeUnit :
    Admissible d (sameRayRoots v) (periods k o v d roots A) ↔
      ∀ i j, i ≠ j → ∀ h : v j = v i, ∀ n : ℤ,
        IsUnit ((↑(relativeUnit (E (v i) i rfl) (E (v i) j h)) : Γ(U.left, ⊤)) - ↑(q ^ n)) := by
  classical
  rw [admissible_iff_isUnit_sub]
  constructor
  · intro H i j hij h n
    rw [rayEvaluation_ratio_eq_period]
    exact H.2 _ ((mem_sameRayRoots_iff v _).mpr ⟨i, j, hij, h.symm, rfl⟩) n
  · intro H
    refine ⟨(admissible_iff_isUnit_sub.mp (periods_admissible k o v d roots A)).1, ?_⟩
    intro x hx n
    obtain ⟨i, j, hij, h, hval⟩ := (mem_sameRayRoots_iff v x).mp hx
    have hu := H i j hij h.symm n
    rw [rayEvaluation_ratio_eq_period] at hu
    have hk : Pi.single i 1 - Pi.single j 1 ∈ (Fintype.linearCombination ℤ v).ker :=
      hval ▸ x.property
    rw [show x = ⟨_, hk⟩ from Subtype.ext hval]
    exact hu

/-- The extra exclusions are exactly disjointness of all the translated
normalized values in each ray, computed with any reference label.
In particular the test does not quantify over local origins. -/
theorem admissible_sameRay_iff_translated_relativeUnit :
    Admissible d (sameRayRoots v) (periods k o v d roots A) ↔
      ∀ (w : N) (a i j : I) (ha : v a = w) (hi : v i = w) (hj : v j = w)
        (m n : ℤ), (i, m) ≠ (j, n) →
        IsUnit ((↑(relativeUnit (E w a ha) (E w i hi) * q ^ m) : Γ(U.left, ⊤)) -
          ↑(relativeUnit (E w a ha) (E w j hj) * q ^ n)) := by
  constructor
  · intro H w a i j ha hi hj m n hne
    let B := {l : I // v l = w}
    let t : B → Γ(U.left, ⊤)ˣ := fun l ↦ relativeUnit (E w a ha) (E w l.val l.property)
    have hs : SameRaySeparated (fun _ : B ↦ w) t q := by
      apply sameRaySeparated_of_isUnit_div _ _ _ (admissible_iff_isUnit_sub.mp H).1
      intro b c hbc _ z
      have hb := b.property
      have hc := c.property
      have ht := (admissible_sameRay_iff_relativeUnit k o v d roots A).mp H
        b.val c.val (fun he ↦ hbc (Subtype.ext he)) (hc.trans hb.symm) z
      dsimp only [t]
      rw [div_eq_mul_inv, relativeUnit_inv, mul_comm, relativeUnit_mul]
      classical
      rw [rayEvaluation_ratio_eq_period] at ht ⊢
      exact ht
    apply (sameRaySeparated_iff _ _ _).mp hs ⟨i, hi⟩ ⟨j, hj⟩ rfl m n
    exact fun h ↦ hne (congrArg (fun p : B × ℤ ↦ (p.1.val, p.2)) h)
  · intro H
    apply (admissible_sameRay_iff_relativeUnit k o v d roots A).mpr
    intro i j hij h n
    simpa only [relativeUnit_self, one_mul, zpow_zero, mul_one] using
      H (v i) i j i rfl h rfl 0 n (fun he ↦ hij (Prod.mk.inj he).1.symm)

/-- The same translated-coefficient test describes the essential image of weakening. -/
theorem essImage_sameRay_iff_relativeUnit (hr : roots ⊆ sameRayRoots v) :
    (weaken k o v d hr U).essImage A ↔
      ∀ (w : N) (a i j : I) (ha : v a = w) (hi : v i = w) (hj : v j = w)
        (m n : ℤ), (i, m) ≠ (j, n) →
        IsUnit ((↑(relativeUnit (E w a ha) (E w i hi) * q ^ m) : Γ(U.left, ⊤)) -
          ↑(relativeUnit (E w a ha) (E w j hj) * q ^ n)) := by
  rw [essImage_weaken_iff, admissible_sameRay_iff_translated_relativeUnit]

end QPainleve.ToricQConnection.configurationStack
