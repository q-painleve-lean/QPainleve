/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Scalar
import QPainleve.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Units
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Sites.Flat

/-! # Descent of proportionality by a unique scalar or unit -/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules} {f g : M ⟶ N}
    (Y : ∀ (T : Type u) [CommRing T] [Algebra R T], Scheme.{u})
    [∀ (T : Type u) [CommRing T] [Algebra R T], (Y T).Over (Spec (.of T))]
    (p : ∀ (T : Type u) [CommRing T] [Algebra R T], Y T ⟶ X)
    (hp : ∀ (T : Type u) [CommRing T] [Algebra R T],
      IsPullback (p T) (Y T ↘ Spec (.of T)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R T))))

include hp

/-- Equality of two morphisms may be tested after pulling back to a
finite affine fpqc cover of the base. -/
theorem eq_iff_forall_pullback_map_eq_of_faithfullyFlat_pi {ι : Type*} [Finite ι] (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Module.FaithfullyFlat R (∀ i, A i)] :
    f = g ↔ ∀ i, (pullback (p (A i))).map f = (pullback (p (A i))).map g := by
  refine ⟨fun h i ↦ congrArg _ h, fun h ↦ ?_⟩
  have H := (TauCeti.faithfullyFlat_pi_iff_mem_flat_precoverage
      (fun i ↦ CommRingCat.ofHom (algebraMap R (A i)))).mp
    (RingHom.faithfullyFlat_algebraMap_iff.mpr
      (inferInstance : Module.FaithfullyFlat R (∀ i, A i)))
  have stable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] :
      (Scheme.precoverage P).IsStableUnderBaseChange := inferInstance
  have := stable @Flat.{u}
  obtain ⟨hc', hflat⟩ := (Scheme.ofArrows_mem_precoverage_iff (@Flat)).mp
    (Precoverage.mem_coverings_of_isPullback _ H (X ↘ Spec (.of R))
      (fun i ↦ p (A i)) _ (fun i ↦ hp (A i)))
  exact (jointlyFaithful_pullback_of_flat (fun i ↦ p (A i)) hc').map_injective h

/-- Scalars relating the two morphisms on each member of an affine fpqc
cover glue uniquely when the scalar is unique on each pairwise overlap.
No invertibility or finiteness of the modules is required. -/
theorem existsUnique_smul_eq_of_faithfullyFlat_pi {ι : Type*} [Finite ι] (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Module.FaithfullyFlat R (∀ i, A i)]
    (hex : ∀ i, ∃ a : A i, a • (pullback (p (A i))).map f = (pullback (p (A i))).map g)
    (huniq : ∀ i j (a b : A i ⊗[R] A j),
      a • (pullback (p (A i ⊗[R] A j))).map f = (pullback (p (A i ⊗[R] A j))).map g →
      b • (pullback (p (A i ⊗[R] A j))).map f = (pullback (p (A i ⊗[R] A j))).map g → a = b) :
    ∃! c : R, c • f = g := by
  choose a ha using hex
  have agree (i j : ι) (u : A i)
      (hu : u • (pullback (p (A i))).map f = (pullback (p (A i))).map g) :
      u ⊗ₜ[R] (1 : A j) = (1 : A i) ⊗ₜ[R] a j :=
    let l : A i →ₐ[R] A i ⊗[R] A j := Algebra.TensorProduct.includeLeft
    let r : A j →ₐ[R] A i ⊗[R] A j := Algebra.TensorProduct.includeRight
    huniq i j (l u) (r (a j)) ((hp (A i)).smul_pullback_map_eq (hp _).w l hu)
      ((hp (A j)).smul_pullback_map_eq (hp _).w r (ha j))
  obtain ⟨c, hc, hu⟩ := TauCeti.CommAlgCat.existsUnique_algebraMap_eq_of_compatible A a
    fun i j ↦ agree i j (a i) (ha i)
  refine ⟨c, (eq_iff_forall_pullback_map_eq_of_faithfullyFlat_pi Y p hp A).mpr fun i ↦ ?_,
    fun d hd ↦ hu d fun i ↦ ?_⟩
  · rw [pullback_map_smul_of_comp_eq (hp (A i)).w, hc, ha]
  · have hd' : algebraMap R (A i) d • (pullback (p (A i))).map f =
        (pullback (p (A i))).map g := by
      rw [← pullback_map_smul_of_comp_eq (hp (A i)).w, hd]
    simpa only [LinearMap.mul'_apply, mul_one, one_mul] using
      congrArg (LinearMap.mul' R (A i)) (agree i i _ hd')

/-- Given a local unit identifying two morphisms on each member of
a finite affine fpqc cover, uniqueness on the pairwise overlaps makes the
units compatible. Their common descent identifies the morphisms. -/
theorem existsUnique_units_smul_eq_of_faithfullyFlat_pi {ι : Type*} [Finite ι] (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Module.FaithfullyFlat R (∀ i, A i)]
    (hex : ∀ i, ∃ a : (A i)ˣ, (a : A i) • (pullback (p (A i))).map f = (pullback (p (A i))).map g)
    (huniq : ∀ i j (a b : (A i ⊗[R] A j)ˣ),
      (a : A i ⊗[R] A j) • (pullback (p (A i ⊗[R] A j))).map f =
        (pullback (p (A i ⊗[R] A j))).map g →
      (b : A i ⊗[R] A j) • (pullback (p (A i ⊗[R] A j))).map f =
        (pullback (p (A i ⊗[R] A j))).map g → a = b) :
    ∃! c : Rˣ, (c : R) • f = g := by
  choose a ha using hex
  have agree (i j : ι) (u : (A i)ˣ)
      (hu : (u : A i) • (pullback (p (A i))).map f = (pullback (p (A i))).map g) :
      (u : A i) ⊗ₜ[R] (1 : A j) = (1 : A i) ⊗ₜ[R] (a j : A j) := by
    let l : A i →ₐ[R] A i ⊗[R] A j := Algebra.TensorProduct.includeLeft
    let r : A j →ₐ[R] A i ⊗[R] A j := Algebra.TensorProduct.includeRight
    exact congrArg Units.val (huniq i j (u.map l.toRingHom.toMonoidHom)
      ((a j).map r.toRingHom.toMonoidHom)
      ((hp _).smul_pullback_map_eq (hp _).w l hu)
      ((hp _).smul_pullback_map_eq (hp _).w r (ha j)))
  obtain ⟨c, hc, hu⟩ := TauCeti.CommAlgCat.existsUnique_unitsMap_eq_of_compatible A a
    fun i j ↦ agree i j (a i) (ha i)
  refine ⟨c, ?_, fun d hd ↦ hu d fun i ↦ ?_⟩
  · refine (eq_iff_forall_pullback_map_eq_of_faithfullyFlat_pi Y p hp A).mpr fun i ↦ ?_
    rw [pullback_map_smul_of_comp_eq (hp (A i)).w,
      show algebraMap R (A i) (c : R) = (a i : A i) from congrArg Units.val (hc i), ha]
  · have hd' : algebraMap R (A i) (d : R) • (pullback (p (A i))).map f =
        (pullback (p (A i))).map g := by
      rw [← pullback_map_smul_of_comp_eq (hp (A i)).w, hd]
    -- Multiplication retracts both inclusions into the self-overlap.
    apply Units.ext
    simpa only [LinearMap.mul'_apply, mul_one, one_mul] using
      congrArg (LinearMap.mul' R (A i)) (agree i i (d.map (algebraMap R (A i)).toMonoidHom) hd')

end AlgebraicGeometry.Scheme.Modules
