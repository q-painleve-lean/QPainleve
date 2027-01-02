/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Scalar
import QPainleve.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Units
import QPainleve.AlgebraicGeometry.Modules.Pullback.Fpqc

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

/-- Descend a unique coefficient relating two sheaf maps along a finite
faithfully flat family. The predicate on coefficients must be preserved
by base algebra homomorphisms and descend along the given family. Existence is
local on the cover and uniqueness is tested on its pairwise overlaps. -/
theorem existsUnique_predicate_and_smul_eq_of_faithfullyFlat_pi {ι : Type*} [Finite ι]
    (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Module.FaithfullyFlat R (∀ i, A i)]
    (P : ∀ (T : Type u) [CommRing T] [Algebra R T], T → Prop)
    (hmap : ∀ {B C : Type u} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
      (φ : B →ₐ[R] C) (a : B), P B a → P C (φ a))
    (hdesc : ∀ r : R, (∀ i, P (A i) (algebraMap R (A i) r)) → P R r)
    (hex : ∀ i, ∃ a : A i, P (A i) a ∧
      a • (pullback (p (A i))).map f = (pullback (p (A i))).map g)
    (huniq : ∀ i j (a b : A i ⊗[R] A j),
      P _ a → P _ b →
      a • (pullback (p (A i ⊗[R] A j))).map f = (pullback (p (A i ⊗[R] A j))).map g →
      b • (pullback (p (A i ⊗[R] A j))).map f = (pullback (p (A i ⊗[R] A j))).map g → a = b) :
    ∃! c : R, P R c ∧ c • f = g := by
  choose a hP ha using hex
  have agree (i j : ι) (u : A i)
      (huP : P (A i) u)
      (hu : u • (pullback (p (A i))).map f = (pullback (p (A i))).map g) :
      u ⊗ₜ[R] (1 : A j) = (1 : A i) ⊗ₜ[R] a j :=
    let l : A i →ₐ[R] A i ⊗[R] A j := Algebra.TensorProduct.includeLeft
    let r : A j →ₐ[R] A i ⊗[R] A j := Algebra.TensorProduct.includeRight
    huniq i j (l u) (r (a j)) (hmap l u huP) (hmap r _ (hP j))
      ((hp (A i)).smul_pullback_map_eq (hp _).w l hu)
      ((hp (A j)).smul_pullback_map_eq (hp _).w r (ha j))
  obtain ⟨c, hc, hu⟩ := TauCeti.CommAlgCat.existsUnique_algebraMap_eq_of_compatible A a
    fun i j ↦ agree i j (a i) (hP i) (ha i)
  have hP' : P R c := hdesc c fun i ↦ by rw [hc]; exact hP i
  refine ⟨c, ⟨hP', (hom_ext_iff_of_faithfullyFlat_pi A
    (fun i ↦ Y (A i)) (fun i ↦ p (A i)) (fun i ↦ hp (A i))).mpr fun i ↦ ?_⟩,
    fun d hd ↦ hu d fun i ↦ ?_⟩
  · rw [pullback_map_smul_of_comp_eq (hp (A i)).w, hc, ha]
  · have hd' : algebraMap R (A i) d • (pullback (p (A i))).map f =
        (pullback (p (A i))).map g := by
      rw [← pullback_map_smul_of_comp_eq (hp (A i)).w, hd.2]
    simpa only [LinearMap.mul'_apply, mul_one, one_mul] using
      congrArg (LinearMap.mul' R (A i)) (agree i i (algebraMap R (A i) d)
        (hmap (Algebra.ofId R (A i)) d hd.1) hd')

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
  simpa only [true_and] using existsUnique_predicate_and_smul_eq_of_faithfullyFlat_pi
    (f := f) (g := g)
    Y p hp A (fun _ _ _ _ ↦ True) (fun _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun i ↦ by simpa only [true_and] using hex i) (fun i j a b _ _ ↦ huniq i j a b)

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
  have hdesc (r : R) (h : ∀ i, IsUnit (algebraMap R (A i) r)) : IsUnit r := by
    rw [← isUnit_map_iff (algebraMap R (∀ i, A i)), Pi.isUnit_iff]
    exact h
  obtain ⟨c, ⟨hc, he⟩, hu⟩ := existsUnique_predicate_and_smul_eq_of_faithfullyFlat_pi
    (f := f) (g := g)
    Y p hp A (fun _ _ _ ↦ IsUnit) (fun φ _ h ↦ h.map φ) hdesc
    (fun i ↦ (hex i).elim fun a ha ↦ ⟨a.val, a.isUnit, ha⟩)
    (fun i j a b ha hb h₁ h₂ ↦ congrArg Units.val (huniq i j ha.unit hb.unit h₁ h₂))
  exact ⟨hc.unit, he, fun d hd ↦ Units.ext (hu d.val ⟨d.isUnit, hd⟩)⟩

end AlgebraicGeometry.Scheme.Modules
