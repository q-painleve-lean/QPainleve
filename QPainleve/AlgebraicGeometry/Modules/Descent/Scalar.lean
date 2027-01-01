/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Scalar
import QPainleve.Algebra.Category.CommAlgCat.Descent.Units
import QPainleve.CategoryTheory.Linear.MapScalar
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-! # Descent of proportionality by a unique unit -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules} {f g : M ⟶ N}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {Y Z : Scheme.{u}} [Y.Over (Spec (.of A))] [Z.Over (Spec (.of B))]
    {p : Y ⟶ X} {q : Z ⟶ X}

/-- A scalar relation over a base change pulls back along an algebra map.
The second test scheme only needs a commutative square. -/
theorem smul_pullback_map_eq_of_isPullback
    (hp : IsPullback p (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (hq : q ≫ X ↘ Spec (.of R) =
      Z ↘ Spec (.of B) ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (φ : A →ₐ[R] B) {a : A} (h : a • (pullback p).map f = (pullback p).map g) :
    φ a • (pullback q).map f = (pullback q).map g := by
  let k := Z ↘ Spec (.of B) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
  have he : q ≫ X ↘ Spec (.of R) = k ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [hq]
    simp only [k, Category.assoc, ← Spec.map_comp]
    congr 3
    ext x
    exact (φ.commutes x).symm
  let i := hp.lift q k he
  have hi : i ≫ Y ↘ Spec (.of A) = k := hp.lift_snd _ _ _
  have hc : i ≫ p = q := hp.lift_fst _ _ _
  let e := pullbackComp i p ≪≫ pullbackCongr hc
  have H := congrArg (pullback i).map h
  rw [pullback_map_smul_of_comp_eq (φ := φ.toRingHom) hi] at H
  exact (Functor.smul_map_eq_map_iff_of_iso e (φ a) f g).mp H

end

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules} {f g : M ⟶ N}
    (Y : ∀ (T : Type u) [CommRing T] [Algebra R T], Scheme.{u})
    [∀ (T : Type u) [CommRing T] [Algebra R T], (Y T).Over (Spec (.of T))]
    (p : ∀ (T : Type u) [CommRing T] [Algebra R T], Y T ⟶ X)
    (hp : ∀ (T : Type u) [CommRing T] [Algebra R T],
      IsPullback (p T) (Y T ↘ Spec (.of T)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R T))))

include hp

/-- Given a local unit identifying two morphisms on each member of
a finite affine fpqc cover, uniqueness on all further test algebras makes the
units agree on overlaps. Their common descent identifies the morphisms. -/
theorem existsUnique_units_smul_eq_of_faithfullyFlat_pi {ι : Type*} [Finite ι] (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Module.FaithfullyFlat R (∀ i, A i)]
    (hex : ∀ i, ∃ a : (A i)ˣ, (a : A i) • (pullback (p (A i))).map f = (pullback (p (A i))).map g)
    (huniq : ∀ i (T : Type u) [CommRing T] [Algebra R T] (_ : A i →ₐ[R] T) (a b : Tˣ),
      (a : T) • (pullback (p T)).map f = (pullback (p T)).map g →
      (b : T) • (pullback (p T)).map f = (pullback (p T)).map g → a = b) :
    ∃! c : Rˣ, (c : R) • f = g := by
  choose a ha using hex
  obtain ⟨c, hc, hu⟩ := TauCeti.CommAlgCat.existsUnique_unitsMap_eq_of_compatible A a
    fun i j T _ _ φ ψ ↦ huniq i T φ _ _
      (smul_pullback_map_eq_of_isPullback (hp _) (hp T).w φ (ha i))
      (smul_pullback_map_eq_of_isPullback (hp _) (hp T).w ψ (ha j))
  refine ⟨c, ?_, fun d hd ↦ hu d fun i ↦ ?_⟩
  · have H := (TauCeti.faithfullyFlat_pi_iff fun i ↦ algebraMap R (A i)).mp
      (RingHom.faithfullyFlat_algebraMap_iff.mpr
        (inferInstance : Module.FaithfullyFlat R (∀ i, A i)))
    have (i : ι) : Flat (p (A i)) := MorphismProperty.of_isPullback (hp (A i)).flip
      (Flat.SpecMap_iff.mpr (H.1 i))
    have hc' (x : X) : ∃ i, x ∈ Set.range (p (A i)) := by
      obtain ⟨i, y, hy⟩ := H.2 ((X ↘ Spec (.of R)) x)
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (hp (A i)) x y hy.symm
      exact ⟨i, z, hz⟩
    refine (jointlyFaithful_pullback_of_flat (fun i ↦ p (A i)) hc').map_injective fun i ↦ ?_
    rw [pullback_map_smul_of_comp_eq (hp (A i)).w,
      show algebraMap R (A i) (c : R) = (a i : A i) from congrArg Units.val (hc i), ha]
  · refine huniq i _ (AlgHom.id R (A i)) _ _ ?_ (ha i)
    change algebraMap R (A i) (d : R) • _ = _
    rw [← pullback_map_smul_of_comp_eq (hp (A i)).w, hd]

end AlgebraicGeometry.Scheme.Modules
