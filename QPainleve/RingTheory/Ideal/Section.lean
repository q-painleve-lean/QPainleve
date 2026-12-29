/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# Ideals of sections in coordinates determining algebra maps

Coordinates on a torus determine algebra maps although they generally
do not generate the Laurent ring as an algebra. The point equations
on any such set of coordinates suffice to cut out a section.
-/

public section

universe u

namespace AlgHom

/-- A set of coordinates detecting equality of algebra maps also detects
the kernel ideal of an augmentation. -/
theorem ker_eq_span_of_ext {R : Type*} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]
    (p : S →ₐ[R] R) {s : Set S}
    (hs : ∀ {T : Type u} [CommRing T] [Algebra R T] (f g : S →ₐ[R] T),
      (∀ a ∈ s, f a = g a) → f = g) :
    RingHom.ker (p : S →+* R) =
      Ideal.span ((fun a ↦ a - algebraMap R S (p a)) '' s) := by
  let I := Ideal.span ((fun a ↦ a - algebraMap R S (p a)) '' s)
  let π := Ideal.Quotient.mkₐ R I
  have he : π = π.comp ((Algebra.ofId R S).comp p) :=
    hs _ _ fun a ha ↦ Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨a, ha, rfl⟩)
  apply le_antisymm
  · intro a ha
    have hz : p a = 0 := ha
    have h := DFunLike.congr_fun he a
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π a = 0
    rw [h, AlgHom.comp_apply, AlgHom.comp_apply, hz, map_zero, map_zero]
  · rw [Ideal.span_le, Set.image_subset_iff]
    exact fun a _ ↦ p.sub_algebraMap_apply_mem_ker a

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

/-- Pulling a section ideal back along an arbitrary point gives the ideal
of differences on any generating set. There are no finiteness conditions
on the algebra or the chosen generators. -/
theorem map_ker_eq_span_sub (φ : A →ₐ[R] R) (ψ : A →ₐ[R] B)
    {s : Set A} (hs : Algebra.adjoin R s = ⊤) :
    (RingHom.ker (φ : A →+* R)).map ψ.toRingHom =
      Ideal.span ((fun x ↦ ψ x - algebraMap R B (φ x)) '' s) := by
  rw [φ.ker_eq_span_of_ext (fun _ _ h ↦ AlgHom.ext_of_adjoin_eq_top hs h),
    Ideal.map_span, Set.image_image]
  simp

end AlgHom
