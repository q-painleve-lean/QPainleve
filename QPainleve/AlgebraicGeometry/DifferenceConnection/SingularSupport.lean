/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Sections
public import TauCeti.AlgebraicGeometry.DifferenceConnection.SingularSupport

/-! # Detecting the singular support by sections -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    (A : RationalDifferenceConnection σ) {U V : X.Opens} [Nonempty U] [Nonempty V]

/-- Away from the singular support, the forward operator preserves the
local lattices, so `frobeniusSections` is defined. -/
theorem mapsTo_localLattice_of_disjoint {s : Set X} (hd : Disjoint s A.singularSupport)
    (x : X) (hx : x ∈ s) :
    Set.MapsTo A.toFrobeniusModule.obj.frobenius
      (A.bundle.localLattice (σ.hom x)) (A.bundle.localLattice x) :=
  Set.mapsTo_iff_image_subset.mpr ((A.notMem_singularSupport_iff x).mp
    (Set.disjoint_left.mp hd hx)).le

/-- On an invariant affine open, even a set-theoretic surjective shift
on the sections with the prescribed generic values rules out singularities. -/
theorem disjoint_singularSupport_of_semiconj (hU : IsAffineOpen U)
    (hu : σ.hom ''ᵁ U = U) {f : Γ(A.bundle.obj, U) → Γ(A.bundle.obj, U)}
    (hs : Function.Surjective f)
    (he : Function.Semiconj (A.bundle.sectionsToGenericFiber U) f
      A.toFrobeniusModule.obj.frobenius) :
    Disjoint (U : Set X) A.singularSupport := by
  have hi := (image_range_sectionsToGenericFiber_eq_iff σ A.toFrobeniusModule.obj.frobenius
    A.frobenius_bijective.1 hU hu).mp
    (Set.image_eq_iff_surjOn_mapsTo.mpr ⟨he.surjOn_range hs, he.mapsTo_range⟩)
  exact Set.disjoint_left.mpr fun x hx ↦ (A.notMem_singularSupport_iff x).mpr (hi x hx)

variable (h : V ≤ σ.hom ⁻¹ᵁ U)

/-- On matching affine opens the singular support is empty on the
target precisely when the shift lifts to a semilinear bijection of
sections. The lift is unique. -/
theorem existsUnique_bijective_frobeniusSections_iff (hV : IsAffineOpen V)
    (hUV : σ.hom ''ᵁ V = U) :
    (∃! φ : Γ(A.bundle.obj, U) →ₛₗ[(σ.hom.appLE U V
      (by rw [← hUV, Scheme.Hom.preimage_image_eq])).hom] Γ(A.bundle.obj, V),
      Function.Bijective φ ∧ ∀ s, A.bundle.sectionsToGenericFiber V (φ s) =
        A.toFrobeniusModule.obj.frobenius (A.bundle.sectionsToGenericFiber U s)) ↔
      Disjoint (V : Set X) A.singularSupport := by
  rw [existsUnique_bijective_semilinear_sections_iff σ.hom _ _ A.frobenius_bijective.1,
    image_range_sectionsToGenericFiber_eq_iff σ _ A.frobenius_bijective.1 hV hUV]
  simp only [A.notMem_singularSupport_iff, Set.disjoint_left, SetLike.mem_coe]

/-- On any corresponding pair of opens avoiding the singular support
on the target, the shift is a bijection. -/
theorem frobeniusSections_bijective_of_disjoint
    (hs : Set.SurjOn σ.hom V U) (hd : Disjoint (V : Set X) A.singularSupport) :
    Function.Bijective (A.frobeniusSections h (A.mapsTo_localLattice_of_disjoint hd)) :=
  ⟨A.frobeniusSections_injective _ _, A.frobeniusSections_surjective _ _ hs fun x hx ↦
    ((A.notMem_singularSupport_iff x).mp (Set.disjoint_left.mp hd hx)).ge⟩

variable
    (hA : ∀ x ∈ V, Set.MapsTo A.toFrobeniusModule.obj.frobenius
      (A.bundle.localLattice (σ.hom x)) (A.bundle.localLattice x))

/-- On corresponding affine opens, poles of the inverse are the sole
obstruction to surjectivity once the forward operator is regular. -/
theorem frobeniusSections_surjective_iff (hV : IsAffineOpen V)
    (hUV : σ.hom ''ᵁ V = U) :
    Function.Surjective (A.frobeniusSections h hA) ↔ Disjoint (V : Set X) A.singularSupport := by
  rw [← A.existsUnique_bijective_frobeniusSections_iff hV hUV]
  have hu := A.existsUnique_frobeniusSections h hA
  have hf := A.sectionsToGenericFiber_frobeniusSections h hA
  constructor
  · intro hs
    exact ⟨_, ⟨⟨A.frobeniusSections_injective h hA, hs⟩, hf⟩, fun _ hg ↦ hu.unique hg.2 hf⟩
  · rintro ⟨φ, ⟨hb, hφ⟩, -⟩
    rw [hu.unique hf hφ]
    exact hb.2

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
