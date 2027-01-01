/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import QPainleve.Algebra.Module.Submodule.Modification.Section

/-! # Lifting coefficient submodules along a regular section -/

public section

open Submodule

variable {R A K M : Type*} [CommRing R] [CommRing A] [CommRing K] [Algebra R A] [Algebra A K]
    [AddCommGroup M] [Module R M] [Module A M] [Module K M]
    [IsScalarTower R A M] [IsScalarTower A K M]

namespace TauCeti.ProjectiveLattice

/-- A projective quotient of the special fiber cuts out a unique projective
lattice with the prescribed underlying coefficient submodule. -/
theorem existsUnique_restrictScalars_eq_of_smul_le (L : ProjectiveLattice A K M)
    {s : A} (hr : IsLeftRegular s)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {s})).comp (algebraMap R A)))
    (hK : IsUnit (algebraMap A K s)) {W : Submodule R M}
    (h : W ≤ L.toSubmodule.restrictScalars R)
    (hx : ∀ x ∈ L, s • x ∈ W)
    [Module.Projective R ((L.toSubmodule.restrictScalars R).Subquotient W)] :
    ∃! N : ProjectiveLattice A K M, N.toSubmodule.restrictScalars R = W := by
  let P : Submodule A M :=
    { W.toAddSubmonoid with
      smul_mem' := by
        intro f x hw
        change f • x ∈ W
        obtain ⟨b, hb⟩ := hs (Ideal.Quotient.mk _ f)
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
          (Ideal.Quotient.eq.mp (show Ideal.Quotient.mk (Ideal.span {s}) f =
            Ideal.Quotient.mk _ (algebraMap R A b) from hb.symm))
        rw [sub_eq_iff_eq_add.mp hc, add_smul, mul_smul, IsScalarTower.algebraMap_smul]
        exact W.add_mem (hx _ (L.toSubmodule.smul_mem _ (h hw))) (W.smul_mem _ hw) }
  let e : (L.toSubmodule.restrictScalars R).Subquotient W ≃ₗ[R] L.toSubmodule.Subquotient P :=
    Quotient.restrictScalarsEquiv R (P.comap L.toSubmodule.subtype)
  have : Module.Projective R (L.toSubmodule.Subquotient P) := Module.Projective.of_equiv e
  have ht (x : M) (hx' : x ∈ L.toSubmodule) : s ^ 1 • x ∈ P := by
    rw [pow_one]
    exact hx _ hx'
  obtain ⟨hf, hp⟩ := finite_projective_of_le_section (N := P) (L := L.toSubmodule)
    h hr hs (fun x hx' ↦ ⟨1, ht x hx'⟩)
  have hm : IsModificationAlong (Ideal.span {s}) L.toSubmodule P :=
    isModificationAlong_span_singleton_iff.mpr
      ⟨1, ht, fun x hx' ↦ L.toSubmodule.smul_mem _ (h hx')⟩
  have hi : (Ideal.span {s}).map (algebraMap A K) = ⊤ := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact hK
  have hp' := hm.span_image_eq hi (LinearMap.id : M →ₗ[A] M)
  simp only [LinearMap.id_coe, Set.image_id, L.span_eq_top] at hp'
  exact ⟨⟨P, Module.Finite.iff_fg.mp hf, hp, hp'.symm⟩, rfl, fun _ hN ↦
    toSubmodule_injective (restrictScalars_injective R _ _ hN)⟩

end TauCeti.ProjectiveLattice
