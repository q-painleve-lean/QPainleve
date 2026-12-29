/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.DeterminantDivisor

/-!
# Determinant divisor of a bundle presentation

A bundle map that is generically invertible presents a torsion sheaf.
Its determinant divisor, defined by indices of lattices in the generic
fibre, is exactly the torsion divisor of the cokernel.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} [IsIntegral X] {E F : FiniteLocallyFreeSheaf X}
  (f : E ⟶ F)

/-- A generically surjective bundle map has torsion cokernel. -/
theorem genericPoint_notMem_stalkSupport_cokernel
    (hf : Function.Surjective ((genericFiber X).map f).hom) :
    genericPoint X ∉ (cokernel f.hom).stalkSupport := by
  rw [mem_stalkSupport, not_nontrivial_iff_subsingleton]
  apply f.hom.subsingleton_stalk_cokernel_of_surjective_stalkₗ
  have hs : Function.Surjective
      (((genericFiber X).map f).hom.hom ∘ₗ E.genericStalkEquiv.toLinearMap) :=
    hf.comp E.genericStalkEquiv.surjective
  rw [genericStalkEquiv_naturality, ← Scheme.Modules.Hom.stalkₗ_eq_stalkMapCommRing] at hs
  exact Function.Surjective.of_comp_left hs F.genericStalkEquiv.injective

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- At every point the colength of the image lattice is the length of
the cokernel stalk, including when both lengths are infinite. -/
theorem length_stalk_cokernel_eq_length_quotient_localLattice (x : X) :
    Module.length (X.presheaf.stalk x) ((cokernel f.hom).presheaf.stalk x) =
      Module.length (X.stalkSubring x) (F.localLattice x ⧸
        ((E.localLattice x).map
          (((genericFiber X).map f).hom.hom.restrictScalars (X.stalkSubring x))).comap
            (F.localLattice x).subtype) := by
  rw [← (f.hom.cokernelStalkLinearEquiv x).length_eq, F.localLattice_def]
  let e := (F.stalkToGenericFiber x).rangeRestrict
  let P := LinearMap.range (f.hom.stalkₗ x)
  let Q := ((E.localLattice x).map
    (((genericFiber X).map f).hom.hom.restrictScalars (X.stalkSubring x))).comap
      (F.stalkToGenericFiber x).range.subtype
  have heq : P = Q.comap e := by
    have hn : (((genericFiber X).map f).hom.hom.restrictScalars (X.stalkSubring x)).comp
        (E.stalkToGenericFiber x) = (F.stalkToGenericFiber x).comp (f.hom.stalkₗ x) :=
      LinearMap.ext fun v ↦ (stalkToGenericFiber_naturality f x v).symm
    dsimp only [Q, P]
    rw [← Submodule.comap_comp, E.localLattice_def, ← LinearMap.range_comp, hn,
      LinearMap.range_comp]
    exact (Submodule.comap_map_eq_of_injective (F.stalkToGenericFiber_injective x) _).symm
  -- The stalk and its image lattice have different scalar rings.
  let g := LinearEquiv.ofInjective (F.stalkToGenericFiber x) (F.stalkToGenericFiber_injective x)
  have hmap : P.map g.toLinearMap = Q := by
    rw [heq]
    exact Submodule.map_comap_eq_of_surjective g.surjective Q
  let q := Submodule.Quotient.equiv P Q g hmap
  exact q.toLinearMap.length_eq_of_bijective q.bijective

/-- The determinant divisor of a generically invertible morphism is the
effective Weil divisor of its cokernel. -/
theorem determinantDivisor_eq_torsionDivisor_cokernel [IsNoetherian X]
    [IsIso ((genericFiber X).map f)] :
    determinantDivisor (asIso ((genericFiber X).map f)) =
      (cokernel f.hom).torsionDivisor (genericPoint_notMem_stalkSupport_cokernel f
        ((ModuleCat.epi_iff_surjective _).mp inferInstance)) := by
  apply WeilDivisor.ext
  intro p
  rw [coeff_determinantDivisor_eq_length _ p (fun _ hv ↦ genericFiber_map_mem_localLattice f p hv),
    modifiedLattice_symm, asIso_hom, coeff_torsionDivisor,
    length_stalk_cokernel_eq_length_quotient_localLattice]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
