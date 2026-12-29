/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.DeterminantDivisor
import TauCeti.LinearAlgebra.Quotient.Basic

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
  intro v
  obtain ⟨w, hw⟩ := hf (F.genericStalkEquiv v)
  refine ⟨E.genericStalkEquiv.symm w, ?_⟩
  apply F.genericStalkEquiv.injective
  rw [genericStalkEquiv_apply, stalkToGenericFiber_naturality,
    ← genericStalkEquiv_apply, LinearEquiv.apply_symm_apply]
  exact hw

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
    ext v
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨_, (E.mem_localLattice_iff x _).mpr ⟨m, rfl⟩,
        (stalkToGenericFiber_naturality f x m).symm⟩
    · rintro ⟨w, hw, hwv⟩
      obtain ⟨m, rfl⟩ := (E.mem_localLattice_iff x _).mp hw
      exact ⟨m, F.stalkToGenericFiber_injective x
        ((stalkToGenericFiber_naturality f x m).trans hwv)⟩
  exact (P.mapQ Q e heq.le).length_eq_of_bijective
    ⟨(P.mapQ_injective_iff Q e heq.le).mpr heq.ge,
      P.mapQ_surjective Q e heq.le (F.stalkToGenericFiber x).surjective_rangeRestrict⟩

/-- The determinant divisor of a generically invertible morphism is the
effective Weil divisor of its cokernel. -/
theorem determinantDivisor_eq_torsionDivisor_cokernel [IsNoetherian X]
    [IsIso ((genericFiber X).map f)] :
    determinantDivisor (asIso ((genericFiber X).map f)) =
      (cokernel f.hom).torsionDivisor (genericPoint_notMem_stalkSupport_cokernel f
        (fun v ↦ ⟨(asIso ((genericFiber X).map f)).inv.hom v,
          (asIso ((genericFiber X).map f)).inv_hom_id_apply v⟩)) := by
  apply WeilDivisor.ext
  intro p
  rw [coeff_determinantDivisor_eq_length _ p (fun _ hv ↦ genericFiber_map_mem_localLattice f p hv),
    modifiedLattice_symm, asIso_hom, coeff_torsionDivisor,
    length_stalk_cokernel_eq_length_quotient_localLattice]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
