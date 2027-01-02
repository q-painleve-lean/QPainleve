/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.AffineCokernel
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import QPainleve.AlgebraicGeometry.VectorBundle.Affine
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.Algebra.Category.ModuleCat.Subobject
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import QPainleve.Algebra.Category.ModuleCat.Functor.Subobject
import QPainleve.Algebra.Category.ModuleCat.Subobject

/-! # Exhaustion and intervals of quasi-coherent subobjects on an affine base -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} {M : (Spec R).Modules}
local notation "G" => moduleSpecΓFunctor (R := R)
local notation "S" U:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G (Subobject.arrow U)))

/-- A family of quasi-coherent subobjects exhausts a quasi-coherent module
precisely when their sections span. The family need not be directed or small. -/
theorem iSup_sections_eq_top_iff [M.IsQuasicoherent] {I : Type*} {P : I → Subobject M}
    (hP : ∀ i, (P i : (Spec R).Modules).IsQuasicoherent) :
    ⨆ i, S (P i) = ⊤ ↔ ⨆ i, P i = ⊤ := by
  constructor
  · intro h
    let V := ⨆ i, P i
    have : Epi ((G).map V.arrow) := by
      rw [ModuleCat.epi_iff_surjective, ← LinearMap.range_eq_top]
      exact top_unique (h.ge.trans (iSup_le fun i ↦
        (G).monotone_range_map_arrow M (le_iSup P i)))
    have := epi_of_epi_moduleSpecΓFunctor_map V.arrow
    exact (isIso_arrow_iff_eq_top V).mp (isIso_of_mono_of_epi V.arrow)
  · intro h
    let U := ⨆ i, S (P i)
    let E := ModuleCat.subobjectModule ((G).obj M)
    let V := E.symm U
    have hM : IsIso M.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp inferInstance
    let a : (tilde.functor R).obj ((G).obj M) ≅ M := @asIso _ _ _ _ _ hM
    have ht : IsIso ((tilde.functor R).map V.arrow ≫ a.hom) := by
      refine (isIso_iff_mk_eq_top _).mpr (top_unique (h.ge.trans (iSup_le fun i ↦ ?_)))
      have hi : Subobject.mk ((G).map (P i).arrow) ≤ V := by
        rw [← E.le_iff_le, show E V = U from E.apply_symm_apply U]
        simp only [E, ModuleCat.subobjectModule_mk]
        exact le_iSup (fun j ↦ S (P j)) i
      have hI : IsIso (P i : (Spec R).Modules).fromTildeΓ :=
        (isQuasicoherent_iff_isIso_fromTildeΓ _).mp (hP i)
      refine le_mk_of_comm (inv (P i : (Spec R).Modules).fromTildeΓ ≫
        (tilde.functor R).map (ofMkLE ((G).map (P i).arrow) V hi)) ?_
      erw [Category.assoc, ← Functor.map_comp_assoc,
        ofMkLE_arrow (f := (G).map (P i).arrow) hi, IsIso.inv_comp_eq]
      exact fromTildeΓNatTrans.naturality (P i).arrow
    have : IsIso ((tilde.functor R).map V.arrow) := IsIso.of_isIso_comp_right _ a.hom
    have := isIso_of_reflects_iso V.arrow (tilde.functor R)
    exact (E.apply_symm_apply U).symm.trans (ModuleCat.range_eq_top_of_epi V.arrow)

/-- An interval is a bundle of rank `r` if and only if the corresponding
linear subquotient is finite projective of that rank at every prime. -/
theorem isVectorBundleOfRank_interval_iff_moduleSpecΓ {U V : Subobject M}
    [(U : (Spec R).Modules).IsQuasicoherent] [(V : (Spec R).Modules).IsQuasicoherent]
    (h : U ≤ V) (r : ℕ) :
    isVectorBundleOfRank (Spec R) r (cokernel (ofLE _ _ h)) ↔
      Module.Finite R ((S V).Subquotient (S U)) ∧ Module.Projective R ((S V).Subquotient (S U)) ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk ((S V).Subquotient (S U)) p = r := by
  have := preservesCokernel_moduleSpecΓFunctor (ofLE _ _ h)
  exact isVectorBundleOfRank_iff_of_moduleSpecΓEquiv ((G).intervalLinearEquiv h) r

end AlgebraicGeometry.Scheme.Modules
