/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.ResidueField
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
import QPainleve.AlgebraicGeometry.Modules.Ext.Skyscraper
import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk.FiniteLength

/-! # Testing vanishing of maps from sheaves supported on closed points -/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {M N : X.Modules}

/-- All stalks of a coherent sheaf supported on closed points have finite length. -/
theorem isFiniteLength_stalk_of_stalkSupport_subset_closedPoints
    (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType]
    (hs : N.stalkSupport ⊆ closedPoints X) (x : X) :
    IsFiniteLength (X.presheaf.stalk x) (N.presheaf.stalk x) := by
  apply N.isFiniteLength_stalk_of_forall_specializes
  intro y hy he
  have hc : IsClosed ({y} : Set X) := hs (mem_stalkSupport.mpr hy)
  exact (Set.mem_singleton_iff.mp (he.mem_closed hc (Set.mem_singleton y))).symm

/-- A coherent sheaf supported on closed points has no nonzero maps to an arbitrary
module if the residue fields of the points of its support have none on stalks. -/
theorem subsingleton_hom_of_stalkSupport_subset_closedPoints
    [N.IsQuasicoherent] [N.IsFiniteType] (hs : N.stalkSupport ⊆ closedPoints X)
    (h : ∀ x ∈ N.stalkSupport, Subsingleton (ModuleCat.of (X.presheaf.stalk x)
      (ResidueField (X.presheaf.stalk x)) ⟶ (linearStalkFunctor x).obj M)) :
    Subsingleton (N ⟶ M) := by
  refine ⟨fun f g ↦ hom_ext_of_stalkₗ fun x ↦ ?_⟩
  by_cases hx : x ∈ N.stalkSupport
  · have hlen := N.isFiniteLength_stalk_of_stalkSupport_subset_closedPoints hs x
    have : IsArtinian (X.presheaf.stalk x) ((linearStalkFunctor x).obj N) :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hlen).2
    have := ModuleCat.subsingleton_hom_of_isArtinian_of_subsingleton_hom_residueField
      ((linearStalkFunctor x).obj N) (h x hx)
    rw [← linearStalkFunctor_map_hom, ← linearStalkFunctor_map_hom]
    exact congrArg ModuleCat.Hom.hom (Subsingleton.elim _ _)
  · have : Subsingleton (N.presheaf.stalk x) :=
      not_nontrivial_iff_subsingleton.mp (mt mem_stalkSupport.mpr hx)
    exact Subsingleton.elim _ _

/-- For a quasi-coherent target, absence of maps from coherent sheaves supported
in a set of closed points is equivalent to absence of maps from the residue fields
to the corresponding stalks. -/
theorem subsingleton_hom_of_stalkSupport_subset_iff [M.IsQuasicoherent]
    {s : Set X} (hs : s ⊆ closedPoints X) :
    (∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
      N.stalkSupport ⊆ s → Subsingleton (N ⟶ M)) ↔
    ∀ x ∈ s, Subsingleton (ModuleCat.of (X.presheaf.stalk x)
      (ResidueField (X.presheaf.stalk x)) ⟶ (linearStalkFunctor x).obj M) := by
  constructor
  · intro h x hx
    have hc : IsClosed ({x} : Set X) := hs hx
    have := isFiniteType_skyscraperResidueField hc
    have hpt := h (skyscraperResidueField x) (by
      rw [stalkSupport_skyscraperResidueField, hc.closure_eq]
      exact Set.singleton_subset_iff.mpr hx)
    apply Abelian.Ext.addEquiv₀.{u}.toEquiv.subsingleton_congr.mp
    apply (skyscraperResidueFieldExtAddEquiv hc M 0).toEquiv.subsingleton_congr.mp
    exact Abelian.Ext.addEquiv₀.toEquiv.subsingleton_congr.mpr hpt
  · intro h N _ _ hN
    exact subsingleton_hom_of_stalkSupport_subset_closedPoints (hN.trans hs)
      (fun x hx ↦ h x (hN hx))

end AlgebraicGeometry.Scheme.Modules
