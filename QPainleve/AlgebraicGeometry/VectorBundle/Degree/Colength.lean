/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Degree.Modification
public import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.Colength
public import QPainleve.AlgebraicGeometry.VectorBundle.DimensionOne
import TauCeti.RingTheory.Artinian.FiniteLength

/-! # Extending a lattice of finite colength on a proper curve -/

public section

open CategoryTheory Module TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

variable (k : Type u) [Field k] {X : Scheme.{u}} [Nontrivial X]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) {E : FiniteLocallyFreeSheaf X}

attribute [local instance 50] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

include hX

/-- A modification between bundles on an irreducible proper curve lowers
the degree by the colength on any affine chart containing its support. -/
theorem degree_eq_add_finrank_quotient [IrreducibleSpace X] (D : E.obj.AffineSubmoduleData)
    (U : X.affineOpens) (h : D.quotient.stalkSupport ⊆ U.val)
    (hf : IsFiniteLength Γ(X, U) (Γ(E.obj, U) ⧸ D.submodule U))
    (hd : isFiniteLocallyFree X D.sheaf) :
    degree k E = degree k ⟨D.sheaf, hd⟩ + finrank k (Γ(E.obj, U) ⧸ D.submodule U) := by
  have := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have := D.isFiniteType_quotient U h hf
  have hη : genericPoint X ∉ D.quotient.stalkSupport := by
    intro he
    have : Finite X := Set.finite_univ_iff.mp ((D.finite_stalkSupport_quotient U h hf).subset
      fun x _ ↦ (genericPoint_specializes x).mem_closed D.quotient.isClosed_stalkSupport he)
    obtain ⟨x, hx⟩ := exists_ne (genericPoint X)
    exact hx (specializes_iff_eq.mp (genericPoint_specializes x)).symm
  rw [← D.eulerCharBelow_quotient_eq_finrank k U h hf 1]
  exact degree_eq_add_eulerCharBelow_of_shortExact k hX (E := ⟨D.sheaf, hd⟩) (F := E)
    D.shortExact_ι_π hη

/-- A submodule of finite colength on an affine chart of a normal proper
integral curve extends uniquely without changing the bundle off the chart.
The extension is locally free and the colength is exactly the degree loss. -/
theorem existsUnique_submodule_eq_and_degree_eq_add_finrank [IsIntegral X] [IsNormalScheme X]
    (U : X.affineOpens) (S : Submodule Γ(X, U) Γ(E.obj, U))
    [Module.Finite k (Γ(E.obj, U) ⧸ S)] :
    ∃! D : E.obj.AffineSubmoduleData, D.submodule U = S ∧ D.quotient.stalkSupport ⊆ U.val ∧
      ∃ hd : isFiniteLocallyFree X D.sheaf,
        degree k E = degree k ⟨D.sheaf, hd⟩ + finrank k (Γ(E.obj, U) ⧸ S) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have : IsAffine U.val.toScheme := U.property
  have hS : IsFiniteLength Γ(X, U) (Γ(E.obj, U) ⧸ S) :=
    TauCeti.isFiniteLength_of_tower k (TauCeti.isFiniteLength_of_finite k _)
  obtain ⟨D, ⟨rfl, h⟩, hu⟩ :=
    existsUnique_submodule_eq_and_stalkSupport_subset_of_isFiniteLength U S hS
  have hd := isFiniteLocallyFree_of_mono_of_topologicalKrullDim_le_one hX E.property D.ι
  exact ⟨D, ⟨rfl, h, hd, D.degree_eq_add_finrank_quotient k hX U h hS hd⟩,
    fun D' h' ↦ hu D' ⟨h'.1, h'.2.1⟩⟩

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
