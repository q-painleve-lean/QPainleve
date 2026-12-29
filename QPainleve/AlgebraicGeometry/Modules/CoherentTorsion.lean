/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Vanishing
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import QPainleve.CategoryTheory.ObjectProperty.Inf
import TauCeti.CategoryTheory.ObjectProperty.Extensions

/-! # The weak Serre subcategory of coherent torsion sheaves -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) [IrreducibleSpace X]

/-- Finitely presented modules whose stalk vanishes at the generic point. On a locally
Noetherian irreducible scheme these are the coherent sheaves supported on a strict closed subset. -/
def coherentTorsion : ObjectProperty X.Modules :=
  isFinitePresentation X ⊓ stalkVanishing X (genericPoint X)

/-- Membership amounts to finite presentation and vanishing at the generic point. -/
theorem coherentTorsion_def (M : X.Modules) :
    coherentTorsion X M ↔ M.IsFinitePresentation ∧ genericPoint X ∉ M.stalkSupport :=
  and_congr_right fun _ ↦ stalkVanishing_iff X (genericPoint X) M

theorem coherentTorsion_le_isFinitePresentation :
    coherentTorsion X ≤ isFinitePresentation X := inf_le_left

/-- On a locally Noetherian scheme one can test coherence by quasi-coherence and finite type. -/
theorem coherentTorsion_iff {X : Scheme.{u}} [IrreducibleSpace X] [IsLocallyNoetherian X]
    {M : X.Modules} :
    coherentTorsion X M ↔ M.IsQuasicoherent ∧ M.IsFiniteType ∧ genericPoint X ∉ M.stalkSupport := by
  rw [coherentTorsion_def]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨inferInstance, inferInstance, hx⟩
  · rintro ⟨h, h', hx⟩
    exact ⟨(isPseudoCoherent_of_isLocallyNoetherian M).isFinitePresentation, hx⟩

instance : (coherentTorsion X).IsClosedUnderIsomorphisms := by
  unfold coherentTorsion
  infer_instance

instance : (coherentTorsion X).ContainsZero := by
  unfold coherentTorsion
  infer_instance

instance [IsLocallyNoetherian X] : (coherentTorsion X).IsClosedUnderKernels := by
  unfold coherentTorsion
  infer_instance

instance : (coherentTorsion X).IsClosedUnderCokernels := by
  unfold coherentTorsion
  infer_instance

instance : (coherentTorsion X).IsClosedUnderExtensions := by
  unfold coherentTorsion
  infer_instance

end AlgebraicGeometry.Scheme.Modules
