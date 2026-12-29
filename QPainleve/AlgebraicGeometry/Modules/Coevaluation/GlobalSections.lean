/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.TraceCriterion
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Concentration
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Fibre
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.TraceDiagram
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Cartier
public import QPainleve.AlgebraicGeometry.Modules.Ext.ExceptionalLine
public import TauCeti.Algebra.Homology.DerivedCategory.IdempotentComplete

/-! # Coevaluation and global sections away from a Cartier divisor -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CategoryTheory.Abelian CategoryTheory.MonoidalCategory DerivedCategory
open CategoryTheory.ObjectProperty
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [HasDerivedCategory.{w} X.Modules] {I : X.IdealSheafData}

local notation "C" => (DerivedCategory X.Modules)
local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "E" => (Functor.obj F (𝟙_ X.Modules))
local notation "P" => (Functor.obj F I.sheaf.dual)
local notation "σ" =>
  (CategoryTheory.Functor.map F
    (Equiv.symm (unitHomEquivTop (X := X) I.sheaf.dual) I.dualSheafSection))

variable {J : Type*} [Category* J] {K : J ⥤ DerivedCategory X.Modules} {d : ℤ}
    {τ : ((singleFunctor X.Modules 0).obj I.sheaf.dual ⟶
      ((singleFunctor X.Modules 0).obj (𝟙_ X.Modules))⟦d⟧) →ₗ[k] k}
    (hI : I.IsEffectiveCartier)
    (hH : ∀ i : ℕ, Subsingleton (Cohomology (𝟙_ X.Modules) (i + 1)))
    (hK : ∀ j, isPerfect X (K.obj j))
    (hU : ∀ j, Disjoint (I.support : Set X) (cohomologySupport (K.obj j)))
    (hD : ∀ j, Linear.hasTraceDuality τ (K.obj j))

include hI hH hK hU hD in
/-- For a diagram of perfect complexes supported off the divisor with a trace pairing
against the structure sheaf, coevaluation triangles exist exactly when every vertex
has bounded, degreewise finite-dimensional derived global sections. -/
theorem exists_coevaluation_triangle_diagram_iff_finite_globalSections
    (h₀ : Function.Surjective (baseRingToGlobalSections k X)) :
    (∃ T : J ⥤ Triangle C, Nonempty (T ⋙ Triangle.π₂ ≅ K) ∧
      ∀ j, (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
        ((singleton E).triangEnvelopeIter 0) (T.obj j)) ↔
      ∀ j, Set.Finite {n : ℤ | Nontrivial (E ⟶ (K.obj j)⟦n⟧)} ∧
        ∀ n : ℤ, Module.Finite k (E ⟶ (K.obj j)⟦n⟧) := by
  refine exists_coevaluation_triangle_diagram_iff_of_bijective_precomp (s := σ)
    (subsingleton_hom_singleFunctor_shift (𝟙_ (InvertibleSheaf X)) hH)
    (surjective_algebraMap_end_singleFunctor (𝟙_ (InvertibleSheaf X)) h₀) hD ?_
  intro j
  exact bijective_precomp_dualSheafSection_of_isPerfect hI (hK j) (hU j)

variable (h₀ : Function.Bijective (baseRingToGlobalSections k X))
    {T : J ⥤ Triangle (DerivedCategory X.Modules)} (e : T ⋙ Triangle.π₂ ≅ K)
    (hT : ∀ j, extensionTriangles
        (singleton ((singleFunctor X.Modules 0).obj (𝟙_ X.Modules))).triangEnvelope.leftOrthogonal
        ((singleton ((singleFunctor X.Modules 0).obj (𝟙_ X.Modules))).triangEnvelopeIter 0)
        (T.obj j)) (n : ℤ)

/-- The coefficient diagram in degree `-n` is the diagram of derived global sections
in degree `d - n`. In dimension two this reads off the cohomology of the coefficient
shifted by `-2` in the same degree as that of the input. -/
def coevaluationGlobalSectionsIso :
    T ⋙ Triangle.π₃ ⋙ shiftFunctor C (-n) ⋙ (linearCoyoneda k C).obj (.op E) ≅
      K ⋙ shiftFunctor C (d - n) ⋙ (linearCoyoneda k C).obj (.op E) :=
  diagramCoefficientIsoOfBijectivePrecomp
    (subsingleton_hom_singleFunctor_shift (𝟙_ (InvertibleSheaf X)) hH)
    (bijective_algebraMap_end_singleFunctor (𝟙_ (InvertibleSheaf X)) h₀) e hT hD n
    (s := σ) (fun j ↦ bijective_precomp_dualSheafSection_of_isPerfect hI (hK j) (hU j) _)

@[simp] theorem coevaluationGlobalSectionsIso_hom_app (j : J)
    (a : E ⟶ (T.obj j).obj₃⟦-n⟧) :
    dsimp% (coevaluationGlobalSectionsIso hI hH hK hU hD h₀ e hT n).hom.app j a =
      σ ≫ (diagramCoefficientTraceEquiv
        (subsingleton_hom_singleFunctor_shift (𝟙_ (InvertibleSheaf X)) hH)
        (bijective_algebraMap_end_singleFunctor (𝟙_ (InvertibleSheaf X)) h₀)
        e hT hD n j).symm a := by
  exact diagramCoefficientIsoOfBijectivePrecomp_hom_app _ _ _ _ _ _ _ _ _

@[simp] theorem coevaluationGlobalSectionsIso_inv_app_comp (j : J)
    (a : P ⟶ (K.obj j)⟦d - n⟧) :
    dsimp% (coevaluationGlobalSectionsIso hI hH hK hU hD h₀ e hT n).inv.app j (σ ≫ a) =
      diagramCoefficientTraceEquiv
        (subsingleton_hom_singleFunctor_shift (𝟙_ (InvertibleSheaf X)) hH)
        (bijective_algebraMap_end_singleFunctor (𝟙_ (InvertibleSheaf X)) h₀) e hT hD n j a := by
  exact diagramCoefficientIsoOfBijectivePrecomp_inv_app_comp _ _ _ _ _ _ _ _ _

include hI hH in
/-- For a candidate triangle whose fibre is acyclic against the trace source,
concentration of global sections determines the last term itself. For instance,
degree-zero sections of dimension one and a trace in degree two give a single
copy of the structure sheaf shifted by two. -/
theorem nonempty_iso_biproduct_shift_of_concentrated_globalSections
    (h₀ : Function.Surjective (baseRingToGlobalSections k X))
    {U : Triangle C} (h : U ∈ distTriang _)
    (hE : Linear.hasTraceDuality τ E) (hD : Linear.hasTraceDuality τ U.obj₂)
    (hK : isPerfect X U.obj₂)
    (hU : Disjoint (I.support : Set X) (cohomologySupport U.obj₂))
    (hB : ∀ i : ℤ, Subsingleton (P ⟶ U.obj₁⟦i⟧))
    (hY : (singleton E).triangEnvelope U.obj₃) (m : ℤ)
    (hv : ∀ i : ℤ, i ≠ m → Subsingleton (E ⟶ U.obj₂⟦i⟧))
    (hf : Module.Finite k (E ⟶ U.obj₂⟦m⟧)) :
    Nonempty (U.obj₃ ≅ ⨁ fun _ : Fin (Module.finrank k (E ⟶ U.obj₂⟦m⟧)) ↦ E⟦d - m⟧) := by
  have hb := (hE.of_fibre hD h hY).forall_subsingleton_hom_shift_iff.mpr hB
  exact hD.nonempty_iso_biproduct_shift_of_coevaluation h (leftOrthogonal_of_subsingleton hb)
    (s := σ) (bijective_precomp_dualSheafSection_of_isPerfect hI hK hU)
    (subsingleton_hom_singleFunctor_shift (𝟙_ (InvertibleSheaf X)) hH)
    (surjective_algebraMap_end_singleFunctor (𝟙_ (InvertibleSheaf X)) h₀) hY m hv hf

end AlgebraicGeometry.Scheme.Modules
