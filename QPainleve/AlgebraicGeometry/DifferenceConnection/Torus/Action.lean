/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Semilinear
public import QPainleve.AlgebraicGeometry.DifferenceConnection.SingularSupport

/-! # The torus action on sections of a rational difference connection -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    (A : RationalDifferenceConnection σ) {U : X.Opens} [Nonempty U]

open QPainleve.IntegralTorus

attribute [local instance] Scheme.Modules.sectionsBaseModule Scheme.algebraOfOver

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))] [σ.hom.IsOver (Spec (.of R))]
    {q : Rˣ} (z : Γ(X, U)ˣ) (hu : U = σ.hom ⁻¹ᵁ U)
    (hz : σ.hom.appLE U U hu.le z.val = algebraMap R Γ(X, U) q * z.val)

include hz in
/-- On an invariant open avoiding the singular support, an eigenunit of
weight `q` gives the coordinate operator and the generic connection gives
the shift. These properties determine the action uniquely. -/
theorem existsUnique_torusOperators (hd : Disjoint (U : Set X) A.singularSupport) :
    ∃! p : Operators q (Module.End R Γ(A.bundle.obj, U)),
      (∀ s, p.X.val s = z.val • s) ∧ Function.Semiconj (A.bundle.sectionsToGenericFiber U)
        p.F.val A.toFrobeniusModule.obj.frobenius := by
  have hs : Set.SurjOn σ.hom U U :=
    (Scheme.homeoOfIso σ).surjective.surjOn_preimage.mono
      (congrArg SetLike.coe hu).ge Set.Subset.rfl
  have := Scheme.Modules.isScalarTower_sectionsBaseModule R A.bundle.obj U
  have hσ (r : R) : (σ.hom.appLE U U hu.le).hom (algebraMap R Γ(X, U) r) =
      algebraMap R Γ(X, U) r := by
    rw [Scheme.algebraMap_eq_baseRingToStructurePresheaf_app]
    exact Scheme.baseRingToStructurePresheaf_app_comp_appLE_of_isOver_apply R σ.hom hu.le r
  let hA := A.mapsTo_localLattice_of_disjoint hd
  have ho := Operators.existsUnique_of_semilinear z.val hz hσ (A.frobeniusSections hu.le hA)
    (A.frobeniusSections_bijective_of_disjoint hu.le hs hd) (MulAction.bijective z)
  simp only [Function.Semiconj]
  simpa only [← A.sectionsToGenericFiber_frobeniusSections hu.le hA,
    (A.bundle.sectionsToGenericFiber_injective U).eq_iff] using ho

include hz in
/-- On an invariant affine open, existence of the torus action with
the prescribed coordinate and generic shift detects the entire singular
support there, including poles of the inverse. -/
theorem existsUnique_torusOperators_iff (hU : IsAffineOpen U) :
    (∃! p : Operators q (Module.End R Γ(A.bundle.obj, U)),
      (∀ s, p.X.val s = z.val • s) ∧ Function.Semiconj (A.bundle.sectionsToGenericFiber U)
        p.F.val A.toFrobeniusModule.obj.frobenius) ↔
      Disjoint (U : Set X) A.singularSupport := by
  refine ⟨?_, A.existsUnique_torusOperators z hu hz⟩
  rintro ⟨p, ⟨-, hp⟩, -⟩
  have h : σ.hom ''ᵁ U = U := by
    conv_lhs => rw [hu]
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso, top_inf_eq]
  exact A.disjoint_singularSupport_of_semiconj hU h (MulAction.surjective p.F) hp

variable (hd : Disjoint (U : Set X) A.singularSupport)

/-- The torus operators on sections in the coordinate `z`. -/
def torusOperators : Operators q (Module.End R Γ(A.bundle.obj, U)) :=
  (A.existsUnique_torusOperators z hu hz hd).choose

@[simp]
theorem torusOperators_X_apply (s : Γ(A.bundle.obj, U)) :
    (A.torusOperators z hu hz hd).X.val s = z.val • s :=
  (A.existsUnique_torusOperators z hu hz hd).choose_spec.1.1 s

theorem semiconj_torusOperators_F :
    Function.Semiconj (A.bundle.sectionsToGenericFiber U) (A.torusOperators z hu hz hd).F.val
      A.toFrobeniusModule.obj.frobenius :=
  (A.existsUnique_torusOperators z hu hz hd).choose_spec.1.2

@[simp]
theorem torusOperators_F_apply (s : Γ(A.bundle.obj, U)) :
    (A.torusOperators z hu hz hd).F.val s =
      A.frobeniusSections hu.le (A.mapsTo_localLattice_of_disjoint hd) s := by
  apply A.bundle.sectionsToGenericFiber_injective U
  rw [A.semiconj_torusOperators_F z hu hz hd s, sectionsToGenericFiber_frobeniusSections]

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
