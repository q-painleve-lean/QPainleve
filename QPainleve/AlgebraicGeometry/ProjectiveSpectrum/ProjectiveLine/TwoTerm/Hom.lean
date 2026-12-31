/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.InternalHom.Presentation
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Basic
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Local
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree
import QPainleve.AlgebraicGeometry.Cohomology.Cech.Comparison

/-! # A single local system of linear equations for morphisms of bundles on the line -/

public section

open CategoryTheory AlgebraicGeometry ComplexShape TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

/-- Near any point of an arbitrary affine base, one differential of finite
free modules presents bundle morphisms over all affine test schemes.
The local evaluations on the two charts are chosen before the test scheme. -/
theorem exists_isAffineOpen_presentsPullbackHom
    (E F : FiniteLocallyFreeSheaf (projectiveLine R)) (s : Spec (.of R)) :
    ∃ U : (Spec (.of R)).Opens, s ∈ U ∧ ∃ hU : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hU.fromSpec).hom.toAlgebra
      let G := FiniteLocallyFreeSheaf.pullback (baseChangeProjection R A)
      ∃ (P Q : ModuleCat.{u} A) (d : P →ₗ[A] Q),
        Module.Finite A P ∧ Module.Free A P ∧ Module.Finite A Q ∧ Module.Free A Q ∧
        PresentsPullbackHom (coordinateOpens A) (G.obj E) (G.obj F).obj d := by
  obtain ⟨U, hs, hU, P, ψ, h₀, h₁, hP, hψ, -⟩ :=
    exists_isAffineOpen_twoTerm_computesDerivedDirectImage R ((ihom E).obj F) s
  refine ⟨U, hs, hU, ?_⟩
  let A := Γ(Spec (.of R), U)
  let : Algebra R A := (Spec.preimage hU.fromSpec).hom.toAlgebra
  let f := baseChangeProjection R A
  let G := FiniteLocallyFreeSheaf.pullback f
  let M := (ihom (G.obj E)).obj (G.obj F)
  let e : (pullback f).obj ((ihom E).obj F).obj ≅ M.obj :=
    (E.pullbackIhomIso f).app F.obj ≪≫ eqToIso (by
      change _ = (ihom (G.obj E).obj).obj (G.obj F).obj
      dsimp only [G, Functor.comp_obj]
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj])
  let c := (embeddingUpNat.extendFunctor _).mapIso
    ((strictMonoCechComplexFunctor (coordinateOpens A)).mapIso
      ((sectionsBasePresheafFunctor A).mapIso e))
  refine ⟨P.X 0, P.X 1, (P.d 0 1).hom, (hP 0).1, (hP 0).2, (hP 1).1, (hP 1).2, ?_⟩
  have : ((ihom (G.obj E).obj).obj (G.obj F).obj).IsQuasicoherent :=
    inferInstanceAs M.obj.IsQuasicoherent
  have hψc : QuasiIso (ψ ≫ c.hom) := quasiIso_comp _ _
  refine presentsPullbackHom_of_orderedCechComplex _ (G.obj E) (G.obj F).obj
    (isAffineOpen_finset_inf_coordinateOpens A) (iSup_coordinateOpens_eq_top A) (ψ ≫ c.hom)
    ((P.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src _ _) fun S _ _ ↦ ?_
  have hM := isFlatOver_of_isFiniteLocallyFree (projectiveLine A ↘ Spec (.of A)) M.property
  have hp (i : ℤ) : Module.Flat A (P.X i) := by
    have := (hP i).2
    exact Module.Flat.of_free
  have := quasiIso_extendScalars_map_of_quasiIso_orderedCechComplex (algebraMap A S)
    (coordinateOpens A) M.obj (isAffineOpen_finset_inf_coordinateOpens A)
    (fun _ x ↦ (isFlatOver_over_iff A M.obj).mp hM x) 1 hp (ψ ≫ c.hom)
  exact this.quasiIsoAt 0

end TauCeti.AlgebraicGeometry.projectiveLine
