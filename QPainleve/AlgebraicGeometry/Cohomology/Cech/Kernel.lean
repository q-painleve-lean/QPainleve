/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Evaluation
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Ordered
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Basic
import QPainleve.Algebra.Homology.HomologicalComplex.Kernel
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Kernel

/-!
# Reading sections on affine opens from a complex

The comparison from a model to Čech cochains gives maps on the entire
degree-zero term. After arbitrary base change the first kernel parametrizes
global sections, and these same maps compute their local restrictions.
-/

public noncomputable section

open CategoryTheory Limits ComplexShape TopologicalSpace AlgebraicGeometry Opposite
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
  {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  {ι : Type u} (U : ι → X.Opens) (M : X.Modules)

section

variable [Finite ι] [M.IsQuasicoherent]
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hc : ⨆ i, U i = ⊤)
  {P : CochainComplex (ModuleCat.{u} R) ℤ}

include hc in
/-- A model of the full Čech complex in degree zero recovers the global sections
of the pulled back sheaf. Its degree-zero map computes the entire family of
restrictions, even for cycles that did not come from cycles before base change. -/
theorem exists_iso_ker_baseChange_cechAugmentation
    (f : P ⟶ ((cechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).extend embeddingUpNat)
    (hP : (ModuleCat.extendScalars (algebraMap R S)).map (P.d (-1) 0) = 0)
    [QuasiIsoAt (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).map f) 0] :
    let V := fun i ↦ g ⁻¹ᵁ U i
    let N := (Scheme.Modules.pullback g).obj M
    let C := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)
    let a : P.X 0 ⟶ C.X 0 := f.f 0 ≫ (C.extendXIso embeddingUpNat (embeddingUpNat_f 0)).hom
    ∃ e : ModuleCat.of S (LinearMap.ker ((P.d 0 1).hom.baseChange S)) ≅
        ((sectionsBasePresheafFunctor S).obj N).obj (op ⊤),
      e.hom ≫ cechAugmentation₀ V isTerminalTop ((sectionsBasePresheafFunctor S).obj N) =
        ModuleCat.ofHom (X := ↥(LinearMap.ker ((P.d 0 1).hom.baseChange S)))
          (LinearMap.ker ((P.d 0 1).hom.baseChange S)).subtype ≫
          (ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).inv ≫
          (ModuleCat.extendScalars (algebraMap R S)).map a ≫
          (cechComplexBaseChangeIso H U M hU).hom.f 0 := by
  intro V N C a
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  let Q := (sectionsBasePresheafFunctor S).obj N
  let D := (cechComplexFunctor V).obj Q
  let b := cechComplexBaseChangeIso H U M hU
  let j := kernel.lift (D.d 0 1) _ (cechAugmentation₀_comp_d V isTerminalTop Q)
  have : IsIso j := isIso_kernelLift_cechAugmentation₀_of_coversTop V isTerminalTop
    ((Opens.coversTop_iff Y V).mpr (g.iSup_preimage_eq_top hc))
    ⟨Q, isSheaf_sectionsBasePresheafFunctor_obj S N⟩
  let k := kernel.mapIso (F.map (C.d 0 1)) (D.d 0 1) (asIso (b.hom.f 0))
    (asIso (b.hom.f 1)) (b.hom.comm 0 1).symm
  let m : ModuleCat.of S (LinearMap.ker ((P.d 0 1).hom.baseChange S)) ≅
      kernel (F.map (P.d 0 1)) :=
    (Arrow.rightFunc.mapIso
      (ModuleCat.kernelComparisonExtendScalarsArrowIso (S := S) (P.d 0 1))).symm
  refine ⟨m ≪≫
    CochainComplex.kernelMapIsoOfQuasiIsoAtZero F f hP ≪≫ k ≪≫ (asIso j).symm, ?_⟩
  have hj : (asIso j).inv ≫ cechAugmentation₀ V isTerminalTop
      ((sectionsBasePresheafFunctor S).obj N) = kernel.ι (D.d 0 1) := by
    rw [Iso.inv_comp_eq, asIso_hom]
    exact (kernel.lift_ι _ _ _).symm
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hj, k, kernel.mapIso_hom,
    kernel.lift_ι, asIso_hom]
  rw [CochainComplex.kernelMapIsoOfQuasiIsoAtZero_hom_ι_assoc]
  exact ModuleCat.kernelComparisonExtendScalarsArrowIso_inv_right_comp_ι_assoc (S := S)
    (P.d 0 1) (F.map a ≫ b.hom.f 0)

/-- The projections from a base-changed degree-zero cochain, evaluated on the
original members of the cover. The same projection works for every test ring. -/
theorem exists_cechProjection_baseChange (i : ι) :
    let T := (sectionsBasePresheafFunctor R).obj M
    ∃ a : ((cechComplexFunctor U).obj T).X 0 ⟶ T.obj (op (U i)),
    ∀ {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
      {g : Y ⟶ X}
      (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))),
      let V := fun j ↦ g ⁻¹ᵁ U j
      let Q := (sectionsBasePresheafFunctor S).obj ((Scheme.Modules.pullback g).obj M)
      ∃ b : ((cechComplexFunctor V).obj Q).X 0 ⟶ Q.obj (op (V i)),
        cechAugmentation₀ V isTerminalTop Q ≫ b = Q.map (homOfLE le_top).op ∧
        (cechComplexBaseChangeIso H U M hU).hom.f 0 ≫ b =
          (ModuleCat.extendScalars (algebraMap R S)).map a ≫
            (sectionsPullbackExtend H.toCommSq M).app (op (U i)) := by
  intro T
  let c : Fin 1 → ι := fun _ ↦ i
  let l := (productUniqueIso fun j ↦ U (c j)).inv
  refine ⟨Pi.π (fun a : Fin 1 → ι ↦ T.obj (op (∏ᶜ fun j ↦ U (a j)))) c ≫
    T.map l.op, ?_⟩
  intro S _ _ Y _ g H V Q
  let r := (productUniqueIso fun j ↦ V (c j)).inv
  refine ⟨Pi.π (fun a : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun j ↦ V (a j)))) c ≫
    Q.map r.op, ?_, ?_⟩
  · exact (cechAugmentation₀_comp_π_assoc V isTerminalTop Q c (Q.map r.op)).trans <|
      (Q.map_comp _ _).symm.trans <| Q.congr_map (Subsingleton.elim _ _)
  · let A := sectionsPullbackExtend H.toCommSq M
    let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
    refine (cechComplexBaseChangeIso_hom_f_π_assoc H U M hU 0 c (Q.map r.op)).trans ?_
    refine Eq.trans ?_ (F.map_comp_assoc _ (T.map l.op) _).symm
    refine (Category.assoc _ _ _).trans ?_
    refine F.map (Pi.π (fun a : Fin 1 → ι ↦ T.obj (op (∏ᶜ fun j ↦ U (a j)))) c) ≫= ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (A.naturality l.op).symm
    exact A.app _ ≫= (Q.map_comp _ _).symm.trans (Q.congr_map (Subsingleton.elim _ _))

include hc hU in
/-- A model with vanishing incoming differential that computes degree zero
after each scalar extension presents sections by a single kernel. The local evaluations
extend to the entire source, with prescribed values on pure tensors. -/
theorem exists_linearEquiv_ker_baseChange_sections_of_orderedCechComplex [LinearOrder ι]
    (ψ : P ⟶ orderedCechComplex R U M) (hP : P.d (-1) 0 = 0)
    (hψ : ∀ (S : Type u) [CommRing S] [Algebra R S],
      QuasiIsoAt (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).map ψ) 0) :
    ∃ a : ∀ i, P.X 0 →ₗ[R] ((sectionsBasePresheafFunctor R).obj M).obj (op (U i)),
    ∀ {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
      {g : Y ⟶ X}, IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) →
      let N := (Scheme.Modules.pullback g).obj M
      ∃ e : LinearMap.ker ((P.d 0 1).hom.baseChange S) ≃ₗ[S] Γ(N, ⊤),
        ∀ x, IsLocalEvaluation U M a S g x.val (e x) := by
  let C := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)
  let θ := orderedCechComplexToExtend R U M
  let f : P ⟶ C.extend embeddingUpNat := ψ ≫ θ
  let l := f.f 0 ≫ (C.extendXIso embeddingUpNat (embeddingUpNat_f 0)).hom
  choose p hp using exists_cechProjection_baseChange (R := R) U M hU
  refine ⟨fun i ↦ (l ≫ p i).hom, ?_⟩
  intro S _ _ Y _ g H N
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  have := hψ S
  have : QuasiIso ((F.mapHomologicalComplex _).map θ) :=
    homotopyEquivalences_le_quasiIso _ _ _
      (F.homotopyEquivalences_mapHomologicalComplex_map θ
        (homotopyEquivalences_orderedCechComplexToExtend R U M))
  have : QuasiIsoAt ((F.mapHomologicalComplex _).map f) 0 := by
    rw [show f = ψ ≫ θ from rfl, Functor.map_comp]
    infer_instance
  obtain ⟨e, he⟩ := exists_iso_ker_baseChange_cechAugmentation H U M hU hc f
    (by rw [hP, Functor.map_zero])
  refine ⟨e.toLinearEquiv ≪≫ₗ (globalSectionsLinearEquivSectionsBaseTop S N).symm, fun x ↦ ?_⟩
  rw [isLocalEvaluation_iff]
  intro i
  obtain ⟨q, hq, hq'⟩ := hp i H
  let t := (ModuleCat.extendScalarsAlgebraMapIso (S := S) (P.X 0)).inv
  let A := sectionsPullbackExtend H.toCommSq M
  refine ⟨(t ≫ F.map (l ≫ p i) ≫ A.app (op (U i))).hom, fun y ↦ ?_, ?_⟩
  · refine (congrArg (A.app (op (U i)))
      (ModuleCat.extendScalars_map_extendScalarsAlgebraMapIso_inv_tmul (l ≫ p i) 1 y)).trans ?_
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
    simpa only [ModuleCat.ExtendScalars.oneTmul_apply] using
      sectionsPullbackExtend_app_oneTmul H.toCommSq M (op (U i)) ((l ≫ p i) y)
  · have h := he =≫ q
    simp only [Category.assoc, hq, hq'] at h
    rw [Functor.map_comp, Category.assoc, LinearEquiv.trans_apply,
      globalSectionsLinearEquivSectionsBaseTop_symm_apply]
    exact (ConcreteCategory.congr_hom h x).symm

end

end TauCeti.AlgebraicGeometry
