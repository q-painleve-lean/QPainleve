/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.Fitting
public import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.LocalIso
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Scalar.Iso
import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Rational.Horizontal
import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.AffineOpen
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Pullback
import QPainleve.AlgebraicGeometry.Modules.Descent.Scalar.AffineOpen
import QPainleve.AlgebraicGeometry.Modules.HorizontalOperator.Pullback
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Hom
import QPainleve.CategoryTheory.Linear.MapScalar
import TauCeti.Algebra.Algebra.Hom
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity

/-! # The isomorphism locus of two relative projective-line shift connections -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLine TauCeti.FunctorOfPoints
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {R : Type u} [CommRing R] {I : (projectiveLine R).IdealSheafData}
    {q : Rˣ} {E F : RelativeDifferenceConnection (qShift R q).hom I}

local notation "D(" S ")" => qShiftPullback q S I

/-- On a chart with a presentation of relative Hom, local isomorphism of the two
connections is cut out by a unique finitely generated ideal. The same test works
Zariski locally and with one faithfully flat witness. On every test algebra the
isomorphisms, when they exist, differ by unique scalar units. -/
theorem existsUnique_fg_cutsOutOn_fppfLocallyIsomorphic_of_presentsPullbackHom
    {P : Type u} {Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]
    {ι : Type*} {U : ι → (projectiveLine R).Opens} {d : P →ₗ[R] Q}
    (h : PresentsPullbackHom U E.sheaf F.sheaf.obj d) (hc : ⨆ i, U i = ⊤)
    (hrI : I.IsRelativeEffectiveCartier (projectiveLine R ↘ Spec (.of R)))
    (hr : ∀ p, fiberRank E.sheaf p ≤ fiberRank F.sheaf p)
    (hd : ∀ p, 0 < fiberDegree E.sheaf p)
    (hle : ∀ p, fiberDegree F.sheaf p ≤ fiberDegree E.sheaf p)
    (hs : HasNonpositiveGeometricInvariantDegrees q E)
    (hs' : HasNonpositiveGeometricInvariantDegrees q F) :
    let Iso := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      Nonempty (D(T).obj E ≅ D(T).obj F)
    ∃! J : Ideal R, J.FG ∧ J.CutsOutOn (FppfLocallyIsomorphic q E F) ∧
      J.CutsOutOn (HasFppfWitness Iso) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
      ((∃ t : Finset S, Ideal.span (t : Set S) = ⊤ ∧ ∀ r ∈ t, Iso (Localization.Away r)) ↔
        J ≤ RingHom.ker (algebraMap R S)) ∧
      ∀ i j : D(S).obj E ≅ D(S).obj F,
        ∃! c : Sˣ, (c : S) • i.hom.hom.hom.hom = j.hom.hom.hom.hom := by
  intro Iso
  have hI := hrI.isEffectiveCartier
  have hT (T : Type u) [CommRing T] [Algebra R T] :=
    (hrI.comap_of_isPullback (isPullback_baseChangeProjection R T)).isEffectiveCartier
  have := I.isAffineHom_support_compl_ι_of_locallyPrincipal hI.locallyPrincipal
  have := hI.isSchemeTheoreticallyDominant_support_compl_ι
  obtain ⟨n, ⟨a, ha, _⟩, ⟨b, hb, _⟩⟩ := ((E.eventually_existsUnique_clearsPoles_pow hI.fg_ideal).and
    (F.eventually_existsUnique_clearsPoles_pow hI.fg_ideal)).exists
  have hL := Scheme.isInvertible_le_isFiniteLocallyFree _ _
    (TauCeti.isEffectiveCartier_pow hI n).isInvertible_sheaf
  let i := (qShift R q).hom
  let s := fun (S : Type u) [CommRing S] [Algebra R S] ↦
    (qShift S (q.map (algebraMap R S))).hom
  let Y : FiniteLocallyFreeSheaf (projectiveLine R) :=
    ⟨(Scheme.Modules.pullback i).obj F.sheaf.obj, isFiniteLocallyFree_pullback i F.sheaf.property⟩
  have ht (S T : Type u) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
      [Algebra S T] [IsScalarTower R S T] :
      baseChangeProjection S T ≫ s S = s T ≫ baseChangeProjection S T := by
    dsimp only [s]
    rw [baseChangeProjection_comp_qShift]
    exact congrArg (fun u ↦ (qShift T u).hom ≫ baseChangeProjection S T)
      (AlgHom.units_map_units_map_algebraMap (IsScalarTower.toAlgHom R S T) q)
  let sq (S : Type u) [CommRing S] [Algebra R S] :
      CommSq (s S) (baseChangeProjection R S) (baseChangeProjection R S) i :=
    ⟨(baseChangeProjection_comp_qShift R S q).symm⟩
  let L : FiniteLocallyFreeSheaf (projectiveLine R) := ⟨_, hL⟩
  let op := fun (S : Type u) [CommRing S] [Algebra R S] ↦
    horizontalOperator S (sq S) a b
  have he (T : Type u) [CommRing T] [Algebra R T] :
      Iso T ↔ ∃ g, op T g = 0 ∧ IsIso g := by
    have := (I.comap (baseChangeProjection R T)).isAffineHom_support_compl_ι_of_locallyPrincipal
      (hT T).locallyPrincipal
    have := (hT T).isSchemeTheoreticallyDominant_support_compl_ι
    simp only [Iso, qShiftPullback_def, op, horizontalOperator_eq_zero_iff]
    exact nonempty_iso_iff_exists_isClearedHorizontal_and_isIso _
      (baseChangeProjection_comp_qShift R T q) E F a b (by
        have := I.isIso_pullback_map_pullback_map_tensorSheafι_pow n
          (baseChangeProjection R T) E.sheaf.obj
        infer_instance) ha hb
  obtain ⟨J, ⟨hfg, hJ, hW, hS⟩, -⟩ :=
    existsUnique_fg_cutsOutOn_isIso_of_hasNonpositiveInvariantDegrees
      (B := E.sheaf ⊗ L) (C := Y) h hc (fun S _ _ g ↦ op S g) (by
        intro S T _ _ _ _ _ _ g
        exact modulesPullHom_horizontalOperator S T (sq S) (sq T)
          (⟨(ht S T).symm⟩ : CommSq (s T) (baseChangeProjection S T)
            (baseChangeProjection S T) (s S))
          (baseChangeProjection_comp_baseChangeProjection R S T) a b g)
      (fun S _ _ c g ↦ (op S).map_smul c g) hr hd hle (by
        intro K _ _ _ g hg _
        have := (hs.at K).nonempty
        have := I.isIso_pullback_map_pullback_map_tensorSheafι_pow n
          (baseChangeProjection R K) E.sheaf.obj
        have hE := hs.toRational K
        have hF := hs'.toRational K
        rw [qShiftPullback_def] at hE hF
        refine ⟨_, _, _, ?_, ?_, hE, hF, ?_⟩
        · exact (FiniteLocallyFreeSheaf.pullbackCompιIso (baseChangeProjection R K)).app E.sheaf
        · exact (FiniteLocallyFreeSheaf.pullbackCompιIso (baseChangeProjection R K)).app F.sheaf
        · exact exists_toRational_of_isClearedHorizontal _
            (baseChangeProjection_comp_qShift R K q) E F a b inferInstance ha hb
            ((horizontalOperator_eq_zero_iff ..).mp hg))
  have he' : Iso = fun (T : Type u) [CommRing T] [Algebra R T] ↦ ∃ g, op T g = 0 ∧ IsIso g := by
    funext T _ _
    exact propext (he T)
  rw [← he'] at hJ hW
  have he'' : FppfLocallyIsomorphic q E F = FppfLocally Iso := by
    funext T _ _
    exact propext (fppfLocallyIsomorphic_iff ..)
  rw [← he''] at hJ
  refine ⟨J, ⟨hfg, hJ, hW, ?_⟩, fun I hI ↦ hI.2.1.unique hJ⟩
  intro S _ _
  obtain ⟨hz, hscalar⟩ := hS S
  refine ⟨by rw [he']; exact hz, ?_⟩
  rw [qShiftPullback_def]
  let p := baseChangeProjection R S
  have e := baseChangeProjection_comp_qShift R S q
  let g := RelativeDifferenceConnection.toModuleHom p e E F
  have H (i : (pullback p e I).obj E ≅ (pullback p e I).obj F) :
      op S (g i.hom) = 0 ∧ IsIso (g i.hom) := by
    have := (I.comap p).isAffineHom_support_compl_ι_of_locallyPrincipal (hT S).locallyPrincipal
    have := (hT S).isSchemeTheoreticallyDominant_support_compl_ι
    exact ⟨(horizontalOperator_eq_zero_iff ..).mpr
      (isClearedHorizontal_toModuleHom p e E F a b ha hb i.hom),
      (isIso_toModuleHom_iff ..).mpr i.isIso_hom⟩
  intro i j
  refine (existsUnique_congr ?_).mp
    (hscalar _ _ (H i).1 (H j).1 (H i).2 (H j).2)
  intro c
  unfold g
  erw [RelativeDifferenceConnection.toModuleHom_def p e E F i.hom,
    RelativeDifferenceConnection.toModuleHom_def p e E F j.hom]
  erw [FiniteLocallyFreeSheaf.toModuleHom_def, FiniteLocallyFreeSheaf.toModuleHom_def,
    ← Linear.comp_smul, ← Linear.smul_comp, cancel_epi, cancel_mono]
  rfl

private theorem exists_isAffineOpen_isomorphism_and_scalar
    (hrI : I.IsRelativeEffectiveCartier (projectiveLine R ↘ Spec (.of R)))
    (hr : ∀ p, fiberRank E.sheaf p ≤ fiberRank F.sheaf p)
    (hd : ∀ p, 0 < fiberDegree E.sheaf p)
    (hle : ∀ p, fiberDegree F.sheaf p ≤ fiberDegree E.sheaf p)
    (hs : HasNonpositiveGeometricInvariantDegrees q E)
    (hs' : HasNonpositiveGeometricInvariantDegrees q F) (x : Spec (.of R)) :
    ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
    let A := Γ(Spec (.of R), U)
    let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
    ∃ J : Ideal A, J.FG ∧
      J.CutsOutOn (FppfLocallyIsomorphic (q.map (algebraMap R A : R →* A))
        (D(A).obj E) (D(A).obj F)) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        (i j : E ≅ F), ∃! c : Tˣ,
          (c : T) • (Scheme.Modules.pullback (baseChangeProjection R T)).map i.hom.hom.hom.hom =
            (Scheme.Modules.pullback (baseChangeProjection R T)).map j.hom.hom.hom.hom := by
  obtain ⟨U, hx, hu, P, Q, d, hP, hp, _, hq, h⟩ :=
    exists_isAffineOpen_presentsPullbackHom R E.sheaf F.sheaf x
  refine ⟨U, hx, hu, ?_⟩
  let A := Γ(Spec (.of R), U)
  let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
  have : Module.Finite A P := hP
  have : Module.Free A P := hp
  have : Module.Free A Q := hq
  have : Module.Projective A P := Module.Projective.of_free
  have : Module.Projective A Q := Module.Projective.of_free
  obtain ⟨J, ⟨hfg, hj, -, hS⟩, -⟩ :=
    existsUnique_fg_cutsOutOn_fppfLocallyIsomorphic_of_presentsPullbackHom
      (E := D(A).obj E) (F := D(A).obj F) (d := d)
      (by rw [qShiftPullback_obj_sheaf, qShiftPullback_obj_sheaf]; exact h)
      (iSup_coordinateOpens_eq_top A)
      (hrI.comap_of_isPullback (isPullback_baseChangeProjection R A))
      (by intro p; simp only [qShiftPullback_obj_sheaf, fiberRank_pullback]; exact hr _)
      (by intro p; simp only [qShiftPullback_obj_sheaf, fiberDegree_pullback]; exact hd _)
      (by intro p; simp only [qShiftPullback_obj_sheaf, fiberDegree_pullback]; exact hle _)
      (hs.qShiftPullback A) (hs'.qShiftPullback A)
  refine ⟨J, hfg, hj, ?_⟩
  intro T _ _ _ _ i j
  let B := D(A) ⋙ qShiftPullback (q.map (algebraMap R A : R →* A)) T
    (I.comap (baseChangeProjection R A))
  refine (existsUnique_congr ?_).mp ((hS T).2 (B.mapIso i) (B.mapIso j))
  intro c
  let e := Functor.isoWhiskerRight (qShiftPullbackCompForget q A T I)
    (Scheme.Modules.isFiniteLocallyFree (projectiveLine T)).ι
  refine (e.smul_map_eq_map_iff (c : T) i.hom j.hom).trans ?_
  simp only [Functor.comp_map, forget_map]
  rw [qShiftPullback_def, pullback_map_hom, pullback_map_hom]
  exact (FiniteLocallyFreeSheaf.pullbackCompιIso (baseChangeProjection R T)).smul_map_eq_map_iff
    (c : T) i.hom.hom.hom j.hom.hom.hom

/-- For a connection of positive fiber degree, the base units are exactly its
automorphisms if, on every geometric fiber, each nonzero proper invariant generic
subspace has saturation of nonpositive degree. -/
theorem HasNonpositiveGeometricInvariantDegrees.bijective_scalarAut
    (hs : HasNonpositiveGeometricInvariantDegrees q E)
    (hrI : I.IsRelativeEffectiveCartier (projectiveLine R ↘ Spec (.of R)))
    (hd : ∀ p, 0 < fiberDegree E.sheaf p) :
    Function.Bijective (scalarAut E R) := by
  rw [bijective_scalarAut_iff]
  intro j
  apply Scheme.Modules.existsUnique_units_smul_eq_of_isAffineOpen
    (fun T _ _ ↦ projectiveLine T) (fun T _ _ ↦ baseChangeProjection R T)
    (fun T _ _ ↦ isPullback_baseChangeProjection R T)
  intro x
  obtain ⟨U, hx, hu, J, _, _, h⟩ :=
    exists_isAffineOpen_isomorphism_and_scalar hrI (fun _ ↦ le_rfl) hd (fun _ ↦ le_rfl) hs hs x
  refine ⟨U, hx, hu, ?_⟩
  intro A _
  exact ⟨(h A (Iso.refl E) j).exists, fun T _ _ _ _ _ _ _ ↦ (h T (Iso.refl E) j).unique⟩

/-- Two horizontal isomorphisms over an arbitrary affine base differ by a unique
unit of the base. Only the source connection needs the fiberwise hypotheses. -/
theorem HasNonpositiveGeometricInvariantDegrees.existsUnique_scalarHom_comp_eq
    (hs : HasNonpositiveGeometricInvariantDegrees q E)
    (hrI : I.IsRelativeEffectiveCartier (projectiveLine R ↘ Spec (.of R)))
    (hd : ∀ p, 0 < fiberDegree E.sheaf p) (i j : E ≅ F) :
    ∃! c : Rˣ, scalarHom E (c : R) ≫ i.hom = j.hom :=
  (bijective_scalarAut_iff_existsUnique E i).mp (hs.bijective_scalarAut hrI hd) j

/-- On an arbitrary affine base, the fppf isomorphism locus of the two connections
is defined by a unique finitely generated ideal. The rank, degree and invariant
subspace conditions are fiberwise. No global presentation of relative Hom is needed. -/
theorem existsUnique_fg_cutsOutOn_fppfLocallyIsomorphic
    (hrI : I.IsRelativeEffectiveCartier (projectiveLine R ↘ Spec (.of R)))
    (hr : ∀ p, fiberRank E.sheaf p ≤ fiberRank F.sheaf p)
    (hd : ∀ p, 0 < fiberDegree E.sheaf p)
    (hle : ∀ p, fiberDegree F.sheaf p ≤ fiberDegree E.sheaf p)
    (hs : HasNonpositiveGeometricInvariantDegrees q E)
    (hs' : HasNonpositiveGeometricInvariantDegrees q F) :
    ∃! J : Ideal R, J.FG ∧ J.CutsOutOn (FppfLocallyIsomorphic q E F) := by
  let Iso := fun (T : Type u) [CommRing T] [Algebra R T] ↦ Nonempty (D(T).obj E ≅ D(T).obj F)
  suffices hh : ∃ J : Ideal R, J.FG ∧ ∀ (T : Type u) [CommRing T] [Algebra R T],
      FppfLocally Iso T ↔ J ≤ RingHom.ker (algebraMap R T) by
    obtain ⟨J, hfg, hj⟩ := hh
    have H : J.CutsOutOn (FppfLocallyIsomorphic q E F) :=
      Ideal.CutsOutOn.self_iff.mpr fun T _ _ ↦ (fppfLocallyIsomorphic_iff ..).trans (hj T)
    exact ⟨J, ⟨hfg, H⟩, fun W hW ↦ hW.2.unique H⟩
  apply exists_fg_fppfLocally_iff_le_ker_of_isAffineOpen
  · exact fun T _ _ B _ _ _ _ ↦ nonempty_iso_qShiftPullback_of_tower q E F T B
  intro x
  obtain ⟨U, hx, hu, J, hfg, hj, -⟩ :=
    exists_isAffineOpen_isomorphism_and_scalar hrI hr hd hle hs hs' x
  refine ⟨U, hx, hu, ?_⟩
  let A := Γ(Spec (.of R), U)
  let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
  refine ⟨J, hfg, Ideal.CutsOutOn.of_isScalarTower ?_⟩
  intro T _ _ _ _
  exact (fppfLocallyIsomorphic_iff q E F T).symm.trans
    ((fppfLocallyIsomorphic_qShiftPullback_iff q E F A T).symm.trans
      (Ideal.CutsOutOn.self_iff.mp hj T))

/-- The ideal cutting out local isomorphism extends to the corresponding ideal
for the pulled-back connections over any coefficient algebra. -/
theorem _root_.Ideal.CutsOutOn.qShiftPullback {J : Ideal R}
    (h : J.CutsOutOn (FppfLocallyIsomorphic q E F)) (A : Type u) [CommRing A] [Algebra R A] :
    (J.map (algebraMap R A)).CutsOutOn
      (FppfLocallyIsomorphic (q.map (algebraMap R A : R →* A)) (D(A).obj E) (D(A).obj F)) := by
  apply Ideal.CutsOutOn.self_iff.mpr
  intro T _ _
  let : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A T := .of_algebraMap_eq' rfl
  rw [fppfLocallyIsomorphic_qShiftPullback_iff, Ideal.CutsOutOn.self_iff.mp h,
    Ideal.map_le_iff_le_comap, RingHom.comap_ker]
  rfl

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
