/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.LocalIso
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Scalar.Iso
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Family
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.Invariants
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Hom
import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.Flagged
import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.Rigidity
import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.AffineOpen
import QPainleve.AlgebraicGeometry.Modules.Descent.Scalar.AffineOpen
import QPainleve.CategoryTheory.Linear.MapScalar

/-! # The isomorphism locus of two relative projective-line shift connections -/

public section

open CategoryTheory AlgebraicGeometry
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
isomorphisms, when they exist, differ by unique scalar units. Each of them
freely generates the full module of horizontal morphisms. -/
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
      (∀ i j : D(S).obj E ≅ D(S).obj F,
        ∃! c : Sˣ, (c : S) • i.hom.hom.hom.hom = j.hom.hom.hom.hom) ∧
      ∀ i j : D(S).obj E ⟶ D(S).obj F, IsIso i →
        ∃! c : S, c • i.hom.hom.hom = j.hom.hom.hom := by
  intro Iso
  have hp (p : PrimeSpectrum R) : 0 < fiberRank F.sheaf p :=
    (Nat.pos_of_ne_zero (mt (fiberDegree_eq_zero_of_fiberRank_eq_zero E.sheaf p)
      (hd p).ne')).trans_le (hr p)
  have hi (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K]
      (f : D(K).obj E ⟶ D(K).obj F) : f ≠ 0 → IsIso f :=
    (hs.at K).isIso_of_ne_zero (hs'.at K) (hr _) (hd _) (hle _) f
  -- The empty family imposes no flag equations.
  let X : PEmpty.{1} → Scheme.{u} := PEmpty.elim
  have : ∀ i, (X i).Over (Spec (.of R)) := fun i ↦ i.elim
  have : ∀ i, AlgebraicGeometry.IsFinite (X i ↘ Spec (.of R)) := fun i ↦ i.elim
  let j : ∀ i, X i ⟶ projectiveLine R := fun i ↦ i.elim
  have : ∀ i, (j i).IsOver (Spec (.of R)) := fun i ↦ i.elim
  have H := existsUnique_fg_cutsOutOn_iso_image_eq_of_isIso_of_ne_zero E F
    (τ := fun T _ _ ↦ (qShift T (q.map (algebraMap R T))).hom)
    (fun T _ _ ↦ baseChangeProjection_comp_qShift R T q) h hc hrI j (k := fun _ ↦ 0)
    (fun i ↦ i.elim) (fun i ↦ i.elim) hp (by
      intro K _ _ _
      specialize hi K
      rw [qShiftPullback_def] at hi
      exact fun f _ ↦ hi f)
  simp only [Scheme.Hom.mapsToAffineRestrictionSteps_iff,
    Scheme.Hom.mapsOntoAffineRestrictionSteps_iff, IsEmpty.forall_iff, exists_true_iff_nonempty,
    forall_true_left] at H
  obtain ⟨J, ⟨hfg, hJ, hW, hS⟩, -⟩ := H
  have he : FppfLocallyIsomorphic q E F = FppfLocally Iso := by
    funext T _ _
    exact propext (fppfLocallyIsomorphic_iff ..)
  simp only [Iso, qShiftPullback_def] at he ⊢
  rw [← he] at hJ
  refine ⟨J, ⟨hfg, hJ, hW, ?_⟩, fun I hI ↦ hI.2.1.unique hJ⟩
  intro S _ _
  obtain ⟨hz, hscalar, hmul⟩ := hS S
  refine ⟨hz, ?_, ?_⟩
  · rw [qShiftPullback_def]
    intro i j
    refine (existsUnique_congr ?_).mp (hscalar i j)
    exact fun c ↦ smul_toModuleHom_eq_iff _ _ E F (c : S) i.hom j.hom
  · rw [qShiftPullback_def]
    intro i j hi
    exact (existsUnique_congr fun c ↦ smul_toModuleHom_eq_iff _ _ E F c i j).mp (hmul i j hi)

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
        (i j : E ⟶ F), IsIso i → ∃! c : T,
          c • (Scheme.Modules.pullback (baseChangeProjection R T)).map i.hom.hom.hom =
            (Scheme.Modules.pullback (baseChangeProjection R T)).map j.hom.hom.hom := by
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
  intro T _ _ _ _ i j hi
  let B := D(A) ⋙ qShiftPullback (q.map (algebraMap R A : R →* A)) T
    (I.comap (baseChangeProjection R A))
  refine (existsUnique_congr ?_).mp ((hS T).2.2 (B.map i) (B.map j) inferInstance)
  intro c
  let e := Functor.isoWhiskerRight (qShiftPullbackCompForget q A T I)
    (Scheme.Modules.isFiniteLocallyFree (projectiveLine T)).ι
  refine (e.smul_map_eq_map_iff c i j).trans ?_
  simp only [Functor.comp_map, forget_map]
  rw [qShiftPullback_def, pullback_map_hom, pullback_map_hom]
  exact (FiniteLocallyFreeSheaf.pullbackCompιIso (baseChangeProjection R T)).smul_map_eq_map_iff
    c i.hom.hom j.hom.hom

/-- Every horizontal endomorphism comes from a unique base scalar. The
geometric hypotheses concern the fibres alone. The conclusion holds on
the given affine base, including nilpotent thickenings. -/
theorem HasNonpositiveGeometricInvariantDegrees.bijective_scalarHom
    (hs : HasNonpositiveGeometricInvariantDegrees q E)
    (hrI : I.IsRelativeEffectiveCartier (projectiveLine R ↘ Spec (.of R)))
    (hd : ∀ p, 0 < fiberDegree E.sheaf p) :
    Function.Bijective (scalarHom E (R := R)) := by
  rw [bijective_scalarHom_iff_existsUnique E (Iso.refl E)]
  intro j
  simp_rw [scalarHom_comp_eq_iff]
  apply Scheme.Modules.existsUnique_smul_eq_of_isAffineOpen
    (fun T _ _ ↦ projectiveLine T) (fun T _ _ ↦ baseChangeProjection R T)
    (fun T _ _ ↦ isPullback_baseChangeProjection R T)
  intro x
  obtain ⟨U, hx, hu, J, _, _, h⟩ :=
    exists_isAffineOpen_isomorphism_and_scalar hrI (fun _ ↦ le_rfl) hd (fun _ ↦ le_rfl) hs hs x
  refine ⟨U, hx, hu, ?_⟩
  intro A _
  exact ⟨(h A (𝟙 E) j inferInstance).exists,
    fun T _ _ _ _ _ _ _ ↦ (h T (𝟙 E) j inferInstance).unique⟩

/-- For a connection of positive fiber degree, the base units are exactly its
automorphisms if, on every geometric fiber, each nonzero proper invariant generic
subspace has saturation of nonpositive degree. -/
theorem HasNonpositiveGeometricInvariantDegrees.bijective_scalarAut
    (hs : HasNonpositiveGeometricInvariantDegrees q E)
    (hrI : I.IsRelativeEffectiveCartier (projectiveLine R ↘ Spec (.of R)))
    (hd : ∀ p, 0 < fiberDegree E.sheaf p) :
    Function.Bijective (scalarAut E R) :=
  bijective_scalarAut_of_bijective_scalarHom E (hs.bijective_scalarHom hrI hd)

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
