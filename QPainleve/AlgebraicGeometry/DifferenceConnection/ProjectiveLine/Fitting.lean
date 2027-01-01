/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.Intertwiner
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Isomorphism
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Family

/-!
# The closed locus of locally isomorphic horizontal solutions

On a chart carrying a presentation of Hom, impose a homogeneous condition
on bundle maps. It suffices to recognize its geometric solutions as horizontal
maps between connections satisfying the invariant degree bound. The equations
then detect local existence on arbitrary test algebras and are independent of
the presentation. For degree one the rank comparison holds in particular at equal ranks.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Descent TauCeti.FunctorOfPoints
open TauCeti.AlgebraicGeometry.RationalDifferenceConnection

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {E F B C : FiniteLocallyFreeSheaf (projectiveLine R)}
    {P : Type u} {Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]
    {ι : Type*} {U : ι → (projectiveLine R).Opens} {d : P →ₗ[R] Q}

local notation "G(" S ")" => pullback (baseChangeProjection R S)
local notation "hdim(" K ")" =>
  le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine K) K)

/-- One finitely generated ideal detects isomorphisms satisfying the condition
both on fppf covering families and on finite principal open covers. Only the
geometric fibres need a comparison with rational difference connections.
One such isomorphism freely generates all solutions over the test algebra,
and the other isomorphisms are precisely its unit multiples. -/
theorem existsUnique_fg_cutsOutOn_isIso_of_hasNonpositiveInvariantDegrees
    (h : PresentsPullbackHom U E F.obj d) (hc : ⨆ i, U i = ⊤)
    (D : ∀ (S : Type u) [CommRing S] [Algebra R S],
      ((G(S)).obj E.obj ⟶ (G(S)).obj F.obj) → ((G(S)).obj B.obj ⟶ (G(S)).obj C.obj))
    (hn : ∀ (S T : Type u) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
      [Algebra S T] [IsScalarTower R S T] (f : ((G(S)).obj E.obj ⟶ (G(S)).obj F.obj)),
      let p := baseChangeProjection R T
      let g := baseChangeProjection S T
      let w := baseChangeProjection_comp_baseChangeProjection R S T
      modulesPullHom (D S f) g p p w w = D T (modulesPullHom f g p p w w))
    (hs : ∀ (S : Type u) [CommRing S] [Algebra R S] (s : S) f, D S (s • f) = s • D S f)
    (hr : ∀ p, fiberRank E p ≤ fiberRank F p)
    (hd : ∀ p, 0 < fiberDegree E p)
    (hle : ∀ p, fiberDegree F p ≤ fiberDegree E p)
    (hh : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] g, D K g = 0 → g ≠ 0 →
      ∃ (σ : projectiveLine K ≅ projectiveLine K) (X Y : RationalDifferenceConnection σ)
        (i : X.bundle.obj ≅ (G(K)).obj E.obj) (j : Y.bundle.obj ≅ (G(K)).obj F.obj),
        X.HasNonpositiveInvariantDegrees K hdim(K) ∧
        Y.HasNonpositiveInvariantDegrees K hdim(K) ∧
        ∃ f : X ⟶ Y, i.hom ≫ g = f.hom.hom.hom ≫ j.hom) :
    let Iso := fun (T : Type u) [CommRing T] [Algebra R T] ↦ ∃ f, D T f = 0 ∧ IsIso f
    ∃! J : Ideal R, J.FG ∧ J.CutsOutOn (FppfLocally Iso) ∧ J.CutsOutOn (HasFppfWitness Iso) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        ((∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s, Iso (Localization.Away r)) ↔
          J ≤ RingHom.ker (algebraMap R S)) ∧
        (∀ f g, D S f = 0 → D S g = 0 → IsIso f → IsIso g → ∃! c : Sˣ, (c : S) • f = g) ∧
        ∀ f g, D S f = 0 → D S g = 0 → IsIso f → ∃! c : S, c • f = g := by
  intro Iso
  obtain ⟨J, hfg, hj⟩ :=
    exists_fg_hasFppfWitness_isIso_iff_le_ker (B := B) (C := C) h hc D hn hs
  have hp (p : PrimeSpectrum R) : 0 < fiberRank F p := by
    refine lt_of_lt_of_le (Nat.pos_of_ne_zero ?_) (hr p)
    exact fun hz ↦ (hd p).ne' (fiberDegree_eq_zero_of_fiberRank_eq_zero E p hz)
  have hi (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K]
      (g : (G(K)).obj E.obj ⟶ (G(K)).obj F.obj) (hg : D K g = 0) (hne : g ≠ 0) : IsIso g := by
    obtain ⟨σ, X, Y, i, j, hx, hy, f, hf⟩ := hh K g hg hne
    exact isIso_of_hasNonpositiveInvariantDegrees_of_fiberRank_le
      (hr _) (hd _) (hle _) i j hx hy g hne f hf
  have hJ : J.CutsOutOn (HasFppfWitness Iso) := by
    apply Ideal.CutsOutOn.self_iff.mpr
    intro S _ _
    exact (hj S (fun q ↦ hp _) (fun K _ _ _ _ _ ↦ hi K)).1
  refine ⟨J, ⟨hfg, hJ.fppfLocally, hJ, ?_⟩, fun I hI ↦ hI.2.1.unique hJ.fppfLocally⟩
  intro S _ _
  exact (hj S (fun q ↦ hp _) (fun K _ _ _ _ _ ↦ hi K)).2

end TauCeti.AlgebraicGeometry.projectiveLine
