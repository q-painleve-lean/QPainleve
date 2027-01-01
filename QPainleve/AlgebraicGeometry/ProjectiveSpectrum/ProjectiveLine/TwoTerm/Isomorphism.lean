/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Equations
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Solutions
import QPainleve.LinearAlgebra.Dual.FinitePresentation

/-!
# The local isomorphism locus of a homogeneous condition on bundle morphisms

The extra condition takes values in bundle morphisms and commutes with
base change. Equalities of two such expressions can be imposed by taking
their difference. The ideal tests local existence on the test algebra itself.
-/

public section

open CategoryTheory Module AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Descent TauCeti.FunctorOfPoints

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {E F : FiniteLocallyFreeSheaf (projectiveLine R)}
    {P : Type u} {Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]

local notation "G(" S ")" => pullback (baseChangeProjection R S)

/-- Transfer the local isomorphism test to a predicate on morphisms presented
as the image of a kernel on every test algebra. The geometric criterion and
the uniqueness of scalar multiples are stated on actual bundle maps. -/
theorem exists_fg_hasFppfWitness_isIso_iff_le_ker_of_range
    (d : P →ₗ[R] Q)
    (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
      LinearMap.ker (d.baseChange T) →ₗ[T] ((G(T)).obj E.obj ⟶ (G(T)).obj F.obj))
    (he : ∀ (T : Type u) [CommRing T] [Algebra R T], Function.Injective (e T))
    (hnat : ∀ (S T : Type u) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
      [Algebra S T] [IsScalarTower R S T] (x : LinearMap.ker (d.baseChange S))
      (y : LinearMap.ker (d.baseChange T)),
      y.val = (IsScalarTower.toAlgHom R S T).toLinearMap.rTensor P x.val →
      let w := baseChangeProjection_comp_baseChangeProjection R S T
      modulesPullHom (e S x) (baseChangeProjection S T) (baseChangeProjection R T)
        (baseChangeProjection R T) w w = e T y)
    (A : ∀ (T : Type u) [CommRing T] [Algebra R T],
      ((G(T)).obj E.obj ⟶ (G(T)).obj F.obj) → Prop)
    (hA : ∀ (T : Type u) [CommRing T] [Algebra R T] f, f ∈ Set.range (e T) ↔ A T f) :
    ∃ J : Ideal R, J.FG ∧ ∀ (S : Type u) [CommRing S] [Algebra R S],
      (∀ q : PrimeSpectrum S, 0 < fiberRank F (PrimeSpectrum.comap (algebraMap R S) q)) →
      (∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
        [IsScalarTower R S K] f, A K f → f ≠ 0 → IsIso f) →
      let Iso := fun (T : Type u) [CommRing T] [Algebra R T] ↦ ∃ f, A T f ∧ IsIso f
      (HasFppfWitness Iso S ↔ J ≤ RingHom.ker (algebraMap R S)) ∧
      ((∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s, Iso (Localization.Away r)) ↔
        J ≤ RingHom.ker (algebraMap R S)) ∧
      (∀ f g, A S f → A S g → IsIso f → IsIso g → ∃! c : Sˣ, (c : S) • f = g) ∧
      ∀ f g, A S f → A S g → IsIso f → ∃! c : S, c • f = g := by
  have := LinearMap.finitePresentation_coker_dualMap d
  refine ⟨fittingIdeal R (Dual R P ⧸ LinearMap.range d.dualMap) 0, fittingIdeal_fg 0, ?_⟩
  intro S _ _ hp hi Iso
  have hL := isIsoLocus_of_isIso_of_ne_zero (E := E) (F := F)
    d (fun T _ _ ↦ e T) hnat (fun T _ _ ↦ (e T).map_smul) S hp (by
      intro K _ _ _ _ _ x hx
      exact hi K _ ((hA K _).mp ⟨x, rfl⟩) (by
        rwa [Ne, map_eq_zero_iff _ (he K)]))
  have hIso (T : Type u) [CommRing T] [Algebra R T] : Iso T ↔ ∃ x, IsIso (e T x) := by
    simp only [Iso, ← hA, Set.exists_range_iff]
  have compare (f g) (hf : A S f) (hg : A S g) (hfi : IsIso f) :
      (IsIso g → ∃! c : Sˣ, (c : S) • f = g) ∧ ∃! c : S, c • f = g := by
    obtain ⟨x, rfl⟩ := (hA S _).mpr hf
    obtain ⟨y, rfl⟩ := (hA S _).mpr hg
    simp only [← LinearMap.map_smul, (he S).eq_iff]
    refine ⟨fun hgi ↦ ?_, (hL.bijective_toSpanSingleton hfi).existsUnique y⟩
    exact hL.existsUnique_smul_eq x y hfi hgi
  refine ⟨?_, ?_, fun f g hf hg hfi ↦ (compare f g hf hg hfi).1,
    fun f g hf hg hfi ↦ (compare f g hf hg hfi).2⟩
  · rw [hasFppfWitness_iff]
    simp only [hIso]
    exact (hasFppfWitness_iff _ S).symm.trans hL.hasFppfWitness_iff
  · simp only [hIso]
    exact hL.exists_finset_iff

variable {ι : Type*} {U : ι → (projectiveLine R).Opens} {d : P →ₗ[R] Q}
    {B C : FiniteLocallyFreeSheaf (projectiveLine R)}

/-- The same finite equations test fppf and Zariski local existence of
isomorphisms satisfying the condition. They work on any test algebra where the
target has positive rank and all nonzero geometric solutions are isomorphisms.
One invertible solution generates all solutions freely and the invertible ones
are precisely its unit multiples. -/
theorem exists_fg_hasFppfWitness_isIso_iff_le_ker
    (h : PresentsPullbackHom U E F.obj d) (hc : ⨆ i, U i = ⊤)
    (D : ∀ (S : Type u) [CommRing S] [Algebra R S],
      ((G(S)).obj E.obj ⟶ (G(S)).obj F.obj) → ((G(S)).obj B.obj ⟶ (G(S)).obj C.obj))
    (hn : ∀ (S T : Type u) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
      [Algebra S T] [IsScalarTower R S T] (f : ((G(S)).obj E.obj ⟶ (G(S)).obj F.obj)),
      let p := baseChangeProjection R T
      let g := baseChangeProjection S T
      let w := baseChangeProjection_comp_baseChangeProjection R S T
      modulesPullHom (D S f) g p p w w = D T (modulesPullHom f g p p w w))
    (hs : ∀ (S : Type u) [CommRing S] [Algebra R S] (s : S) f, D S (s • f) = s • D S f) :
    ∃ J : Ideal R, J.FG ∧ ∀ (S : Type u) [CommRing S] [Algebra R S],
      (∀ q : PrimeSpectrum S, 0 < fiberRank F (PrimeSpectrum.comap (algebraMap R S) q)) →
      (∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
        [IsScalarTower R S K] f, D K f = 0 → f ≠ 0 → IsIso f) →
      let Iso := fun (T : Type u) [CommRing T] [Algebra R T] ↦ ∃ f, D T f = 0 ∧ IsIso f
      (HasFppfWitness Iso S ↔ J ≤ RingHom.ker (algebraMap R S)) ∧
      ((∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s, Iso (Localization.Away r)) ↔
        J ≤ RingHom.ker (algebraMap R S)) ∧
      (∀ f g, D S f = 0 → D S g = 0 → IsIso f → IsIso g → ∃! c : Sˣ, (c : S) • f = g) ∧
      ∀ f g, D S f = 0 → D S g = 0 → IsIso f → ∃! c : S, c • f = g := by
  obtain ⟨m, a, e, he, hD, hnat⟩ :=
    exists_range_ker_prod_eq_of_presentsPullbackHom (B := B) (C := C) h hc D hn hs
  exact exists_fg_hasFppfWitness_isIso_iff_le_ker_of_range (E := E) (F := F)
    (d.prod a) e he hnat (fun T _ _ f ↦ D T f = 0) fun T _ _ f ↦ by
      rw [hD, Set.mem_ofPred_eq]

end TauCeti.AlgebraicGeometry.projectiveLine
