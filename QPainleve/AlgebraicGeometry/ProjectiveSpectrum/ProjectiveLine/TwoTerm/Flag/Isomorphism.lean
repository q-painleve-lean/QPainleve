/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Family
public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineEvaluation.Incidence
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.Invariants
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Equations
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Flag.Equations
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Isomorphism
import QPainleve.LinearAlgebra.TensorProduct.Kernel.Prod

/-!
# The local isomorphism locus with flags on affine restrictions

Append incidence equations to a homogeneous condition on bundle morphisms.
It suffices to check geometric invertibility on nonzero solutions satisfying
the inclusions. The resulting ideal tests exact preservation of the steps by
an isomorphism after arbitrary base change.
-/

public section

open CategoryTheory Module AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Hom
open TauCeti.AlgebraicGeometry.Descent TauCeti.FunctorOfPoints

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {E F B C : FiniteLocallyFreeSheaf (projectiveLine R)}
    {P : Type u} {Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]
    {ι : Type*} {U : ι → (projectiveLine R).Opens} {d : P →ₗ[R] Q}

local notation "G(" S ")" => pullback (baseChangeProjection R S)

/-- Append flag equations to any kernel presentation. The ideal is fixed
before the test algebra is chosen. Only fibres over that algebra need the
rank and invertibility hypotheses. -/
theorem exists_fg_hasFppfWitness_isIso_image_eq_iff_le_ker_of_range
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
    (hA : ∀ (T : Type u) [CommRing T] [Algebra R T] f, f ∈ Set.range (e T) ↔ A T f)
    {α : Type*} [Finite α] {X : α → Scheme.{u}} [∀ i, (X i).Over (Spec (.of R))]
    [∀ i, IsAffine (X i)]
    (j : ∀ i, X i ⟶ projectiveLine R) [∀ i, (j i).IsOver (Spec (.of R))]
    {k : α → ℕ} (L : ∀ i, Grassmannian R Γ((pullback (j i)).obj E.obj, ⊤) (k i))
    (M : ∀ i, Grassmannian R Γ((pullback (j i)).obj F.obj, ⊤) (k i))
    (hfg : ∀ i, (L i).toSubmodule.FG) :
    let Preserves := fun (T : Type u) [CommRing T] [Algebra R T]
        (f : (G(T)).obj E.obj ⟶ (G(T)).obj F.obj) ↦ ∀ i,
        let p := baseChangeProjection R T
        Set.MapsTo (((pullback (Limits.pullback.snd (j i) p)).map f).app ⊤)
          (affineRestrictionStep (S := T) (p := p) (j i) E.obj (L i).toSubmodule)
          (affineRestrictionStep (S := T) (p := p) (j i) F.obj (M i).toSubmodule)
    let Identifies := fun (T : Type u) [CommRing T] [Algebra R T]
        (f : (G(T)).obj E.obj ⟶ (G(T)).obj F.obj) ↦ ∀ i,
        let p := baseChangeProjection R T
        ((pullback (Limits.pullback.snd (j i) p)).map f).app ⊤ ''
          (affineRestrictionStep (S := T) (p := p) (j i) E.obj (L i).toSubmodule : Set _) =
          (affineRestrictionStep (S := T) (p := p) (j i) F.obj (M i).toSubmodule : Set _)
    let Iso := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      ∃ f, A T f ∧ IsIso f ∧ Identifies T f
    ∃ J : Ideal R, J.FG ∧ ∀ (S : Type u) [CommRing S] [Algebra R S],
      (∀ q : PrimeSpectrum S, 0 < fiberRank F (PrimeSpectrum.comap (algebraMap R S) q)) →
      (∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
        [IsScalarTower R S K] f, A K f →
        Preserves K f → f ≠ 0 → IsIso f) →
      (HasFppfWitness Iso S ↔ J ≤ RingHom.ker (algebraMap R S)) ∧
      ((∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s, Iso (Localization.Away r)) ↔
        J ≤ RingHom.ker (algebraMap R S)) ∧
      ∀ f g, A S f → A S g → IsIso f → Preserves S f → Preserves S g →
        ∃! c : S, c • f = g := by
  intro Preserves Identifies Iso
  obtain ⟨n, b, hb⟩ :=
    exists_baseChange_apply_eq_zero_iff_forall_mapsTo_affineRestrictionStep
      (E := E.obj) (F := F.obj) d (fun S _ _ ↦ e S) hnat
      (fun S _ _ ↦ (e S).map_smul) j
      (fun i ↦ (L i).toSubmodule) (fun i ↦ (M i).toSubmodule) hfg
  let δ := d.prod b
  let hk (S : Type u) [CommRing S] [Algebra R S] := d.ker_prod_baseChange_le b S
  let ev (S : Type u) [CommRing S] [Algebra R S] := (e S).comp (Submodule.inclusion (hk S))
  let Good (T : Type u) [CommRing T] [Algebra R T]
      (f : (G(T)).obj E.obj ⟶ (G(T)).obj F.obj) := A T f ∧ Preserves T f
  have hr (T : Type u) [CommRing T] [Algebra R T]
      (f : (G(T)).obj E.obj ⟶ (G(T)).obj F.obj) :
      f ∈ Set.range (ev T) ↔ Good T f := by
    refine (d.mem_range_comp_inclusion_ker_prod_baseChange_iff b T (e T)
      (A := Preserves T) (hb T) f).trans ?_
    rw [hA]
  obtain ⟨J, hfgJ, hJ⟩ := exists_fg_hasFppfWitness_isIso_iff_le_ker_of_range (E := E) (F := F)
    δ (fun T _ _ ↦ ev T) (fun T _ _ ↦ (he T).comp (Submodule.inclusion_injective _))
    (fun S T _ _ _ _ _ _ x y hxy ↦ hnat S T
      (Submodule.inclusion (hk S) x) (Submodule.inclusion (hk T) y) hxy)
    (fun T _ _ ↦ Good T) hr
  have flag (T : Type u) [CommRing T] [Algebra R T]
      (f : (G(T)).obj E.obj ⟶ (G(T)).obj F.obj) [IsIso f] :
      Preserves T f ↔ Identifies T f :=
    forall_congr' fun i ↦ mapsTo_affineRestrictionStep_iff_image_eq_of_isIso (j i)
      (isPullback_baseChangeProjection R T) f (L i) (M i)
  have heq : Iso = fun (T : Type u) [CommRing T] [Algebra R T] ↦ ∃ f, Good T f ∧ IsIso f := by
    funext T _ _
    apply propext
    constructor
    · rintro ⟨f, hf, hfi, hflag⟩
      exact ⟨f, ⟨hf, (flag T f).mpr hflag⟩, hfi⟩
    · rintro ⟨f, ⟨hf, hflag⟩, hfi⟩
      exact ⟨f, hf, hfi, (flag T f).mp hflag⟩
  rw [heq]
  refine ⟨J, hfgJ, ?_⟩
  intro S _ _ hp hi
  obtain ⟨hw, hz, hmul⟩ := hJ S hp fun K _ _ _ _ _ f hf ↦ hi K f hf.1 hf.2
  exact ⟨hw, hz, fun f g hf hg hfi hfl hgl ↦ hmul f g ⟨hf, hfl⟩ ⟨hg, hgl⟩ hfi⟩

variable
    (h : PresentsPullbackHom U E F.obj d) (hc : ⨆ i, U i = ⊤)
    (D : ∀ (S : Type u) [CommRing S] [Algebra R S],
      ((pullback (baseChangeProjection R S)).obj E.obj
        ⟶ (pullback (baseChangeProjection R S)).obj F.obj) →
        ((pullback (baseChangeProjection R S)).obj B.obj
        ⟶ (pullback (baseChangeProjection R S)).obj C.obj))
    (hn : ∀ (S T : Type u) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
      [Algebra S T] [IsScalarTower R S T]
      (f : ((pullback (baseChangeProjection R S)).obj E.obj
        ⟶ (pullback (baseChangeProjection R S)).obj F.obj)),
      let p := baseChangeProjection R T
      let g := baseChangeProjection S T
      let w := baseChangeProjection_comp_baseChangeProjection R S T
      modulesPullHom (D S f) g p p w w = D T (modulesPullHom f g p p w w))
    (hs : ∀ (S : Type u) [CommRing S] [Algebra R S] (s : S) f, D S (s • f) = s • D S f)
    {α : Type*} [Finite α] {X : α → Scheme.{u}} [∀ i, (X i).Over (Spec (.of R))]
    [∀ i, IsAffine (X i)]
    (j : ∀ i, X i ⟶ projectiveLine R) [∀ i, (j i).IsOver (Spec (.of R))]
    {k : α → ℕ} (L : ∀ i, Grassmannian R Γ((pullback (j i)).obj E.obj, ⊤) (k i))
    (M : ∀ i, Grassmannian R Γ((pullback (j i)).obj F.obj, ⊤) (k i))
    (hfg : ∀ i, (L i).toSubmodule.FG)

include h hc hn hs hfg

/-- For a homogeneous equation on bundle maps, impose the steps on its
kernel and test invertibility only over the chosen algebra. -/
theorem exists_fg_hasFppfWitness_isIso_image_eq_iff_le_ker :
    let Preserves := fun (T : Type u) [CommRing T] [Algebra R T]
        (f : (G(T)).obj E.obj ⟶ (G(T)).obj F.obj) ↦ ∀ i,
        let p := baseChangeProjection R T
        Set.MapsTo (((pullback (Limits.pullback.snd (j i) p)).map f).app ⊤)
          (affineRestrictionStep (S := T) (p := p) (j i) E.obj (L i).toSubmodule)
          (affineRestrictionStep (S := T) (p := p) (j i) F.obj (M i).toSubmodule)
    let Identifies := fun (T : Type u) [CommRing T] [Algebra R T]
        (f : (G(T)).obj E.obj ⟶ (G(T)).obj F.obj) ↦ ∀ i,
        let p := baseChangeProjection R T
        ((pullback (Limits.pullback.snd (j i) p)).map f).app ⊤ ''
          (affineRestrictionStep (S := T) (p := p) (j i) E.obj (L i).toSubmodule : Set _) =
          (affineRestrictionStep (S := T) (p := p) (j i) F.obj (M i).toSubmodule : Set _)
    let Iso := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      ∃ f, D T f = 0 ∧ IsIso f ∧ Identifies T f
    ∃ J : Ideal R, J.FG ∧ ∀ (S : Type u) [CommRing S] [Algebra R S],
      (∀ q : PrimeSpectrum S, 0 < fiberRank F (PrimeSpectrum.comap (algebraMap R S) q)) →
      (∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
        [IsScalarTower R S K] f, D K f = 0 →
        Preserves K f → f ≠ 0 → IsIso f) →
      (HasFppfWitness Iso S ↔ J ≤ RingHom.ker (algebraMap R S)) ∧
      ((∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s, Iso (Localization.Away r)) ↔
        J ≤ RingHom.ker (algebraMap R S)) ∧
      ∀ f g, D S f = 0 → D S g = 0 → IsIso f → Preserves S f → Preserves S g →
        ∃! c : S, c • f = g := by
  intro Preserves Identifies Iso
  obtain ⟨m, a, e, he, hD, hnat⟩ :=
    exists_range_ker_prod_eq_of_presentsPullbackHom (B := B) (C := C) h hc D hn hs
  exact exists_fg_hasFppfWitness_isIso_image_eq_iff_le_ker_of_range (E := E) (F := F)
    (d.prod a) e he hnat (fun T _ _ f ↦ D T f = 0) (by
      intro T _ _ f
      rw [hD, Set.mem_ofPred_eq]) j L M hfg

/-- The unique finitely generated ideal for local existence of an isomorphism
satisfying a homogeneous equation and identifying all prescribed steps on
affine restrictions. Each source step is finitely generated, and the two
steps in each pair have the same quotient rank. Every solution preserving the
steps is a unique scalar multiple of any such isomorphism. -/
theorem existsUnique_fg_cutsOutOn_isIso_image_eq_of_isIso_of_ne_zero
    (hp : ∀ p, 0 < fiberRank F p)
    (hi : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] f, D K f = 0 →
      (∀ i, let p := baseChangeProjection R K
        Set.MapsTo (((pullback (Limits.pullback.snd (j i) p)).map f).app ⊤)
          (affineRestrictionStep (S := K) (p := p) (j i) E.obj (L i).toSubmodule)
          (affineRestrictionStep (S := K) (p := p) (j i) F.obj (M i).toSubmodule)) →
      f ≠ 0 → IsIso f) :
    let Preserves := fun (T : Type u) [CommRing T] [Algebra R T]
        (f : (G(T)).obj E.obj ⟶ (G(T)).obj F.obj) ↦ ∀ i,
        let p := baseChangeProjection R T
        Set.MapsTo (((pullback (Limits.pullback.snd (j i) p)).map f).app ⊤)
          (affineRestrictionStep (S := T) (p := p) (j i) E.obj (L i).toSubmodule)
          (affineRestrictionStep (S := T) (p := p) (j i) F.obj (M i).toSubmodule)
    let Identifies := fun (T : Type u) [CommRing T] [Algebra R T]
        (f : (G(T)).obj E.obj ⟶ (G(T)).obj F.obj) ↦ ∀ i,
        let p := baseChangeProjection R T
        ((pullback (Limits.pullback.snd (j i) p)).map f).app ⊤ ''
          (affineRestrictionStep (S := T) (p := p) (j i) E.obj (L i).toSubmodule : Set _) =
          (affineRestrictionStep (S := T) (p := p) (j i) F.obj (M i).toSubmodule : Set _)
    let Iso := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      ∃ f, D T f = 0 ∧ IsIso f ∧ Identifies T f
    ∃! J : Ideal R, J.FG ∧ J.CutsOutOn (FppfLocally Iso) ∧ J.CutsOutOn (HasFppfWitness Iso) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        ((∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s, Iso (Localization.Away r)) ↔
          J ≤ RingHom.ker (algebraMap R S)) ∧
        ∀ f g, D S f = 0 → D S g = 0 → IsIso f → Preserves S f → Preserves S g →
          ∃! c : S, c • f = g := by
  intro Preserves Identifies Iso
  obtain ⟨J, hfgJ, hJ⟩ := exists_fg_hasFppfWitness_isIso_image_eq_iff_le_ker
    (B := B) (C := C) h hc D hn hs j L M hfg
  have hL (S : Type u) [CommRing S] [Algebra R S] :=
    hJ S (fun _ ↦ hp _) (fun K _ _ _ _ _ ↦ hi K)
  have hc : J.CutsOutOn (HasFppfWitness Iso) :=
    Ideal.CutsOutOn.self_iff.mpr fun S _ _ ↦ (hL S).1
  exact ⟨J, ⟨hfgJ, hc.fppfLocally, hc, fun S _ _ ↦ (hL S).2⟩,
    fun I hI ↦ hI.2.1.unique hc.fppfLocally⟩

end TauCeti.AlgebraicGeometry.projectiveLine
