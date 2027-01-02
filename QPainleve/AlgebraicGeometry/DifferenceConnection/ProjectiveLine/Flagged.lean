/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Horizontal
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Scalar.Iso
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Flag.Isomorphism
import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Kernel
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Pullback
import QPainleve.AlgebraicGeometry.Modules.HorizontalOperator.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity

/-!
# Local isomorphisms of relative difference connections with flags

A common pole bound lifts the test to a homogeneous equation on the underlying
bundle map. On each finite restriction impose the flag condition on that same
map. No choice of a frame of the restriction is required.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Hom
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.FunctorOfPoints

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {R : Type u} [CommRing R] {I : (projectiveLine R).IdealSheafData}
    {σ : projectiveLine R ⟶ projectiveLine R}
    (E F : RelativeDifferenceConnection σ I)
    {τ : ∀ (T : Type u) [CommRing T] [Algebra R T], projectiveLine T ⟶ projectiveLine T}
    [∀ (T : Type u) [CommRing T] [Algebra R T], (τ T).IsOver (Spec (.of T))]
    (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
      baseChangeProjection R T ≫ σ = τ T ≫ baseChangeProjection R T)

local notation "p(" T ")" => baseChangeProjection R T
local notation "G(" T ")" => RelativeDifferenceConnection.pullback (p(T)) (e T) I

variable
    {P : Type u} {Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]
    {ι : Type*} {U : ι → (projectiveLine R).Opens} {d : P →ₗ[R] Q}
    (h : PresentsPullbackHom U E.sheaf F.sheaf.obj d) (hc : ⨆ i, U i = ⊤)
    (hrI : I.IsRelativeEffectiveCartier (projectiveLine R ↘ Spec (.of R)))
    {α : Type*} [Finite α] {X : α → Scheme.{u}} [∀ i, (X i).Over (Spec (.of R))]
    [∀ i, IsFinite (X i ↘ Spec (.of R))]
    (j : ∀ i, X i ⟶ projectiveLine R) [∀ i, (j i).IsOver (Spec (.of R))]
    {k : α → ℕ}
    (L : ∀ i, Grassmannian R Γ((Scheme.Modules.pullback (j i)).obj E.sheaf.obj, ⊤) (k i))
    (M : ∀ i, Grassmannian R Γ((Scheme.Modules.pullback (j i)).obj F.sheaf.obj, ⊤) (k i))

include h hc hrI

/-- A common pole bound and the flag equations determine one ideal over the
base ring. The geometric hypotheses are needed only above the test algebra
on which the ideal is used. -/
theorem exists_fg_hasFppfWitness_iso_image_eq_iff_le_ker :
    let Preserves := fun (T : Type u) [CommRing T] [Algebra R T]
        (f : (G(T)).obj E ⟶ (G(T)).obj F) ↦ ∀ i,
        let g := toModuleHom (p(T)) (e T) E F f
        Set.MapsTo (((Scheme.Modules.pullback (Limits.pullback.snd (j i) (p(T)))).map g).app ⊤)
          (affineRestrictionStep (S := T) (p := p(T)) (j i) E.sheaf.obj (L i).toSubmodule)
          (affineRestrictionStep (S := T) (p := p(T)) (j i) F.sheaf.obj (M i).toSubmodule)
    let Identifies := fun (T : Type u) [CommRing T] [Algebra R T]
        (f : (G(T)).obj E ≅ (G(T)).obj F) ↦ ∀ i,
        let g := toModuleHom (p(T)) (e T) E F f.hom
        ((Scheme.Modules.pullback (Limits.pullback.snd (j i) (p(T)))).map g).app ⊤ ''
          (affineRestrictionStep (S := T) (p := p(T)) (j i) E.sheaf.obj (L i).toSubmodule : Set _) =
          (affineRestrictionStep (S := T) (p := p(T)) (j i) F.sheaf.obj (M i).toSubmodule : Set _)
    let Iso := fun (T : Type u) [CommRing T] [Algebra R T] ↦ ∃ f, Identifies T f
    ∃ J : Ideal R, J.FG ∧ ∀ (S : Type u) [CommRing S] [Algebra R S],
      (∀ q : PrimeSpectrum S, 0 < fiberRank F.sheaf (PrimeSpectrum.comap (algebraMap R S) q)) →
      (∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
        [IsScalarTower R S K] (f : (G(K)).obj E ⟶ (G(K)).obj F),
        Preserves K f → f ≠ 0 → IsIso f) →
      (HasFppfWitness Iso S ↔ J ≤ RingHom.ker (algebraMap R S)) ∧
      ((∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s, Iso (Localization.Away r)) ↔
        J ≤ RingHom.ker (algebraMap R S)) ∧
      ∀ f g, IsIso f → Preserves S f → Preserves S g →
        ∃! c : S, scalarHom ((G(S)).obj E) c ≫ f = g := by
  intro Preserves Identifies Iso
  have hI := hrI.isEffectiveCartier
  have := I.isAffineHom_support_compl_ι_of_locallyPrincipal hI.locallyPrincipal
  have := hI.isSchemeTheoreticallyDominant_support_compl_ι
  obtain ⟨n, ⟨a, ha, _⟩, ⟨b, hb, _⟩⟩ := ((E.eventually_existsUnique_clearsPoles_pow hI.fg_ideal).and
    (F.eventually_existsUnique_clearsPoles_pow hI.fg_ideal)).exists
  have hD (T : Type u) [CommRing T] [Algebra R T] :
      Epi ((Scheme.Modules.pullback (Scheme.Opens.ι (I.comap (p(T))).support.compl)).map
        ((Scheme.Modules.pullback (p(T))).map ((I ^ n).tensorSheafι E.sheaf.obj))) := by
    have hu := (I.comap_eq_top_iff _).mpr (Scheme.Opens.ι_preimage_self _)
    have htop : (I ^ n).comap (Scheme.Opens.ι I.support.compl) = ⊤ := by
      rw [Scheme.IdealSheafData.comap_pow, hu, ← Scheme.IdealSheafData.one_eq_top, one_pow]
    let sq := (⟨Scheme.Hom.resLE_comp_ι (p(T)) (I.compl_support_comap (p(T))).le⟩ :
      CommSq ((p(T)).resLE _ _ (I.compl_support_comap (p(T))).le) _ _ (p(T)))
    have := (I ^ n).isIso_pullback_map_pullback_map_tensorSheafι_of_comap_eq_top
      sq htop E.sheaf.obj
    infer_instance
  let W : FiniteLocallyFreeSheaf (projectiveLine R) := ⟨(I ^ n).sheaf,
    Scheme.isInvertible_le_isFiniteLocallyFree _ _
      (TauCeti.isEffectiveCartier_pow hI n).isInvertible_sheaf⟩
  let Y : FiniteLocallyFreeSheaf (projectiveLine R) :=
    ⟨(Scheme.Modules.pullback σ).obj F.sheaf.obj, isFiniteLocallyFree_pullback σ F.sheaf.property⟩
  let sq (T : Type u) [CommRing T] [Algebra R T] : CommSq (τ T) (p(T)) (p(T)) σ := ⟨(e T).symm⟩
  let D := fun (T : Type u) [CommRing T] [Algebra R T] ↦ horizontalOperator T (sq T) a b
  have he : Iso = fun (T : Type u) [CommRing T] [Algebra R T] ↦
      ∃ g, D T g = 0 ∧ IsIso g ∧ ∀ i,
        ((Scheme.Modules.pullback (Limits.pullback.snd (j i) (p(T)))).map g).app ⊤ ''
          (affineRestrictionStep (S := T) (p := p(T)) (j i) E.sheaf.obj (L i).toSubmodule : Set _) =
          (affineRestrictionStep (S := T) (p := p(T)) (j i) F.sheaf.obj (M i).toSubmodule :
            Set _) := by
    funext T _ _
    have ht := (hrI.comap_of_isPullback (isPullback_baseChangeProjection R T)).isEffectiveCartier
    have := (I.comap (p(T))).isAffineHom_support_compl_ι_of_locallyPrincipal ht.locallyPrincipal
    have := ht.isSchemeTheoreticallyDominant_support_compl_ι
    apply propext
    dsimp only [Iso, Identifies]
    rw [(isoEquivKer (p(T)) (e T) E F a b T (hD T) ha hb).exists_congr_left]
    simp only [isoEquivKer_symm_hom, toModuleHom_homEquivKer_symm, Subtype.exists,
      LinearMap.mem_ker, D, exists_prop]
  rw [he]
  have : ∀ i, IsAffine (X i) := fun i ↦ isAffine_of_isAffineHom (X i ↘ Spec (.of R))
  have hfg (i : α) : (L i).toSubmodule.FG := by
    let V := (Scheme.Modules.pullback (j i)).obj E.sheaf.obj
    have := moduleFinite_cohomology_of_isFinite_over_spec R V 0
    have : Module.Finite R Γ(V, ⊤) := .equiv (cohomologyZeroBaseLinearEquiv R (X i) V)
    exact (L i).fg_toSubmodule
  obtain ⟨J, hfin, hJ⟩ := exists_fg_hasFppfWitness_isIso_image_eq_iff_le_ker
    (B := E.sheaf ⊗ W) (C := Y) h hc (fun T _ _ g ↦ D T g) (by
      intro S T _ _ _ _ _ _ f
      exact modulesPullHom_horizontalOperator S T (sq S) (sq T)
        (commSq_baseChangeProjection R S T (e S) (e T))
        (baseChangeProjection_comp_baseChangeProjection R S T) a b f)
    (fun T _ _ ↦ (D T).map_smul) j L M hfg
  refine ⟨J, hfin, ?_⟩
  intro S _ _ hp hi
  obtain ⟨hw, hcover, hmul⟩ := hJ S hp (by
    intro K _ _ _ _ _ g hg hflag hne
    obtain ⟨f, rfl, _⟩ := existsUnique_of_isClearedHorizontal (p(K)) (e K) E F a b
      (hD K) ha hb ((horizontalOperator_eq_zero_iff ..).mp hg)
    refine (isIso_toModuleHom_iff ..).mpr (hi K f hflag ?_)
    rintro rfl
    apply hne
    erw [toModuleHom_def, FiniteLocallyFreeSheaf.toModuleHom_def, Limits.zero_comp,
      Limits.comp_zero])
  have ht := (hrI.comap_of_isPullback (isPullback_baseChangeProjection R S)).isEffectiveCartier
  have := (I.comap (p(S))).isAffineHom_support_compl_ι_of_locallyPrincipal ht.locallyPrincipal
  have := ht.isSchemeTheoreticallyDominant_support_compl_ι
  have hz (u : (G(S)).obj E ⟶ (G(S)).obj F) :
      D S (toModuleHom (p(S)) (e S) E F u) = 0 :=
    (horizontalOperator_eq_zero_iff ..).mpr
      (isClearedHorizontal_toModuleHom (p(S)) (e S) E F a b ha hb u)
  refine ⟨hw, hcover, fun f g hfi hf hg ↦ ?_⟩
  refine (existsUnique_congr ?_).mp
    (hmul _ _ (hz f) (hz g) ((isIso_toModuleHom_iff ..).mpr hfi) hf hg)
  intro c
  rw [scalarHom_comp_eq_iff, toModuleHom_def, toModuleHom_def]
  exact FiniteLocallyFreeSheaf.smul_toModuleHom_eq_iff (p(S)) E.sheaf F.sheaf c
    f.hom.hom g.hom.hom

/-- If every nonzero horizontal map respecting the steps on a geometric fibre
is invertible, a single finitely generated ideal detects the existence of a
local horizontal isomorphism identifying the steps on all finite restrictions.
Each such isomorphism freely generates all horizontal maps preserving the steps. -/
theorem existsUnique_fg_cutsOutOn_iso_image_eq_of_isIso_of_ne_zero
    (hp : ∀ p, 0 < fiberRank F.sheaf p)
    (hi : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K]
      (f : (G(K)).obj E ⟶ (G(K)).obj F),
      (∀ i, let g := toModuleHom (p(K)) (e K) E F f
        Set.MapsTo (((Scheme.Modules.pullback (Limits.pullback.snd (j i) (p(K)))).map g).app ⊤)
          (affineRestrictionStep (S := K) (p := p(K)) (j i) E.sheaf.obj (L i).toSubmodule)
          (affineRestrictionStep (S := K) (p := p(K)) (j i) F.sheaf.obj (M i).toSubmodule)) →
      f ≠ 0 → IsIso f) :
    let Preserves := fun (T : Type u) [CommRing T] [Algebra R T]
        (f : (G(T)).obj E ⟶ (G(T)).obj F) ↦ ∀ i,
        let g := toModuleHom (p(T)) (e T) E F f
        Set.MapsTo (((Scheme.Modules.pullback (Limits.pullback.snd (j i) (p(T)))).map g).app ⊤)
          (affineRestrictionStep (S := T) (p := p(T)) (j i) E.sheaf.obj (L i).toSubmodule)
          (affineRestrictionStep (S := T) (p := p(T)) (j i) F.sheaf.obj (M i).toSubmodule)
    let Identifies := fun (T : Type u) [CommRing T] [Algebra R T]
        (f : (G(T)).obj E ≅ (G(T)).obj F) ↦ ∀ i,
        let g := toModuleHom (p(T)) (e T) E F f.hom
        ((Scheme.Modules.pullback (Limits.pullback.snd (j i) (p(T)))).map g).app ⊤ ''
          (affineRestrictionStep (S := T) (p := p(T)) (j i) E.sheaf.obj (L i).toSubmodule : Set _) =
          (affineRestrictionStep (S := T) (p := p(T)) (j i) F.sheaf.obj (M i).toSubmodule : Set _)
    let Iso := fun (T : Type u) [CommRing T] [Algebra R T] ↦ ∃ f, Identifies T f
    ∃! J : Ideal R, J.FG ∧ J.CutsOutOn (FppfLocally Iso) ∧ J.CutsOutOn (HasFppfWitness Iso) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        ((∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s, Iso (Localization.Away r)) ↔
          J ≤ RingHom.ker (algebraMap R S)) ∧
        ∀ f g, IsIso f → Preserves S f → Preserves S g →
          ∃! c : S, scalarHom ((G(S)).obj E) c ≫ f = g := by
  intro Preserves Identifies Iso
  obtain ⟨J, hfin, hJ⟩ := exists_fg_hasFppfWitness_iso_image_eq_iff_le_ker E F e h hc hrI j L M
  have hL (S : Type u) [CommRing S] [Algebra R S] :=
    hJ S (fun _ ↦ hp _) (fun K _ _ _ _ _ ↦ hi K)
  have hw : J.CutsOutOn (HasFppfWitness Iso) :=
    Ideal.CutsOutOn.self_iff.mpr fun S _ _ ↦ (hL S).1
  exact ⟨J, ⟨hfin, hw.fppfLocally, hw, fun S _ _ ↦ (hL S).2⟩,
    fun I hI ↦ hI.2.1.unique hw.fppfLocally⟩

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
