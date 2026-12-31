/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FiniteProjectiveModel
import QPainleve.AlgebraicGeometry.Cohomology.Cech.InjectiveResolution
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv

/-!
# Derived direct images on all changes of base

The comparison here is a single quasi-isomorphism to the pushforward
of an injective resolution in each cartesian square. This strengthens
a degreewise computation of higher direct images.
-/

public section

open CategoryTheory Limits AlgebraicGeometry ComplexShape
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace CochainComplex

/-- After any base change the pulled back complex of associated sheaves
maps by a quasi-isomorphism to the pushforward of any injective resolution
of the pulled back coefficients. This asks for a comparison in
each square without requiring compatibility between different squares. -/
structure ComputesDerivedDirectImage {A : CommRingCat.{u}} {X : Scheme.{u}}
    (P : CochainComplex (ModuleCat.{u} A) ℤ) (f : X ⟶ Spec A) (M : X.Modules) : Prop where
  /-- The comparison to a chosen injective resolution in a cartesian square. -/
  exists_quasiIso {Y S : Scheme.{u}} {i : Y ⟶ X} {p : Y ⟶ S} {g : S ⟶ Spec A} :
    IsPullback i p f g → ∀ I : InjectiveResolution ((Scheme.Modules.pullback i).obj M),
      ∃ φ : ((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
          (Scheme.Modules.pullback g).mapHomologicalComplex (.up ℤ)).obj P ⟶
        (((pushforward p).mapHomologicalComplex _).obj I.cocomplex).extend embeddingUpNat,
        QuasiIso φ

/-- A derived comparison computes higher direct images in every degree. -/
theorem ComputesDerivedDirectImage.computesHigherDirectImages
    {A : CommRingCat.{u}} {X : Scheme.{u}} {P : CochainComplex (ModuleCat.{u} A) ℤ}
    {f : X ⟶ Spec A} {M : X.Modules} (h : P.ComputesDerivedDirectImage f M) :
    P.ComputesHigherDirectImages f M := by
  apply ComputesHigherDirectImages.of_nonempty_iso
  intro Y S i p g H n
  let I := injectiveResolution ((Scheme.Modules.pullback i).obj M)
  obtain ⟨φ, hφ⟩ := h.exists_quasiIso H I
  exact ⟨isoOfQuasiIsoAt φ (n : ℤ) ≪≫
    HomologicalComplex.extendHomologyIso _ embeddingUpNat (embeddingUpNat_f n) ≪≫
    (I.isoRightDerivedObj (pushforward p) n).symm⟩

variable
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsAffineHom (pullback.diagonal (X ↘ Spec (.of R)))]
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens)
    (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ i, IsAffineOpen (U i)) (hc : ⨆ i, U i = ⊤)
    {P : CochainComplex (ModuleCat.{u} R) ℤ}

include hU hc in
/-- A universally quasi-isomorphic model of the ordered Čech complex
computes the derived direct image on arbitrary base schemes. The two
cover conditions ensure that the Čech resolution is acyclic for pushforward
and that pushforward of its terms commutes with base change. -/
theorem ComputesDerivedDirectImage.of_orderedCechComplex
    (ψ : P ⟶ orderedCechComplex R U M)
    (hψ : ∀ (A : Type u) [CommRing A] (r : R →+* A),
      QuasiIso (((ModuleCat.extendScalars r).mapHomologicalComplex _).map ψ)) :
    P.ComputesDerivedDirectImage (X ↘ Spec (.of R)) M := by
  constructor
  intro Y S i p g H I
  let f := X ↘ Spec (.of R)
  let T := tilde.functor (.of R)
  let G := Scheme.Modules.pullback g
  let F := T.mapHomologicalComplex (.up ℤ) ⋙ G.mapHomologicalComplex (.up ℤ)
  have : QuasiIso (F.map ψ) :=
    quasiIso_pullback_tilde_of_quasiIso_extendScalars (R := .of R) ψ (fun A r ↦ hψ A r.hom) g
  have := f.isAffineHom_diagonal_terminal_from
  have ha (s : Finset ι) (hs : s.Nonempty) : IsAffineHom ((s.inf U).ι ≫ f) := by
    have : IsAffine (s.inf U).toScheme := IsAffineOpen.finset_inf s hs fun j _ ↦ hU j
    infer_instance
  have hi (j : ι) : IsAffineHom ((i ⁻¹ᵁ U j).ι ≫ p) := by
    have : IsAffineHom ((U j).ι ≫ f) := by
      have : IsAffine (U j).toScheme := hU j
      infer_instance
    exact MorphismProperty.of_isPullback (H.restrictSource (U j)) inferInstance
  have : IsAffineHom (pullback.diagonal p) := IsAffineHom.diagonal_of_isPullback H
  obtain ⟨φ, _, hφ⟩ := exists_quasiIso_pushforward_cechSheafComplex
    (fun j ↦ i ⁻¹ᵁ U j) p hi (i.iSup_preimage_eq_top hc) _ I
  let E := (strictMonoCechComplexHomotopyEquiv U
    ((sectionsBasePresheafFunctor R).obj M)).symm.extend embeddingUpNat
  let a := G.mapHomotopyEquiv (T.mapHomotopyEquiv E)
  have : IsIso (cechSheafComplexPushforwardBaseChange H.toCommSq M U) :=
    isIso_cechSheafComplexPushforwardBaseChange H M U ha
  let b := tildeCechComplexIso R U M fun s hs ↦ by
    have := ha s hs
    exact ⟨inferInstance, inferInstance⟩
  let e := (G.mapHomologicalComplex (.up ℤ)).mapIso
      (HomologicalComplex.mapExtendIso T _ embeddingUpNat ≪≫
        (embeddingUpNat.extendFunctor _).mapIso b) ≪≫
    HomologicalComplex.mapExtendIso G _ embeddingUpNat ≪≫
    (embeddingUpNat.extendFunctor _).mapIso
      (asIso (cechSheafComplexPushforwardBaseChange H.toCommSq M U))
  exact ⟨F.map ψ ≫ a.hom ≫ e.hom ≫
    HomologicalComplex.extendMap (((pushforward p).mapHomologicalComplex _).map φ) embeddingUpNat,
    inferInstance⟩

include hU hc in
/-- For coefficients flat over the base, any bounded above flat complex
mapping by a quasi-isomorphism to the ordered Čech complex computes the
derived direct image on arbitrary base changes. -/
theorem ComputesDerivedDirectImage.of_quasiIso_orderedCechComplex
    (hM : M.IsFlatOver (X ↘ Spec (.of R))) (b : ℤ) [P.IsStrictlyLE b]
    (hP : ∀ i, Module.Flat R (P.X i)) (ψ : P ⟶ orderedCechComplex R U M)
    [QuasiIso ψ] : P.ComputesDerivedDirectImage (X ↘ Spec (.of R)) M := by
  refine ComputesDerivedDirectImage.of_orderedCechComplex U M hU hc ψ fun S _ r ↦ ?_
  let c : ℤ := Nat.card ι - 1
  have := isStrictlyLE_orderedCechComplex (R := R) U M
  have := (orderedCechComplex R U M).isStrictlyLE_of_le c _ (le_max_right b c)
  have := P.isStrictlyLE_of_le b _ (le_max_left b c)
  have := (X ↘ Spec (.of R)).isAffineHom_diagonal_terminal_from
  exact quasiIso_mapHomologicalComplex_extendScalars_map r ψ (max b c) hP
    (flat_orderedCechComplex_X_of_flat_stalk U M
      (fun s hs ↦ IsAffineOpen.finset_inf s hs fun j _ ↦ hU j) fun _ x ↦
      (isFlatOver_over_iff R M).mp hM x)

end CochainComplex
