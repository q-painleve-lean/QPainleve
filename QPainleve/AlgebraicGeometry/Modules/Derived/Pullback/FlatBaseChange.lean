/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Single
public import QPainleve.AlgebraicGeometry.Modules.Flat.Complex
import QPainleve.AlgebraicGeometry.Modules.Tilde.Resolution
import QPainleve.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat
import QPainleve.AlgebraicGeometry.Modules.Restriction.QuasiIso
import QPainleve.AlgebraicGeometry.Modules.Flat.Restriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre

/-! # Computing derived pullback under arbitrary base change of a flat family -/

public section

open CategoryTheory DerivedCategory CochainComplex AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w

variable {X Y S T : Scheme.{u}}

local notation "P" p:arg => Functor.mapHomologicalComplex (Scheme.Modules.pullback p)
  (ComplexShape.up ℤ)

/-- A K-flat resolution computes the comparison with ordinary pullback:
the comparison is invertible exactly when the augmentation remains a quasi-isomorphism. -/
theorem AlgebraicGeometry.Scheme.Hom.isIso_derivedPullbackCounit_app_iff_quasiIso_map
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    (p : Y ⟶ X) {L K : CochainComplex X.Modules ℤ} (π : L ⟶ K) [L.IsKFlat] [QuasiIso π] :
    IsIso (p.derivedPullbackCounit.app K) ↔ QuasiIso ((P p).map π) := by
  rw [← isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff
    (p.derivedPullback.map (Q.map π)) (p.derivedPullbackCounit.app K)]
  have h := p.derivedPullbackCounit.naturality π
  simp only [Functor.comp_map] at h
  rw [h, isIso_comp_left_iff]

namespace CategoryTheory.IsPullback

private theorem isIso_derivedPullbackCounit_app_of_spec {R : CommRingCat.{u}}
    [HasDerivedCategory.{v} (Spec R).Modules] [HasDerivedCategory.{w} Y.Modules]
    {p : Y ⟶ Spec R} {q : Y ⟶ T} {f : Spec R ⟶ S} {g : T ⟶ S}
    (H : IsPullback p q f g) [Flat f] (K : CochainComplex (Spec R).Modules ℤ)
    (b : ℤ) [K.IsStrictlyLE b] [∀ i, (K.X i).IsQuasicoherent]
    (hK : ∀ i, (K.X i).IsFlatOver f) : IsIso (p.derivedPullbackCounit.app K) := by
  obtain ⟨L, π, hπ, hL, hb, hQ, hF⟩ := K.exists_quasiIso_isKFlat_isQuasicoherent_of_spec b
  rw [p.isIso_derivedPullbackCounit_app_iff_quasiIso_map π]
  refine H.quasiIso_map_pullback_of_isFlatOver π b b (fun i ↦ ?_) hK
  have h := (SheafOfModules.preservesFiniteLimits_tensorLeft_iff_flat_stalk
    (R := (Spec R).sheaf) (L.X i)).mp (hF i)
  exact @IsFlatOver.of_flat _ _ _ f _ h

variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

omit [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules] in
private theorem quasiIso_on_affine_patch (H : IsPullback p q f g) [Flat f]
    {K L : CochainComplex X.Modules ℤ} (π : L ⟶ K) [QuasiIso π] [L.IsKFlat]
    (b : ℤ) [K.IsStrictlyLE b] [∀ i, (K.X i).IsQuasicoherent]
    (hK : ∀ i, (K.X i).IsFlatOver f) {R : CommRingCat.{u}} (i : Spec R ⟶ X)
    [hi : IsOpenImmersion i] :
    QuasiIso (((restrictFunctor (Limits.pullback.fst p i)).mapHomologicalComplex (.up ℤ)).map
      ((P p).map π)) := by
  let r := Limits.pullback.snd p i
  have sq := IsPullback.of_hasPullback p i
  refine (sq.toCommSq.quasiIso_map_restrictFunctor_map_pullback_iff π).mpr ?_
  let F := (restrictFunctor i).mapHomologicalComplex (.up ℤ)
  let := HasDerivedCategory.standard (Spec R).Modules
  let := HasDerivedCategory.standard (Limits.pullback p i).Modules
  have := HomologicalComplex.quasiIso_map_of_preservesHomology π (restrictFunctor i)
  apply (Scheme.Hom.isIso_derivedPullbackCounit_app_iff_quasiIso_map r (F.map π)).mp
  have hQ (n : ℤ) : ((F.obj K).X n).IsQuasicoherent :=
    inferInstanceAs ((K.X n).restrict i).IsQuasicoherent
  exact (sq.flip.paste_vert H).isIso_derivedPullbackCounit_app_of_spec (F.obj K) b
    (fun n ↦ (hK n).restrict i)

/-- In a flat family, arbitrary base change of a bounded above complex of
quasi-coherent modules flat over the base computes its derived pullback.
No flatness condition is imposed on the morphism of bases. -/
theorem isIso_derivedPullbackCounit_app_of_isFlatOver (H : IsPullback p q f g) [Flat f]
    (K : CochainComplex X.Modules ℤ) (b : ℤ) [K.IsStrictlyLE b]
    [∀ i, (K.X i).IsQuasicoherent] (hK : ∀ i, (K.X i).IsFlatOver f) :
    IsIso (p.derivedPullbackCounit.app K) := by
  obtain ⟨(L : CochainComplex X.Modules ℤ), π, hπ, _, hL⟩ :=
    exists_quasiIso_isKFlat_sheafOfModules (R := X.sheaf) K
  change L.IsKFlat at hL
  change QuasiIso (show L ⟶ K from π) at hπ
  rw [p.isIso_derivedPullbackCounit_app_iff_quasiIso_map π]
  refine Scheme.OpenCover.quasiIso_of_restrictFunctor_map (X.affineCover.pullback₁ p) _ ?_
  intro a
  exact H.quasiIso_on_affine_patch π b hK (X.affineCover.f a)
    (hi := X.affineCover.map_prop a)

/-- A quasi-coherent module flat over the base of a flat family has no higher Tor
under arbitrary change of base, in any single degree. -/
theorem isIso_derivedPullbackSingleHom_app_of_isFlatOver (H : IsPullback p q f g) [Flat f]
    (M : X.Modules) [M.IsQuasicoherent] (hM : M.IsFlatOver f) (n : ℤ) :
    IsIso ((p.derivedPullbackSingleHom n).app M) := by
  let K := (HomologicalComplex.single X.Modules (.up ℤ) n).obj M
  have h (i : ℤ) : (isQuasicoherent X ⊓ flatOver f) (K.X i) := by
    by_cases hi : i = n
    · subst i
      exact (isQuasicoherent X ⊓ flatOver f).prop_of_iso
        (HomologicalComplex.singleObjXSelf (.up ℤ) n M).symm ⟨inferInstance, hM⟩
    exact (isQuasicoherent X ⊓ flatOver f).prop_of_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)
  have hQ (i : ℤ) : (K.X i).IsQuasicoherent := (h i).1
  have := H.isIso_derivedPullbackCounit_app_of_isFlatOver K n (fun i ↦ (h i).2)
  exact p.isIso_derivedPullbackSingleHom_app M n

end CategoryTheory.IsPullback
