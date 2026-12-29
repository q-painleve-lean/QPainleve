/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Fiber.ProjectiveLine
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Evaluation.Kernel
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Evaluation.Relation

/-! # Evaluation on families of projective lines -/

public section

open CategoryTheory.Limits (kernel)
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f] [IsLocallyNoetherian S]
    (E : FiniteLocallyFreeSheaf X)

local notation "ε" => NatTrans.app (Adjunction.counit (pullbackPushforwardAdjunction f)) E.obj
local notation "P(" s ")" => projectiveLine (S.residueField s)
local notation "π(" s ")" => (P(s) ↘ Spec (CommRingCat.of (S.residueField s)))

/-- Fiberwise trivial bundles on a proper flat family of projective lines
are recovered by evaluation from their finite locally free direct images,
whose formation commutes with arbitrary base change. -/
theorem pushforward_and_isIso_counit_of_trivial_projectiveLine_fibers
    (he : ∀ s : S, ∃ e : P(s) ≅ f.fiber s, e.hom ≫ f.fiberToSpecResidueField s = π(s))
    (ht : ∀ s : S, ∃ n : ℕ, Nonempty ((pullback (f.fiberι s)).obj E.obj ≅
      SheafOfModules.free (ULift.{u} (Fin n)))) :
    isFiniteLocallyFree S ((pushforward f).obj E.obj) ∧ IsIso ε ∧
    ∀ {T Z : Scheme.{u}} {g : T ⟶ S} {k : Z ⟶ X} {p : Z ⟶ T}
      (H : IsPullback k p f g), IsIso ((pushforwardBaseChange H.toCommSq).app E.obj) := by
  obtain ⟨⟨hp, hr⟩, hb⟩ := f.exists_pushforward_of_trivial_projectiveLine_fibers E he ht
  refine ⟨hp, ?_, hb⟩
  refine isIso_counit_of_fiberwise_pullback f E hp (fun x ↦ (hr x).le)
    (fun s ↦ ?_) fun s ↦ ?_
  · have := hb (IsPullback.of_hasPullback f (S.fromSpecResidueField s))
    infer_instance
  · obtain ⟨n, ⟨a⟩⟩ := ht s
    exact ⟨SheafOfModules.free (ULift.{u} (Fin n)),
      ⟨SheafOfModules.pullbackObjFreeIso (f.fiberToSpecResidueField s).toRingCatSheafHom
        (ULift.{u} (Fin n)) ≪≫ a.symm⟩⟩

variable (L : InvertibleSheaf X)
    (hL : ∀ s : S, ∃ e : projectiveLine (S.residueField s) ≅ f.fiber s,
      e.hom ≫ f.fiberToSpecResidueField s =
        (projectiveLine (S.residueField s) ↘ Spec (.of (S.residueField s))) ∧
      Nonempty ((pullback (e.hom ≫ f.fiberι s)).obj L.obj ≅
        (projectiveLine.twistingLineBundleOne (S.residueField s)).obj))
    (hG : ∀ s : S, ∃ σ : ((pullback (f.fiberι s)).obj E.obj).GeneratingSections,
      σ.IsFiniteType)

include hL hG

/-- On each residue fiber the kernel of evaluation becomes trivial after
tensoring with the relative degree-one line. This uses no constancy assumption
on the splitting type of the original bundle. -/
theorem exists_iso_free_fiber_kernel_counit_tensor (s : S) :
    ∃ n : ℕ, Nonempty ((pullback (f.fiberι s)).obj (kernel ε ⊗ L.obj) ≅
      SheafOfModules.free (ULift.{u} (Fin n))) := by
  obtain ⟨e, he, ⟨a⟩⟩ := hL s
  let i := e.hom ≫ f.fiberι s
  have H : IsPullback i π(s) f (S.fromSpecResidueField s) := by
    refine (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).of_iso'
      e (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id i).symm
    · exact he.trans (Category.comp_id _).symm
    · simp
    · simp
  have hP (t : S) : Nonempty (P(t) ≅ f.fiber t) := ⟨(hL t).choose⟩
  have hp := f.isFiniteLocallyFree_pushforward_of_projectiveLine_fibers hP E hG
  obtain ⟨n, ⟨b⟩⟩ := f.exists_iso_pullback_kernel_counit_tensor_one_free
    H.toCommSq E (isFiniteLocallyFree_pullback _ hp)
    (f.isIso_pushforwardBaseChange_app_of_projectiveLine_fibers hP E hG H)
    (f.epi_counit_of_generatingSections_on_projectiveLine_fibers hP E hG)
  rw [projectiveLine.twistingLineBundleOne_obj] at a
  let c : (pullback i).obj (kernel ε ⊗ L.obj) ≅ SheafOfModules.free (ULift.{u} (Fin n)) :=
    asIso (Functor.OplaxMonoidal.δ (pullback i) _ _) ≪≫
      (tensorLeft ((pullback i).obj (kernel ε))).mapIso a ≪≫ b
  have hi : e.inv ≫ i = f.fiberι s := e.inv_hom_id_assoc _
  exact ⟨n, ⟨(pullbackCongr hi).symm.app _ ≪≫ ((pullbackComp e.inv i).app _).symm ≪≫
    (pullback e.inv).mapIso c ≪≫ SheafOfModules.pullbackObjFreeIso e.inv.toRingCatSheafHom _⟩⟩

local notation "V(" M ")" => Functor.obj (pushforward f) M

/-- The relations of a fiberwise generated vector bundle on a family of
projective lines form a vector bundle of sections after twisting by a
relative degree-one line. Its formation commutes with arbitrary base change.
Evaluation recovers the twisted kernel. -/
theorem pushforward_kernel_counit_tensor_of_projectiveLine_fibers :
    isFiniteLocallyFree S (V(kernel ε ⊗ L.obj)) ∧
    IsIso ((pullbackPushforwardAdjunction f).counit.app (kernel ε ⊗ L.obj)) ∧
    ∀ {T Z : Scheme.{u}} {g : T ⟶ S} {k : Z ⟶ X} {p : Z ⟶ T}
      (H : IsPullback k p f g),
      IsIso ((pushforwardBaseChange H.toCommSq).app (kernel ε ⊗ L.obj)) := by
  have he (s : S) : ∃ e : P(s) ≅ f.fiber s, e.hom ≫ f.fiberToSpecResidueField s = π(s) :=
    ⟨(hL s).choose, (hL s).choose_spec.1⟩
  have hP (s : S) : Nonempty (P(s) ≅ f.fiber s) := ⟨(he s).choose⟩
  have hp := f.isFiniteLocallyFree_pushforward_of_projectiveLine_fibers hP E hG
  have := f.epi_counit_of_generatingSections_on_projectiveLine_fibers hP E hG
  have hk := (TauCeti.kernelSequence_shortExact ε).isFiniteLocallyFree_X₁
    (isFiniteLocallyFree_pullback f hp) E.property
  let B : FiniteLocallyFreeSheaf X := ⟨kernel ε ⊗ L.obj,
    (isFiniteLocallyFree X).prop_tensor hk (X.isInvertible_le_isFiniteLocallyFree _ L.property)⟩
  have ht := f.exists_iso_free_fiber_kernel_counit_tensor E L hL hG
  exact f.pushforward_and_isIso_counit_of_trivial_projectiveLine_fibers B he ht

/-- A relative linear presentation. Both coefficient modules on the base
are finite locally free. The first arrow evaluates relations, and the second
is the original evaluation map. Its quotient is locally free, so every pullback is exact. -/
theorem shortExact_evaluationRelation_of_projectiveLine_fibers :
    isFiniteLocallyFree S (V(E.obj)) ∧
    isFiniteLocallyFree S (V(kernel ε ⊗ L.obj)) ∧
    (ShortComplex.mk _ _ (f.evaluationRelation_comp_counit L E.obj)).ShortExact := by
  have hP (s : S) : Nonempty (P(s) ≅ f.fiber s) := ⟨(hL s).choose⟩
  obtain ⟨hb, hi, -⟩ := f.pushforward_kernel_counit_tensor_of_projectiveLine_fibers E L hL hG
  exact ⟨f.isFiniteLocallyFree_pushforward_of_projectiveLine_fibers hP E hG, hb,
    f.shortExact_evaluationRelation L E.obj
      (f.epi_counit_of_generatingSections_on_projectiveLine_fibers hP E hG) hi⟩

end AlgebraicGeometry.Scheme.Hom
