/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.InternalHom.Sections
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Evaluation
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Ordered
import QPainleve.AlgebraicGeometry.Cohomology.Cech.Kernel

/-!
# Presenting morphisms between pullbacks by a kernel

The differential and all local evaluation maps are defined over the
original ring. This makes the kernel description functorial in test
algebras without imposing any constancy of the fibre dimensions.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {ι : Type*} (U : ι → X.Opens) (E : FiniteLocallyFreeSheaf X) (F : X.Modules)
  {P Q : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]

/-- After any affine base change the kernel parametrizes morphisms, with
restrictions on the given opens computed by fixed linear evaluations. -/
def PresentsPullbackHom (d : P →ₗ[R] Q) : Prop :=
  ∃ a : ∀ i, P →ₗ[R] ((sectionsBasePresheafFunctor R).obj ((ihom E.obj).obj F)).obj
      (op (U i)),
    ∀ {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
      {g : Y ⟶ X}, IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) →
      ∃ e : LinearMap.ker (d.baseChange S) ≃ₗ[S]
          ((pullback g).obj E.obj ⟶ (pullback g).obj F),
        ∀ x, IsLocalEvaluation U ((ihom E.obj).obj F) a S g x.val
          ((E.pullbackIhomSectionsEquiv g F).symm (e x))

/-- Choose evaluations once over the base and a compatible equivalence for each pullback. -/
theorem presentsPullbackHom_iff {U : ι → X.Opens} {E : FiniteLocallyFreeSheaf X} {F : X.Modules}
    {d : P →ₗ[R] Q} :
    PresentsPullbackHom U E F d ↔
    ∃ a : ∀ i, P →ₗ[R] ((sectionsBasePresheafFunctor R).obj ((ihom E.obj).obj F)).obj
        (op (U i)),
      ∀ {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
        {g : Y ⟶ X}, IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) →
        ∃ e : LinearMap.ker (d.baseChange S) ≃ₗ[S]
            ((pullback g).obj E.obj ⟶ (pullback g).obj F),
          ∀ x, IsLocalEvaluation U ((ihom E.obj).obj F) a S g x.val
            ((E.pullbackIhomSectionsEquiv g F).symm (e x)) := Iff.rfl

/-- A model of the internal Hom that computes degree zero universally gives
a presentation of morphisms. -/
theorem presentsPullbackHom_of_orderedCechComplex {ι : Type u}
    (U : ι → X.Opens) (E : FiniteLocallyFreeSheaf X) (F : X.Modules) [LinearOrder ι] [Finite ι]
    [((ihom (C := X.Modules) E.obj).obj F).IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hc : ⨆ i, U i = ⊤)
    {K : CochainComplex (ModuleCat.{u} R) ℤ} (ψ : K ⟶ orderedCechComplex R U ((ihom E.obj).obj F))
    (hK : K.d (-1) 0 = 0)
    (hψ : ∀ (S : Type u) [CommRing S] [Algebra R S],
      QuasiIsoAt (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).map ψ) 0) :
    PresentsPullbackHom U E F (K.d 0 1).hom := by
  obtain ⟨a, ha⟩ :=
    exists_linearEquiv_ker_baseChange_sections_of_orderedCechComplex U _ hU hc ψ hK hψ
  rw [presentsPullbackHom_iff]
  refine ⟨a, ?_⟩
  intro S _ _ Y _ g H
  obtain ⟨e, he⟩ := ha H
  refine ⟨e ≪≫ₗ E.pullbackIhomSectionsLinearEquiv S g F, fun x ↦ ?_⟩
  rw [LinearEquiv.trans_apply, FiniteLocallyFreeSheaf.pullbackIhomSectionsLinearEquiv_apply,
    Equiv.symm_apply_apply]
  exact he x

variable {U E F} {d : P →ₗ[R] Q}

/-- Use a presentation with any chosen family of Cartesian squares.
The same equivalences compute the local evaluations and carry change of coefficients
to pullback of morphisms, including the comparison for composite pullbacks. -/
theorem PresentsPullbackHom.exists_linearEquiv_modulesPullHom
    (h : PresentsPullbackHom U E F d) (hc : ⨆ i, U i = ⊤)
    (Y : ∀ (S : Type u) [CommRing S] [Algebra R S], Scheme.{u})
    [∀ (S : Type u) [CommRing S] [Algebra R S], (Y S).Over (Spec (.of S))]
    (g : ∀ (S : Type u) [CommRing S] [Algebra R S], Y S ⟶ X)
    (H : ∀ (S : Type u) [CommRing S] [Algebra R S],
      IsPullback (g S) (Y S ↘ Spec (.of S)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    ∃ (a : ∀ i, P →ₗ[R] ((sectionsBasePresheafFunctor R).obj ((ihom E.obj).obj F)).obj
        (op (U i)))
      (e : ∀ (S : Type u) [CommRing S] [Algebra R S], LinearMap.ker (d.baseChange S) ≃ₗ[S]
        ((pullback (g S)).obj E.obj ⟶ (pullback (g S)).obj F)),
      (∀ (S : Type u) [CommRing S] [Algebra R S] (x : LinearMap.ker (d.baseChange S)),
        IsLocalEvaluation U ((ihom E.obj).obj F) a S (g S) x.val
          ((E.pullbackIhomSectionsEquiv (g S) F).symm (e S x))) ∧
      ∀ {S T : Type u} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
        (φ : S →ₐ[R] T) (f : Y T ⟶ Y S) (w : f ≫ g S = g T),
        CommSq f (Y T ↘ Spec (.of T)) (Y S ↘ Spec (.of S))
          (Spec.map (CommRingCat.ofHom φ.toRingHom)) →
        ∀ (x : LinearMap.ker (d.baseChange S)) (y : LinearMap.ker (d.baseChange T)),
          y.val = φ.toLinearMap.rTensor P x.val →
          modulesPullHom (e S x) f (g T) (g T) w w = e T y := by
  obtain ⟨a, ha⟩ := presentsPullbackHom_iff.mp h
  choose e he using fun (S : Type u) [CommRing S] [Algebra R S] ↦ ha (H S)
  refine ⟨a, e, he, ?_⟩
  intro S T _ _ _ _ φ f w W x y hy
  have ht := he T y
  rw [hy] at ht
  have eq := IsLocalEvaluation.bigSectionsRestrictLE_eq φ f w W (he S x)
    ((g T).iSup_preimage_eq_top hc) ht
  apply (E.pullbackIhomSectionsEquiv (g T) F).symm.injective
  rw [← FiniteLocallyFreeSheaf.bigSectionsRestrictLE_pullbackIhomSectionsEquiv_symm]
  exact eq

end TauCeti.AlgebraicGeometry
