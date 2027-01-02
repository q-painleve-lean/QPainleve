/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.BaseChange.Sections
public import TauCeti.RingTheory.Pure.Basic
import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineSections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.CategoryTheory.Subobject.Limits

/-! # Universal vanishing of arbitrary intersections on affine tests

The intersection need not be quasi-coherent, even when every member is.
Accordingly we test on all affine schemes over the base.
-/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {I : Type*}

local notation "S" U:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map moduleSpecΓFunctor
    (Subobject.arrow U)))

/-- If the intersection vanishes, there is no nonzero common section.
We view a common section as a morphism from the structure sheaf. -/
theorem iInf_range_eq_bot_of_iInf_eq_bot {R : CommRingCat.{u}} {M : (Spec R).Modules}
    {U : I → Subobject M} (h : ⨅ i, U i = ⊥) : ⨅ i, S (U i) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  let f : (show (Spec R).Modules from SheafOfModules.unit (Spec R).ringCatSheaf) ⟶ M :=
    M.unitHomEquivTop.symm (M.moduleSpecΓAddEquiv x)
  have hf : f = 0 := by
    refine (imageSubobject_eq_bot_iff f).mp (bot_unique ((le_iInf fun i ↦ ?_).trans h.le))
    obtain ⟨y, hy⟩ := (Submodule.mem_iInf _).mp hx i
    let V : (Spec R).Modules := U i
    refine imageSubobject_le _ (V.unitHomEquivTop.symm (V.moduleSpecΓAddEquiv y)) ?_
    apply M.unitHomEquivTop.injective
    erw [unitHomEquivTop_comp, Equiv.apply_symm_apply, ← Hom.moduleSpecΓAddEquiv_naturality]
    exact (congrArg M.moduleSpecΓAddEquiv hy).trans (Equiv.apply_symm_apply _ _).symm
  apply M.moduleSpecΓAddEquiv.injective
  change M.moduleSpecΓAddEquiv x = M.moduleSpecΓAddEquiv 0
  rw [map_zero, ← M.unitHomEquivTop_zero, ← hf]
  exact (Equiv.apply_symm_apply _ _).symm

/-- All base changes have zero common intersection precisely when the
linear intersection of the images vanishes on each affine test. -/
theorem forall_iInf_pulled_eq_bot_iff_sections {Y : Scheme.{u}} {M : Y.Modules}
    (U : I → Subobject M) :
    (∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ Y), (⨅ i, pulled f (U i)) = ⊥) ↔
      ∀ ⦃R : CommRingCat.{u}⦄ (g : Spec R ⟶ Y), (⨅ i, S (pulled g (U i))) = ⊥ := by
  refine ⟨fun h _ g ↦ iInf_range_eq_bot_of_iInf_eq_bot (h g), fun h T f ↦ ?_⟩
  let V := ⨅ i, pulled f (U i)
  let N := (V : T.Modules)
  have hn : 𝟙 N = 0 := by
    apply hom_ext_of_isAffineOpen
    intro W hW
    let g := hW.fromSpec
    let G := moduleSpecΓFunctor (R := Γ(T, W))
    let e := (pullbackComp g f).app M
    have hz : LinearMap.range (G.map ((pullback g).map V.arrow ≫ e.hom)).hom = ⊥ := by
      refine bot_unique ((le_iInf fun i ↦ ?_).trans (h (g ≫ f)).le)
      have hi := pulled_mono g (iInf_le (fun j ↦ pulled f (U j)) i)
      have hi' : Subobject.mk ((pullback g).map V.arrow ≫ e.hom) ≤ pulled (g ≫ f) (U i) := by
        have hle := (mapIsoToOrderIso e).monotone hi
        have he : mapIsoToOrderIso e (pulled g (pulled f (U i))) = pulled (g ≫ f) (U i) :=
          pulled_comp g f (U i)
        rw [he] at hle
        rw [mapIsoToOrderIso_apply, pulled_eq_imageSubobject, imageSubobject_mono, map_mk] at hle
        exact hle
      rw [← ofMkLE_arrow hi', G.map_comp, ModuleCat.hom_comp]
      exact LinearMap.range_comp_le_range _ _
    have : Subsingleton Γ(N, W) := by
      refine @Function.Injective.subsingleton _ _ _
        (N.fromSpecPullbackSectionsEquiv hW).injective ?_
      have hm := (ModuleCat.mono_iff_injective
        (G.map ((pullback g).map V.arrow ≫ e.hom))).mp inferInstance
      have hzero := LinearMap.range_eq_bot.mp hz
      exact ⟨fun x y ↦ hm ((DFunLike.congr_fun hzero x).trans
        (DFunLike.congr_fun hzero y).symm)⟩
    ext x
    exact Subsingleton.elim _ _
  exact (mk_arrow V).symm.trans (mk_eq_bot_iff_zero.mpr
    ((Limits.IsZero.iff_id_eq_zero N).mpr hn |>.eq_of_src _ _))

variable {R : CommRingCat.{u}} {M : (Spec R).Modules} [M.IsQuasicoherent]
    {U : I → Subobject M}

/-- Compare the intersection of the images after a change of rings with
the intersection in the module of sections of the new ambient sheaf. -/
theorem iInf_baseChange_eq_bot_iff_pulled (hU : ∀ i, (U i : (Spec R).Modules).IsQuasicoherent)
    {A : CommRingCat.{u}} (φ : R ⟶ A) :
    let := φ.hom.toAlgebra
    (⨅ i, (S (U i)).baseChange A) = ⊥ ↔ (⨅ i, S (pulled (Spec.map φ) (U i))) = ⊥ := by
  intro alg
  let a : TensorProduct R A (moduleSpecΓFunctor.obj M) ≃ₗ[A]
      moduleSpecΓFunctor.obj ((pullback (Spec.map φ)).obj M) :=
    (φ.moduleSpecΓPullbackIso M).toLinearEquiv
  let e := Submodule.orderIsoMapComap a
  rw [← e.injective.eq_iff, e.map_bot, e.map_iInf]
  refine iff_of_eq (congrArg (fun p ↦ p = ⊥) ?_)
  exact iInf_congr fun i ↦ map_baseChange_eq_range_pulled φ (U i)

/-- For a fixed test ring, giving a morphism of spectra amounts to
specifying its algebra structure on the linear side. -/
theorem forall_iInf_range_pulled_eq_bot_iff
    (hU : ∀ i, (U i : (Spec R).Modules).IsQuasicoherent) (A : CommRingCat.{u}) :
    (∀ g : Spec A ⟶ Spec R, (⨅ i, S (pulled g (U i))) = ⊥) ↔
      ∀ [Algebra R A], (⨅ i, (S (U i)).baseChange A) = ⊥ := by
  constructor
  · intro h _
    let φ : R ⟶ A := CommRingCat.ofHom (algebraMap R A)
    have H := (iInf_baseChange_eq_bot_iff_pulled hU φ).mpr (h _)
    have ha : φ.hom.toAlgebra = ‹Algebra R A› := toAlgebra_algebraMap
    rwa [ha] at H
  · intro h x
    let := (Spec.preimage x).hom.toAlgebra
    rw [← Spec.map_preimage x]
    exact (iInf_baseChange_eq_bot_iff_pulled hU (Spec.preimage x)).mp h

/-- Universal vanishing of the intersection of quasi-coherent subobjects
over a spectrum amounts to vanishing after all scalar extensions. -/
theorem forall_iInf_pulled_eq_bot_iff_baseChange
    (hU : ∀ i, (U i : (Spec R).Modules).IsQuasicoherent) :
    (∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ Spec R), (⨅ i, pulled f (U i)) = ⊥) ↔
      ∀ (A : Type u) [CommRing A] [Algebra R A], (⨅ i, (S (U i)).baseChange A) = ⊥ := by
  rw [forall_iInf_pulled_eq_bot_iff_sections]
  exact ⟨fun h A _ _ ↦ (forall_iInf_range_pulled_eq_bot_iff hU (.of A)).mp (fun g ↦ h g),
    fun h A ↦ (forall_iInf_range_pulled_eq_bot_iff hU A).mpr (h A)⟩

/-- A pure comparison with a separated family suffices for universal
vanishing. Each target bound need only contain the image of some source
step, and no compatibility between those choices is required. -/
theorem forall_iInf_pulled_eq_bot_of_isPure
    (hU : ∀ i, (U i : (Spec R).Modules).IsQuasicoherent)
    {N : Type*} [AddCommGroup N] [Module R N] {f : moduleSpecΓFunctor.obj M →ₗ[R] N}
    (hf : f.IsPure) {J : Type*} {V : J → Submodule R N}
    (hle : ∀ j, ∃ i, (S(U i)).map f ≤ V j)
    (hv : ∀ (A : Type u) [CommRing A] [Algebra R A], (⨅ j, (V j).baseChange A) = ⊥) :
    ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ Spec R), (⨅ i, pulled g (U i)) = ⊥ := by
  apply (forall_iInf_pulled_eq_bot_iff_baseChange hU).mpr
  intro A _ _
  have hi : Function.Injective (f.baseChange A) := hf.lTensor_injective A
  apply (Submodule.map_injective_of_injective hi)
  rw [Submodule.map_bot, eq_bot_iff, ← hv A]
  refine le_iInf fun j ↦ ?_
  obtain ⟨i, hi⟩ := hle j
  refine (Submodule.map_mono (iInf_le _ i)).trans ?_
  rw [← Submodule.baseChange_map]
  exact Submodule.baseChange_mono A hi

end AlgebraicGeometry.Scheme.Modules
