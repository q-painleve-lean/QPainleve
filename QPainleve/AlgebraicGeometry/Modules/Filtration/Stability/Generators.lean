/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Affine
public import QPainleve.AlgebraicGeometry.Modules.Twist.Total
import QPainleve.CategoryTheory.Monoidal.Mod.Additive
import QPainleve.AlgebraicGeometry.Modules.Sections.Induction
import TauCeti.CategoryTheory.Subobject.Limits

/-! # Index stability by homogeneous operators -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits hiding pullback
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} {A : (Spec R).Modules} [A.IsQuasicoherent]
    {J : Type*} {L : J → (Spec R).Modules} [∀ j, (L j).IsQuasicoherent] (ι : ∀ j, L j ⟶ A)

namespace Filtration

variable [MonObj A] {I : Type*} (W : Mod (Spec R).Modules A) [W.X.IsQuasicoherent]
    {P : I → Subobject W.X}

local notation "op" c:arg => ModuleCat.Hom.hom
  (CategoryTheory.Functor.map moduleSpecΓFunctor (Mod.operator W c))

/-- If the algebra is generated as a module by the specified summands,
only the operators coming from the summands need to be tested. -/
theorem geometricallyIndexStable_iff_of_iSup_imageSubobject_eq_top
    (hι : ⨆ j, imageSubobject (ι j) = ⊤)
    (hP : ∀ i, (P i : (Spec R).Modules).IsQuasicoherent) :
    GeometricallyIndexStable W P ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
        Submodule.IsIndexStable (K := K)
          (fun p : Σ j, 𝟙_ (Spec R).Modules ⟶ L j ↦ (op (p.2 ≫ ι p.1)).baseChange K)
          (fun i ↦ (LinearMap.range (moduleSpecΓFunctor.map (P i).arrow).hom).baseChange K) := by
  rw [geometricallyIndexStable_iff_baseChange W hP]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [Submodule.isIndexStable_iff, Submodule.isIndexStable_iff]
  refine ⟨fun h V hb ht hv ↦ h V hb ht fun c ↦ ?_, fun h V hb ht hv ↦
    h V hb ht fun p ↦ hv (p.2 ≫ ι p.1)⟩
  induction c using induction_on_section_of_iSup_imageSubobject_eq_top ι hι with
  | mem j a => exact hv ⟨j, a⟩
  | zero =>
    simp only [Mod.operator_def, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero,
      Functor.map_zero, ModuleCat.hom_zero, LinearMap.baseChange_zero]
    exact fun _ _ ↦ V.zero_mem
  | add a b ha hb =>
    simp only [Mod.operator_add, Functor.map_add, ModuleCat.hom_add, LinearMap.baseChange_add]
    exact fun _ hx ↦ V.add_mem (ha hx) (hb hx)

open TauCeti

/-- For a twisted total algebra, homogeneous sections suffice in every
geometric fibre. The weight modules need not admit global frames. -/
theorem geometricallyIndexStable_twistedTotal_iff
    {M : Type} [AddMonoid M] [DecidableEq M] (F : Discrete M ⥤ (Spec R).Modules)
    [F.LaxMonoidal] [∀ m, (F.obj m).IsQuasicoherent]
    (a : Multiplicative M → Multiplicative M → Γ(Spec R, ⊤)ˣ) [IsFactorSet a]
    (Z : Mod (Spec R).Modules (twistedTotal F a).X) [Z.X.IsQuasicoherent]
    {Q : I → Subobject Z.X} (hQ : ∀ i, (Q i : (Spec R).Modules).IsQuasicoherent) :
    GeometricallyIndexStable Z Q ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
        Submodule.IsIndexStable (K := K)
          (fun p : Σ m, 𝟙_ (Spec R).Modules ⟶ F.obj (Discrete.mk m) ↦
            (moduleSpecΓFunctor.map
              (Mod.operator Z (p.2 ≫ ιTwistedTotal F a p.1))).hom.baseChange K)
          (fun i ↦ (LinearMap.range (moduleSpecΓFunctor.map (Q i).arrow).hom).baseChange K) := by
  refine geometricallyIndexStable_iff_of_iSup_imageSubobject_eq_top (ιTwistedTotal F a) Z ?_ hQ
  let B := (twist F a).gradedMon.X
  change ⨆ m, imageSubobject (Sigma.ι B m) = ⊤
  simp only [imageSubobject_mono]
  exact isLUB_iSup.unique (Subobject.isLUB_range_mk_sigma_ι B)

end Filtration

end AlgebraicGeometry.Scheme.Modules
