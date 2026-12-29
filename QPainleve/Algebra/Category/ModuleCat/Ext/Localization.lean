/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.Localization
public import QPainleve.RingTheory.Support.Scalar
public import TauCeti.Algebra.Category.ModuleCat.Ext.ExtendScalars

/-!
# Localization of Ext with local source

If every denominator acts invertibly on a finite module over a Noetherian ring,
extension of scalars to the localization preserves all Ext groups out of that module.
This applies in particular when the support consists of a single closed point.
-/

public section

open CategoryTheory CategoryTheory.Abelian TensorProduct

universe u

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  (M N : ModuleCat.{u} R) (n : ℕ)

/-- An invertible scalar action on the source induces an invertible action on Ext. -/
theorem bijective_smul_ext_of_left {r : R} (h : Function.Bijective (r • · : M → M)) :
    Function.Bijective (r • · : Ext M N n → Ext M N n) := by
  have : IsIso (r • 𝟙 M) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  have he : (r • · : Ext M N n → Ext M N n) =
      fun x ↦ (Ext.mk₀ (r • 𝟙 M)).comp x (zero_add n) := by
    funext x
    simp [Ext.mk₀_smul]
  rw [he]
  exact ConcreteCategory.bijective_of_isIso (((extFunctor n).map (r • 𝟙 M).op).app N)

variable [IsNoetherianRing R] [Module.Finite R M]

/-- Localization preserves Ext out of a finite module on which all denominators
act bijectively. The target module may be arbitrary. -/
theorem mapExtAddHom_extendScalars_bijective_of_isLocalization
    (T : Submonoid R) [IsLocalization T S]
    (h : ∀ t : T, Function.Bijective ((t : R) • · : M → M)) :
    letI := IsLocalization.flat S T
    Function.Bijective ((extendScalars (algebraMap R S)).mapExtAddHom M N n) := by
  have := IsLocalization.flat S T
  have : IsLocalizedModule T (LinearMap.id : Ext M N n →ₗ[R] Ext M N n) := {
    map_units t := (Module.End.isUnit_iff _).mpr (bijective_smul_ext_of_left M N n (h t))
    surj x := ⟨(x, 1), one_smul _ _⟩
    exists_of_eq hx := ⟨1, congrArg (fun x ↦ (1 : T) • x) hx⟩ }
  let f := TensorProduct.mk R S (Ext M N n) 1
  have hf : Function.Bijective f := by
    have he : ⇑(IsLocalizedModule.linearEquiv T LinearMap.id f) = f :=
      funext (IsLocalizedModule.linearEquiv_apply T LinearMap.id f)
    rw [← he]
    exact LinearEquiv.bijective _
  let a := extendScalarsExtLinearEquiv M (of S (S ⊗[R] N)) n
  have hb := ConcreteCategory.bijective_of_isIso
    ((extFunctorObj ((extendScalars (algebraMap R S)).obj M) n).map
      (extendScalarsAlgebraMapIso (S := S) N).hom)
  have hc := ConcreteCategory.bijective_of_isIso ((extFunctorObj M n).map
    (restrictScalarsAlgebraMapIso (S := S) (S ⊗[R] N)).inv)
  apply ((a.bijective.comp hb).of_comp_iff' _).mp
  convert! hc.comp ((tensorExt_bijective (N := S) M N n).comp hf) using 1
  exact funext fun x ↦ extendScalarsExtLinearEquiv_mapExactFunctor_comp (R := R) (S := S) x

/-- Localization at a prime preserves Ext when every prime in the support of the
finite source is contained in it. -/
theorem mapExtAddHom_extendScalars_bijective_of_support_subset
    (p : PrimeSpectrum R) [IsLocalization.AtPrime S p.asIdeal]
    (h : Module.support R M ⊆ Set.Iic p) :
    letI := IsLocalization.flat S p.asIdeal.primeCompl
    Function.Bijective ((extendScalars (algebraMap R S)).mapExtAddHom M N n) := by
  apply mapExtAddHom_extendScalars_bijective_of_isLocalization M N n p.asIdeal.primeCompl
  exact fun t ↦ Module.bijective_smul_of_support_subset_basicOpen fun _ hq ht ↦
    t.property (h hq ht)

end ModuleCat
