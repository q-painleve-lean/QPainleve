/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Annihilator

/-!
# Annihilators of extensions of sheaves

Let `0 ⟶ A ⟶ M ⟶ B ⟶ 0` be an extension of sheaves of modules. If `I` annihilates both
ends, its action on the middle term factors through a map `B ⊗ I ⟶ A`. Vanishing of this
Hom group makes `M` a module over the same closed subscheme. When `A` is faithful there,
the annihilator of `M` recovers the defining ideal, including its nilpotent structure.

The comparisons of annihilators require no finiteness of the
modules and do not assume that taking sections preserves the epimorphism to `B`.
-/

public section

open CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData} {S : ShortComplex X.Modules}

/-- Multiplication by an ideal annihilating both ends of a short exact sequence is zero
on the middle term if the possible factorization from the right to the left vanishes.
The ideal need not be locally principal. -/
theorem tensorSheafι_eq_zero_of_shortExact (hS : S.ShortExact)
    (h₁ : I.tensorSheafι S.X₁ = 0) (h₃ : I.tensorSheafι S.X₃ = 0)
    (h : Subsingleton (S.X₃ ⊗ I.sheaf ⟶ S.X₁)) : I.tensorSheafι S.X₂ = 0 := by
  obtain ⟨φ, hφ, -⟩ := I.tensorSheafιNatTrans.existsUnique_map_comp_eq_app hS
    (by rw [tensorSheafιNatTrans_app, h₁]) (by rw [tensorSheafιNatTrans_app, h₃])
  rw [h.elim φ 0, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero,
    tensorSheafιNatTrans_app] at hφ
  exact hφ.symm

/-- An extension preserves the full ideal of the left term when the quotient is killed by
that ideal and there are no maps from its tensor product with the ideal to the left term. -/
theorem annihilator_sections_eq_of_shortExact (hS : S.ShortExact)
    (h₁ : ∀ U : X.affineOpens, Module.annihilator Γ(X, U) Γ(S.X₁, U) = I.ideal U)
    (h₃ : I.tensorSheafι S.X₃ = 0) (h : Subsingleton (S.X₃ ⊗ I.sheaf ⟶ S.X₁))
    (U : X.affineOpens) : Module.annihilator Γ(X, U) Γ(S.X₂, U) = I.ideal U := by
  have := hS.mono_f
  have hm := tensorSheafι_eq_zero_of_shortExact hS
    ((I.tensorSheafι_eq_zero_iff _).mpr fun V ↦ (h₁ V).ge) h₃ h
  apply le_antisymm _ ((I.tensorSheafι_eq_zero_iff S.X₂).mp hm U)
  rw [← h₁ U]
  apply (S.f.appₗ U).annihilator_le_of_injective
  rw [Modules.Hom.coe_appₗ]
  exact S.f.app_injective_of_mono U

/-- For an embedded structure sheaf of a closed subscheme, the image of the unit
section has exactly the defining ideal as its annihilator on every open. -/
theorem torsionOf_unit_eq_sections {M : X.Modules} (f : I.pushforwardSubscheme ⟶ M)
    [Mono f] (U : X.Opens) :
    Ideal.torsionOf Γ(X, U) Γ(M, U)
      (f.app U (I.toPushforwardSubscheme.app U (1 : Γ(X, U)))) = I.sections U := by
  ext r
  have he : r • f.app U (I.toPushforwardSubscheme.app U (1 : Γ(X, U))) =
      f.app U (I.toPushforwardSubscheme.app U r) := by
    erw [← Modules.Hom.app_smul, ← Modules.Hom.app_smul]
    exact congrArg (fun s : Γ(X, U) ↦ f.app U (I.toPushforwardSubscheme.app U s)) (mul_one r)
  rw [Ideal.mem_torsionOf_iff, he, ← map_zero (f.app U).hom, (f.app_injective_of_mono U).eq_iff]
  exact I.subschemeι_app_eq_zero_iff

end AlgebraicGeometry.Scheme.IdealSheafData
