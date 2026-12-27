/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import QPainleve.ToricQConnection.Moduli.Affine
public import TauCeti.RingTheory.PicardGroup.RankOne

/-!
# Scalar automorphisms in the affine fibre

The window at the zero bound is a line. Its faithful scalar action separates
the scalar automorphisms of a filtered module without any field assumption.
-/

public noncomputable section

open CategoryTheory

namespace QPainleve.ToricQConnection.FilteredModule

universe w u r

variable {ι : Type*} [Fintype ι] {R : Type r} [CommRing R]
  {v : ι → ℤ × ℤ} {d : ι → ℤ} {q : Rˣ} {t : ι → Rˣ}

/-- Every window of Euler characteristic one is an invertible module. -/
theorem invertible_of_orthogonal (X : FilteredModule.{w, u} v d q t)
    {h : ι → ℤ} (hh : h ⬝ᵥ d = 0) :
    Module.Invertible R (↥(⨅ i, X.step i (h i))) := by
  -- Only the base-ring fields of the window condition are needed.
  have hw := X.filtration.windows (PUnit.{w+1}) h
  simp only [hh, sub_zero] at hw
  have := hw.finite (by decide)
  have := hw.projective (by decide)
  exact Module.Invertible.of_rankAtStalk_eq_one (hw.rank (by decide))

variable (X : FilteredModule.{w, u} v d q t)

/-- Scalar automorphisms of the filtered representation. -/
@[expose] def scalar : Rˣ →* Aut X where
  toFun a := .of <| (Groupoid.isoEquivHom _ _).symm (show X ⟶ X from
    ⟨LinearEquiv.smulOfUnit a, fun b x ↦ ((X.action b).map_smul (a : R) x).symm,
      fun i n ↦ Submodule.smul_eq_self_of_isUnit (N := X.step i n) (Group.isUnit a)⟩)
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply hom_ext
    intro x
    exact one_smul R x
  map_mul' a b := by
    apply Aut.ext
    apply Iso.ext
    apply hom_ext
    intro x
    exact mul_smul (a : R) (b : R) x

@[simp] theorem scalar_apply (a : Rˣ) (x : X.carrier) :
    (X.scalar a).asIso.hom.equiv x = (a : R) • x := rfl

/-- Scalar automorphisms commute with every arrow in the fibre. -/
theorem scalar_naturality {X Y : FilteredModule.{w, u} v d q t} (f : X ⟶ Y) (a : Rˣ) :
    (X.scalar a).asIso.hom ≫ f = f ≫ (Y.scalar a).asIso.hom :=
  hom_ext fun x ↦ f.equiv.map_smul (a : R) x

/-- The line at zero detects equality of scalar automorphisms. -/
theorem scalar_injective (X : FilteredModule.{w, u} v d q t) : Function.Injective X.scalar := by
  have := X.invertible_of_orthogonal (zero_dotProduct d)
  intro a b he
  apply Units.ext
  apply eq_of_smul_eq_smul (α := ↥(⨅ i, X.step i 0))
  intro x
  exact Subtype.ext (congrArg (fun f : Aut X ↦ f.asIso.hom.equiv x.val) he)

end QPainleve.ToricQConnection.FilteredModule
