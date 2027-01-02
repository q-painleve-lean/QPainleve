/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Inf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import QPainleve.CategoryTheory.Subobject.Diagonal.Exact
import TauCeti.CategoryTheory.ObjectProperty.Extensions

/-! # Quasi-coherence of finite quotient products and intersections -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type v}

/-- The target of the simultaneous quotient map is quasi-coherent for a
finite family of quasi-coherent inclusions. -/
theorem isQuasicoherent_quotientProduct [M.IsQuasicoherent] [Finite I]
    (U : I → Subobject M) (h : ∀ i, (U i : Y.Modules).IsQuasicoherent) :
    (∏ᶜ fun i ↦ cokernel (U i).arrow).IsQuasicoherent := by
  let Q := fun i ↦ cokernel (U i).arrow
  have hQ : ∀ i, (Q i).IsQuasicoherent := fun i ↦ isQuasicoherent_cokernel (U i).arrow
  exact (Scheme.Modules.isQuasicoherent Y).prop_product (f := Q) hQ

/-- A finite intersection of quasi-coherent submodules of a quasi-coherent module is
quasi-coherent. It is the kernel of the map to the product of the quotients. -/
theorem isQuasicoherent_iInf_subobject [M.IsQuasicoherent] [Finite I]
    (U : I → Subobject M) (h : ∀ i, (U i : Y.Modules).IsQuasicoherent) :
    ((⨅ i, U i : Subobject M) : Y.Modules).IsQuasicoherent := by
  have := isQuasicoherent_quotientProduct U h
  rw [← Subobject.kernelSubobject_quotientDiagonal U]
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (kernelSubobjectIso (Subobject.quotientDiagonal U)).symm
    (isQuasicoherent_kernel (Subobject.quotientDiagonal U))

end AlgebraicGeometry.Scheme.Modules
