/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-! # Comparing line bundles after restriction to a closed subscheme -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

open LineBundleClass

/-- Equal restricted classes yield isomorphic restrictions pushed to the ambient scheme. -/
theorem nonempty_iso_tensor_pushforwardSubscheme_of_pullback_eq
    (L M : InvertibleSheaf X)
    (h : LineBundleClass.pullback I.subschemeι (LineBundleClass.mk L) =
      LineBundleClass.pullback I.subschemeι (LineBundleClass.mk M)) :
    Nonempty (L.obj ⊗ I.pushforwardSubscheme ≅ M.obj ⊗ I.pushforwardSubscheme) := by
  rw [pullback_mk, pullback_mk, mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj,
    InvertibleSheaf.pullback_obj_obj] at h
  obtain ⟨e⟩ := h
  have hh (A : InvertibleSheaf X) : IsIso (I.tensorPushforwardSubschemeHom A.obj) :=
    I.isIso_tensorPushforwardSubschemeHom ((InvertibleSheaf.toFiniteLocallyFree X).obj A)
  exact ⟨asIso (I.tensorPushforwardSubschemeHom L.obj) ≪≫
    (pushforward I.subschemeι).mapIso e ≪≫ (asIso (I.tensorPushforwardSubschemeHom M.obj)).symm⟩

/-- If a line bundle restricts to the trivial class on a closed subscheme,
its restriction pushed to the ambient scheme is isomorphic to the quotient. -/
theorem nonempty_iso_tensor_pushforwardSubscheme_of_pullback_eq_one (L : InvertibleSheaf X)
    (h : LineBundleClass.pullback I.subschemeι (LineBundleClass.mk L) = 1) :
    Nonempty (L.obj ⊗ I.pushforwardSubscheme ≅ I.pushforwardSubscheme) := by
  obtain ⟨e⟩ := I.nonempty_iso_tensor_pushforwardSubscheme_of_pullback_eq L
    (InvertibleSheaf.trivial X) (by rw [mk_trivial, pullback_one, h])
  exact ⟨e ≪≫ (InvertibleSheaf.trivialObjIsoUnit X ▷ᵢ _) ≪≫ (λ_ I.pushforwardSubscheme)⟩

end AlgebraicGeometry.Scheme.IdealSheafData
