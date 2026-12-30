/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.HomologicalComplex.Acyclic
public import QPainleve.AlgebraicGeometry.Modules.Flat.Extensions
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre

/-! # Base change of bounded above complexes flat over the base -/

public section

open CochainComplex CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {X Y S T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    (H : IsPullback p q f g)

include H in
/-- Arbitrary base change preserves quasi-isomorphisms between bounded above
complexes of quasi-coherent modules flat over the base. Neither the structure
morphism nor the change of base is required to be flat. -/
theorem quasiIso_map_pullback_of_isFlatOver {K L : CochainComplex X.Modules ℤ}
    (φ : K ⟶ L) [QuasiIso φ] (a b : ℤ) [K.IsStrictlyLE a] [L.IsStrictlyLE b]
    [∀ i, (K.X i).IsQuasicoherent] [∀ i, (L.X i).IsQuasicoherent]
    (hK : ∀ i, (K.X i).IsFlatOver f) (hL : ∀ i, (L.X i).IsFlatOver f) :
    QuasiIso (((pullback p).mapHomologicalComplex (.up ℤ)).map φ) := by
  let P := isQuasicoherent X ⊓ flatOver f
  have : P.IsClosedUnderBinaryProducts := P.isClosedUnderBinaryProducts_of_isClosedUnderExtensions
  have hP (A : ShortComplex X.Modules) (hA : A.ShortExact) (h₂ : P A.X₂) (h₃ : P A.X₃) :
      P A.X₁ :=
    ⟨(isQuasicoherent X).prop_of_isLimit_kernelFork hA.fIsKernel h₂.1 h₃.1,
      (hA.isFlatOver_X₂_iff_of_isFlatOver_X₃ h₃.2).mp h₂.2⟩
  refine (pullback p).quasiIso_map_of_shortExact_of_isStrictlyLE P hP ?_ φ a b
    (fun i ↦ ⟨inferInstance, hK i⟩) (fun i ↦ ⟨inferInstance, hL i⟩)
  intro A hA h₂ h₃
  have : A.X₁.IsQuasicoherent := (hP A hA h₂ h₃).1
  have : A.X₃.IsQuasicoherent := h₃.1
  exact shortExact_map_pullback_of_isPullback_of_isFlatOver_X₃ H hA h₃.2

end CategoryTheory.IsPullback
