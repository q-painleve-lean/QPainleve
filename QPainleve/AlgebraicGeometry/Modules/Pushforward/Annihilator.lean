/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic

/-! # The scheme-theoretic image recovered from a direct image -/

public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (M : X.Modules)

/-- If sections over inverse images of affine opens act faithfully, the
annihilator on each affine open recovers the full kernel ideal. -/
theorem annihilator_sections_pushforward_eq_ker (U : Y.affineOpens)
    [FaithfulSMul Γ(X, f ⁻¹ᵁ U.val) Γ(M, f ⁻¹ᵁ U.val)] :
    Module.annihilator Γ(Y, U) Γ((pushforward f).obj M, U) = f.ker.ideal U := by
  refine le_antisymm ?_ (f.ker_ideal_le_annihilator_pushforward M U)
  rw [f.ker_apply]
  intro r hr
  apply RingHom.mem_ker.mpr
  refine FaithfulSMul.eq_of_smul_eq_smul (α := Γ(M, f ⁻¹ᵁ U.val)) fun x ↦ ?_
  rw [zero_smul]
  exact Module.mem_annihilator.mp hr x

/-- An isomorphism to a second direct image forces containment of
scheme-theoretic images. Only the first module needs faithful sections. -/
theorem ker_le_of_iso_pushforward (g : Z ⟶ Y) {N : Z.Modules}
    (h : ∀ U : Y.affineOpens, FaithfulSMul Γ(X, f ⁻¹ᵁ U.val) Γ(M, f ⁻¹ᵁ U.val))
    (e : (pushforward f).obj M ≅ (pushforward g).obj N) : g.ker ≤ f.ker := by
  refine IdealSheafData.le_def.mpr fun U ↦ ?_
  have := h U
  rw [← f.annihilator_sections_pushforward_eq_ker M U, (sectionsLinearEquiv e U).annihilator_eq]
  exact g.ker_ideal_le_annihilator_pushforward N U

open TauCeti.AlgebraicGeometry

/-- For a finite type quasi-coherent direct image of a line, the
annihilator is precisely the ideal of the scheme-theoretic image. -/
theorem annihilator_eq_ker_of_iso_pushforward_line (f : X ⟶ Y) [IsAffineHom f]
    (L : InvertibleSheaf X) {N : Y.Modules} [N.IsQuasicoherent]
    (hN : ∀ U : Y.affineOpens, Module.Finite Γ(Y, U) Γ(N, U))
    (e : N ≅ (pushforward f).obj L.obj) : N.annihilator hN = f.ker := by
  apply IdealSheafData.ext
  funext U
  have := L.invertible_sections_of_isAffineOpen (U.property.preimage f)
  rw [annihilator_ideal, (sectionsLinearEquiv e U).annihilator_eq,
    annihilator_sections_pushforward_eq_ker]

/-- In particular, the pushforward of a line bundle along an affine
morphism recovers its scheme-theoretic image, including nilpotents. -/
theorem ker_le_of_iso_pushforward_line (f : X ⟶ Y) [IsAffineHom f]
    (L : InvertibleSheaf X) (g : Z ⟶ Y) {N : Z.Modules}
    (e : (pushforward f).obj L.obj ≅ (pushforward g).obj N) : g.ker ≤ f.ker := by
  refine f.ker_le_of_iso_pushforward L.obj g (fun U ↦ ?_) e
  have := L.invertible_sections_of_isAffineOpen (U.property.preimage f)
  infer_instance

end AlgebraicGeometry.Scheme.Hom
