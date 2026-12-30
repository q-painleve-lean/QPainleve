/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Class
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme
import QPainleve.AlgebraicGeometry.IdealSheaf.QuotientSequence
import QPainleve.AlgebraicGeometry.IdealSheaf.Support

/-! # Torsion divisors of structure sheaves of effective Cartier divisors -/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

variable {X : Scheme.{u}} [IsIntegral X] {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)

include hI in
/-- The structure sheaf of an effective Cartier divisor is torsion on the ambient scheme. -/
theorem genericPoint_notMem_stalkSupport_pushforwardSubscheme :
    genericPoint X ∉ I.pushforwardSubscheme.stalkSupport := by
  rw [I.stalkSupport_pushforwardSubscheme]
  exact hI.genericPoint_notMem_support

variable [IsNoetherian X]

/-- The torsion divisor of the structure sheaf recovers the Weil divisor, including
the multiplicities of nonreduced components. -/
theorem torsionDivisor_pushforwardSubscheme :
    I.pushforwardSubscheme.torsionDivisor hI.genericPoint_notMem_stalkSupport_pushforwardSubscheme =
      hI.toCartierDivisor.toWeilDivisor := by
  apply Finsupp.ext
  intro x
  obtain ⟨U, hxU, a, ha, hUa⟩ := (isEffectiveCartier_iff I).mp hI (x : X)
  have : Nonempty U.val := ⟨⟨x, hxU⟩⟩
  rw [← WeilDivisor.coeff, ← WeilDivisor.coeff, Modules.coeff_torsionDivisor,
    ← (I.stalkQuotientEquivPushforwardSubscheme x).length_eq,
    hI.toCartierDivisor.coeff_toWeilDivisor_eq_ord x hxU _
      (hI.toCartierDivisor_restrict U ha.isLeftRegular.ne_zero hUa).symm,
    Units.val_mk0, ← X.algebraMap_germ_eq_germToFunctionField hxU a,
    Scheme.ord_algebraMap_stalk x.property, Ring.ord, I.stalkIdeal_eq_map U x hxU, hUa,
    Ideal.map_span, Set.image_singleton]

/-- The torsion class of the structure sheaf is the class of the dual of the defining ideal. -/
theorem torsionClass_pushforwardSubscheme
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    I.pushforwardSubscheme.torsionClass hI.genericPoint_notMem_stalkSupport_pushforwardSubscheme =
      Additive.ofMul (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  rw [Modules.torsionClass_def, hI.torsionDivisor_pushforwardSubscheme,
    Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor,
    hI.toLineBundleClass_toCartierDivisor]

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
