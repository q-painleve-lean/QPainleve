/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem

/-! # A normalized pencil from a trivial normal bundle -/

public section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- If the normal bundle is trivial and the first cohomology of the
structure sheaf vanishes, the ideal inclusion extends to a base-point-free
pencil of functionals with the *given* ideal sheaf as source. -/
theorem exists_imageIdealSheaf_sup_eq_top (hI : I.IsEffectiveCartier)
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1))
    (hn : LineBundleClass.mk
      ((InvertibleSheaf.pullback I.subschemeι).obj hI.toInvertibleSheaf.dual) = 1) :
    ∃ s : I.sheaf ⟶ Modules.unit X, s.imageIdealSheaf ⊔ I = ⊤ := by
  let L := hI.toInvertibleSheaf.dual
  have hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ := by
    rw [show LineBundleClass.mk L = _ from
      (LineBundleClass.inv_mk hI.toInvertibleSheaf).symm, inv_inv]
  obtain ⟨b, s, hb, hs⟩ :=
    (L.mk_pullback_eq_one_iff_exists_zeroIdealSheaf_eq_and_sup_eq_top hI hL hvan).mp hn
  rw [LineBundleClass.inv_mk, LineBundleClass.mk_eq_mk_iff] at hL
  obtain ⟨e⟩ := hL
  let d : I.sheaf ≅ L.dual.obj :=
    eqToIso (hI.toInvertibleSheaf_obj).symm ≪≫ e
  refine ⟨d.hom ≫ L.sectionFunctional s, ?_⟩
  rw [Modules.Hom.imageIdealSheaf_comp_iso, L.imageIdealSheaf_sectionFunctional,
    ← support_eq_bot_iff, support_sup]
  apply le_bot_iff.mp
  intro x hx
  have hx' : x ∈ L.obj.nonvanishingLocus b ⊔ L.obj.nonvanishingLocus s := by
    rw [hs]
    exact Set.mem_univ _
  rcases hx' with h | h
  · exact ((L.notMem_support_zeroIdealSheaf_iff b x).mpr h (hb.symm ▸ hx.2)).elim
  · exact ((L.notMem_support_zeroIdealSheaf_iff s x).mpr h hx.1).elim

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
