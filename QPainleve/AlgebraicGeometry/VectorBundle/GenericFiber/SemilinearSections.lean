/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic
import QPainleve.Algebra.Module.LinearMap.Factor

/-! # Restricting semilinear maps of generic fibers to sections -/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

variable {E : FiniteLocallyFreeSheaf X} {F : FiniteLocallyFreeSheaf Y}
    {U : X.Opens} [Nonempty U] {V : Y.Opens} [Nonempty V]
    (g : Y ⟶ X) [IsDominant g]
    (f : ((genericFiber X).obj E).obj →ₛₗ[g.functionFieldMap.hom] ((genericFiber Y).obj F).obj)
    (h : V ≤ g ⁻¹ᵁ U)

local instance : RingHomCompTriple (X.germToFunctionField U).hom g.functionFieldMap.hom
    (g.functionFieldMap.hom.comp (X.germToFunctionField U).hom) := ⟨rfl⟩

local instance : RingHomCompTriple (g.appLE U V h).hom (Y.germToFunctionField V).hom
    (g.functionFieldMap.hom.comp (X.germToFunctionField U).hom) :=
  ⟨congrArg CommRingCat.Hom.hom (g.appLE_germToFunctionField U V h)⟩

/-- The generic map restricts to a unique semilinear map of sections
precisely when it takes regular vectors to regular vectors. -/
theorem existsUnique_semilinear_sections_iff :
    (∃! φ : Γ(E.obj, U) →ₛₗ[(g.appLE U V h).hom] Γ(F.obj, V),
      ∀ s, F.sectionsToGenericFiber V (φ s) = f (E.sectionsToGenericFiber U s)) ↔
      Set.MapsTo f (Set.range (E.sectionsToGenericFiber U))
        (Set.range (F.sectionsToGenericFiber V)) := by
  simpa only [DFunLike.ext_iff, LinearMap.comp_apply, LinearMap.coe_comp,
    Set.range_comp, Set.image_subset_iff, Set.mapsTo_iff_subset_preimage] using
    LinearMap.existsUnique_comp_eq_iff_range_subset (g.appLE U V h).hom
      (f.comp (E.sectionsToGenericFiber U)) (F.sectionsToGenericFiber V)
      (F.sectionsToGenericFiber_injective V)

/-- For an injective generic map, equality of the two sets of regular
vectors is equivalent to a unique semilinear bijection of sections. -/
theorem existsUnique_bijective_semilinear_sections_iff (hf : Function.Injective f) :
    (∃! φ : Γ(E.obj, U) →ₛₗ[(g.appLE U V h).hom] Γ(F.obj, V), Function.Bijective φ ∧
      ∀ s, F.sectionsToGenericFiber V (φ s) = f (E.sectionsToGenericFiber U s)) ↔
      f '' Set.range (E.sectionsToGenericFiber U) = Set.range (F.sectionsToGenericFiber V) := by
  simpa only [DFunLike.ext_iff, LinearMap.comp_apply, LinearMap.coe_comp, Set.range_comp] using
    LinearMap.existsUnique_bijective_comp_eq_iff_range_eq (g.appLE U V h).hom
      (f.comp (E.sectionsToGenericFiber U)) (F.sectionsToGenericFiber V)
      (F.sectionsToGenericFiber_injective V) (hf.comp (E.sectionsToGenericFiber_injective U))

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
