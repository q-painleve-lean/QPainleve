/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import QPainleve.RingTheory.FittingIdeal.Composition
import Mathlib.Algebra.Category.ModuleCat.Kernels
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Cokernel
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# The Fitting ideal of a composite of bundle maps

For a composite of maps through finite locally free sheaves of equal rank at each point, the
zeroth Fitting ideal of the cokernel is the product of the two cokernel Fitting ideals. This is
a determinant calculation over the spectrum of each local ring, where the bundles become free;
Tau Ceti's `Scheme.Modules.fittingIdeal_cokernel_pullback` reduces to that case.

See the Stacks Project, Sections 31.9 (tag 0C3C) and 15.120 (tag 0FJ9).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

local notation "fit₀(" M ")" =>
  Scheme.Modules.fittingIdeal M
    (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0

variable {X : Scheme.{u}}

private theorem fittingIdeal_zero_cokernel_Spec {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] [N.IsFiniteType]
    (f : M ⟶ N) :
    letI := N.finite_moduleSpecΓ
    fit₀(cokernel f) = Scheme.IdealSheafData.ofIdealTop
      ((TauCeti.fittingIdeal R
        ((moduleSpecΓFunctor.obj N) ⧸ LinearMap.range (moduleSpecΓFunctor.map f).hom) 0).map
          (Scheme.ΓSpecIso R).inv.hom) := by
  have := N.finite_moduleSpecΓ
  let ε := (tilde.adjunction (R := R)).counit
  have : IsIso (ε.app M) := isIso_fromTildeΓ_of_isQuasicoherent M
  have : IsIso (ε.app N) := isIso_fromTildeΓ_of_isQuasicoherent N
  let e := cokernel.mapIso _ f (asIso (ε.app M)) (asIso (ε.app N)) (ε.naturality f)
  exact (fittingIdeal_congr _ e.symm 0).trans (fittingIdeal_cokernel_tilde _ 0)

private theorem fittingIdeal_zero_cokernel_comp_of_isLocalRing
    {R : CommRingCat.{u}} [IsLocalRing R] {E F G : FiniteLocallyFreeSheaf (Spec R)}
    (f : E.obj ⟶ F.obj) (g : F.obj ⟶ G.obj)
    (hEF : E.rank (IsLocalRing.closedPoint R) = F.rank (IsLocalRing.closedPoint R))
    (hFG : F.rank (IsLocalRing.closedPoint R) = G.rank (IsLocalRing.closedPoint R)) :
    fit₀(cokernel (f ≫ g)) = fit₀(cokernel g) * fit₀(cokernel f) := by
  have := (E.finite_projective_moduleSpecΓ).1
  have := (F.finite_projective_moduleSpecΓ).1
  have := (G.finite_projective_moduleSpecΓ).1
  rw [fittingIdeal_zero_cokernel_Spec, fittingIdeal_zero_cokernel_Spec (f := g),
    fittingIdeal_zero_cokernel_Spec (f := f), ← Scheme.IdealSheafData.ofIdealTop_mul,
    ← Ideal.map_mul, Functor.map_comp, ModuleCat.hom_comp]
  congr 2
  exact LinearMap.fittingIdeal_coker_zero_comp_of_finrank_eq _ _
    ((E.finrank_moduleSpecΓ _).trans (hEF.trans (F.finrank_moduleSpecΓ _).symm))
    ((F.finrank_moduleSpecΓ _).trans (hFG.trans (G.finrank_moduleSpecΓ _).symm))

/-- For a composite of maps between finite locally free sheaves of the same rank at
each point, the zeroth Fitting ideal of the cokernel is the product of the two
zeroth cokernel Fitting ideals. -/
theorem fittingIdeal_zero_cokernel_comp {E F G : FiniteLocallyFreeSheaf X}
    (f : E.obj ⟶ F.obj) (g : F.obj ⟶ G.obj)
    (hEF : ∀ x, E.rank x = F.rank x) (hFG : ∀ x, F.rank x = G.rank x) :
    fit₀(cokernel (f ≫ g)) = fit₀(cokernel g) * fit₀(cokernel f) := by
  suffices h : ∀ (R : Type u) [CommRing R] [IsLocalRing R] (p : Spec (.of R) ⟶ X),
      (fit₀(cokernel (f ≫ g))).comap p = (fit₀(cokernel g) * fit₀(cokernel f)).comap p from
    le_antisymm (Scheme.IdealSheafData.le_of_comap_Spec_isLocalRing fun R _ _ p ↦ (h R p).le)
      (Scheme.IdealSheafData.le_of_comap_Spec_isLocalRing fun R _ _ p ↦ (h R p).ge)
  intro R _ _ p
  let P := FiniteLocallyFreeSheaf.pullback p
  let Q := pullback p
  let e (V : FiniteLocallyFreeSheaf X) : (P.obj V).obj ≅ Q.obj V.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p V)
  let f' := (e E).hom ≫ Q.map f ≫ (e F).inv
  let g' := (e F).hom ≫ Q.map g ≫ (e G).inv
  have hrank (V : FiniteLocallyFreeSheaf X) (x : Spec (.of R)) :
      (P.obj V).rank x = V.rank (p x) := FiniteLocallyFreeSheaf.rank_pullback_apply p V x
  have hlocal := fittingIdeal_zero_cokernel_comp_of_isLocalRing f' g'
    ((hrank E _).trans ((hEF _).trans (hrank F _).symm))
    ((hrank F _).trans ((hFG _).trans (hrank G _).symm))
  let ef := cokernel.mapIso f' (Q.map f) (e E) (e F) (by simp [f'])
  let eg := cokernel.mapIso g' (Q.map g) (e F) (e G) (by simp [g'])
  let efg := cokernel.mapIso (f' ≫ g') (Q.map (f ≫ g)) (e E) (e G) (by simp [f', g', Q])
  rw [Scheme.IdealSheafData.comap_mul, ← fittingIdeal_cokernel_pullback,
    ← fittingIdeal_cokernel_pullback, ← fittingIdeal_cokernel_pullback]
  rw [← fittingIdeal_congr _ efg 0, ← fittingIdeal_congr _ ef 0, ← fittingIdeal_congr _ eg 0]
  exact hlocal

end

end AlgebraicGeometry.Scheme.Modules
