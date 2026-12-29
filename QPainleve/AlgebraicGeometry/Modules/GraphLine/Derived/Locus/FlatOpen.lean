/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.FpqcCover.Open
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.Descent

/-! # Flat open base change of the derived graph-line locus -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w' w₁ w₂

open TauCeti.AlgebraicGeometry

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [Flat p] (H : IsPullback p q f g) (n : ℤ) (K : Core (DerivedCategory X.Modules))
    [((homologyFunctor X.Modules n).obj K.of).IsQuasicoherent]

include H

/-- Descend a neighbourhood along a single chart which covers its target
in the fpqc topology. Neither chart needs to be affine. -/
theorem le_derivedGraphLineLocus_iff_of_isFpqcCover_resLE
    {U : S.Opens} {V : T.Opens} (e : V ≤ g ⁻¹ᵁ U) (hc : IsFpqcCover (g.resLE U V e)) :
    U ≤ f.derivedGraphLineLocus n K ↔
      V ≤ q.derivedGraphLineLocus n ((pullback p).mapDerivedCategory.core.obj K) := by
  have hm : Sieve.ofArrows (fun _ : Unit ↦ V.toScheme) (fun _ ↦ g.resLE U V e) ∈
      Scheme.fpqcTopology U.toScheme := by
    change Sieve.generate (Presieve.ofArrows _ _) ∈ _
    rw [Presieve.ofArrows_pUnit]
    exact Precoverage.generate_mem_toGrothendieck
      ((isFpqcCover_iff_singleton_mem_fpqcPrecoverage _).mp hc)
  exact (f.le_derivedGraphLineLocus_iff_of_resLE_mem_fpqcTopology n K
    (fun _ : Unit ↦ H) (fun _ ↦ e) hm).trans (forall_const _)

omit [Flat p] in
/-- Formation of the largest neighbourhood commutes with any flat open
base change. No finiteness assumption on the morphism is needed. -/
theorem derivedGraphLineLocus_pullback [Flat g] (hg : IsOpenMap g) :
    letI : Flat p := MorphismProperty.of_isPullback H.flip inferInstance
    q.derivedGraphLineLocus n ((pullback p).mapDerivedCategory.core.obj K) =
      g ⁻¹ᵁ f.derivedGraphLineLocus n K := by
  let : Flat p := MorphismProperty.of_isPullback H.flip inferInstance
  exact g.eq_preimage_of_isFpqcCover_resLE hg fun _ _ e ↦
    H.le_derivedGraphLineLocus_iff_of_isFpqcCover_resLE n K e

end CategoryTheory.IsPullback
