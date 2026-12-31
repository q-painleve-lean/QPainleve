/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.StalkSupport

/-! # The degree change under a generically invertible modification -/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} {Q : X.Modules}
    {f : E.obj ⟶ F.obj} {g : F.obj ⟶ Q} {w : f ≫ g = 0}

/-- On an irreducible proper curve the Euler characteristic of the quotient
measures the degree change when the modification is generically invertible. -/
theorem degree_eq_add_eulerCharBelow_of_shortExact (k : Type u) [Field k]
    [IrreducibleSpace X] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) (hs : (ShortComplex.mk f g w).ShortExact)
    (hq : genericPoint X ∉ Q.stalkSupport) :
    degree k F = degree k E + eulerCharBelow k X Q 2 := by
  have hr := hs.rank_eq_of_notMem_stalkSupport hq
  generalize hF : F.rank (genericPoint X) = r at hr
  obtain ⟨E, rfl⟩ : ∃ E' : FixedRank X r, E'.obj = E := ⟨_, E.toFixedRank_obj hr⟩
  obtain ⟨F, rfl⟩ : ∃ F' : FixedRank X r, F'.obj = F := ⟨_, F.toFixedRank_obj hF⟩
  rw [degree_obj, degree_obj]
  exact
    FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_topologicalKrullDim_le_one
      k hX hs

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
