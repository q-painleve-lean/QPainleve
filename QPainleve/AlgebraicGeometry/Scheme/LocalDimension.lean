/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Chow.TopDimension
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Dimension of curves on surfaces

On an irreducible surface locally of finite type over a field, the generic point of a
closed integral curve has codimension one, and the reduced closure of a codimension-one
point has dimension one.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The generic point of a closed integral curve on an irreducible surface of finite type
over a field maps to a point of codimension one. -/
public theorem coheight_apply_genericPoint_eq_one_of_dim_eq_two
    {C X : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C]
    (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IrreducibleSpace X] (hX : topologicalKrullDim X = 2)
    (hC : topologicalKrullDim C = 1) : Order.coheight (i (genericPoint C)) = 1 := by
  obtain ⟨c, d, hc, hd, h⟩ := exists_coheight_height k (n := 2) (by exact_mod_cast hX)
    (i (genericPoint C))
  have h1 := (genericPoint_spec C).height_eq_topologicalKrullDim
  rw [← i.height_apply_eq_height, hd, hC] at h1
  obtain rfl : d = 1 := by exact_mod_cast h1
  rw [hc]; norm_cast; omega

end AlgebraicGeometry.Scheme.Hom

namespace QPainleve

open Scheme.IdealSheafData

/-- The reduced closure of a codimension-one point on an irreducible surface of finite type
over a field is a curve. -/
public theorem topologicalKrullDim_vanishingIdeal_subscheme
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IrreducibleSpace X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (p : CodimensionOnePoint X) :
    topologicalKrullDim
      (vanishingIdeal ⟨closure {(p : X)}, isClosed_closure⟩).subscheme = 1 := by
  obtain ⟨c, d, hc, hd, h⟩ := exists_coheight_height k (n := 2) (by exact_mod_cast hX) (p : X)
  obtain rfl : c = 1 := by exact_mod_cast hc.symm.trans p.property
  exact_mod_cast Chow.topologicalKrullDim_subscheme_vanishingIdeal_closure_of_mem_pointsOfDimension
    (d := 1) (Chow.mem_pointsOfDimension.mpr ⟨d, hd, by omega⟩)

end QPainleve
