/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.Inclusion
public import QPainleve.ToricQConnection.Moduli.Ordered.Section

/-! # Effective descent on the framed parameter scheme -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Bicategory
open AlgebraicGeometry.Scheme
open Function (FiberOrder)
open TauCeti (IsPrimitive)
open QPainleve.CharacterTorus.Period

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)

section Ordered

variable (roots : Set (Fintype.linearCombination ℤ v).ker) (s : FiberOrder v) (r : I → ℕ)

local notation "B" => centerScheme k v d roots
local notation "F" => chartFunctor k o v d roots

/-- For any choice of excluded roots and ranks, the ordered groupoids on the
framed chart satisfy fpqc descent. Only the comparison scalars need to be units,
so the eigenvalues on a ray may coincide. -/
theorem orderedOver_chart_isStack :
    ((F).op.toPseudofunctor.comp (orderedOver k o v d roots s r)).IsStack
      ((fpqcTopology.over (Spec (CommRingCat.of k))).over B) :=
  orderedOver_isStack_of_section k o v d roots s r F rfl

end Ordered

variable (s : FiberOrder v)

local notation "B" => centerScheme k v d ∅
local notation "J" => GrothendieckTopology.over (fppfTopology.over (Spec (CommRingCat.of k))) B

/-- The ordered ambient problem is an fpqc stack on the full framed base. -/
theorem framedOrdered_isStack :
    (framedOrdered k o v d s).IsStack ((fpqcTopology.over (Spec (CommRingCat.of k))).over B) :=
  orderedOver_chart_isStack k o v d ∅ s (fun i ↦ Int.toNat (d.val i))

variable [Fintype (Set.range v)]

/-- The stable groupoids form an fppf stack on the full framed parameter
scheme, including every root wall. -/
theorem framedStable_isStack (hv : ∀ i, IsPrimitive (v i)) :
    (framedStable k o v d s).IsStack J :=
  stableOver_isStack_of_section k o v d ∅ s (fun i ↦ Int.toNat (d.val i))
    (chartFunctor k o v d ∅) rfl hv

end QPainleve.ToricQConnection.configurationStack
