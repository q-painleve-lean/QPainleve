/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.Open
public import QPainleve.AlgebraicGeometry.Morphisms.OpenImmersion.Over
public import QPainleve.CategoryTheory.Sites.Descent.LocalImage
public import QPainleve.CategoryTheory.Sites.Sieves

/-! # The universal property of the surjective open on the framed base -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans
open Function (FiberOrder)
open TauCeti (IsPrimitive)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)
    (s : FiberOrder v) [Fintype (Set.range v)]

open QPainleve.CharacterTorus.Period

local notation "B" => centerScheme k v d ∅
local notation "P" => framedStable k o v d s
local notation "O" U:arg => LocallyDiscrete.mk (op U)
local notation "η" => framedStableEpiAtZeroInclusion k o v d s
variable (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val)
local notation "W" => framedStableEpiAtZeroOpen k o v d s hv

local notation "test" => mem_framedStableEpiAtZero_localImageSieve_iff k o v d s hv

/-- The open depends only on the isomorphism class of the stable diagram. -/
theorem framedStableEpiAtZeroOpen_eq_of_iso {U : Over B} {M N : (P).obj (O U)}
    (e : M ≅ N) : W M = W N := by
  apply Scheme.Opens.ext_over_over (D := U)
  intro V f
  rw [← test M f, ← test N f, (η).localImageSieve_eq_of_iso e]

/-- The same open represents simultaneous lifting after arbitrary base change. -/
@[simp]
theorem framedStableEpiAtZeroOpen_map {U V : Over B} (f : V ⟶ U) (M : (P).obj (O U)) :
    W (((P).map f.op.toLoc).toFunctor.obj M) = f.left.left ⁻¹ᵁ W M := by
  apply Scheme.Opens.ext_over_over (D := V)
  intro T g
  rw [← test _ g, (η).localImageSieve_map]
  change (η).localImageSieve M (g ≫ f) ↔ _
  rw [test M (g ≫ f), Set.range_subset_iff, Set.range_subset_iff]
  rfl

/-- The inclusion of the open as a test over the framed parameter scheme. -/
abbrev framedStableEpiAtZeroOpenι {U : Over B} (M : (P).obj (O U)) :
    Over.mk (Scheme.overOpensι U.left (W M) ≫ U.hom) ⟶ U :=
  Over.homMk (Scheme.overOpensι U.left (W M)) rfl

local notation "ι" => framedStableEpiAtZeroOpenι k o v d s hv

/-- A lift through the full subfamily exists precisely on maps factoring
uniquely through the open inclusion in the test category. -/
theorem framedStableEpiAtZeroInclusion_map_essImage_iff_existsUnique {U V : Over B}
    (M : (P).obj (O U)) (f : V ⟶ U) :
    ((η).app (O V)).toFunctor.essImage (((P).map f.op.toLoc).toFunctor.obj M) ↔
      ∃! g : V ⟶ _, g ≫ ι M = f := by
  have hi : IsOpenImmersion (ι M).left.left := inferInstanceAs (IsOpenImmersion (W M).ι)
  rw [IsOpenImmersion.existsUnique_lift_over_over_iff]
  change _ ↔ Set.range f.left.left ⊆ Set.range (W M).ι
  rw [(W M).range_ι, ← test M f, (η).mem_localImageSieve_iff]
  rfl

@[simp]
theorem framedStableEpiAtZeroOpenι_left_left {U : Over B} (M : (P).obj (O U)) :
    (ι M).left.left = (W M).ι := by rfl

/-- The representing open inclusions form a cartesian square in the category
of framed test schemes itself. -/
theorem exists_isPullback_framedStableEpiAtZeroOpenι {U V : Over B}
    (f : V ⟶ U) (M : (P).obj (O U)) :
    ∃ g, IsPullback (ι (((P).map f.op.toLoc).toFunctor.obj M)) g f (ι M) := by
  have mem {T : Over B} (N : (P).obj (O T)) : (η).localImageSieve N (ι N) := by
    rw [test N, framedStableEpiAtZeroOpenι_left_left, Scheme.Opens.range_ι]
  apply ((η).localImageSieve M).exists_isPullback f _ _ (mem M)
  · rw [← (η).localImageSieve_map]
    exact mem _
  · intro T a ha
    rw [(η).mem_localImageSieve_iff] at ha
    exact (framedStableEpiAtZeroInclusion_map_essImage_iff_existsUnique k o v d s hv M a).mp ha
  · rw [← (η).localImageSieve_map]
    intro T a ha
    rw [(η).mem_localImageSieve_iff] at ha
    exact (framedStableEpiAtZeroInclusion_map_essImage_iff_existsUnique k o v d s hv _ a).mp ha

end QPainleve.ToricQConnection.configurationStack
