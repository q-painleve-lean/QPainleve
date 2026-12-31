/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Image
public import QPainleve.AlgebraicGeometry.VectorBundle.Degree.Iso

/-! # Bundle maps intertwining operators on the generic fibers

The kernel and image are invariant. If their degree bounds would add
up to less than the source degree, every nonzero map is generically
surjective. No simplicity hypothesis on the generic fibers is needed.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Module
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) {E F : FiniteLocallyFreeSheaf X}

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {A : ((genericFiber X).obj E).obj → ((genericFiber X).obj E).obj}
    {B : ((genericFiber X).obj F).obj → ((genericFiber X).obj F).obj}
    {a b : ℤ} {f : E ⟶ F}
    (h : Function.Semiconj ((genericFiber X).map f).hom A B)
    (hB : B 0 = 0)
    (hE : ∀ W : Submodule X.functionField ((genericFiber X).obj E).obj,
      Set.MapsTo A W W → W ≠ ⊤ → degree k (E.saturatedSubbundle W hX) ≤ a)
    (hF : ∀ W : Submodule X.functionField ((genericFiber X).obj F).obj,
      Set.MapsTo B W W → W ≠ ⊥ → W ≠ ⊤ → degree k (F.saturatedSubbundle W hX) ≤ b)
    (hd : a + b < degree k E) (hf : f ≠ 0)

include h hB hE hF hd hf

/-- A nonzero intertwiner is generically surjective if the upper bounds
for proper invariant subspaces in the source and nonzero proper invariant
subspaces in the target sum to less than the degree of the source. -/
theorem genericFiber_map_surjective_of_semiconj_of_degree_bounds :
    Function.Surjective ((genericFiber X).map f).hom := by
  let g := ((genericFiber X).map f).hom.hom
  have hg : g ≠ 0 := by
    intro he
    apply hf
    apply ((genericFiber X).map_eq_zero_iff).mp
    exact ObjectProperty.hom_ext _ (ModuleCat.hom_ext he)
  have hk : Set.MapsTo A (LinearMap.ker g) (LinearMap.ker g) :=
    h.mapsTo_preimage (s := {0}) (t := {0}) (by simpa using hB)
  have hi : Set.MapsTo B (LinearMap.range g) (LinearMap.range g) := h.mapsTo_range
  change Function.Surjective g
  rw [← LinearMap.range_eq_top]
  by_contra ht
  have he := hE _ hk (mt LinearMap.ker_eq_top.mp hg)
  have hr := hF _ hi (mt LinearMap.range_eq_bot.mp hg) ht
  exact hd.not_ge (by
    have hu := degree_sub_degree_saturatedSubbundle_ker_le_degree_saturatedSubbundle_range hX k f
    exact (sub_le_iff_le_add'.mp (hu.trans hr)).trans (add_le_add_left he _))

/-- If the rank does not drop and the degree does not increase, the
intertwiner is an isomorphism on the curve. -/
theorem isIso_of_semiconj_of_degree_bounds
    (hr : E.rank (genericPoint X) ≤ F.rank (genericPoint X))
    (hle : degree k F ≤ degree k E) : IsIso f := by
  have hs := genericFiber_map_surjective_of_semiconj_of_degree_bounds hX k h hB hE hF hd hf
  have hr' := LinearMap.finrank_le_finrank_of_surjective (f := ((genericFiber X).map f).hom.hom) hs
  rw [finrank_genericFiber, finrank_genericFiber] at hr'
  have : Mono f.hom := (genericFiber_map_injective_iff f).mp
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_genericFiber, finrank_genericFiber, le_antisymm hr hr'])).mpr hs)
  exact (isIso_iff_rank_le_and_degree_le_of_mono k hX f).mpr ⟨hr', hle⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
