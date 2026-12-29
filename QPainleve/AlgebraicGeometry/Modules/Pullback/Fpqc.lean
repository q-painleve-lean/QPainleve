/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import QPainleve.CategoryTheory.Sites.UniversalTest

/-!
# Detecting invertibility and universal monicity over an fpqc cover
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

section

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

variable {X S : Scheme.{u}} {f : X ⟶ S} {I : Type*}
    {T Y : I → Scheme.{u}} {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : Sieve.ofArrows T g ∈ Scheme.fpqcTopology S)

include H hg

/-- A quasi-coherent pullback is invertible exactly when its
restrictions to the members of the induced covering family are invertible. -/
theorem isInvertible_pullback_iff_of_mem_fpqcTopology (M : S.Modules)
    [((pullback f).obj M).IsQuasicoherent] :
    isInvertible X ((pullback f).obj M) ↔
      ∀ i, isInvertible (Y i) ((pullback (q i)).obj ((pullback (g i)).obj M)) := by
  have hp : Sieve.ofArrows Y p ∈ Scheme.fpqcTopology X := by
    rw [Sieve.ofArrows_eq_pullback_of_isPullback g H]
    exact Scheme.fpqcTopology.pullback_stable f hg
  rw [SheafOfModules.isInvertible_iff_forall_pullback_of_mem_fpqcTopology p hp]
  exact forall_congr' fun i ↦ (isInvertible _).prop_iff_of_iso
    ((pullbackCompIsoOfCommSq (H i).toCommSq).app M)

end

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {M N : Y.Modules}

include hf

/-- All base changes of a map are monomorphisms exactly when this holds over the cover. -/
theorem forall_mono_pullback_iff (m : M ⟶ N) :
    (∀ {S : Scheme.{u}} (g : S ⟶ Y), Mono ((pullback g).map m)) ↔
      ∀ j {Z : Scheme.{u}} (b : Z ⟶ T j), Mono ((pullback b).map ((pullback (f j)).map m)) := by
  have comp {S Z : Scheme.{u}} (g : S ⟶ Y) (b : Z ⟶ S) :
      Mono ((pullback (b ≫ g)).map m) ↔ Mono ((pullback b).map ((pullback g).map m)) :=
    ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (pullbackComp b g) (Arrow.mk m))).symm
  refine (Scheme.fpqcTopology.forall_iff_forall_comp_of_local f hf
    (fun g ↦ Mono ((pullback g).map m)) ?_).trans ?_
  · intro S g hc h
    have hmono (j : J) : Mono ((pullback (Limits.pullback.fst g (f j))).map
        ((pullback g).map m)) := (comp g _).mp (h j)
    exact (jointlyFaithful_pullback_of_mem_fpqcTopology _
      hc).jointlyReflectMonomorphisms.mono _
  · exact forall_congr' fun j ↦ forall_congr' fun _ ↦ forall_congr' fun b ↦ comp (f j) b

end AlgebraicGeometry.Scheme.Modules
