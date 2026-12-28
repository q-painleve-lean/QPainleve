/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Overlap
public import QPainleve.CategoryTheory.Monoidal.Mod.Transport
import TauCeti.CategoryTheory.Monoidal.Mod.OfMap
import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc

/-!
# Gluing actions on a quasi-coherent sheaf

Given the underlying sheaf and its local identifications, transport the actions
through the local algebra and sheaf isomorphisms. The resulting maps from the
pullbacks of the tensor product glue by descent for quasi-coherent sheaves.
The unit and multiplication laws are detected jointly by the covering family.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj CategoryTheory.MonObj

open CategoryTheory.Mod

public noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

universe u v

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] (W : Y.Modules)
variable {J : Type v} {T : J → Scheme.{u}} (f : ∀ j, T j ⟶ Y)
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {B : ∀ j, (T j).Modules} [∀ j, MonObj (B j)]
    (a : ∀ j, B j ⟶ (pullback (f j)).obj A) [∀ j, IsMonHom (a j)] [∀ j, IsIso (a j)]
    (X : ∀ j, Mod (T j).Modules (B j)) (e : ∀ j, (X j).X ≅ (pullback (f j)).obj W)

local notation "L[" j "]" => transportActionMap W (pullback (f j)) (a j) (X j) (e j)

/-- Compatibility of transported local action maps on the pairwise overlaps. -/
abbrev ActionsAgree : Prop :=
  MapsAgreeOnOverlaps f (M := A ⊗ W) (N := W) (fun j ↦ L[j])

include hf

/-- The prescribed actions descend uniquely to the global sheaf. -/
theorem existsUnique_modObj [(A ⊗ W).IsQuasicoherent] [W.IsQuasicoherent]
    (h : ActionsAgree W f a X e) :
    ∃! m : ModObj A W, ∀ j, (pullback (f j)).map m.smul = L[j] := by
  obtain ⟨b, hb, hu⟩ := (mapsAgreeOnOverlaps_iff_existsUnique f hf).mp h
  have h₁ : η[A] ▷ W ≫ b = (λ_ W).hom := by
    refine Scheme.Modules.Hom.ext_of_fpqc _ _ f hf fun j ↦ ?_
    let := transportAction W (pullback (f j)) (a j) (X j) (e j)
    exact (pullback (f j)).map_one_smul ((hb j).trans (transportActionMap_def ..))
  have h₂ : μ[A] ▷ W ≫ b = (α_ A A W).hom ≫ A ◁ b ≫ b := by
    refine Scheme.Modules.Hom.ext_of_fpqc _ _ f hf fun j ↦ ?_
    let := transportAction W (pullback (f j)) (a j) (X j) (e j)
    exact (pullback (f j)).map_mul_smul ((hb j).trans (transportActionMap_def ..))
  exact ⟨⟨b, h₁, h₂⟩, hb, fun m hm ↦ ModObj.ext _ _ (hu m.smul hm)⟩

/-- The overlap criterion characterizes existence of a unique action for which
the chosen local sheaf identifications lift to module isomorphisms. -/
theorem actionsAgree_iff_existsUnique_lifts [(A ⊗ W).IsQuasicoherent] [W.IsQuasicoherent] :
    ActionsAgree W f a X e ↔
      ∃! m : ModObj A W, ∀ j, ∃ t : X j ≅ (Mod.comap (a j)).obj
        (((pullback (f j)).mapMod A).obj { X := W, mod := m }), t.hom.hom = (e j).hom := by
  simp only [← transportActionMap_iff_lift]
  refine ⟨existsUnique_modObj W f hf a X e, ?_⟩
  rintro ⟨m, hm, _⟩
  unfold ActionsAgree
  simp only [← hm]
  exact mapsAgreeOnOverlaps_map f m.smul

end AlgebraicGeometry.Scheme.Modules
