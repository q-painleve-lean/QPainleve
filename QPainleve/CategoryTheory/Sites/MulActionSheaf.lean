/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf
import Mathlib.CategoryTheory.Sites.LocallyInjective

/-!
# Restricting equivariant maps to a dense subsite

For a continuous, locally full and cover-dense functor, the extension of a morphism
of sheaves from the smaller site preserves equivariance.
-/

public noncomputable section

open CategoryTheory Opposite

universe w

namespace CategoryTheory.Sheaf.MulActionSheaf

variable {C D : Type*} [Category* C] [Category* D] (J : GrothendieckTopology C)
    {K : GrothendieckTopology D} (F : C ⥤ D) [F.IsContinuous J K]
    [F.IsCoverDense K] [F.IsLocallyFull K] {G : Sheaf K GrpCat.{w}} (X Y : MulActionSheaf G)

/-- Equivariant maps extend uniquely from a locally full and cover-dense functor. -/
def restrictHomEquiv :
    (X ⟶ Y) ≃ (X.restrict J F ⟶ Y.restrict J F) := by
  let e := (Functor.IsCoverDense.restrictHomEquivHom (G := F)
    (ℱ := X.sheaf.obj) (ℱ' := Y.sheaf)).symm
  refine Equiv.ofBijective (fun f ↦ (restrictFunctor J F G).map f) ⟨?_, ?_⟩
  · intro f g h
    exact hom_ext (Sheaf.hom_ext (e.injective (congrArg (fun a ↦ a.hom.hom) h)))
  · intro ψ
    obtain ⟨f, hf⟩ := e.surjective ψ.hom.hom
    refine ⟨⟨⟨f⟩, ?_⟩, hom_ext (Sheaf.hom_ext hf)⟩
    intro T g p
    refine Functor.IsCoverDense.ext F Y.sheaf T.unop fun Z a ↦ ?_
    change Y.sheaf.obj.map a.op (f.app T (g • p)) = Y.sheaf.obj.map a.op (g • f.app T p)
    rw [Y.map_smul, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, X.map_smul]
    have h := ψ.map_smul (op Z) (G.obj.map a.op g) (X.sheaf.obj.map a.op p)
    rw [← hf] at h
    exact h

/-- The forward equivalence is restriction of equivariant maps. -/
@[simp] theorem restrictHomEquiv_apply (f : X ⟶ Y) :
    restrictHomEquiv J F X Y f = (restrictFunctor J F G).map f := by rfl

section Monomorphisms

variable {J : GrothendieckTopology C} {H : Sheaf J GrpCat.{w}} {A B : MulActionSheaf H}
    (f : A ⟶ B)

/-- An equivariant map injective on sections is a monomorphism. -/
theorem mono_of_injective (hf : ∀ T, Function.Injective (f.hom.hom.app T)) : Mono f := by
  have := Sheaf.mono_of_injective f.hom hf
  exact ⟨fun a b h ↦ hom_ext ((cancel_mono f.hom).mp (congrArg Hom.hom h))⟩

/-- Componentwise injectivity gives a monomorphism on every slice. -/
theorem mono_over_of_injective (U : C) (hf : ∀ T, Function.Injective (f.hom.hom.app T)) :
    Mono ((overFunctor U).map f) :=
  mono_of_injective ((overFunctor U).map f) fun T ↦ hf (op T.unop.left)

end Monomorphisms

end CategoryTheory.Sheaf.MulActionSheaf
