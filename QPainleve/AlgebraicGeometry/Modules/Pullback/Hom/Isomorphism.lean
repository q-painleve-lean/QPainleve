/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.Modules.Pullback.Hom.Basic
public import TauCeti.LinearAlgebra.BilinearMap.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # Composition and inverse equations for base-changed sheaf morphisms -/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}
    (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {M N P : X.Modules}

/-- Pullback carries the extended composition pairing to ordinary composition. -/
@[simp]
theorem homBaseChange_baseChange₂_comp (x : S ⊗[R] (M ⟶ N)) (y : S ⊗[R] (N ⟶ P)) :
    homBaseChange H M P ((Linear.comp (S := R) M N P).baseChange₂ S x y) =
      homBaseChange H M N x ≫ homBaseChange H N P y := by
  have h : ((Linear.comp (S := R) M N P).baseChange₂ S).compr₂ (homBaseChange H M P) =
      (Linear.comp (S := S) _ _ _).compl₁₂ (homBaseChange H M N) (homBaseChange H N P) := by
    refine LinearMap.ext_one_tmul₂ fun f p ↦ ?_
    simp [Linear.comp_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- A two-sided inverse in the extended composition pairing gives a
geometric inverse, without hypotheses on the base square. -/
theorem isIso_homBaseChange_of_inverse {x : S ⊗[R] (M ⟶ N)} (y : S ⊗[R] (N ⟶ M))
    (hxy : (Linear.comp (S := R) M N M).baseChange₂ S x y = 1 ⊗ₜ[R] 𝟙 M)
    (hyx : (Linear.comp (S := R) N M N).baseChange₂ S y x = 1 ⊗ₜ[R] 𝟙 N) :
    IsIso (homBaseChange H M N x) :=
  ⟨⟨homBaseChange H N M y, by simpa using congrArg (homBaseChange H M M) hxy,
    by simpa using congrArg (homBaseChange H N N) hyx⟩⟩

/-- Inverse equations require surjectivity of the comparison only on
the reverse Hom and injectivity only on the two endomorphism spaces. -/
theorem isIso_homBaseChange_iff
    (hm : Function.Injective (homBaseChange H M M))
    (hn : Function.Injective (homBaseChange H N N))
    (hs : Function.Surjective (homBaseChange H N M)) (x : S ⊗[R] (M ⟶ N)) :
    IsIso (homBaseChange H M N x) ↔
      ∃ y : S ⊗[R] (N ⟶ M),
        (Linear.comp (S := R) M N M).baseChange₂ S x y = 1 ⊗ₜ[R] 𝟙 M ∧
        (Linear.comp (S := R) N M N).baseChange₂ S y x = 1 ⊗ₜ[R] 𝟙 N := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := hs (inv (homBaseChange H M N x))
    refine ⟨y, hm ?_, hn ?_⟩ <;> simp [hy]
  · rintro ⟨y, hy, hy'⟩
    exact isIso_homBaseChange_of_inverse H y hy hy'

end TauCeti.AlgebraicGeometry
