/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.Site.Fppf.Lifting
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-! # Local injectivity and surjectivity on affine test algebras -/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}
    (p : F ⟶ G) {A : CommAlgCat.{u} R}

local notation "J" => fppfTopologyAlgebraic R

/-- A single fppf extension witnessing each equality implies local injectivity. -/
theorem isLocallyInjective_fppfTopologyAlgebraic_of_exists
    (h : ∀ ⦃A : CommAlgCat.{u} R⦄ (x y : F.obj (op (op A))), p.app _ x = p.app _ y →
        ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
          f.hom.toRingHom.FinitePresentation ∧ F.map f.op.op x = F.map f.op.op y) :
    Presheaf.IsLocallyInjective J p :=
  ⟨fun x y he ↦ mem_fppfTopologyAlgebraic_of_exists (h x y he)⟩

/-- Lifting each section over one fppf extension implies local surjectivity. -/
theorem isLocallySurjective_fppfTopologyAlgebraic_of_exists
    (h : ∀ ⦃A : CommAlgCat.{u} R⦄ (y : G.obj (op (op A))),
        ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
          f.hom.toRingHom.FinitePresentation ∧ ∃ x, p.app _ x = G.map f.op.op y) :
    Presheaf.IsLocallySurjective J p :=
  ⟨fun y ↦ mem_fppfTopologyAlgebraic_of_exists (h y)⟩

/-- When projections detect equality in the source, local injectivity can be tested using
one faithfully flat algebra of finite presentation for each equality. -/
theorem isLocallyInjective_fppfTopologyAlgebraic_iff (hF : InjectivePiMap F) :
    Presheaf.IsLocallyInjective J p ↔
      ∀ ⦃A : CommAlgCat.{u} R⦄ (x y : F.obj (op (op A))), p.app _ x = p.app _ y →
        ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
          f.hom.toRingHom.FinitePresentation ∧ F.map f.op.op x = F.map f.op.op y := by
  constructor
  · intro h A x y he
    exact (equalizerSieve_mem_fppfTopologyAlgebraic_iff hF x y).mp (h.equalizerSieve_mem x y he)
  · exact isLocallyInjective_fppfTopologyAlgebraic_of_exists p

/-- For maps into a separated presheaf, local injectivity characterizes
equality of images by equality after one fppf extension. -/
theorem app_eq_iff_exists_fppf [Presheaf.IsLocallyInjective J p]
    (hF : InjectivePiMap F) (hG : Presieve.IsSeparated J G) (x y : F.obj (op (op A))) :
    p.app _ x = p.app _ y ↔
      ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
        f.hom.toRingHom.FinitePresentation ∧ F.map f.op.op x = F.map f.op.op y := by
  exact (Presheaf.app_eq_iff_equalizerSieve_mem J p (by exact hG) x y).trans
    (equalizerSieve_mem_fppfTopologyAlgebraic_iff hF x y)

variable [PreservesFiniteProducts F]

/-- Test local surjectivity by lifting each section over one fppf algebra. -/
theorem isLocallySurjective_fppfTopologyAlgebraic_iff (hG : InjectivePiMap G) :
    Presheaf.IsLocallySurjective J p ↔
      ∀ ⦃A : CommAlgCat.{u} R⦄ (y : G.obj (op (op A))),
        ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
          f.hom.toRingHom.FinitePresentation ∧ ∃ x, p.app _ x = G.map f.op.op y := by
  constructor
  · intro h A y
    exact (imageSieve_mem_fppfTopologyAlgebraic_iff p hG y).mp (h.imageSieve_mem y)
  · exact isLocallySurjective_fppfTopologyAlgebraic_of_exists p

end TauCeti.CommAlgCat
