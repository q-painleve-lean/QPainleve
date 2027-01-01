/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.Comparison.Fppf.Presentation
public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import QPainleve.AlgebraicGeometry.FunctorOfPoints.Site.Fppf.Stack

/-! # Affine representatives of sections of a moduli sheaf

For a stack over a scheme, the map to its sheaf of isomorphism classes
is locally bijective on classes. The two directions have separate uses.
Local surjectivity gives representatives on a common affine cover, and
local injectivity detects equality by an isomorphism after extension.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.CommAlgCat

universe u v w

namespace CategoryTheory.Pseudofunctor

variable {R : Type u} [CommRing R]
    (F : LocallyDiscrete (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ᵖ Cat.{v, w})
    [F.IsStack (Scheme.fppfTopology.over (Spec (CommRingCat.of R)))]
    {G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type w} (p : F.moduliFunctor ⟶ G)
    {A : CommAlgCat.{u} R}

local notation "J" => Scheme.fppfTopology.over (Spec (CommRingCat.of R))
local notation "Sp" => algSpec (CommRingCat.of R)

/-- For a locally injective map from the isomorphism classes of a stack
to a presheaf fppf separated on affines, two affine objects have equal images exactly
when they become isomorphic over one fppf algebra. -/
theorem app_moduliClass_eq_iff_exists_fppf_iso [Presheaf.IsLocallyInjective J p]
    (hG : Presieve.IsSeparated (fppfTopologyAlgebraic R) ((Sp).op ⋙ G))
    (x y : F.obj (.mk (op ((Sp).obj (op A))))) :
    p.app _ (F.moduliClass x) = p.app _ (F.moduliClass y) ↔
      ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
        f.hom.toRingHom.FinitePresentation ∧
        let r := (F.map ((Sp).map f.op).op.toLoc).toFunctor
        Nonempty (r.obj x ≅ r.obj y) := by
  have := preservesFiniteProducts_algSpec_moduliFunctor F
  exact (app_eq_iff_exists_fppf_algSpec p (injectivePiMap_of_preservesFiniteProducts _)
    hG (A := A) (F.moduliClass x) (F.moduliClass y)).trans
    (exists_congr fun B ↦ exists_congr fun f ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
      let g := ((Sp).map f.op).op
      exact (congrArg₂ Eq (F.moduliFunctor_map_moduliClass g x)
        (F.moduliFunctor_map_moduliClass g y)).to_iff.trans F.moduliClass_eq_iff)

/-- For a locally surjective map from isomorphism classes to a presheaf whose
affine product projections detect equality, every finite family of affine sections
has simultaneous object representatives after a single fppf extension. -/
theorem exists_moduliClass_lifts_of_isLocallySurjective_fppf
    [Presheaf.IsLocallySurjective J p] (hG : InjectivePiMap ((Sp).op ⋙ G))
    {ι : Type*} [_root_.Finite ι] (y : ι → G.obj (op ((Sp).obj (op A)))) :
    ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
      f.hom.toRingHom.FinitePresentation ∧
      ∃ x : ι → F.obj (.mk (op ((Sp).obj (op B)))),
        ∀ i, p.app _ (F.moduliClass (x i)) = G.map ((Sp).map f.op).op (y i) := by
  have := preservesFiniteProducts_algSpec_moduliFunctor F
  obtain ⟨B, f, hf, hp, z, hz⟩ :=
    exists_lifts_of_isLocallySurjective_algSpec p
      (surjectivePiMap_of_preservesFiniteProducts _) hG (A := A) y
  choose x hx using fun i ↦ F.moduliClass_surjective (op ((Sp).obj (op B))) (z i)
  exact ⟨B, f, hf, hp, x, fun i ↦ (congrArg (p.app _) (hx i)).trans (hz i)⟩

end CategoryTheory.Pseudofunctor
