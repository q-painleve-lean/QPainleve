/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
public import QPainleve.Algebra.Category.CommAlgCat.FiniteProducts
import QPainleve.AlgebraicGeometry.FunctorOfPoints.Comparison.Fppf
import Mathlib.CategoryTheory.Sites.Preserves
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
import TauCeti.Algebra.Category.CommAlgCat.Limits
import TauCeti.CategoryTheory.Limits.Types.Products
import QPainleve.RingTheory.Localization.Pi

/-! # Finite product covers on the affine fppf site

The projections are principal localizations. Two different factors meet
only over the zero ring, so arbitrary sections on the factors glue.
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}

variable {ι : Type*} {B : ι → CommAlgCat.{u} R}

variable [_root_.Finite ι] {C : CommAlgCat.{u} R} (π : ∀ i, C ⟶ B i)
    (hπ : Function.Bijective (RingHom.pi fun i ↦ (π i).hom.toRingHom))

include hπ in
/-- The coordinate projections of a finite product form an fppf cover,
including the empty product. -/
theorem ofArrows_mem_fppfPrecoverageAlgebraic_of_bijective :
    Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (π i).op) ∈
      fppfPrecoverageAlgebraic R (op C) :=
  (ofArrows_mem_fppfPrecoverageAlgebraic_iff _).mpr
    ⟨.of_bijective hπ, fun i ↦
      (Pi.finitePresentation_evalRingHom (B := fun j ↦ B j) i).comp (.of_bijective hπ)⟩

/-- Separatedness suffices to detect equality on finite product projections. -/
theorem injectivePiMap_of_isSeparated_fppfTopologyAlgebraic
    (hF : Presieve.IsSeparated (fppfTopologyAlgebraic R) F) : InjectivePiMap F := by
  intro n B C π hπ x y h
  rw [fppfTopologyAlgebraic_def] at hF
  have hs := hF _ (Precoverage.generate_mem_toGrothendieck
    (ofArrows_mem_fppfPrecoverageAlgebraic_of_bijective π hπ))
  rw [← Presieve.isSeparatedFor_iff_generate] at hs
  apply hs.ext
  rintro _ _ ⟨i⟩
  exact congrFun h i

/-- Every fppf sheaf on algebras preserves finite products. -/
theorem preservesFiniteProducts_of_isSheaf_fppfTopologyAlgebraic
    (hF : Presieve.IsSheaf (fppfTopologyAlgebraic R) F) : PreservesFiniteProducts F := by
  refine ⟨fun n ↦ ⟨fun {K} ↦ ?_⟩⟩
  -- Follow Tau Ceti’s affine fpqc proof with the fppf product and empty covers.
  let X (i : Fin n) := (K.obj ⟨i⟩).unop
  let π (i : Fin n) := (Sigma.ι X i).unop
  let U := unopUnop (CommAlgCat.{u} R) ⋙ forget₂ _ CommRingCat.{u} ⋙ forget CommRingCat
  have hπ : Function.Bijective (RingHom.pi fun i ↦ (π i).hom.toRingHom) := by
    have h := isLimitFanMkObjOfIsLimit U (fun i ↦ op (X i)) (fun i ↦ (Sigma.ι X i).op)
      (Cofan.IsColimit.op (coproductIsCoproduct X))
    have he : ⇑(RingHom.pi fun i ↦ (π i).hom.toRingHom) =
        fun x i ↦ U.map (Sigma.ι X i).op x := by
      funext x i
      simp only [U, π, Functor.comp_map, unopUnop_map, Quiver.Hom.unop_op,
        CommAlgCat.forget₂_commRingCat_map, TypeCat.ofHom_apply, RingHom.pi_apply]
      exact (CommRingCat.ofHom_apply (π i).hom.toRingHom x).symm
    rw [he]
    exact (Types.nonempty_isLimit_fan_iff_bijective _).mp ⟨h⟩
  have (i : Fin n) : Mono ((Cofan.mk (∐ X) (Sigma.ι X)).inj i) := by
    have := ConcreteCategory.epi_of_surjective (π i) ((Function.surjective_eval i).comp hπ.2)
    exact inferInstanceAs (Mono (π i).op)
  have hd : Pairwise fun i j ↦ IsPullback (initial.to _) (initial.to _) (Sigma.ι X i)
      (Sigma.ι X j) := by
    intro i j hij
    let P := pullback (Sigma.ι X i) (Sigma.ι X j)
    have : Subsingleton P.unop := subsingleton_of_surjective_pi π hπ.2 hij
      (pullback.condition (f := Sigma.ι X i) (g := Sigma.ι X j))
    have hP : IsInitial P := initialOpOfTerminal (X := P.unop) (IsTerminal.ofUniqueHom
      (fun A ↦ CommAlgCat.ofHom (default : A →ₐ[R] P.unop))
      (fun _ _ ↦ CommAlgCat.hom_ext (Subsingleton.elim _ _)))
    exact IsPullback.of_iso_pullback ⟨initialIsInitial.hom_ext _ _⟩
      (initialIsoIsInitial hP) (initialIsInitial.hom_ext _ _) (initialIsInitial.hom_ext _ _)
  have : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) F := by
    refine Presieve.preservesProduct_of_isSheafFor F ?_ initialIsInitial _
      (coproductIsCoproduct X) hd ?_
    · apply hF.isSheafFor
      rw [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot, fppfTopologyAlgebraic_eq_fppfTopology]
      have : Subsingleton (⊥_ (CommAlgCat.{u} R)ᵒᵖ).unop :=
        (initial.to (op (CommAlgCat.of R PUnit.{u+1}))).unop.hom.toRingHom.codomain_trivial
      exact bot_mem_fppfTopology (⊥_ (CommAlgCat.{u} R)ᵒᵖ).unop
    · apply hF.isSheafFor
      rw [fppfTopologyAlgebraic_def]
      exact Precoverage.generate_mem_toGrothendieck
        (ofArrows_mem_fppfPrecoverageAlgebraic_of_bijective π hπ)
  exact preservesLimit_of_iso_diagram F Discrete.natIsoFunctor.symm

include hπ in
/-- Sections of an fppf sheaf on a finite product are independent tuples
of sections on its factors. -/
theorem bijective_pi_map_of_isSheaf_fppfTopologyAlgebraic
    (hF : Presieve.IsSheaf (fppfTopologyAlgebraic R) F) :
    Function.Bijective fun (x : F.obj (op (op C))) i ↦ F.map (π i).op.op x := by
  have := preservesFiniteProducts_of_isSheaf_fppfTopologyAlgebraic hF
  exact (opOp _ ⋙ F).bijective_pi_map_of_bijective
    (F := forget (CommAlgCat.{u} R)) (f := π) hπ

end TauCeti.CommAlgCat
