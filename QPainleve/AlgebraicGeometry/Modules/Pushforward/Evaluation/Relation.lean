/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Relations among sections of a relatively generated module

Evaluate the twisted kernel and cancel the twist to obtain the canonical
relation map. When evaluation recovers the twisted kernel, these relations
give a two-term presentation.
-/

public noncomputable section

open CategoryTheory.Limits (kernel kernel.ι)
open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : InvertibleSheaf X) (M : X.Modules)

local notation "ε(" M ")" => NatTrans.app (Adjunction.counit (pullbackPushforwardAdjunction f)) M
local notation "V(" M ")" => Functor.obj (pushforward f) M
local notation "F(" M ")" => Functor.obj (pullback f) M
local notation "K" => kernel (NatTrans.app (Adjunction.counit (pullbackPushforwardAdjunction f)) M)

local notation "E" => InvertibleSheaf.tensorRightDualEquivalence L

local notation "cancelEq" =>
  congrArg₂ (fun F G : X.Modules ⥤ X.Modules ↦ Functor.obj G (Functor.obj F K))
    (Eq.symm (InvertibleSheaf.tensorRightDualEquivalence_inverse L))
    (Eq.symm (InvertibleSheaf.tensorRightDualEquivalence_functor L))

/-- Evaluate the relations twisted by `L` and tensor back by the dual line. -/
def evaluationRelation :
    F(V(K ⊗ L.obj)) ⊗ L.dual.obj ⟶ F(V(M)) :=
  (tensorRight L.dual.obj).map ε(K ⊗ L.obj) ≫
    eqToHom cancelEq ≫ (E).counit.app K ≫ kernel.ι ε(M)

/-- The relation map is twisted evaluation followed by cancellation and kernel inclusion. -/
theorem evaluationRelation_def :
    f.evaluationRelation L M =
      (tensorRight L.dual.obj).map ε(K ⊗ L.obj) ≫
        eqToHom cancelEq ≫ (E).counit.app K ≫ kernel.ι ε(M) := (rfl)

/-- Evaluation kills the canonical relations. -/
@[reassoc (attr := simp)]
theorem evaluationRelation_comp_counit : f.evaluationRelation L M ≫ ε(M) = 0 := by
  simp [evaluationRelation]

/-- Evaluation and the relations form a short exact sequence when evaluation
is surjective on the module and invertible on its twisted kernel. -/
theorem shortExact_evaluationRelation (he : Epi ε(M)) (hi : IsIso ε(K ⊗ L.obj)) :
    (ShortComplex.mk _ _ (f.evaluationRelation_comp_counit L M)).ShortExact := by
  let c : (K ⊗ L.obj) ⊗ L.dual.obj ≅ K :=
    eqToIso cancelEq ≪≫ (E).counitIso.app K
  let e : F(V(K ⊗ L.obj)) ⊗ L.dual.obj ≅ K :=
    (tensorRight L.dual.obj).mapIso (asIso ε(K ⊗ L.obj)) ≪≫ c
  refine ShortComplex.shortExact_of_iso (Iso.symm ?_) (TauCeti.kernelSequence_shortExact ε(M))
  exact ShortComplex.isoMk e (Iso.refl _) (Iso.refl _)
    (by
      simp only [e, c, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.refl_hom,
        ShortComplex.kernelSequence, Category.assoc]
      rfl)
    (by simp [ShortComplex.kernelSequence])

end AlgebraicGeometry.Scheme.Hom
