/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.Product
public import QPainleve.CategoryTheory.ObjectProperty.Inf
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TauCeti.CategoryTheory.ObjectProperty.Inf
public import QPainleve.CategoryTheory.NatTrans.Serre
public import QPainleve.Algebra.Category.ModuleCat.SerreClass
import TauCeti.CategoryTheory.ObjectProperty.Kernels
import QPainleve.CategoryTheory.ObjectProperty.Cokernels
import TauCeti.CategoryTheory.Abelian.SerreClass.MorphismProperty

/-!
# Finite defects in the vertex heart

The arrows into the common vertex compute global sections by a single
gluing difference. The marked edges have their own kernel and cokernel
conditions. Both kinds of conditions are imposed simultaneously.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Functor

variable {J : Type*} [Category* J] {R : Type*} [Ring R] [IsNoetherianRing R]
    {ι : Type u} {w₀ : J} {j : ι → J} (p : ∀ i, j i ⟶ w₀)
    {I : Type*} {a b : I → J} (e : ∀ i, a i ⟶ b i)

local notation "ev" => evaluation J (ModuleCat R)
local notation "Γ" => NatTrans.gluingDifference (fun i ↦ Functor.map (ev) (p i))
local notation "E" => fun i ↦ Functor.map (ev) (e i)
local notation "G" X:arg =>
  LinearMap.gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map X (p i))

/-- The subcategory where gluing and all designated edges have finitely
generated kernel and cokernel. -/
def finiteDiagramDefects : ObjectProperty (J ⥤ ModuleCat.{u} R) :=
  NatTrans.commonIsoModSerre (fun _ : Unit ↦ Γ) (fun _ ↦ ModuleCat.isFG R) ⊓
    NatTrans.commonIsoModSerre (E) (fun _ ↦ ModuleCat.isFG R)

theorem finiteDiagramDefects_eq :
    finiteDiagramDefects (R := R) p e =
      NatTrans.commonIsoModSerre (fun _ : Unit ↦ Γ) (fun _ ↦ ModuleCat.isFG R) ⊓
        NatTrans.commonIsoModSerre (E) (fun _ ↦ ModuleCat.isFG R) := by rfl

theorem finiteDiagramDefects_iff (X : J ⥤ ModuleCat.{u} R) :
    finiteDiagramDefects p e X ↔
      (Module.Finite R (LinearMap.ker (G X)) ∧
        Module.Finite R ((ι → X.obj w₀) ⧸ LinearMap.range (G X))) ∧
      ∀ i, Module.Finite R (LinearMap.ker (X.map (e i)).hom) ∧
        Module.Finite R (X.obj (b i) ⧸ LinearMap.range (X.map (e i)).hom) := by
  simp only [finiteDiagramDefects, ObjectProperty.prop_inf_iff, NatTrans.commonIsoModSerre_iff,
    ModuleCat.isoModSerre_isFG_iff, forall_const]
  rw [NatTrans.gluingDifference_app_hom (fun i ↦ (ev).map (p i)) X]
  rfl

/-- For a subdiagram cartesian along the designated edges the only
remaining finiteness test is the gluing cokernel. -/
theorem finiteDiagramDefects_iff_of_isPullback {X Y : J ⥤ ModuleCat.{u} R}
    (i : Y ⟶ X) [Mono i] (hX : finiteDiagramDefects p e X)
    (h : ∀ l, IsPullback (Y.map (e l)) (i.app (a l)) (i.app (b l)) (X.map (e l))) :
    finiteDiagramDefects p e Y ↔ Module.Finite R ((ι → Y.obj w₀) ⧸ LinearMap.range (G Y)) := by
  refine ⟨fun hY ↦ ((finiteDiagramDefects_iff p e Y).mp hY).1.2, fun hc ↦ ?_⟩
  simp only [finiteDiagramDefects, ObjectProperty.prop_inf_iff, NatTrans.commonIsoModSerre_iff,
    forall_const] at hX ⊢
  refine ⟨⟨?_, ?_⟩, fun l ↦ MorphismProperty.of_isPullback (h l).flip (hX.2 l)⟩
  · exact (ModuleCat.isFG R).prop_of_mono (kernel.map _ _ _ _ ((Γ).naturality i).symm) hX.1.1
  · rw [ObjectProperty.epiModSerre_iff, (ModuleCat.isFG R).prop_iff_of_iso
      (ModuleCat.cokernelIsoRangeQuotient _), ModuleCat.isFG_iff,
      NatTrans.gluingDifference_app_hom (fun l ↦ (ev).map (p l)) Y]
    exact hc

instance : (finiteDiagramDefects (R := R) p e).IsClosedUnderIsomorphisms := by
  unfold finiteDiagramDefects
  infer_instance

instance : (finiteDiagramDefects (R := R) p e).IsClosedUnderFiniteLimits := by
  unfold finiteDiagramDefects
  infer_instance

instance : (finiteDiagramDefects (R := R) p e).IsClosedUnderFiniteColimits := by
  unfold finiteDiagramDefects
  infer_instance

instance : (finiteDiagramDefects (R := R) p e).IsClosedUnderKernels :=
  ObjectProperty.isClosedUnderKernels_of_isClosedUnderLimitsOfShape _

instance : (finiteDiagramDefects (R := R) p e).IsClosedUnderCokernels :=
  ObjectProperty.isClosedUnderCokernels_of_isClosedUnderColimitsOfShape _

end CategoryTheory.Functor
