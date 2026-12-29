/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Defects
public import QPainleve.Algebra.Homology.DerivedCategory.Homology.Serre.Comparison

/-! # Gluing and edge cones of a derived diagram -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u w w'

namespace CategoryTheory.Functor

variable {J : Type*} [Category* J] {R : Type*} [Ring R] [IsNoetherianRing R]
    {ι : Type u} {w₀ : J} {j : ι → J} (p : ∀ i, j i ⟶ w₀)
    {I : Type*} {a b : I → J} (e : ∀ i, a i ⟶ b i)

local notation "ev" => evaluation J (ModuleCat R)
local notation "Γ" => NatTrans.gluingDifference (fun i ↦ Functor.map (ev) (p i))
local notation "E" => fun i ↦ Functor.map (ev) (e i)

variable [HasDerivedCategory.{w} (J ⥤ ModuleCat.{u} R)]

instance : (homologyIn.{w} (finiteDiagramDefects (R := R) p e)).IsTriangulated := by
  rw [finiteDiagramDefects_eq]
  infer_instance

/-- On a derived diagram the finite-defect condition amounts to finiteness
of cohomology on the gluing cone and each edge cone. -/
theorem homologyIn_finiteDiagramDefects_iff [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
    (X : DerivedCategory (J ⥤ ModuleCat.{u} R)) :
    homologyIn (finiteDiagramDefects p e) X ↔
      (homologyIn (ModuleCat.isFG R)).trW ((Γ).mapDerivedCategory.app X) ∧
      ∀ i, (homologyIn (ModuleCat.isFG R)).trW (((E) i).mapDerivedCategory.app X) := by
  simp only [finiteDiagramDefects_eq, ObjectProperty.homologyIn_inf, ObjectProperty.prop_inf_iff]
  rw [NatTrans.homologyIn_commonIsoModSerre_iff (fun _ : Unit ↦ Γ) (fun _ ↦ ModuleCat.isFG R) X,
    NatTrans.homologyIn_commonIsoModSerre_iff (E) (fun _ ↦ ModuleCat.isFG R) X, forall_const]

end CategoryTheory.Functor
