/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Sheaf
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Restriction

/-!
# Transport along an isomorphism of torsors
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Multiplicative Module QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.FilteredFibre
universe u

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2)
    {Y : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {G : Sheaf (J.over Y) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q : Γ(Y, ⊤)ˣ)
    {P Q : Sheaf.Torsor G} (e : P ≅ Q)

local notation "Lines" => χ.transport hJ hZ
local notation "Fam" => family o hN χ hJ hZ q
local notation "Φ" => Functor.mapIso Fam e

variable {I : Type*} [Fintype I] {v : I → N} (d : I → ℤ) (k : ℤ)
    {p : ∀ i, χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) P ≅ 𝟙_ Y.Modules}
    {r : ∀ i, χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) Q ≅ 𝟙_ Y.Modules}
    (h : ∀ i, ((χ.transport hJ hZ).map e.hom).app ⟨ofAdd (o.intersectionForm (v i))⟩ ≫
      (r i).hom = (p i).hom)

local notation "alg" => Iso.mk (Mon.Hom.hom (Iso.hom Φ)) (Mon.Hom.hom (Iso.inv Φ))
  (Iso.hom_inv_id (Functor.mapIso (Mon.forget _) Φ))
  (Iso.inv_hom_id (Functor.mapIso (Mon.forget _) Φ))

local notation "FP" => FilteredFibre o hN χ hJ hZ q P v p d k
local notation "FQ" => FilteredFibre o hN χ hJ hZ q Q v r d k

/-- An evaluation-preserving isomorphism induces an equivalence of the filtered
fibres, contravariantly in the torsor. -/
@[expose] def transport : FQ ≌ FP :=
  Filtration.Filtered.restrictEquivalence (A := ((Fam).obj Q).X) (B := ((Fam).obj P).X)
    (K := fun m : Dual ℤ N ↦ ((Lines).obj P).obj ⟨ofAdd m⟩)
    (L := fun m : Dual ℤ N ↦ ((Lines).obj Q).obj ⟨ofAdd m⟩) (alg)
    (fun m ↦ (((Lines).mapIso e).app ⟨ofAdd m⟩).hom)
    (ι_family_map o hN χ hJ hZ q e.hom)
    (fun i ↦ normalized_family_map o hN χ hJ hZ q e.hom _ (p i) (r i) (h i))

local notation "R" => transport o hN χ hJ hZ q e d k h

/-- Transport fixes each step of the filtration. -/
@[simp] theorem transport_step (X : FQ) (i : I) (n : ℤ) :
    ((R).functor.obj X).obj.step i n = X.obj.step i n := by rfl

/-- The underlying sheaf map of an isomorphism does not change. -/
@[simp] theorem transport_map_hom {X Z : FQ} (f : X ⟶ Z) :
    ((R).functor.map f).hom.iso.hom.hom = f.hom.iso.hom.hom := by rfl

/-- Transport fixes every intersection, including those of Euler characteristic zero. -/
theorem transport_window (X : FQ) (t : I → ℤ) :
    Filtration.Filtered.window ((R).functor.obj X) t = Filtration.Filtered.window X t := by
  rw [Filtration.Filtered.window_eq_iInf, Filtration.Filtered.window_eq_iInf]
  rfl

/-- The inverse equivalence likewise keeps every step. -/
@[simp] theorem transport_inverse_step (X : FP) (i : I) (n : ℤ) :
    ((R).inverse.obj X).obj.step i n = X.obj.step i n := by rfl

/-- On the way back the underlying maps are also unchanged. -/
@[simp] theorem transport_inverse_map_hom {X Z : FP} (f : X ⟶ Z) :
    ((R).inverse.map f).hom.iso.hom.hom = f.hom.iso.hom.hom := by rfl

/-- Restricting along the inverse isomorphism preserves all intersections. -/
theorem transport_inverse_window (X : FP) (t : I → ℤ) :
    Filtration.Filtered.window ((R).inverse.obj X) t = Filtration.Filtered.window X t := by
  rw [Filtration.Filtered.window_eq_iInf, Filtration.Filtered.window_eq_iInf]
  rfl

end QPainleve.ToricQConnection.FilteredFibre
