/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Sheaf
public import QPainleve.ToricQConnection.Filtration.Sheaf.Coboundary
public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.ChangeRoot

/-!
# Filtered actions in the alternating normalization

A square root of the period allows use of the alternating product.
The same period still acts on the graded quotients, so the boundary
sections must include the inverse parity power.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative TauCeti Module
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.FilteredFibre

universe u

variable {Y : Scheme.{u}} {I : Type*}
    {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2)
    {J : GrothendieckTopology Scheme.{u}} {G : Sheaf (J.over Y) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q u : Γ(Y, ⊤)ˣ)
    (hu : q = u ^ 2) (P : Sheaf.Torsor G)

attribute [local instance] QPainleve.IntegralTorus.dualDecidableEq

local notation "F" => Functor.onAdditiveWeights (WeightEvaluation.weightFunctor χ hJ hZ P)
local notation "a" => orientedFactor o hN q
local notation "b" => QuantumTorus.factorSet u (dualSkew o hN)
local notation "C" => normalized o hN χ hJ hZ q P

/-- The normalized boundary operator in the alternating algebra. -/
def alternatingSection (m : Dual ℤ N) (p : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules) :
    𝟙_ Y.Modules ⟶ (twistedTotal F b).X :=
  globalSectionsSmul _ ↑(u ^ (-parity m)) ≫ p.inv ≫ ιTwistedTotal F b m

local notation "B" => alternatingSection o hN χ hJ hZ u P

/-- Explicit formula with the parity factor on the source of the section. -/
theorem alternatingSection_eq (m : Dual ℤ N)
    (p : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules) :
    B m p = globalSectionsSmul _ ↑(u ^ (-parity m)) ≫ p.inv ≫ ιTwistedTotal F b m := by rfl

/-- Rescaling brings the integral section to the corrected alternating section. -/
@[reassoc] theorem normalized_orientedSquareIso (m : Dual ℤ N)
    (p : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules) :
    C m p ≫ (orientedSquareIso o hN F q u hu).hom.hom = B m p := by
  erw [alternatingSection_eq, normalized_def, Category.assoc, ι_orientedSquareIso_hom,
    globalSectionsSmul_naturality_assoc]
  rfl

/-- Changing the root carries the normalized boundary operator to the
normalized operator for the new root, including in characteristic two. -/
@[reassoc] theorem alternatingSection_changeRoot (v : Γ(Y, ⊤)ˣ) (huv : u ^ 2 = v ^ 2)
    (m : Dual ℤ N) (p : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules) :
    B m p ≫ (changeRoot o hN F huv).hom.hom = alternatingSection o hN χ hJ hZ v P m p := by
  have H := congrArg (fun e ↦ e.hom.hom) (orientedSquareIso_changeRoot o hN F huv _ rfl)
  erw [Iso.trans_hom, Mon.comp_hom] at H
  erw [← normalized_orientedSquareIso o hN χ hJ hZ _ u rfl, Category.assoc, H,
    normalized_orientedSquareIso]

variable [Fintype I] (v : I → N)
    (ev : ∀ i, χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) P ≅ 𝟙_ Y.Modules)
    (d : I → ℤ) (e : ℤ)

/-- The filtered fibre for the alternating multiplication, at the same period. -/
abbrev Alternating :=
  Filtration.Filtered (ιTwistedTotal F b) (fun m i ↦ m (v i)) q
    (fun i ↦ B (o.intersectionForm (v i)) (ev i)) d e

/-- The alternating presentation gives exactly the groupoid of integral actions. -/
def squareEquivalence :
    Alternating o hN χ hJ hZ q u P v ev d e ≌ FilteredFibre o hN χ hJ hZ q P v ev d e :=
  Filtration.Filtered.coboundaryEquivalence F a b (fun m ↦ u ^ (-parity m.toAdd))
    (oriented_square_coboundary o hN q u hu)
    (fun i ↦ C (o.intersectionForm (v i)) (ev i)) (fun i ↦ B (o.intersectionForm (v i)) (ev i))
    (fun i ↦ by
      have h := normalized_orientedSquareIso o hN χ hJ hZ q u hu P _ (ev i)
      rw [orientedSquareIso_eq] at h
      exact h)
    (fun m i ↦ m (v i)) q d e

open Filtration.Filtered

local notation "E" => squareEquivalence o hN χ hJ hZ q u hu P v ev d e

local notation "Src" => Alternating o hN χ hJ hZ q u P v ev d e
local notation "Dst" => FilteredFibre o hN χ hJ hZ q P v ev d e
local notation "φ" => orientedSquareIso o hN F q u hu

@[simp] theorem squareEquivalence_module (V : Src) :
    ((E).functor.obj V).obj.W = (Mod.comap (φ).hom.hom).obj V.obj.W := by
  unfold squareEquivalence
  rw [orientedSquareIso_eq]
  apply coboundaryEquivalence_module

@[simp] theorem squareEquivalence_map_iso {V W : Src} (f : V ⟶ W) :
    ((E).functor.map f).hom.iso =
      eqToIso (squareEquivalence_module o hN χ hJ hZ q u hu P v ev d e V) ≪≫
        (Mod.comap (φ).hom.hom).mapIso f.hom.iso ≪≫
        (eqToIso (squareEquivalence_module o hN χ hJ hZ q u hu P v ev d e W)).symm := by
  suffices ∀ (hV : ((E).functor.obj V).obj.W = (Mod.comap (φ).hom.hom).obj V.obj.W)
      (hW : ((E).functor.obj W).obj.W = (Mod.comap (φ).hom.hom).obj W.obj.W),
      ((E).functor.map f).hom.iso = eqToIso hV ≪≫
        (Mod.comap (φ).hom.hom).mapIso f.hom.iso ≪≫ (eqToIso hW).symm from this _ _
  unfold squareEquivalence
  rw [orientedSquareIso_eq]
  intro hV hW
  apply coboundaryEquivalence_map_iso

@[simp] theorem squareEquivalence_inverse_module (V : Dst) :
    ((E).inverse.obj V).obj.W = (Mod.comap (φ).inv.hom).obj V.obj.W := by
  unfold squareEquivalence
  rw [orientedSquareIso_eq]
  apply coboundaryEquivalence_inverse_module

@[simp] theorem squareEquivalence_inverse_map_iso {V W : Dst} (f : V ⟶ W) :
    ((E).inverse.map f).hom.iso =
      eqToIso (squareEquivalence_inverse_module o hN χ hJ hZ q u hu P v ev d e V) ≪≫
        (Mod.comap (φ).inv.hom).mapIso f.hom.iso ≪≫
        (eqToIso (squareEquivalence_inverse_module o hN χ hJ hZ q u hu P v ev d e W)).symm := by
  suffices ∀ (hV : ((E).inverse.obj V).obj.W = (Mod.comap (φ).inv.hom).obj V.obj.W)
      (hW : ((E).inverse.obj W).obj.W = (Mod.comap (φ).inv.hom).obj W.obj.W),
      ((E).inverse.map f).hom.iso = eqToIso hV ≪≫
        (Mod.comap (φ).inv.hom).mapIso f.hom.iso ≪≫ (eqToIso hW).symm from this _ _
  unfold squareEquivalence
  rw [orientedSquareIso_eq]
  intro hV hW
  apply coboundaryEquivalence_inverse_map_iso

@[simp] theorem squareEquivalence_unitIso_hom_app_hom (V : Src) :
    ((E).unitIso.hom.app V).hom.iso.hom.hom = eqToHom (by
      simp only [Functor.id_obj, Functor.comp_obj, squareEquivalence_module,
        squareEquivalence_inverse_module,
        Mod.comap_obj_X]) := by
  unfold squareEquivalence
  apply coboundaryEquivalence_unitIso_hom_app_hom

@[simp] theorem squareEquivalence_unitIso_inv_app_hom (V : Src) :
    ((E).unitIso.inv.app V).hom.iso.hom.hom = eqToHom (by
      simp only [Functor.id_obj, Functor.comp_obj, squareEquivalence_module,
        squareEquivalence_inverse_module,
        Mod.comap_obj_X]) := by
  unfold squareEquivalence
  apply coboundaryEquivalence_unitIso_inv_app_hom

@[simp] theorem squareEquivalence_counitIso_hom_app_hom (V : Dst) :
    ((E).counitIso.hom.app V).hom.iso.hom.hom = eqToHom (by
      simp only [Functor.id_obj, Functor.comp_obj, squareEquivalence_module,
        squareEquivalence_inverse_module,
        Mod.comap_obj_X]) := by
  unfold squareEquivalence
  apply coboundaryEquivalence_counitIso_hom_app_hom

@[simp] theorem squareEquivalence_counitIso_inv_app_hom (V : Dst) :
    ((E).counitIso.inv.app V).hom.iso.hom.hom = eqToHom (by
      simp only [Functor.id_obj, Functor.comp_obj, squareEquivalence_module,
        squareEquivalence_inverse_module,
        Mod.comap_obj_X]) := by
  unfold squareEquivalence
  apply coboundaryEquivalence_counitIso_inv_app_hom

/-- Returning to the integral action preserves the underlying filtered sheaf. -/
@[simp] theorem squareEquivalence_steps (V : Src) :
    underlyingSteps ((E).functor.obj V) = underlyingSteps V := by
  unfold squareEquivalence
  apply coboundaryEquivalence_steps

/-- Passing to the alternating action also preserves the underlying filtered sheaf. -/
@[simp] theorem squareEquivalence_inverse_steps (V : Dst) :
    underlyingSteps ((E).inverse.obj V) = underlyingSteps V := by
  unfold squareEquivalence
  apply coboundaryEquivalence_inverse_steps

end QPainleve.ToricQConnection.FilteredFibre
