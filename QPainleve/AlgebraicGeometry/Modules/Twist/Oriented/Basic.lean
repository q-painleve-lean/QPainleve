/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Basic
public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Transport
public import QPainleve.AlgebraicGeometry.Modules.Twist.Family
public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Evaluation

/-!
# Integral quantum torus of a torsor

The oriented factor set twists the sum of character lines. The boundary
commutation law holds before choosing an origin. An evaluation of a line
gives a normalized section of the algebra. In any local frame the scalar
relating it to the monomial is the reciprocal of the value of the frame.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Module Opposite

universe u

namespace QPainleve.IntegralTorus

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2)
    {Y : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {G : Sheaf (J.over Y) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q : Γ(Y, ⊤)ˣ)

open scoped Ring

/-- Classical equality for forming the sum of character lines. -/
local instance dualDecidableEq : DecidableEq (Dual ℤ N) := Classical.typeDecidableEq _
local notation "W" => fun P ↦ Functor.onAdditiveWeights (WeightEvaluation.weightFunctor χ hJ hZ P)
local notation "a" => orientedFactor o hN q

/-- The integral quantum algebra varies functorially with the torsor. -/
abbrev family : Sheaf.Torsor G ⥤ Mon Y.Modules :=
  gradedFamily (χ.transport hJ hZ) a

variable (P : Sheaf.Torsor G)

local notation "ι" => ιTwistedTotal ((W) P) a
local notation "A" => Mon.X (twistedTotal ((W) P) a)

/-- Commutation with the boundary character before taking any sections. -/
theorem boundary (v : N) (m : Dual ℤ N) :
    (ι (o.intersectionForm v) ⊗ₘ ι m) ≫ MonObj.mul (X := A) =
      (β_ _ _).hom ≫ (ι m ⊗ₘ ι (o.intersectionForm v)) ≫ MonObj.mul (X := A) ≫
        (A).globalSectionsSmul ↑(q ^ m v) := by
  apply ιTwistedTotal_mul_comm
  rw [orientedFactor_apply, orientedFactor_apply, toAdd_ofAdd, toAdd_ofAdd,
    orientedTwist_comm o hN (o.intersectionForm v), zpow_add,
    dualSkew_apply, Orientation.intersectionFormEquiv_symm_intersectionForm]

variable (m : Dual ℤ N) (ev : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules)
  (T : Over Y) (p : P.sheaf.obj.obj (op T))

/-- The element C for an evaluation is a section of the algebra, with no origin as input. -/
def normalized : 𝟙_ Y.Modules ⟶ A := ev.inv ≫ ι m

/-- Normalization includes the section evaluating to one in its homogeneous summand. -/
theorem normalized_def : normalized o hN χ hJ hZ q P m ev = ev.inv ≫ ι m := by rfl

/-- The local monomial in the frame given by the chosen origin. -/
def monomial : (pullback T.hom).obj (𝟙_ Y.Modules) ⟶ (pullback T.hom).obj A :=
  (χ.weightFrame hJ hZ (ofAdd m) P T p).hom ≫ (pullback T.hom).map (ι m)

local notation "Z" => monomial o hN χ hJ hZ q P

/-- The monomial includes the local frame in the pullback of the twisted algebra. -/
theorem monomial_def :
    Z m T p = (χ.weightFrame hJ hZ (ofAdd m) P T p).hom ≫ (pullback T.hom).map (ι m) := by rfl

/-- The normalized section is the local monomial divided by the value of the frame. -/
theorem normalized_local :
    (pullback T.hom).map (normalized o hN χ hJ hZ q P m ev) =
      globalSectionsSmul _ (ev.hom.frameValue T
        (characterFrameSection hZ (χ.character hJ (ofAdd m)) P T p))⁻¹ʳ ≫ Z m T p := by
  let t := (unitsGlobalSectionsMulEquivAut ((pullback T.hom).obj (𝟙_ Y.Modules))).symm
    (.of (χ.weightFrame hJ hZ (ofAdd m) P T p ≪≫ (pullback T.hom).mapIso ev))
  have ht : globalSectionsSmul ((pullback T.hom).obj (𝟙_ Y.Modules)) (t : Γ(T.left, ⊤)) =
      (χ.weightFrame hJ hZ (ofAdd m) P T p).hom ≫ (pullback T.hom).map ev.hom :=
    globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm _ _
  have hv := ev.hom.frameValue_eq_of_globalSectionsSmul_eq T
    (characterFrameSection hZ (χ.character hJ (ofAdd m)) P T p) (↑t)
    (by rw [frameSheafObjEquiv_characterFrameSection]; exact ht)
  erw [hv, Ring.inverse_unit, normalized_def, monomial_def, CategoryTheory.Functor.map_comp,
    ← Category.assoc]
  congr 1
  let frame := χ.weightFrame hJ hZ (ofAdd m) P T p
  exact inv_eq_of_hom_eq_comp_globalSectionsSmul frame.symm ((pullback T.hom).mapIso ev)
    t (frame.eq_inv_comp.mpr ht.symm)

/-- The neutral weight gives the pulled-back unit, independently of the chosen origin. -/
@[simp] theorem monomial_zero :
    Z 0 T p = (pullback T.hom).map (MonObj.one (X := A)) := by
  erw [monomial_def, twistedTotal_one, CategoryTheory.Functor.map_comp,
    WeightEvaluation.weightFunctor_ε, χ.frame_one hJ hZ P T p]
  rfl

/-- Translating the origin multiplies the monomial by the corresponding character. -/
theorem monomial_smul (g : G.obj.obj (op T)) :
    Z m T (g • p) = globalSectionsSmul _ (χ.eval T g (ofAdd m)) ≫ Z m T p := by
  rw [monomial_def, monomial_def, WeightEvaluation.weightFrame_smul, Iso.trans_hom, asIso_hom,
    Category.assoc]

/-- Multiplication of framed monomials uses the oriented integral factor. -/
theorem monomial_mul (n : Dual ℤ N) :
    frameTensor T.hom (Z m T p) (Z n T p) ≫
      (pullback T.hom).map (MonObj.mul (X := A)) =
    globalSectionsSmul _ (T.hom.appTop ↑(q ^ orientedTwist o hN m n)) ≫ Z (m + n) T p := by
  simp only [monomial_def]
  erw [frameTensor_comp_pullback_map, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ιTwistedTotal_tensorHom_ιTwistedTotal_mul, orientedFactor_apply,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    pullback_map_globalSectionsSmul, WeightEvaluation.weightFunctor_μ, ← Category.assoc,
    WeightEvaluation.frame_mul, ← Category.assoc, ← globalSectionsSmul_naturality, Category.assoc]

variable {P} {Q : Sheaf.Torsor G} (f : P ⟶ Q)

local notation "Lines" => χ.transport hJ hZ
local notation "α" => orientedFactor o hN q
local notation "F" => fun R ↦ Functor.onAdditiveWeights (WeightEvaluation.weightFunctor χ hJ hZ R)
local notation "Fam" => family o hN χ hJ hZ q
local notation "φ" => Mon.Hom.hom (CategoryTheory.Functor.map Fam f)

/-- The algebra map acts on each homogeneous summand by line transport. -/
@[reassoc (attr := simp↓)] theorem ι_family_map (m : Dual ℤ N) :
    ιTwistedTotal ((F) P) α m ≫ φ =
      ((Lines).map f).app ⟨ofAdd m⟩ ≫ ιTwistedTotal ((F) Q) α m := by
  rw [gradedFamily_map]
  exact ιTwistedTotal_twistedTotalMap_hom α (Functor.onAdditiveWeightsMap ((Lines).map f)) m

/-- Evaluation-preserving transport takes the normalized section to its counterpart.
Supply the target evaluation explicitly since it does not occur on the left-hand side. -/
@[reassoc] theorem normalized_family_map (m : Dual ℤ N)
    (p : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules)
    (r : χ.weightLine hJ hZ (ofAdd m) Q ≅ 𝟙_ Y.Modules)
    (h : ((Lines).map f).app ⟨ofAdd m⟩ ≫ r.hom = p.hom) :
    normalized o hN χ hJ hZ q P m p ≫ φ =
      normalized o hN χ hJ hZ q Q m r := by
  have he : p.inv ≫ ((Lines).map f).app ⟨ofAdd m⟩ = r.inv := by
    apply (cancel_mono r.hom).mp
    erw [Category.assoc, h, Iso.inv_hom_id, Iso.inv_hom_id]
  erw [normalized_def, normalized_def, Category.assoc, ι_family_map, ← Category.assoc, he]
  rfl

/-- The local monomial for a transported origin is the image of the original monomial. -/
@[reassoc (attr := simp↓)] theorem monomial_family_map (m : Dual ℤ N) (T : Over Y)
    (p : P.sheaf.obj.obj (Opposite.op T)) :
    monomial o hN χ hJ hZ q P m T p ≫ (pullback T.hom).map φ =
      monomial o hN χ hJ hZ q Q m T (f.hom.hom.app (Opposite.op T) p) := by
  erw [monomial_def, monomial_def, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ι_family_map, CategoryTheory.Functor.map_comp,
    ← Category.assoc, WeightEvaluation.frame_transport_mk]
  rfl

/-- For origins differing by `g`, a monomial acts with the extra factor `χ(g)(m)`. -/
theorem monomial_family_map_of_smul (m : Dual ℤ N) (T : Over Y)
    (p : P.sheaf.obj.obj (Opposite.op T)) (r : Q.sheaf.obj.obj (Opposite.op T))
    (g : G.obj.obj (Opposite.op T)) (h : f.hom.hom.app (Opposite.op T) p = g • r) :
    monomial o hN χ hJ hZ q P m T p ≫ (pullback T.hom).map φ =
      globalSectionsSmul _ (χ.eval T g (ofAdd m)) ≫ monomial o hN χ hJ hZ q Q m T r := by
  rw [monomial_family_map, h, monomial_smul]

end QPainleve.IntegralTorus
