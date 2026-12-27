/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Monoidal

/-!
# Monoidal transport of weight lines along maps of torsors
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]
    (χ : WeightEvaluation G M) (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

/-- A map of torsors transports the entire family of weight lines. -/
@[expose] def transport : Sheaf.Torsor G ⥤ Discrete M ⥤ S.Modules where
  obj := χ.weightFunctor hJ hZ
  map f := Discrete.natTrans fun m ↦
    ((SheafOfModules.isInvertible S).ι.mapIso
      ((characterLineFunctor hZ (χ.character hJ m.as)).map f).iso).hom
  map_id P := by
    ext m : 2
    simp [Discrete.natTrans, weightLine, characterLine]
  map_comp f g := by
    ext m : 2
    simp [Discrete.natTrans, weightLine, characterLine]

variable {P Q : Sheaf.Torsor G} (f : P ⟶ Q)

@[simp] theorem transport_obj (P : Sheaf.Torsor G) :
    (χ.transport hJ hZ).obj P = χ.weightFunctor hJ hZ P := rfl

/-- The component of transport is the isomorphism induced by the character functor. -/
theorem transport_map_app (m : Discrete M) :
    ((χ.transport hJ hZ).map f).app m =
      ((SheafOfModules.isInvertible S).ι.mapIso
        ((characterLineFunctor hZ (χ.character hJ m.as)).map f).iso).hom := by rfl

/-- Transport sends the frame of a section to the frame of its image. -/
@[reassoc (attr := simp↓)]
theorem frame_transport (m : Discrete M) (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (χ.weightFrame hJ hZ m.as P T p).hom ≫
      (pullback T.hom).map (((χ.transport hJ hZ).map f).app m) =
        (χ.weightFrame hJ hZ m.as Q T (f.hom.hom.app (op T) p)).hom :=
  congrArg Iso.hom (characterFrame_naturality hZ (χ.character hJ m.as) f T p)

instance (P : Sheaf.Torsor G) : ((χ.transport hJ hZ).obj P).Monoidal :=
  inferInstanceAs (χ.weightFunctor hJ hZ P).Monoidal

instance : NatTrans.IsMonoidal ((χ.transport hJ hZ).map f) where
  unit := by
    refine Hom.ext_of_coversTop hJ _ _ P.coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
    erw [Functor.map_comp, weightFunctor_ε, weightFunctor_ε, χ.frame_one hJ hZ P T p,
      χ.frame_one hJ hZ Q T (f.hom.hom.app (op T) p)]
    exact χ.frame_transport hJ hZ f (𝟙_ (Discrete M)) T p
  tensor m n := by
    refine Hom.ext_of_coversTop hJ _ _ P.coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
    apply (cancel_epi (frameTensor T.hom (χ.weightFrame hJ hZ m.as P T p).hom
      (χ.weightFrame hJ hZ n.as P T p).hom)).mp
    erw [Functor.map_comp, Functor.map_comp, weightFunctor_μ, weightFunctor_μ,
      ← Category.assoc, frame_mul, ← Category.assoc, ← frameTensor_comp_pullback_map,
      frame_transport, frame_transport, frame_transport, frame_mul]

instance (e : P ≅ Q) : NatTrans.IsMonoidal ((χ.transport hJ hZ).mapIso e).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((χ.transport hJ hZ).map e.hom))

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
