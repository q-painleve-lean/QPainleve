/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Discrete
public import QPainleve.AlgebraicGeometry.LineBundle.WeightMultiplication
import QPainleve.AlgebraicGeometry.LineBundle.FrameCoherence

/-!
# The monoidal functor of weight lines

The torsor covers the base, so the coherence laws may be tested in its
tautological frames. For commutative weights the functor also preserves
the braiding.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]
    (χ : WeightEvaluation G M) (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
    (P : Sheaf.Torsor G)

/-- Weight lines form a functor from the discrete monoidal category of weights. -/
@[expose] def weightFunctor : Discrete M ⥤ S.Modules :=
  Discrete.functor fun m ↦ χ.weightLine hJ hZ m P

local notation "W" => χ.weightFunctor hJ hZ P

private theorem frame_map {m n : Discrete M} (f : m ⟶ n) (T : Over S)
    (p : P.sheaf.obj.obj (op T)) :
    (χ.weightFrame hJ hZ m.as P T p).hom ≫ (pullback T.hom).map ((W).map f) =
      (χ.weightFrame hJ hZ n.as P T p).hom := by
  obtain rfl : m = n := Discrete.ext (Discrete.eq_of_hom f)
  rw [Subsingleton.elim f (𝟙 _)]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem frame_whiskerRight {L N K : S.Modules} (T : Over S)
    (a : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj L)
    (b : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj N) (f : L ⟶ K) :
    frameTensor T.hom a b ≫ (pullback T.hom).map (f ▷ N) =
      frameTensor T.hom (a ≫ (pullback T.hom).map f) b := by
  simpa using (frameTensor_comp_pullback_map T.hom a b f (𝟙 N)).symm

private theorem frame_whiskerLeft {L N K : S.Modules} (T : Over S)
    (a : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj L)
    (b : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj N) (f : N ⟶ K) :
    frameTensor T.hom a b ≫ (pullback T.hom).map (L ◁ f) =
      frameTensor T.hom a (b ≫ (pullback T.hom).map f) := by
  simpa using (frameTensor_comp_pullback_map T.hom a b (𝟙 L) f).symm

instance : (W).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := χ.unitIso hJ hZ P
  μIso m n := χ.mulIso hJ hZ P m.as n.as
  μIso_hom_natural_left {m n} f x := by
    obtain rfl : m = n := Discrete.ext (Discrete.eq_of_hom f)
    rw [Subsingleton.elim f (𝟙 _)]
    simp
  μIso_hom_natural_right {m n} x f := by
    obtain rfl : m = n := Discrete.ext (Discrete.eq_of_hom f)
    rw [Subsingleton.elim f (𝟙 _)]
    simp
  associativity m n l := by
    refine Hom.ext_of_coversTop hJ _ _ P.coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
    let a (x : M) := (χ.weightFrame hJ hZ x P T p).hom
    apply (cancel_epi (frameTensor T.hom (frameTensor T.hom (a m.as) (a n.as)) (a l.as))).mp
    simp only [Functor.map_comp, a]
    erw [← Category.assoc, frame_whiskerRight, frame_mul, ← Category.assoc, frame_mul,
      ← Category.assoc, frameTensor_assoc, ← Category.assoc, frame_whiskerLeft,
      frame_mul, frame_mul]
    exact χ.frame_map hJ hZ P (α_ m n l).hom T p
  left_unitality m := by
    refine Hom.ext_of_coversTop hJ _ _ P.coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
    apply (cancel_epi (frameTensor T.hom (𝟙 _) (χ.weightFrame hJ hZ m.as P T p).hom)).mp
    simp only [Functor.map_comp]
    erw [frameTensor_leftUnitor, ← Category.assoc, frame_whiskerRight, Category.id_comp,
      χ.frame_one hJ hZ P T p, ← Category.assoc, frame_mul]
    exact (χ.frame_map hJ hZ P (λ_ m).hom T p).symm
  right_unitality m := by
    refine Hom.ext_of_coversTop hJ _ _ P.coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
    apply (cancel_epi (frameTensor T.hom (χ.weightFrame hJ hZ m.as P T p).hom (𝟙 _))).mp
    simp only [Functor.map_comp]
    erw [frameTensor_rightUnitor, ← Category.assoc, frame_whiskerLeft, Category.id_comp,
      χ.frame_one hJ hZ P T p, ← Category.assoc, frame_mul]
    exact (χ.frame_map hJ hZ P (ρ_ m).hom T p).symm

}

@[simp] theorem weightFunctor_obj (m : Discrete M) :
    (W).obj m = χ.weightLine hJ hZ m.as P := rfl

@[simp] theorem weightFunctor_μ (m n : Discrete M) :
    Functor.LaxMonoidal.μ (W) m n = (χ.mulIso hJ hZ P m.as n.as).hom := by rfl

@[simp] theorem weightFunctor_ε :
    Functor.LaxMonoidal.ε (W) = (χ.unitIso hJ hZ P).hom := by rfl

@[simp] theorem weightFunctor_δ (m n : Discrete M) :
    Functor.OplaxMonoidal.δ (W) m n = (χ.mulIso hJ hZ P m.as n.as).inv := by rfl

@[simp] theorem weightFunctor_η :
    Functor.OplaxMonoidal.η (W) = (χ.unitIso hJ hZ P).inv := by rfl

instance {M : Type*} [CommMonoid M] (χ : WeightEvaluation G M) :
    (χ.weightFunctor hJ hZ P).Braided where
  braided m n := by
    refine Hom.ext_of_coversTop hJ _ _ P.coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
    apply (cancel_epi (frameTensor T.hom (χ.weightFrame hJ hZ m.as P T p).hom
      (χ.weightFrame hJ hZ n.as P T p).hom)).mp
    simp only [weightFunctor_μ]
    erw [Functor.map_comp, Functor.map_comp, ← Category.assoc, frame_mul,
      ← Category.assoc, frameTensor_braiding, frame_mul]
    exact χ.frame_map hJ hZ P (β_ m n).hom T p

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
