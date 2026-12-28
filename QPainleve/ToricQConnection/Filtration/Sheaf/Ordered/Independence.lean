/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Torus
import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Graded
import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Invariant
import QPainleve.LinearAlgebra.Orientation.RayBasis

/-! # Independence of the transverse weight in an ordered flag -/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Module Opposite
open AlgebraicGeometry.Scheme.Modules.Filtration
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace QPainleve.IntegralTorus

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2)
    {Y : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {G : Sheaf (J.over Y) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q : Γ(Y, ⊤)ˣ)
    (P : Sheaf.Torsor G)

attribute [local instance] dualDecidableEq
open RayDiagram Action

variable {I : Type*} {n : I → ℕ} {v : I → N} {b : I → (𝟙_ Y.Modules ⟶
      ((family o hN χ hJ hZ q).obj P).X)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}
    (X : Ordered (ιTwistedTotal (Functor.onAdditiveWeights (χ.weightFunctor hJ hZ P))
      (orientedFactor o hN q)) (fun m i ↦ m (v i)) b t d) (i : I)

local notation "F" => Scheme.Modules.twist
  (Functor.onAdditiveWeights (χ.weightFunctor hJ hZ P)) (orientedFactor o hN q)
local notation "ι" => Functor.ιTotalMon F

/-- The boundary weight fixes each intermediate stage exactly. Only the
image of the chosen section and invertibility of the scalars matter. -/
theorem boundary_fixes_flag
    (hb : Limits.imageSubobject (b i) = Limits.imageSubobject (ι (o.intersectionForm (v i))))
    (ht : ∀ s, IsUnit (t i s)) (s : Fin (n i + 1)) :
    actionImage X.obj.W (ι (o.intersectionForm (v i))) (flag X.obj i s) = flag X.obj i s := by
  have act (U : Subobject X.obj.W.X) :
      actionImage X.obj.W (ι (o.intersectionForm (v i))) U =
        (Subobject.exists (operator X.obj.W (b i))).obj U :=
    (actionImage_congr X.obj.W hb.symm U).trans (actionImage_section _ _ _)
  rw [act]
  apply (X.property.flags i).exists_eq ht
  rw [← act]
  have h := X.property.homogeneous (o.intersectionForm (v i)) i 1
  rw [Orientation.intersectionForm_self, add_zero] at h
  exact h

/-- Any two weights of the same degree give equal flags, including all
intermediate stages in a repeated eigenspace. -/
theorem shiftedFlag_eq (hv : IsPrimitive (v i))
    (ev : χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) P ≅ 𝟙_ Y.Modules)
    (hb : b i = normalized o hN χ hJ hZ q P _ ev)
    (ht : ∀ s, IsUnit (t i s)) (m m' : Dual ℤ N) (hm : m (v i) = m' (v i)) :
    X.obj.shiftedFlag i (ι m) = X.obj.shiftedFlag i (ι m') := by
  obtain ⟨l, hl⟩ := isPrimitive_def.mp hv
  obtain ⟨k, rfl, _⟩ := o.existsUnique_boundary_shift hN hl m m' hm
  funext s
  rw [shiftedFlag_apply, shiftedFlag_apply]
  have hi : Limits.imageSubobject (b i) = Limits.imageSubobject (ι (o.intersectionForm (v i))) := by
    rw [hb, normalized_def]
    exact imageSubobject_comp_eq_of_epi ev.inv _
  exact (actionImage_add_zsmul F X.obj.W
    (boundary_fixes_flag o hN χ hJ hZ q P X i hi ht s) m k).symm

end QPainleve.IntegralTorus
