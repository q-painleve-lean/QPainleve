/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Transition
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Descent

/-!
# Subobjects compatible with a quasicoherent descent datum
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding pullback
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ j, T j ⟶ Y}
    (D : qcohPseudofunctor.DescentData f) (U : ∀ j, Subobject (descentComponent D j))

/-- The transition on a square identifies the two pulled subobjects. -/
abbrev SubobjectsCommute {R : Scheme.{u}} {i j : J} {p : R ⟶ T i} {q : R ⟶ T j}
    (s : CommSq p q (f i) (f j)) : Prop :=
  Subobject.mapIsoToOrderIso (descentTransitionIso D s) (pulled p (U i)) = pulled q (U j)

/-- It suffices to check compatibility on the pairwise fibre products. -/
abbrev HasDescentSubobjects : Prop :=
  ∀ i j, SubobjectsCommute D U (i := i) (j := j) (IsPullback.of_hasPullback (f i) (f j)).toCommSq

variable {W : QuasicoherentSheaf Y} (e : (qcohPseudofunctor.toDescentData f).obj W ≅ D)

local notation "u[" j "]" => Iso.symm (qcohPullbackIsoOfToDescentDataIso e j)

/-- Test compatibility on a square using any realization of the ambient sheaf. -/
theorem subobjectsCommute_iff {R : Scheme.{u}} {i j : J} {p : R ⟶ T i} {q : R ⟶ T j}
    (s : CommSq p q (f i) (f j)) :
    SubobjectsCommute D U s ↔ Subobject.mapIsoToOrderIso
      ((pullbackCompIsoOfCommSq s).app W.obj)
        (pulled p (Subobject.mapIsoToOrderIso u[i] (U i))) =
      pulled q (Subobject.mapIsoToOrderIso u[j] (U j)) := by
  let a := (pullback p).mapIso u[i]
  let b := (pullback q).mapIso u[j]
  let c := (pullbackCompIsoOfCommSq s).app W.obj
  have H : a ≪≫ c = descentTransitionIso D s ≪≫ b := Iso.ext (descentTransition_comm D s e)
  erw [SubobjectsCommute, pulled_mapIso, pulled_mapIso]
  conv_lhs => rw [← (Subobject.mapIsoToOrderIso b).injective.eq_iff]
  have h := congrArg (fun z ↦ Subobject.mapIsoToOrderIso z (pulled p (U i))) H
  exact iff_of_eq (congrArg (· = Subobject.mapIsoToOrderIso b (pulled q (U j)))
    (((Subobject.map_comp (descentTransitionIso D s).hom b.hom _).symm.trans h.symm).trans
      (Subobject.map_comp a.hom c.hom _)))

/-- The intrinsic overlap condition is exactly agreement inside a realization. -/
theorem hasDescentSubobjects_iff :
    HasDescentSubobjects D U ↔ SubobjectsAgree f (M := W.obj)
      (fun j ↦ Subobject.mapIsoToOrderIso u[j] (U j)) := by
  erw [HasDescentSubobjects, subobjectsAgree_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  erw [subobjectsCommute_iff D U e, pulled_eq_imageSubobject, pulled_eq_imageSubobject]

variable {D}

/-- Restrict a subobject and identify its ambient sheaf with each component. -/
def restrictDescentSubobject (V : Subobject (W.obj : Y.Modules)) (i : J) :
    Subobject (descentComponent D i) :=
  Subobject.mapIsoToOrderIso (qcohPullbackIsoOfToDescentDataIso e i) (pulled (f i) V)

/-- The subobject on a component is the image of the pulled inclusion,
transported by the given identification. -/
theorem restrictDescentSubobject_apply (V : Subobject (W.obj : Y.Modules)) (i : J) :
    restrictDescentSubobject e V i =
      Subobject.mapIsoToOrderIso (qcohPullbackIsoOfToDescentDataIso e i) (pulled (f i) V) := by rfl

/-- Express componentwise equalities after restriction in the pullbacks of the
global sheaf. -/
theorem eq_restrictDescentSubobject_iff (V : Subobject (W.obj : Y.Modules)) :
    U = restrictDescentSubobject e V ↔ ∀ i,
      pulled (f i) V = Subobject.mapIsoToOrderIso u[i] (U i) := by
  rw [funext_iff]
  exact forall_congr' fun i ↦
    (Subobject.mapIsoToOrderIso u[i]).toEquiv.eq_symm_apply.trans eq_comm

/-- An fpqc covering family detects equality of subobjects in any realization.
Neither flatness of each arrow nor quasicoherence of the subobjects is required. -/
theorem restrictDescentSubobject_injective (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y) :
    Function.Injective (restrictDescentSubobject e) := by
  intro V V' h
  apply eq_of_pulled_eq f hf
  intro i
  have H := (eq_restrictDescentSubobject_iff _ e V').mp h i
  have H' := (eq_restrictDescentSubobject_iff _ e V).mp rfl i
  exact (pulled_eq_imageSubobject (f i) _).symm.trans
    ((H'.trans H.symm).trans (pulled_eq_imageSubobject (f i) _))

/-- Restrictions agree with the transition on any commutative square. -/
theorem subobjectsCommute_restrict (V : Subobject (W.obj : Y.Modules))
    {R : Scheme.{u}} {i j : J} {p : R ⟶ T i} {q : R ⟶ T j}
    (s : CommSq p q (f i) (f j)) :
    SubobjectsCommute D (restrictDescentSubobject e V) s := by
  have H := (eq_restrictDescentSubobject_iff _ e V).mp rfl
  erw [subobjectsCommute_iff _ _ e, ← H i, ← H j]
  exact pulled_commSq V s

/-- Restriction takes values in compatible families, without flatness or coverage. -/
theorem hasDescentSubobjects_restrict (V : Subobject (W.obj : Y.Modules)) :
    HasDescentSubobjects D (restrictDescentSubobject e V) :=
  fun i j ↦ subobjectsCommute_restrict e V (IsPullback.of_hasPullback (f i) (f j)).toCommSq

variable [∀ j, Flat (f j)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf in
/-- Compatible quasicoherent subobjects descend uniquely through any realization. -/
theorem hasDescentSubobjects_iff_existsUnique
    (hu : ∀ j, (U j : (T j).Modules).IsQuasicoherent) :
    HasDescentSubobjects D U ↔ ∃! V : Subobject (W.obj : Y.Modules),
      (Subobject.underlying.obj V).IsQuasicoherent ∧ U = restrictDescentSubobject e V := by
  let : (W.obj : Y.Modules).IsQuasicoherent := W.property
  refine (hasDescentSubobjects_iff D U e).trans ?_
  refine (existsUnique_subobject_iff f hf (M := W.obj)
    (fun i ↦ Subobject.mapIsoToOrderIso u[i] (U i)) ?_).symm.trans ?_
  · intro i
    exact (SheafOfModules.isQuasicoherent (T i).ringCatSheaf).prop_of_iso
      (Subobject.mapIsoToOrderIsoObjIso u[i] (U i)) (hu i)
  · apply existsUnique_congr
    intro V
    erw [eq_restrictDescentSubobject_iff U e V]
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦
      iff_of_eq (congrArg (· = Subobject.mapIsoToOrderIso u[i] (U i))
        (pulled_eq_imageSubobject (f i) V).symm)

end AlgebraicGeometry.Scheme.Modules
