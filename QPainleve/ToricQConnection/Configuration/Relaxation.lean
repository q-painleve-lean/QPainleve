/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Reconstruction
public import QPainleve.ToricQConnection.Configuration.Shift
public import QPainleve.Geometry.Toric.CharacterTorus.Center.SameRay
public import QPainleve.CategoryTheory.Sites.Torsor.Postcomp
import QPainleve.AlgebraicGeometry.Sites.GlobalUnits

/-!
# Changing the set of excluded relations

A smaller set allows additional configurations. The inclusion is fully faithful,
commutes with base change and shifts, and has an essential image detected by
the descended periods. No openness assumption is made on this localization.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open TauCeti DiagonalizableGroup QPainleve.CharacterTorus.Period
open CategoryTheory.Sheaf.MulActionSheaf

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)
    {r s t : Set (Fintype.linearCombination ℤ v).ker} (h : r ⊆ s)

local notation "B" => Spec (CommRingCat.of k)
local notation "Ω" => configurationAction k o v d
local notation "c" => sectionCoordinates k o v d

private def weakenSection (U : (Over B)ᵒᵖ) (x : ((Ω) s).sheaf.obj.obj U) :
    ((Ω) r).sheaf.obj.obj U :=
  ((c) r U).symm ⟨((c) s U x).val, ((c) s U x).property.mono h⟩

/-- Relax the exclusions, retaining the centers and the torus action. -/
def weakenAction : (Ω) s ⟶ (Ω) r where
  hom := ⟨{
    app U := ↾(weakenSection k o v d h U)
    naturality {U V} f := by
      ext x
      apply ((c) r V).injective
      apply Subtype.ext
      funext i
      change ((c) r V (weakenSection k o v d h V (((Ω) s).sheaf.obj.map f x))).val i =
        ((c) r V (((Ω) r).sheaf.obj.map f (weakenSection k o v d h U x))).val i
      rw [weakenSection, Equiv.apply_symm_apply, sectionCoordinates_map, sectionCoordinates_map,
        weakenSection, Equiv.apply_symm_apply]
    }⟩
  map_smul U g x := by
    apply ((c) r U).injective
    apply Subtype.ext
    funext i
    change ((c) r U (weakenSection k o v d h U (g • x))).val i =
      ((c) r U (g • weakenSection k o v d h U x)).val i
    rw [weakenSection, Equiv.apply_symm_apply, sectionCoordinates_smul, sectionCoordinates_smul,
      weakenSection, Equiv.apply_symm_apply]

/-- Relaxation preserves every coordinate of the tuple. -/
@[simp] theorem sectionCoordinates_weaken (U : (Over B)ᵒᵖ) (x : ((Ω) s).sheaf.obj.obj U) :
    ((c) r U ((weakenAction k o v d h).hom.hom.app U x)).val = ((c) s U x).val := by
  change ((c) r U (weakenSection k o v d h U x)).val = _
  rw [weakenSection, Equiv.apply_symm_apply]

/-- The inclusion from the more restrictive problem acts by postcomposition. -/
abbrev weaken (U : Over B) : TorsorWithMap ((Ω) s) U ⥤ TorsorWithMap ((Ω) r) U :=
  TorsorWithMap.postcomp (weakenAction k o v d h) U

open scoped Pseudofunctor.StrongTrans in
/-- Relaxation of exclusions defines a morphism between configuration stacks. -/
abbrev weakenStack : configurationStack k o v d s ⟶ configurationStack k o v d r :=
  torsorWithMapPostcomp (weakenAction k o v d h)

variable {U V : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d s) U)

local notation "W" => weaken k o v d h
local notation "A'" => Functor.obj ((W) U) A

local notation "P" => A.left.restrict (fppfTopology.over U.left) U.iteratedSliceBackward

/-- At each local origin relaxation preserves the tuple of centers. -/
@[simp] theorem centerTuple_weaken (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    (centerTuple k o v d r A' T p).val = (centerTuple k o v d s A T p).val := by
  erw [centerTuple_def, centerTuple_def]
  exact sectionCoordinates_weaken k o v d h (op ((Over.map U.hom).obj T))
    (A.hom.hom.hom.app (op (U.iteratedSliceBackward.obj T)) p)

/-- The descended period character is independent of the exclusions. -/
@[simp] theorem periods_weaken : periods k o v d r A' = periods k o v d s A := by
  refine MonoidHom.ext fun x ↦ ?_
  refine units_ext_of_coversTop fppfTopology_le_fpqcTopology (P).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  refine (DFunLike.congr_fun (periods_spec k o v d r A' T p) x).trans ?_
  rw [centerTuple_weaken]
  exact DFunLike.congr_fun (periods_spec k o v d s A T p).symm x

/-- Relaxation preserves the normal period. -/
@[simp] theorem normalPeriod_weaken : normalPeriod k o v d r A' = normalPeriod k o v d s A :=
  DFunLike.congr_fun (periods_weaken k o v d h A) _

instance mono_over_weakenAction (U : Over B) :
    Mono ((overFunctor U).map (weakenAction k o v d h)) :=
  mono_over_of_injective (weakenAction k o v d h) U (by
    intro T x y e
    apply ((c) s T).injective
    apply Subtype.ext
    erw [← sectionCoordinates_weaken k o v d h T x, ← sectionCoordinates_weaken k o v d h T y]
    exact congrArg (fun z ↦ ((c) r T z).val) e)

/-- Relaxation induces a bijection on arrows between any two configurations. -/
abbrev weakenFullyFaithful (U : Over B) : ((W) U).FullyFaithful :=
  TorsorWithMap.postcompFullyFaithful (weakenAction k o v d h) U

/-- Relaxing the exclusions leaves the boundary evaluations unchanged. -/
@[simp] theorem boundaryEvaluation_weaken (i : I) :
    boundaryEvaluation k o v d r A' i = boundaryEvaluation k o v d s A i := by
  let χ := diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)
  apply ((χ.overScheme U).evaluationEquiv fppfTopology_le_fpqcTopology
    zariskiTopology_le_fppfTopology (ofAdd (o.intersectionForm (v i))) P).symm.injective
  apply WeightEvaluation.EquivariantUnit.ext
  funext T p
  erw [boundaryEvaluation_coordinate k o v d r A' i, boundaryEvaluation_coordinate k o v d s A i,
    centerUnit_app k o v d r A' i, centerUnit_app k o v d s A i, centerTuple_weaken]

variable (E : TorsorWithMap (configurationAction k o v d r) U)

/-- The extra exclusions can be checked directly on the period character of the base. -/
theorem admissible_evaluations_iff :
    EvaluationsAdmissible k o v d s E.left (boundaryEvaluation k o v d r E) ↔
      Admissible d s (periods k o v d r E) := by
  rw [evaluationsAdmissible_def]
  constructor
  · intro he
    let P₀ := E.left.restrict (fppfTopology.over U.left) U.iteratedSliceBackward
    rw [admissible_def]
    intro x hx
    refine isUnit_of_coversTop fppfTopology_le_fpqcTopology P₀.coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
    have hT := (admissible_def _ _ _).mp (he T p) x hx
    erw [evaluationTuple_boundaryEvaluation, ← periods_spec k o v d r E T p,
      binomial_map _ T.hom.appTop.hom] at hT
    exact hT
  · intro he T p
    rw [evaluationTuple_boundaryEvaluation, ← periods_spec k o v d r E T p]
    exact he.map T.hom.appTop.hom

/-- Recover a configuration before relaxation when all extra exclusions hold. -/
-- The type of the center map in `strengthen_hom` depends on the underlying
-- torsor, which needs to reduce to the original one.
@[expose] def strengthen (he : Admissible d s (periods k o v d r E)) : TorsorWithMap ((Ω) s) U :=
  ofEvaluations k o v d s E.left (boundaryEvaluation k o v d r E)
    ((admissible_evaluations_iff k o v d E).mpr he)

variable (he : Admissible d s (periods k o v d r E))
local notation "D" => strengthen k o v d E he

/-- Restoring exclusions retains the underlying torsor. -/
@[simp] theorem strengthen_left : (D).left = E.left := by rfl

/-- The strengthened map is determined by the original boundary evaluations. -/
@[simp] theorem strengthen_hom :
    (D).hom = centerMapOfEvaluations k o v d s E.left (boundaryEvaluation k o v d r E)
      ((admissible_evaluations_iff k o v d E).mpr he) := by rfl

/-- Restoring exclusions preserves the center tuple at each local origin. -/
@[simp] theorem centerTuple_strengthen (T : Over U.left)
    (p : (E.left.restrict (fppfTopology.over U.left)
      U.iteratedSliceBackward).sheaf.obj.obj (op T)) :
    (centerTuple k o v d s D T p).val = (centerTuple k o v d r E T p).val :=
  (centerTuple_ofEvaluations k o v d s E.left _ ((admissible_evaluations_iff k o v d E).mpr he)
    T p).trans (evaluationTuple_boundaryEvaluation k o v d r E T p)

/-- Recover the given boundary evaluations after restoring exclusions. -/
@[simp] theorem boundaryEvaluation_strengthen (i : I) :
    boundaryEvaluation k o v d s D i = boundaryEvaluation k o v d r E i :=
  boundaryEvaluation_ofEvaluations k o v d s E.left _
    ((admissible_evaluations_iff k o v d E).mpr he) i

/-- Restoring exclusions preserves the descended period character. -/
@[simp] theorem periods_strengthen : periods k o v d s D = periods k o v d r E := by
  refine MonoidHom.ext fun x ↦ ?_
  let P₀ := E.left.restrict (fppfTopology.over U.left) U.iteratedSliceBackward
  refine units_ext_of_coversTop fppfTopology_le_fpqcTopology P₀.coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  refine (DFunLike.congr_fun (periods_spec k o v d s D T p) x).trans ?_
  rw [centerTuple_strengthen]
  exact DFunLike.congr_fun (periods_spec k o v d r E T p).symm x

/-- Restoring exclusions preserves the normal period. -/
@[simp] theorem normalPeriod_strengthen :
    normalPeriod k o v d s D = normalPeriod k o v d r E :=
  DFunLike.congr_fun (periods_strengthen k o v d E he) _

/-- Relaxation commutes with reconstructing the configuration from evaluations. -/
theorem weaken_ofEvaluations (P₀ : Sheaf.Torsor ((configurationGroupSheaf k N).over U))
    (e : BoundaryEvaluations k o v P₀)
    (hs : EvaluationsAdmissible k o v d s P₀ e)
    (hr : EvaluationsAdmissible k o v d r P₀ e) :
    ((W) U).obj (ofEvaluations k o v d s P₀ e hs) = ofEvaluations k o v d r P₀ e hr := by
  let X := ofEvaluations k o v d s P₀ e hs
  refine (ofEvaluations_boundaryEvaluation k o v d r (((W) U).obj X)).symm.trans ?_
  have hi := funext fun i ↦ (boundaryEvaluation_weaken k o v d h X i).trans
    (boundaryEvaluation_ofEvaluations k o v d s P₀ e hs i)
  congr 1

/-- Strengthening does not modify the torsor or the center map after relaxation. -/
@[simp] theorem weaken_strengthen : ((W) U).obj D = E := by
  exact (weaken_ofEvaluations k o v d h E.left _ ((admissible_evaluations_iff k o v d E).mpr he)
    (boundaryEvaluation_admissible k o v d r E)).trans
      (ofEvaluations_boundaryEvaluation k o v d r E)

/-- Restoring the original exclusions after relaxation recovers the configuration. -/
@[simp] theorem strengthen_weaken (ha : Admissible d s (periods k o v d r A')) :
    strengthen k o v d A' ha = A := by
  refine Eq.trans ?_ (ofEvaluations_boundaryEvaluation k o v d s A)
  unfold strengthen
  have hi := funext (boundaryEvaluation_weaken k o v d h A)
  congr 1

/-- The more restrictive problem identifies with the full subgroupoid
cut out by the additional period conditions on the base. -/
theorem essImage_weaken_iff :
    ((W) U).essImage E ↔ Admissible d s (periods k o v d r E) := by
  constructor
  · rintro ⟨A, ⟨e⟩⟩
    rw [← periods_eq_of_hom k o v d r e.hom, periods_weaken]
    exact periods_admissible k o v d s A
  · intro hE
    exact ⟨strengthen k o v d E hE, ⟨eqToIso (weaken_strengthen k o v d h E hE)⟩⟩

/-- Orthogonal shifts preserve the inclusion of admissible tuples. -/
theorem weakenAction_shift {l : I → ℤ} (hl : l ⬝ᵥ d.val = 0) :
    shiftAction k o v d s hl ≫ weakenAction k o v d h =
      weakenAction k o v d h ≫ shiftAction k o v d r hl := by
  ext U x
  apply ((c) r U).injective
  apply Subtype.ext
  let y := (shiftAction k o v d s hl).hom.hom.app U x
  let z := (weakenAction k o v d h).hom.hom.app U x
  refine (sectionCoordinates_weaken k o v d h U y).trans ?_
  refine (sectionCoordinates_shiftAction k o v d s hl U x).trans ?_
  refine Eq.trans ?_ (sectionCoordinates_shiftAction k o v d r hl U z).symm
  dsimp only [z]
  rw [sectionCoordinates_weaken]

/-- Changing no exclusions is the identity on the target sheaf. -/
@[simp] theorem weakenAction_refl :
    weakenAction k o v d (Set.Subset.refl r) = 𝟙 _ := by
  ext U x
  apply ((c) r U).injective
  apply Subtype.ext
  exact sectionCoordinates_weaken k o v d (Set.Subset.refl r) U x

/-- Changing no exclusions is the identity on the configuration groupoid. -/
@[simp] theorem weaken_refl (U : Over B) :
    weaken k o v d (Set.Subset.refl r) U = 𝟭 _ := by
  unfold weaken
  rw [weakenAction_refl, TorsorWithMap.postcomp_id]

/-- Successive relaxations agree with the direct inclusion. -/
theorem weakenAction_comp (g : s ⊆ t) :
    weakenAction k o v d g ≫ weakenAction k o v d h = weakenAction k o v d (h.trans g) := by
  ext U x
  apply ((c) r U).injective
  apply Subtype.ext
  exact (sectionCoordinates_weaken k o v d h U ((weakenAction k o v d g).hom.hom.app U x)).trans
    ((sectionCoordinates_weaken k o v d g U x).trans
      (sectionCoordinates_weaken k o v d (h.trans g) U x).symm)

/-- Orthogonal shifts commute with relaxation on configurations. -/
theorem weaken_shift {l : I → ℤ} (hl : l ⬝ᵥ d.val = 0) (U : Over B) :
    shiftConfiguration k o v d s hl U ⋙ weaken k o v d h U =
      weaken k o v d h U ⋙ shiftConfiguration k o v d r hl U := by
  unfold shiftConfiguration weaken
  rw [← TorsorWithMap.postcomp_comp, ← TorsorWithMap.postcomp_comp, weakenAction_shift]

/-- Relaxing the exclusions in two stages gives the same functor. -/
theorem weaken_comp (g : s ⊆ t) (U : Over B) :
    weaken k o v d g U ⋙ weaken k o v d h U = weaken k o v d (h.trans g) U := by
  unfold weaken
  rw [← TorsorWithMap.postcomp_comp, weakenAction_comp]

/-- A family with relaxed exclusions is in the image over a new base
exactly when the additional binomials become units on that base. -/
theorem essImage_weaken_pullback_iff (a : V ⟶ U) :
    (weaken k o v d h V).essImage ((TorsorWithMap.overMapPullback a).obj E) ↔
      ∀ α ∈ s \ r, ∀ n : ℤ, IsUnit (a.left.appTop
        ((periods k o v d r E (ofAdd α) : Γ(U.left, ⊤)) - ↑(normalPeriod k o v d r E ^ n))) := by
  rw [essImage_weaken_iff, periods_overMapPullback]
  refine (admissible_iff_of_additional_roots (s := s)
    ((periods_admissible k o v d r E).map a.left.appTop.hom)).trans ?_
  simp only [map_sub, MonoidHom.comp_apply, ← map_zpow, Units.coe_map, normalPeriod]
  rfl

open QPainleve.Toric

/-- The same-ray exclusions are detected by separation on each ray. -/
theorem essImage_sameRay_iff (hr : r ⊆ sameRayRoots v) :
    (weaken k o v d hr U).essImage E ↔
      ∀ (T : Over U.left) (p : (E.left.restrict (fppfTopology.over U.left)
        U.iteratedSliceBackward).sheaf.obj.obj (op T)),
        SameRaySeparated v (centerTuple k o v d r E T p).val
          (Units.map T.hom.appTop.hom.toMonoidHom (normalPeriod k o v d r E)) := by
  rw [essImage_weaken_iff, ← admissible_evaluations_iff, evaluationsAdmissible_def]
  refine forall_congr' fun T ↦ forall_congr' fun p ↦ ?_
  rw [evaluationTuple_boundaryEvaluation, admissible_sameRayRoots_iff_of_empty v _ d
    ((centerTuple k o v d r E T p).property.mono (Set.empty_subset r))]
  exact (congrArg (SameRaySeparated v _) (DFunLike.congr_fun
    (periods_spec k o v d r E T p).symm (ofAdd d))).to_iff

/-- Over geometric fields one need only check the additional root exclusions. -/
theorem essImage_weaken_iff_geometric :
    ((W) U).essImage E ↔
      ∀ (L : Type u) [Field L] [IsAlgClosed L] (f : Γ(U.left, ⊤) →+* L),
        ∀ α ∈ s \ r, Units.map f.toMonoidHom (periods k o v d r E (ofAdd α)) ∉
          Subgroup.zpowers (Units.map f.toMonoidHom (normalPeriod k o v d r E)) := by
  rw [essImage_weaken_iff, admissible_iff_geometric]
  refine forall_congr' fun L ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun f ↦ ?_
  have h₀ := (admissible_iff _).mp ((periods_admissible k o v d r E).map f)
  rw [admissible_iff, and_iff_right h₀.1]
  refine ⟨fun hs α hα ↦ hs α hα.1, fun hs α hα ↦ ?_⟩
  by_cases hm : α ∈ r
  · exact h₀.2 α hm
  · exact hs α ⟨hα, hm⟩

/-- Over the base allowing all root walls, the periodic problem is recovered
by imposing the geometric root conditions alone. -/
theorem essImage_periodic_iff (A : TorsorWithMap ((Ω) ∅) U) :
    (weaken k o v d (Set.empty_subset (relationRoots v)) U).essImage A ↔
      ∀ (L : Type u) [Field L] [IsAlgClosed L] (f : Γ(U.left, ⊤) →+* L),
        ∀ α ∈ relationRoots v, Units.map f.toMonoidHom (periods k o v d ∅ A (ofAdd α)) ∉
          Subgroup.zpowers (Units.map f.toMonoidHom (normalPeriod k o v d ∅ A)) := by
  simpa only [Set.sdiff_empty] using
    essImage_weaken_iff_geometric k o v d (Set.empty_subset (relationRoots v)) A

end QPainleve.ToricQConnection.configurationStack
