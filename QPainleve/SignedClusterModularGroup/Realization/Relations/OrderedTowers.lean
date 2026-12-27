/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Cluster.Word.SubtractionFree
public import QPainleve.Algebra.Cluster.Word.TerminalRelabel
public import QPainleve.SignedClusterModularGroup.Realization.Presentation.Reference.Finite
public import QPainleve.SignedClusterModularGroup.Realization.Relations.IntersectionKernel

/-!
# Signed cluster relations from ordered blowup towers

A specified toric presentation supplies a marked reference contraction for the
complete integer relation criterion. Its numbered boundary orders and exchange
matrix give an input to the same comparison theorems used with integer tables
supplied separately. The intersection kernel of the strict boundary recovers the
orders from the cyclic ray coordinates and the ordered center labels.
For terminally relabeled words, the same comparison applies to the universal
coefficient substitutions determined by the final Y-seed.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Module Quiver
open QPainleve.CharacterTorus QPainleve.Cluster
open Scheme Scheme.IdealSheafData TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric

namespace QPainleve.SignedClusterModularGroup

variable {k₀ : Type} [Field k₀] {n : ℕ} [NeZero n]

local notation "S" => Spec (CommRingCat.of k₀)
local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹

local notation "cartier[" M "]" => MarkedSurface.isEffectiveCartier_boundaryIdeal M

/-- Numerical hypotheses on the boundary for the integer comparison of signed loops.
The reference fiber already fixes the projection and the numbered boundary orders. -/
structure OrderedToricRelationCriterion [IsSepClosed k₀] {L : Type} [AddCommGroup L]
    {B : LinearMap.BilinForm ℤ L} {Y : Scheme} (M : MarkedSurface k₀ n B Y) : Prop where
  /-- The total boundary class is primitive. -/
  boundary_primitive : IsPrimitive (Additive.ofMul classOf(cartier[M]))
  /-- The total boundary class is nef. -/
  boundary_nef : (classOf(cartier[M])).IsNef k₀ (M.surface ↘ S)
  /-- The total boundary class has self-intersection zero. -/
  boundary_square_zero :
    let δ := classOf(cartier[M])
    Chow.classIntersectionNumber k₀ M.surface δ δ = 0

variable [IsAlgClosed k₀] {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]

variable {X : Scheme} [X.Over (Spec (.of k₀))] [X.IsProjectiveOver k₀]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k₀))]
  {D : X.IdealSheafData} [PrestableFamily (D.subscheme ↘ Spec (.of k₀))]

section Comparison

variable [IsIntegral X] {i : N →+ V} {b : Basis (Fin 2) ℤ N} {r : ℕ}
  {L : Type} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  {A : Scheme.NodalCycleNumbering (X := D.subscheme)
    (Empty.elim : Empty → (D.subscheme ↘ Spec (.of k₀)).smoothLocus) n}
  {μ : B.IsometryEquiv (Chow.intersectionBilinForm k₀ X)}
  (R : MarkedReferenceFiber k₀ i b r A μ)

local notation "Q" => R.presentation

local instance : Nonempty (Q).fan.cones := (Q).complete.nonempty_cones
local instance : PrestableFamily (((Q).fan.boundaryIdealSheaf k₀).subscheme ↘ S) := (Q).prestable
local instance : NeZero (Q).length := (Q).neZero

namespace OrderedToricRelationCriterion

variable (C : OrderedToricRelationCriterion R.markedSurface)

local notation "rayAt" => Fan.rayFinEquivOfNodalCycleNumbering k₀
  (Φ := CompleteToricPresentation.fan Q)
  (CompleteToricPresentation.cycle Q) (CompleteToricPresentation.origin Q)

include C in
/-- On the ray table of the specified presentation, a Boolean result witnesses two
loops and is true exactly when they act identically on independent X coordinates over
the given field. The ordered center labels may have the same ray or center parameter. -/
theorem compareSignedLoopListsFromRays_eq_some_iff_xPullback_eq
    [Uncountable k₀] [CharZero k₀]
    (ray : Fin (Q).length → Fin 2 → ℤ) (centerRay : Fin r → Fin (Q).length)
    (hray : ∀ j, ray j = b.repr (rayAt j).primitiveGenerator)
    (hcenter : ∀ j, rayAt (centerRay j) = (Q).rays j)
    (k : Type*) [Field k] (gs hs : List (Generator (Fin r))) (result : Bool) :
    compareSignedLoopListsFromRays (n := n) ray centerRay gs hs = some result ↔
      ∃ w v : Word R.exchangeMatrix R.exchangeMatrix,
        w.generators = gs ∧ v.generators = hs ∧
          (result = true ↔ w.xPullback k = v.xPullback k) := by
  rw [(Q).compareSignedLoopListsFromRays_eq_compareSignedLoopLists
    R.contraction R.isNodalContraction
    C.boundary_nef C.boundary_square_zero ray centerRay hray hcenter]
  exact R.comparisonInput.compareSignedLoopLists_eq_some_iff_xPullback_eq k
    R.isNodalContraction C.boundary_primitive C.boundary_nef C.boundary_square_zero
    gs hs result

local notation "P[" e "]" => SkewExchangeMatrix.reindexPrefunctor e

include C in
/-- A Boolean result for generator lists in any labeling certifies two closed
words and compares their independent X pullbacks over the chosen field. -/
theorem compareSignedLoopListsFromRays_reindex_eq_some_iff_xPullback_eq
    [Uncountable k₀] [CharZero k₀]
    {ι : Type*} [DecidableEq ι] (E : SkewExchangeMatrix ι) (e : ι ≃ Fin r)
    (hE : E.reindex e = R.exchangeMatrix)
    (ray : Fin (Q).length → Fin 2 → ℤ) (centerRay : Fin r → Fin (Q).length)
    (hray : ∀ j, ray j = b.repr (rayAt j).primitiveGenerator)
    (hcenter : ∀ j, rayAt (centerRay j) = (Q).rays j)
    (k : Type*) [Field k] (gs hs : List (Generator ι)) (result : Bool) :
    compareSignedLoopListsFromRays (n := n) ray centerRay
        (gs.map (Generator.reindex e)) (hs.map (Generator.reindex e)) = some result ↔
      ∃ w v : Word E E, w.generators = gs ∧ v.generators = hs ∧
        (result = true ↔ w.xPullback k = v.xPullback k) := by
  let : Fintype ι := Fintype.ofEquiv (Fin r) e.symm
  have he : P[e].obj E = R.exchangeMatrix := by
    simpa only [SkewExchangeMatrix.reindexPrefunctor_obj] using hE
  rw [C.compareSignedLoopListsFromRays_eq_some_iff_xPullback_eq R ray centerRay hray hcenter k,
    ← he]
  have hgen (ls : List (Generator ι)) (p : Word (P[e].obj E) (P[e].obj E)) :
      p.generators = ls.map (Generator.reindex e) ↔
        ∃ w : Word E E, w.generators = ls ∧ P[e].mapPath w = p := by
    rw [← Generator.loopOfList?_eq_some_iff, Generator.loopOfList?_reindex,
      Option.map_eq_some_iff]
    simp only [Generator.loopOfList?_eq_some_iff]
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    obtain ⟨w, hw, rfl⟩ := (hgen gs p).mp hp
    obtain ⟨v, hv, rfl⟩ := (hgen hs q).mp hq
    exact ⟨w, v, hw, hv, h.trans (Path.xPullback_reindex_eq_iff k e w v)⟩
  · rintro ⟨w, v, hw, hv, h⟩
    exact ⟨P[e].mapPath w, P[e].mapPath v, (hgen gs _).mpr ⟨w, hw, rfl⟩,
      (hgen hs _).mpr ⟨v, hv, rfl⟩, h.trans (Path.xPullback_reindex_eq_iff k e w v).symm⟩

local notation "seed[" E "]" => YSeed.mk Qsf.X (Subtype.val E)
local notation "signedList[" ps "," τ "]" =>
  ((List.map Generator.mutationOrInversion ps) ++ [Generator.permute τ])
local notation "endSeed[" E "," ps "]" =>
  (List.foldl (fun t g ↦ Generator.ySeed g t) seed[E] (List.map Generator.mutationOrInversion ps))

include C in
/-- The ray checker for two mutation and inversion lists with terminal relabelings
returns a Boolean exactly when both relabeled native matrices close. The Boolean
is true exactly when the two substitutions on the universal semifield agree. -/
theorem compareSignedLoopListsFromRays_reindex_eq_some_iff_qsf_eval_eq
    [Uncountable k₀] [CharZero k₀]
    {ι : Type*} [DecidableEq ι] (E : SkewExchangeMatrix ι) (e : ι ≃ Fin r)
    (hE : E.reindex e = R.exchangeMatrix)
    (ray : Fin (Q).length → Fin 2 → ℤ) (centerRay : Fin r → Fin (Q).length)
    (hray : ∀ j, ray j = b.repr (rayAt j).primitiveGenerator)
    (hcenter : ∀ j, rayAt (centerRay j) = (Q).rays j)
    (ps qs : List (Option ι)) (τ σ : Equiv.Perm ι) (result : Bool) :
    compareSignedLoopListsFromRays (n := n) ray centerRay
        (signedList[ps, τ].map (Generator.reindex e))
        (signedList[qs, σ].map (Generator.reindex e)) = some result ↔
      (∀ a b, endSeed[E, ps].exchangeMatrix.matrix (τ a) (τ b) = E.val.matrix a b) ∧
      (∀ a b, endSeed[E, qs].exchangeMatrix.matrix (σ a) (σ b) = E.val.matrix a b) ∧
      (result = true ↔ Qsf.eval (fun a ↦ endSeed[E, ps].coefficient (τ a)) =
        Qsf.eval (fun a ↦ endSeed[E, qs].coefficient (σ a))) := by
  rw [C.compareSignedLoopListsFromRays_reindex_eq_some_iff_xPullback_eq
    R E e hE ray centerRay hray hcenter ℚ]
  have hclose (ls : List (Option ι)) (π : Equiv.Perm ι) :
      (∃ w : Word E E, w.generators = signedList[ls, π]) ↔
        ∀ a b, endSeed[E, ls].exchangeMatrix.matrix (π a) (π b) = E.val.matrix a b :=
    (Generator.exists_word_generators_iff E E _).trans
      (Generator.wordOfList_append_permute_fst_eq_iff E _ π seed[E] rfl)
  have heval (w v : Word E E) (hw : w.generators = signedList[ps, τ])
      (hv : v.generators = signedList[qs, σ]) :
      w.xPullback ℚ = v.xPullback ℚ ↔ Qsf.eval (fun a ↦ endSeed[E, ps].coefficient (τ a)) =
        Qsf.eval (fun a ↦ endSeed[E, qs].coefficient (σ a)) := by
    rw [w.xPullback_eq_iff_qsf_eval_eq ℚ v]
    have hcoeff (s : YSeed ι (Qsf ι)) (π : Equiv.Perm ι) :
        (s.reindex π.symm).coefficient = fun a ↦ s.coefficient (π a) :=
      funext fun _ ↦ by simp
    simp [Path.ySeed_eq_foldl_generators, hw, hv, List.foldl_append, hcoeff]
  constructor
  · rintro ⟨w, v, hw, hv, h⟩
    exact ⟨(hclose ps τ).mp ⟨w, hw⟩, (hclose qs σ).mp ⟨v, hv⟩, h.trans (heval w v hw hv)⟩
  · rintro ⟨hp, hq, h⟩
    obtain ⟨w, hw⟩ := (hclose ps τ).mpr hp
    obtain ⟨v, hv⟩ := (hclose qs σ).mpr hq
    exact ⟨w, v, hw, hv, h.trans (heval w v hw hv).symm⟩

end OrderedToricRelationCriterion

/-- A reference fiber of a primitive nef square-zero anticanonical cycle
satisfies the numerical hypotheses for the integer relation criterion. -/
theorem MarkedReferenceFiber.orderedToricRelationCriterion (hD : D.IsEffectiveCartier)
    (hprim : IsPrimitive (Additive.ofMul classOf(hD))) (hnef : classOf(hD).IsNef k₀ (X ↘ S))
    (hsq : Chow.classIntersectionNumber k₀ X classOf(hD) classOf(hD) = 0) :
    OrderedToricRelationCriterion R.markedSurface := by
  let hD' := cartier[R.markedSurface]
  have hδ : classOf(hD') = classOf(hD) :=
    MarkedSurface.ofBoundary_boundaryIdeal_class D A μ R.evaluation hD' hD
  exact ⟨by rwa [hδ], by rwa [hδ], by rwa [hδ]⟩

end Comparison

variable {i : N →+ V} {b : Basis (Fin 2) ℤ N} {r : ℕ}
variable [IsIntegral X]

/-- A specified toric presentation supplies a reference contraction and the certified
input to the complete integer criterion over every field. The original projection,
numbering, fan and ray labels are retained. Transposing the frame inverts all
reference center parameters. -/
theorem exists_ordered_toric_relation_criterion
    (P : D.ToricPresentation (X ↘ S) b i r)
    (A : Scheme.NodalCycleNumbering (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n)
    (hD : D.IsEffectiveCartier)
    (hprim : IsPrimitive (Additive.ofMul classOf(hD))) (hnef : classOf(hD).IsNef k₀ (X ↘ S))
    (hsq : Chow.classIntersectionNumber k₀ X classOf(hD) classOf(hD) = 0) :
    ∃ R : FiniteMarkedReferenceFiber i r A,
      R.reference.HasToricData P ∧ OrderedToricRelationCriterion R.reference.markedSurface := by
  obtain ⟨R, hR⟩ := exists_fin_marked_reference_fiber_of_toric_presentation P A
  exact ⟨R, hR, R.reference.orderedToricRelationCriterion hD hprim hnef hsq⟩

/-- An ordered toric presentation of a primitive nef square-zero anticanonical cycle
supplies cyclic integer ray coordinates and ordered center offsets for the executable
comparison. The ray of the original component zero starts the table, and the frame
and center parameters obey the reference orientation convention. -/
theorem exists_ordered_toric_relation_comparison_from_rays
    [Uncountable k₀] [CharZero k₀]
    (P : D.ToricPresentation (X ↘ S) b i r)
    (A : Scheme.NodalCycleNumbering (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n)
    (hD : D.IsEffectiveCartier)
    (hprim : IsPrimitive (Additive.ofMul classOf(hD))) (hnef : classOf(hD).IsNef k₀ (X ↘ S))
    (hsq : Chow.classIntersectionNumber k₀ X classOf(hD) classOf(hD) = 0) :
    ∃ R : FiniteMarkedReferenceFiber i r A,
      R.reference.HasToricData P ∧
      let Q := R.reference.presentation
      letI := Q.complete.nonempty_cones
      letI := Q.prestable
      letI := Q.neZero
      let rayAt := Q.fan.rayFinEquivOfNodalCycleNumbering k₀ Q.cycle Q.origin
      ∃ (ray : Fin Q.length → Fin 2 → ℤ) (centerRay : Fin r → Fin Q.length),
        (∀ j, ray j = R.basis.repr (rayAt j).primitiveGenerator) ∧
        (∀ j, rayAt (centerRay j) = Q.rays j) ∧
        ∀ (k : Type*) [Field k] (gs hs : List (Generator (Fin r))) (result : Bool),
          compareSignedLoopListsFromRays (n := n) ray centerRay gs hs = some result ↔
            ∃ w v : Word R.reference.exchangeMatrix R.reference.exchangeMatrix,
              w.generators = gs ∧ v.generators = hs ∧
                (result = true ↔ w.xPullback k = v.xPullback k) := by
  obtain ⟨R, hR, C⟩ := exists_ordered_toric_relation_criterion P A hD hprim hnef hsq
  let Q := R.reference.presentation
  let := Q.complete.nonempty_cones
  let := Q.prestable
  let := Q.neZero
  let rayAt := Q.fan.rayFinEquivOfNodalCycleNumbering k₀ Q.cycle Q.origin
  let ray (j : Fin Q.length) (k : Fin 2) := R.basis.repr (rayAt j).primitiveGenerator k
  let centerRay := rayAt.symm ∘ Q.rays
  have hcenter (j : Fin r) : rayAt (centerRay j) = Q.rays j :=
    rayAt.apply_symm_apply _
  exact ⟨R, hR, ray, centerRay, fun _ ↦ rfl, hcenter,
    C.compareSignedLoopListsFromRays_eq_some_iff_xPullback_eq R.reference ray centerRay
      (fun _ ↦ rfl) hcenter⟩

end QPainleve.SignedClusterModularGroup
