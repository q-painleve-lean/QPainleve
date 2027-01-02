/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Ray.Functor
public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Recognition
import QPainleve.ToricQConnection.Filtration.Transverse.Connection.LaurentFunctor

/-!
# Recovering a cyclic connection from its normalized ray filtrations

At the last flag stages, gluing at degree zero on the normalized rows
uses one extra period at infinity. To recover the given connection, we
glue at degree zero at the positive end and minus one period at the
negative end. The comparison on the torus fixes every section and is
natural on all flag-preserving morphisms.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.CyclicConnection

universe u v w

variable {R : Type u} [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

variable {I : (projectiveLine R).IdealSheafData}
    {ι : Fin 2 → Type w} {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {q : Rˣ} {hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1)}

open Module Module.Basis QPainleve.AlgebraicGeometry.projectiveLine
open scoped TorusAtZero

variable [∀ i, Finite (ι i)]
    {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {ρ : (Σ i, ι i) → N}
    (hx : ∀ l, b.repr (ρ l) 0 = m l.1 l.2 * (if l.1 = 0 then (1 : ℤ) else -1))
    (hy : ∀ l, b.repr (ρ l) 1 = a l.1 l.2)

local notation "J" => Σ i, ι i
local notation "lastStage" => fun l : (Σ i, ι i) ↦ Fin.last (r (Sigma.fst l) (Sigma.snd l))
local notation "cut" => fun l : J ↦ (0 : ℤ) - ite (Sigma.fst l = 0) 0
  (m (Sigma.fst l) (Sigma.snd l) : ℤ)
local notation "hc" => Orientation.coord_one_transverse_coord_zero o h hb
local notation "M(" E ")" => ObjectProperty.FullSubcategory.obj (sheaf (connection E))
local notation "H(" E ")" => Γ(M(E), U)
local notation "X(" E ")" => rayModule E h hb hx hy lastStage

private theorem chartRange_eq_rayModule_cut (E : CyclicConnection.{u, v, w} q hI m a r)
    (i : Fin 2) :
    chartRange R M(E) i =
      (if i = 0 then {x | ∀ l, 0 < b.coord 0 (ρ l) → x ∈ X(E).step l (cut l)}
      else {x | ∀ l, b.coord 0 (ρ l) < 0 → x ∈ X(E).step l (cut l)}) := by
  have hs (l : J) := (E.factor l.1 l.2).flag.repr_zero_pos_iff_and_neg_iff (hx l)
  ext x
  fin_cases i
  · change x ∈ chartRange R M(E) 0 ↔ ∀ l, 0 < b.repr (ρ l) 0 → x ∈ X(E).step l (cut l)
    simp only [rayModule_step, sub_add_cancel, step_eq_expansionStep]
    exact E.mem_chartRange_iff_forall 0 (fun l ↦ (hs l).1) x
  · have hneg : ∀ i : Fin 2, i ≠ 0 ↔ i = 1 := by decide
    change x ∈ chartRange R M(E) 1 ↔ ∀ l, b.repr (ρ l) 0 < 0 → x ∈ X(E).step l (cut l)
    simp only [rayModule_step, sub_add_cancel, step_eq_expansionStep]
    exact E.mem_chartRange_iff_forall 1 (fun l ↦ (hs l).2.trans (hneg _)) x

/-- Gluing the normalized rows at their original chart bounds recovers
the relative difference connection. The comparison is uniquely determined
by the identity on the original torus sections. -/
theorem existsUnique_iso_connection_app_eq (E : CyclicConnection.{u, v, w} q hI m a r)
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1)) :
    let hv : ∀ l, IsPrimitive (ρ l) := fun l ↦
      (E.factor l.1 l.2).flag.isPrimitive_of_repr (by split <;> simp) (hx l) (hy l)
    let hn : ∀ l, b.coord 0 (ρ l) ≠ 0 := fun l ↦
      (E.factor l.1 l.2).flag.coord_ne_zero_of_repr (by split <;> simp) (hx l)
    ∃! φ : RayModule.connection hq hv hn hc cut hI X(E) ≅ E.connection,
      ∀ z, φ.hom.hom.hom.hom.app U z =
        RayModule.connectionSectionsEquiv hq hv hn hc cut hI X(E) z := by
  intro hv hn
  apply (RayModule.existsUnique_iso_connection_app_eq_iff hq hv hn hc cut hI X(E)
    E.connection LinearMap.id).mpr
  refine ⟨⟨fun z ↦ ?_, fun z ↦ ?_⟩, fun i ↦ ?_⟩
  · exact (E.rayModule_action_generators h hb hx hy lastStage z).1
  · exact (E.rayModule_action_generators h hb hx hy lastStage z).2
  · rw [chartRange_eq_rayModule_cut h hb hx hy E i]
    exact Set.bijOn_id _

section Functor

variable (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hv : ∀ l, IsPrimitive (ρ l))
    (hn : ∀ l, b.coord 0 (ρ l) ≠ 0)
    (hi : Function.Injective ρ)

local notation "T₀" => rayFunctor (q := q) (hI := hI) (r := r) h hb hx hy lastStage
local notation "G" => RayModule.transverseFunctor hq hv hn hc cut hI hi
local notation "TL" => RayModule.transverseLaurentFunctor hq hv hn hc cut
local notation "L" => LaurentPresentation.restriction q hI
local notation "F₀" => forget (q := q) (hI := hI) (m := m) (a := a) (r := r)
local notation "P(" E ")" => RayModule.transversePresentation hq hv hn hc cut X(E)
local notation "C(" E ")" => RayModule.connection hq hv hn hc cut hI X(E)

private def laurentComparisonObj (E : CyclicConnection.{u, v, w} q hI m a r) :
    P(E) ≅ (L).obj E.connection := by
  let Z : (Module.End R H(E))ˣ :=
    Units.map (RingHom.toMonoidHom (AlgHom.toRingHom X(E).action))
      (Orientation.projectionX o h q (b.coord 0))
  have := isScalarTower_laurentModule R M(E) 0
  have hX : Algebra.lsmul R R H(E) (T 1 : R[T;T⁻¹]) = (Z : Module.End R H(E)) := by
    rw [← torusAction_X R q hI E.connection]
    ext z
    exact (E.rayModule_action_generators h hb hx hy lastStage z).1.symm
  have hsmul : ∀ (f : R[T;T⁻¹]) (z : H(E)), laurentEval (R := R) Z f z = f • z := by
    intro f z
    have he := laurentEval_unique Z (Algebra.lsmul R R H(E)) hX
    exact (DFunLike.congr_fun (congrArg (fun g : R[T;T⁻¹] →ₐ[R] Module.End R H(E) ↦ g f) he)
      z).symm
  let e : P(E).carrier ≃ₗ[R[T;T⁻¹]] ((L).obj E.connection).carrier :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun f z ↦ hsmul f z }
  refine LaurentPresentation.isoMk e (fun z ↦ ?_) (fun i ↦ ?_)
  · let z₀ : H(E) := z
    change P(E).shift z₀ = ((L).obj E.connection).shift z₀
    erw [RayModule.transversePresentation_shift_apply,
      LaurentPresentation.restriction_obj_shift_apply, ← torusAction_F_apply]
    exact (E.rayModule_action_generators h hb hx hy lastStage z₀).2
  · erw [RayModule.coe_transversePresentation_chart,
      LaurentPresentation.coe_restriction_obj_chart]
    exact (Set.image_id _).trans (chartRange_eq_rayModule_cut h hb hx hy E i).symm

private theorem laurentComparisonObj_hom_linear_apply
    (E : CyclicConnection.{u, v, w} q hI m a r) (z : H(E)) :
    (laurentComparisonObj h hb hx hy hq hv hn E).hom.linear z = z := by
  erw [laurentComparisonObj, LaurentPresentation.isoMk_hom_linear]
  rfl

private theorem laurentComparisonObj_inv_linear_apply
    (E : CyclicConnection.{u, v, w} q hI m a r) (z : H(E)) :
    (laurentComparisonObj h hb hx hy hq hv hn E).inv.linear z = z := by
  erw [laurentComparisonObj, LaurentPresentation.isoMk_inv_linear]
  rfl

private def laurentComparisonIso : T₀ ⋙ TL ≅ F₀ ⋙ L :=
  NatIso.ofComponents
    (fun E ↦
      (TL).mapIso (eqToIso (rayFunctor_obj h hb hx hy lastStage E)) ≪≫
      eqToIso (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut X(E)) ≪≫
      laurentComparisonObj h hb hx hy hq hv hn E ≪≫
      (L).mapIso (eqToIso (forget_obj E).symm))
    (fun {E F} f ↦ by
      dsimp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
        eqToIso.hom]
      have h1 : (TL).map ((T₀).map f) ≫ (TL).map (eqToHom (rayFunctor_obj h hb hx hy lastStage F)) =
          (TL).map (eqToHom (rayFunctor_obj h hb hx hy lastStage E)) ≫
            (TL).map (eqToHom (rayFunctor_obj h hb hx hy lastStage E).symm ≫ (T₀).map f ≫
              eqToHom (rayFunctor_obj h hb hx hy lastStage F)) := by
        rw [← Functor.map_comp, ← Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
      have h2 : (L).map (eqToHom (forget_obj E).symm) ≫ (L).map ((F₀).map f) =
          (L).map f.hom ≫ (L).map (eqToHom (forget_obj F).symm) := by
        rw [forget_map, ← Functor.map_comp, ← Functor.map_comp]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hmid :
          eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut X(E)).symm ≫
            (TL).map (eqToHom (rayFunctor_obj h hb hx hy lastStage E).symm ≫ (T₀).map f ≫
              eqToHom (rayFunctor_obj h hb hx hy lastStage F)) ≫
            eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut X(F)) ≫
            (laurentComparisonObj h hb hx hy hq hv hn F).hom =
            (laurentComparisonObj h hb hx hy hq hv hn E).hom ≫ (L).map f.hom := by
        rw [RayModule.transverseLaurentFunctor_map]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        apply LaurentPresentation.Hom.ext
        apply LinearMap.ext
        intro z
        let z₀ : H(E) := z
        change (laurentComparisonObj h hb hx hy hq hv hn F).hom.linear
            ((RayModule.transversePresentationMap hq hv hn hc cut
              (eqToHom (rayFunctor_obj h hb hx hy lastStage E).symm ≫ (T₀).map f ≫
                eqToHom (rayFunctor_obj h hb hx hy lastStage F))).linear z₀) =
          ((L).map f.hom).linear ((laurentComparisonObj h hb hx hy hq hv hn E).hom.linear z₀)
        erw [laurentComparisonObj_hom_linear_apply, laurentComparisonObj_hom_linear_apply,
          RayModule.transversePresentationMap_linear_apply,
          LaurentPresentation.restriction_map_linear_apply,
          rayFunctor_map_linear, Hom.linear_apply]
      calc
        (TL).map ((T₀).map f) ≫
            (TL).map (eqToHom (rayFunctor_obj h hb hx hy lastStage F)) ≫
            eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut X(F)) ≫
            (laurentComparisonObj h hb hx hy hq hv hn F).hom ≫
            (L).map (eqToHom (forget_obj F).symm)
            = ((TL).map ((T₀).map f) ≫
                (TL).map (eqToHom (rayFunctor_obj h hb hx hy lastStage F))) ≫
              (eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut X(F)) ≫
                (laurentComparisonObj h hb hx hy hq hv hn F).hom ≫
                (L).map (eqToHom (forget_obj F).symm)) := by simp only [Category.assoc]
        _ = (TL).map (eqToHom (rayFunctor_obj h hb hx hy lastStage E)) ≫
              eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut X(E)) ≫
              (eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut X(E)).symm ≫
                (TL).map (eqToHom (rayFunctor_obj h hb hx hy lastStage E).symm ≫ (T₀).map f ≫
                  eqToHom (rayFunctor_obj h hb hx hy lastStage F)) ≫
                eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut X(F)) ≫
                (laurentComparisonObj h hb hx hy hq hv hn F).hom) ≫
              (L).map (eqToHom (forget_obj F).symm) := by
            rw [h1]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        _ = (TL).map (eqToHom (rayFunctor_obj h hb hx hy lastStage E)) ≫
              eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut X(E)) ≫
              (laurentComparisonObj h hb hx hy hq hv hn E).hom ≫
              ((L).map f.hom ≫ (L).map (eqToHom (forget_obj F).symm)) := by
            rw [hmid]
            simp only [Category.assoc]
        _ = (TL).map (eqToHom (rayFunctor_obj h hb hx hy lastStage E)) ≫
              eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut X(E)) ≫
              (laurentComparisonObj h hb hx hy hq hv hn E).hom ≫
              (L).map (eqToHom (forget_obj E).symm) ≫ (L).map ((F₀).map f) := by
            rw [← h2])

private def restrictionComparisonIso : (T₀ ⋙ G) ⋙ L ≅ F₀ ⋙ L :=
  Functor.associator T₀ G L ≪≫
    Functor.isoWhiskerLeft T₀ (RayModule.restrictionTransverseIso hq hv hn hc cut hI hi) ≪≫
    laurentComparisonIso (q := q) (hI := hI) (r := r) h hb hx hy hq hv hn

/-- The comparison with the input connection is natural on all
flag-preserving maps. The end positions are the last positions, and
the compensating negative cut restores the original infinity chart. -/
def reconstructionIso :
    (T₀ ⋙ G) ≅ forget (q := q) (hI := hI) (m := m) (a := a) (r := r) :=
  ((LaurentPresentation.fullyFaithfulRestriction q hI).whiskeringRight
    (CyclicConnection.{u, v, w} q hI m a r)).isoEquiv.symm
    (restrictionComparisonIso (q := q) (hI := hI) (r := r) h hb hx hy hq hv hn hi)

private theorem restriction_map_reconstructionIso_hom_app
    (E : CyclicConnection.{u, v, w} q hI m a r) :
    (L).map ((reconstructionIso h hb hx hy hq hv hn hi).hom.app E) =
      (restrictionComparisonIso (q := q) (hI := hI) (r := r) h hb hx hy hq hv hn hi).hom.app E := by
  have h := ((LaurentPresentation.fullyFaithfulRestriction q hI).whiskeringRight
    (CyclicConnection.{u, v, w} q hI m a r)).isoEquiv (X := T₀ ⋙ G) (Y := F₀)
    |>.apply_symm_apply
      (restrictionComparisonIso (q := q) (hI := hI) (r := r) h hb hx hy hq hv hn hi)
  exact NatTrans.congr_app (congrArg Iso.hom h) E

private theorem restriction_map_reconstructionIso_inv_app
    (E : CyclicConnection.{u, v, w} q hI m a r) :
    (L).map ((reconstructionIso h hb hx hy hq hv hn hi).inv.app E) =
      (restrictionComparisonIso (q := q) (hI := hI) (r := r) h hb hx hy hq hv hn hi).inv.app E := by
  have h := ((LaurentPresentation.fullyFaithfulRestriction q hI).whiskeringRight
    (CyclicConnection.{u, v, w} q hI m a r)).isoEquiv (X := T₀ ⋙ G) (Y := F₀)
    |>.apply_symm_apply
      (restrictionComparisonIso (q := q) (hI := hI) (r := r) h hb hx hy hq hv hn hi)
  exact NatTrans.congr_app (congrArg Iso.inv h) E

private theorem restrictionConnectionIso_hom_eqToHom
    {A B : RayModule.{u, u} o h q ρ} (hAB : A = B) :
    (L).map (eqToHom (congrArg (RayModule.connection hq hv hn hc cut hI) hAB.symm)) ≫
      (RayModule.restrictionConnectionIso hq hv hn hc cut hI A).hom ≫
      eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut A).symm ≫
      (TL).map (eqToHom hAB) ≫
      eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut B) =
      (RayModule.restrictionConnectionIso hq hv hn hc cut hI B).hom := by
  subst hAB
  simp

private theorem restrictionConnectionIso_inv_eqToHom
    {A B : RayModule.{u, u} o h q ρ} (hAB : A = B) :
    eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut B).symm ≫
      (TL).map (eqToHom hAB.symm) ≫
      eqToHom (RayModule.transverseLaurentFunctor_obj hq hv hn hc cut A) ≫
      (RayModule.restrictionConnectionIso hq hv hn hc cut hI A).inv ≫
      (L).map (eqToHom (congrArg (RayModule.connection hq hv hn hc cut hI) hAB)) =
      (RayModule.restrictionConnectionIso hq hv hn hc cut hI B).inv := by
  subst hAB
  simp

local notation "η(" E ")" =>
  Eq.trans (RayModule.transverseFunctor_obj hq hv hn hc cut hI hi (Functor.obj T₀ E))
    (congrArg (RayModule.connection hq hv hn hc cut hI)
      (rayFunctor_obj (q := q) (hI := hI) (r := r) h hb hx hy lastStage E))

/-- On torus sections the forward reconstruction comparison is the
canonical sections equivalence of the glued ray module. -/
theorem reconstructionIso_hom_app_app (E : CyclicConnection.{u, v, w} q hI m a r)
    (z : Γ(C(E).sheaf.obj, U)) :
    (eqToHom (η(E)).symm ≫ (reconstructionIso h hb hx hy hq hv hn hi).hom.app E ≫
      eqToHom (forget_obj E)).hom.hom.hom.app U z =
      RayModule.connectionSectionsEquiv hq hv hn hc cut hI X(E) z := by
  rw [← LaurentPresentation.restriction_map_linear_apply q hI, Functor.map_comp,
    Functor.map_comp, restriction_map_reconstructionIso_hom_app]
  have hcomp :
      (L).map (eqToHom (η(E)).symm) ≫
        (restrictionComparisonIso (q := q) (hI := hI) (r := r) h hb hx hy hq hv hn hi).hom.app E ≫
        (L).map (eqToHom (forget_obj E)) =
        (RayModule.restrictionConnectionIso hq hv hn hc cut hI X(E)).hom ≫
          (laurentComparisonObj h hb hx hy hq hv hn E).hom := by
    dsimp only [restrictionComparisonIso, laurentComparisonIso, Iso.trans_hom,
      NatTrans.comp_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
      NatIso.ofComponents_hom_app, Functor.whiskerLeft_app,
      Functor.mapIso_hom, eqToIso.hom]
    rw [Category.id_comp, RayModule.restrictionTransverseIso_hom_app]
    have hsplit : (L).map (eqToHom (η(E)).symm) =
        (L).map (eqToHom (congrArg (RayModule.connection hq hv hn hc cut hI)
          (rayFunctor_obj h hb hx hy lastStage E)).symm) ≫
        (L).map (eqToHom (RayModule.transverseFunctor_obj hq hv hn hc cut hI hi
          ((T₀).obj E)).symm) := by
      rw [← Functor.map_comp, eqToHom_trans]
    rw [hsplit]
    simp only [Category.assoc, ← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, ← Functor.map_comp, CategoryTheory.Functor.map_id]
    have hmid := restrictionConnectionIso_hom_eqToHom (m := m) (hI := hI) h hb hq hv hn
      (rayFunctor_obj h hb hx hy lastStage E)
    simpa only [Category.assoc] using
      congrArg (· ≫ (laurentComparisonObj h hb hx hy hq hv hn E).hom) hmid
  rw [hcomp]
  erw [LaurentPresentation.comp_linear, LinearMap.comp_apply,
    laurentComparisonObj_hom_linear_apply, RayModule.connectionSectionsEquiv_apply]

/-- On torus sections the inverse reconstruction comparison is the
inverse of the canonical sections equivalence. -/
theorem reconstructionIso_inv_app_app (E : CyclicConnection.{u, v, w} q hI m a r) (z : H(E)) :
    (eqToHom (forget_obj E).symm ≫ (reconstructionIso h hb hx hy hq hv hn hi).inv.app E ≫
      eqToHom η(E)).hom.hom.hom.app U z =
      (RayModule.connectionSectionsEquiv hq hv hn hc cut hI X(E)).symm z := by
  rw [← LaurentPresentation.restriction_map_linear_apply q hI, Functor.map_comp,
    Functor.map_comp, restriction_map_reconstructionIso_inv_app]
  have hcomp :
      (L).map (eqToHom (forget_obj E).symm) ≫
        (restrictionComparisonIso (q := q) (hI := hI) (r := r) h hb hx hy hq hv hn hi).inv.app E ≫
        (L).map (eqToHom η(E)) =
        (laurentComparisonObj h hb hx hy hq hv hn E).inv ≫
          (RayModule.restrictionConnectionIso hq hv hn hc cut hI X(E)).inv := by
    dsimp only [restrictionComparisonIso, laurentComparisonIso, Iso.trans_inv,
      NatTrans.comp_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_inv,
      NatIso.ofComponents_inv_app, Functor.whiskerLeft_app,
      Functor.mapIso_inv, eqToIso.inv]
    rw [Category.comp_id, RayModule.restrictionTransverseIso_inv_app]
    have hsplit : (L).map (eqToHom η(E)) =
        (L).map (eqToHom (RayModule.transverseFunctor_obj hq hv hn hc cut hI hi ((T₀).obj E))) ≫
        (L).map (eqToHom (congrArg (RayModule.connection hq hv hn hc cut hI)
          (rayFunctor_obj h hb hx hy lastStage E))) := by
      rw [← Functor.map_comp, eqToHom_trans]
    rw [hsplit]
    simp only [Category.assoc, ← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp]
    have hmid := restrictionConnectionIso_inv_eqToHom (m := m) (hI := hI) h hb hq hv hn
      (rayFunctor_obj h hb hx hy lastStage E)
    simpa only [Category.assoc] using
      congrArg ((laurentComparisonObj h hb hx hy hq hv hn E).inv ≫ ·) hmid
  rw [hcomp]
  erw [LaurentPresentation.comp_linear, LinearMap.comp_apply,
    laurentComparisonObj_inv_linear_apply, RayModule.connectionSectionsEquiv_symm_apply]

end Functor

end QPainleve.ToricQConnection.CyclicConnection
