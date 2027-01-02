/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Descent
public import QPainleve.RingTheory.Flat.ModuleDescent.Submodule
import QPainleve.Algebra.Module.Submodule.Directed.Basic
import QPainleve.Algebra.MonoidAlgebra.Twisted.Descent
import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Descent
import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Transport
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Descent
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Descent

/-! # Effective descent of ordered ray modules

A coaction on the ambient module is effective precisely when it commutes
with the monomial operators and preserves the flag stages. This recovers
the action of the entire torus. Neither an integral row nor a witness
to the cut condition has to be supplied downstairs.
-/

public section

open CategoryTheory Module Submodule TauCeti TensorProduct
open TwistedMonoidAlgebra (of)

namespace QPainleve.IntegralTorus.FlaggedRayModule

universe u w s

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    {r : ι → ℕ} {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    [Finite ι] {S : Type s} [CommRing S] [Algebra R S]

variable (X : FlaggedRayModule.{s, max s w} o h (Units.map (algebraMap R S : R →* S) q)
      v (fun i j ↦ algebraMap R S (t i j)) d)
    [Module R X.underlying.carrier] [IsScalarTower R S X.underlying.carrier]
    (D : ModuleDescent R S X.underlying.carrier)

variable [Module.FaithfullyFlat R S]

/-- Recover the representation, rows, flags and a good cut simultaneously.
The comparison with the given object respects the specified coaction. -/
theorem exists_iso_baseChange_iff :
    (∃ (Y : FlaggedRayModule.{u, max s w} o h q v t d) (e : Y.baseChange S ≅ X),
      (ModuleDescent.baseChange R S Y.underlying.carrier).CompatibleHom D e.hom.val.linear) ↔
      (∀ g, D.CompatibleHom D (X.underlying.action (of g))) ∧
      ∀ i n j, D.Stable (X.stage i n j) := by
  constructor
  · rintro ⟨Y, e, he⟩
    have hiso : IsIso e.hom.val := forget.map_isIso e.hom
    obtain ⟨hb, hp⟩ := (RayModule.isIso_iff _).mp hiso
    constructor
    · intro g
      refine he.of_comp_surjective hb.2 ?_
      have hsc : (e.hom.val.linear : S ⊗[R] Y.underlying.carrier →ₗ[S] X.underlying.carrier) ∘ₗ
          (Y.underlying.action (of g)).baseChange S =
          X.underlying.action (of g) ∘ₗ e.hom.val.linear :=
        LinearMap.ext fun x ↦ by
          simp only [← baseChangeAction_of, ← baseChange_action]
          exact e.hom.val.intertwine (of g) x
      exact hsc ▸ he.comp (ModuleDescent.compatibleHom_baseChange S _)
    · intro i n j
      rw [← map_stage_eq_of_map_step_eq e.hom.val (hp i n)
        ((mem_homSpace_iff _).mp e.hom.property i n j), baseChange_stage]
      exact he.stable_map (ModuleDescent.stable_baseChange S (Y.stage i n j))
  rintro ⟨ha, hs⟩
  let α : OrientedTorus o h q →ₐ[R] Module.End R D.descended :=
    TwistedMonoidAlgebra.descendedAction (algebraMap_orientedFactor o h q S) D
      X.underlying.action ha
  have he (z) : Function.Semiconj D.baseChangeEquiv (baseChangeAction α S z)
      (X.underlying.action z) := by
    rw [baseChangeAction_def]
    exact TwistedMonoidAlgebra.semiconj_baseChangeEquiv_descendedAction
      (algebraMap_orientedFactor o h q S) D X.underlying.action ha z
  let P i n := ((X.underlying.step i n).restrictScalars R).submoduleOf D.descended
  let C i n j := ((X.stage i n j).restrictScalars R).submoduleOf D.descended
  have hp (i n) : (P i n).baseChange S =
      (X.underlying.step i n).comap D.baseChangeEquiv.toLinearMap := by
    have hstep : D.Stable (X.underlying.step i n) := by
      rw [← ((X.flag i).flag n).last]
      exact hs i n _
    exact hstep.baseChange_contract
  have hc (i n j) : (C i n j).baseChange S =
      (X.stage i n j).comap D.baseChangeEquiv.toLinearMap := (hs i n j).baseChange_contract
  have H (i) : IsRayScalarFlag α (v i) (P i) (t i) (d i) (C i) := by
    apply (isRayScalarFlag_baseChange_iff S).mp
    simp only [hp, hc]
    exact (X.flag i).comap D.baseChangeEquiv he
  have hex (i) : ⨆ n, P i n = ⊤ := by
    apply Submodule.baseChange_injective (A := S)
    rw [baseChange_iSup, baseChange_top]
    simp only [hp]
    rw [← comap_iSup_of_directed _ (X.underlying.antitone i).directed_le,
      X.underlying.exhaustive, comap_top]
  let Y : FlaggedRayModule.{u, max s w} o h q v t d :=
    ofRows (ModuleCat.of R D.descended) α P C H hex (by
      obtain ⟨c, hsurj, hf, hproj⟩ := X.underlying.exists_cut
      refine ⟨c, ?_⟩
      rw [intersectionStep_def] at hf hproj ⊢
      rw [filtrationDiagonal_def] at hsurj ⊢
      exact ⟨(surjective_pi_mkQ_iff_of_baseChange
        (by rw [LinearMap.range_eq_top.mpr D.baseChangeEquiv.surjective, top_sup_eq])
        (fun i ↦ hp i (c i))).mpr hsurj,
        finite_projective_iInf_of_baseChange D.baseChangeEquiv (fun i ↦ hp i (c i))⟩)
  let f : Y.baseChange S ⟶ X := ⟨{
    linear := D.baseChangeEquiv.toLinearMap
    intertwine := he
    mapsTo := fun i n ↦ le_of_eq (hp i n) },
    (mem_homSpace_iff _).mpr fun i n j ↦ le_of_eq (hc i n j)⟩
  have : IsIso (forget.map f) := by
    change IsIso f.val
    refine (RayModule.isIso_iff _).mpr ⟨D.baseChangeEquiv.bijective, fun i n ↦ ?_⟩
    rw [baseChange_step, ofRows_step]
    erw [hp]
    exact map_comap_eq_of_surjective D.baseChangeEquiv.surjective _
  have := isIso_of_reflects_iso f forget
  exact ⟨Y, asIso f, D.compatibleHom_baseChangeEquiv⟩

/-- For primitive rays, only one degree of each step sequence and one
degree per intermediate position need be checked. The degrees can be
chosen independently, and the criterion includes empty flags. -/
theorem exists_iso_baseChange_iff_of_primitive (hv : ∀ i, IsPrimitive (v i)) :
    (∃ (Y : FlaggedRayModule.{u, max s w} o h q v t d) (e : Y.baseChange S ≅ X),
      (ModuleDescent.baseChange R S Y.underlying.carrier).CompatibleHom D e.hom.val.linear) ↔
      (∀ g, D.CompatibleHom D (X.underlying.action (of g))) ∧
      (∀ i, ∃ n, D.Stable (X.underlying.step i n)) ∧
      ∀ i j, j ≠ 0 → j ≠ Fin.last (r i) → ∃ n, D.Stable (X.stage i n j) := by
  rw [exists_iso_baseChange_iff]
  apply and_congr_right
  intro ha
  constructor
  · intro hs
    refine ⟨fun i ↦ ⟨0, ?_⟩, fun i j _ _ ↦ ⟨0, hs i 0 j⟩⟩
    rw [← ((X.flag i).flag 0).last]
    exact hs i 0 _
  rintro ⟨hp, hc⟩ i n j
  exact (X.flag i).stable_of_exists_of_stable_row (hv i) (fun _ ↦ ha _) (hp i) (hc i) n j

local notation "B" => baseChangeFunctor (o := o) (h := h) (q := q) (v := v) (t := t) (d := d) S

variable {X D}

/-- Two realizations of the same descent datum are related by a unique
isomorphism commuting with the specified comparisons. -/
theorem existsUnique_iso_of_compatibleHom {Y Z : FlaggedRayModule.{u, w} o h q v t d}
    (e : Y.baseChange S ≅ X) (f : Z.baseChange S ≅ X)
    (he : (ModuleDescent.baseChange R S Y.underlying.carrier).CompatibleHom D e.hom.val.linear)
    (hf : (ModuleDescent.baseChange R S Z.underlying.carrier).CompatibleHom D f.hom.val.linear) :
    ∃! a : Y ≅ Z, (B).map a.hom ≫ f.hom = e.hom := by
  let l : S ⊗[R] Z.underlying.carrier ≃ₗ[S] X.underlying.carrier :=
    LinearEquiv.ofLinearMap f.hom.val.linear f.inv.val.linear
      (by simpa only [comp_val, RayModule.comp_linear, id_val, RayModule.id_linear] using!
        congrArg (fun u : X ⟶ X ↦ u.val.linear) f.inv_hom_id)
      (by simpa only [comp_val, RayModule.comp_linear, id_val, RayModule.id_linear] using!
        congrArg (fun u : Z.baseChange S ⟶ Z.baseChange S ↦ u.val.linear) f.hom_inv_id)
  have hi := ModuleDescent.CompatibleHom.symm (e := l) hf
  have h : ∃! a : Y ≅ Z, (B).mapIso a = e ≪≫ f.symm := by
    apply (existsUnique_mapIso_eq_iff S _).mpr
    rw [Iso.trans_hom, comp_val, RayModule.comp_linear]
    exact hi.comp he
  refine (existsUnique_congr fun a ↦ ?_).mp h
  exact Iff.trans ⟨fun ha ↦ congrArg Iso.hom ha, fun ha ↦ Iso.ext ha⟩ f.eq_comp_inv

end QPainleve.IntegralTorus.FlaggedRayModule
