/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Pullback.Basic

/-!
# Coherence of pullback for weight lines

The identity and composition comparisons of the torsor pseudofunctor
intertwine the weight comparisons with the corresponding comparisons
for pullback of modules. This can be checked at local origins over the
final base. On the common test scheme the origins differ only by the
identifications of the iterated slice categories.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open Functor.LaxMonoidal Sheaf.Torsor

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]
    (χ : WeightEvaluation G M) (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
    {U V W : Over S} (a : V ⟶ U) (b : W ⟶ V) (P : Sheaf.Torsor (G.over U)) (m : M)

local notation "P₁" => P.restrict (J.over U.left) U.iteratedSliceBackward
local notation "L" => WeightEvaluation.weightLine (χ.overScheme U) hJ hZ m P₁
local notation "P₂" => Sheaf.Torsor.restrict (J.over V.left) V.iteratedSliceBackward
  (Functor.obj (overMapPullback a) P)

-- Taking 𝒪 on the test scheme as the source removes unit comparisons there.
private def basisAt {Z : Scheme.{u}} (s : Z ⟶ U.left)
    (p : (P₁).sheaf.obj.obj (op (Over.mk s))) :
    𝟙_ Z.Modules ⟶ (pullback s).obj L :=
  ε (pullback s) ≫ ((χ.overScheme U).weightFrame hJ hZ m P₁ (Over.mk s) p).hom

private instance {Z : Scheme.{u}} (s : Z ⟶ U.left) (p : (P₁).sheaf.obj.obj (op (Over.mk s))) :
    IsIso (basisAt χ hJ hZ P m s p) := by
  unfold basisAt
  infer_instance

private theorem basisAt_congr {Z : Scheme.{u}} {s s' : Z ⟶ U.left} (h : s = s')
    {X : Over U}
    (i : U.iteratedSliceBackward.obj (Over.mk s) ⟶ X)
    (j : U.iteratedSliceBackward.obj (Over.mk s') ⟶ X) (hij : i.left.left = j.left.left)
    (p : P.sheaf.obj.obj (op X)) :
    basisAt χ hJ hZ P m s (P.sheaf.obj.map i.op p) ≫
      eqToHom (congrArg (fun r ↦ (pullback r).obj L) h) =
        basisAt χ hJ hZ P m s' (P.sheaf.obj.map j.op p) := by
  subst s'
  have e : i = j := Over.OverMorphism.ext (Over.OverMorphism.ext hij)
  rw [e, eqToHom_refl, Category.comp_id]

private theorem basisAt_transport {Q : Sheaf.Torsor (G.over U)} (f : P ⟶ Q)
    {Z : Scheme.{u}} (s : Z ⟶ U.left) (p : (P₁).sheaf.obj.obj (op (Over.mk s))) :
    basisAt χ hJ hZ P m s p ≫ (pullback s).map
      ((((χ.overScheme U).transport hJ hZ).map
        (restrictMap (J.over U.left) U.iteratedSliceBackward f)).app (.mk m)) =
      basisAt χ hJ hZ Q m s (f.hom.hom.app (op (U.iteratedSliceBackward.obj (Over.mk s))) p) := by
  unfold basisAt
  erw [Category.assoc, frame_transport_mk, restrictMap_hom_hom_app]
  rfl

private theorem basisAt_pullback {Z : Scheme.{u}} (s : Z ⟶ V.left)
    (p : (P₂).sheaf.obj.obj (op (Over.mk s))) :
    basisAt χ hJ hZ ((overMapPullback a).obj P) m s p ≫
      (pullback s).map (χ.weightPullbackIso hJ hZ a P m).hom =
      basisAt χ hJ hZ P m (s ≫ a.left) (mapOrigin a P (Over.mk s) p) ≫
        (pullbackComp s a.left).inv.app L := by
  unfold basisAt
  erw [Category.assoc, frame_weightPullbackIso]
  simp only [Over.mk_hom, Category.assoc, Functor.Monoidal.ε_η_assoc]
  rfl

private theorem unitAt_congr (t : (χ.overScheme U).EquivariantUnit m P₁)
    {Z : Scheme.{u}} {s s' : Z ⟶ U.left} (h : s = s') {X : Over U}
    (i : U.iteratedSliceBackward.obj (Over.mk s) ⟶ X)
    (j : U.iteratedSliceBackward.obj (Over.mk s') ⟶ X) (hij : i.left.left = j.left.left)
    (p : P.sheaf.obj.obj (op X)) :
    t.app (Over.mk s) (P.sheaf.obj.map i.op p) =
      t.app (Over.mk s') (P.sheaf.obj.map j.op p) := by
  subst s'
  rw [show i = j from Over.OverMorphism.ext (Over.OverMorphism.ext hij)]

section Identity

local notation "P₀" => Sheaf.Torsor.restrict (J.over U.left) U.iteratedSliceBackward
  (Functor.obj (overMapPullback (𝟙 U)) P)
local notation "τ" => NatTrans.app (Iso.hom (overMapPullbackId G U)) P

/-- Restriction of a unit along the identity uses the identity comparison of torsors. -/
theorem pullUnit_id (t : (χ.overScheme U).EquivariantUnit m P₁) :
    χ.pullUnit (𝟙 U) P m t = t.comp (restrictMap (J.over U.left) U.iteratedSliceBackward τ) := by
  apply EquivariantUnit.ext
  funext T p
  erw [pullUnit_app, EquivariantUnit.comp_app, restrictMap_hom_hom_app,
    overMapPullbackId_hom_app_hom_hom_app, mapOrigin_def]
  refine unitAt_congr χ P m t (Category.comp_id T.hom)
    ((Over.iteratedSliceBackwardNaturalityIso (𝟙 U)).inv.app T)
    ((Over.mapId U).inv.app (U.iteratedSliceBackward.obj T)) ?_ p
  rw [Over.iteratedSliceBackwardNaturalityIso_inv_app_left_left]
  rfl

private theorem basisAt_id {Z : Scheme.{u}} (s : Z ⟶ U.left)
    (p : (P₀).sheaf.obj.obj (op (Over.mk s))) :
    basisAt χ hJ hZ P m (s ≫ 𝟙 U.left) (mapOrigin (𝟙 U) P (Over.mk s) p) ≫
      eqToHom (congrArg (fun r ↦ (pullback r).obj L) (Category.comp_id s)) =
      basisAt χ hJ hZ P m s ((τ).hom.hom.app (op (U.iteratedSliceBackward.obj (Over.mk s))) p) := by
  erw [overMapPullbackId_hom_app_hom_hom_app, mapOrigin_def]
  refine basisAt_congr χ hJ hZ P m (Category.comp_id s)
    ((Over.iteratedSliceBackwardNaturalityIso (𝟙 U)).inv.app (Over.mk s))
    ((Over.mapId U).inv.app (U.iteratedSliceBackward.obj (Over.mk s))) ?_ p
  rw [Over.iteratedSliceBackwardNaturalityIso_inv_app_left_left]
  rfl

/-- Pullback over the identity induces transport along the identity comparison of torsors. -/
@[reassoc]
theorem weightPullbackIso_id :
    (χ.weightPullbackIso hJ hZ (𝟙 U) P m).hom ≫ (pullbackId U.left).hom.app L =
      (((χ.overScheme U).transport hJ hZ).map
        (restrictMap (J.over U.left) U.iteratedSliceBackward τ)).app (.mk m) := by
  refine Hom.ext_of_coversTop hJ _ _ (P₀).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  apply (cancel_epi (basisAt χ hJ hZ ((overMapPullback (𝟙 U)).obj P) m T.hom p)).mp
  rw [Functor.map_comp, ← Category.assoc, basisAt_pullback χ hJ hZ (𝟙 U) P m T.hom p]
  refine Eq.trans ?_ (basisAt_transport χ hJ hZ _ m τ T.hom p).symm
  rw [Category.assoc]
  erw [pseudofunctor_left_unitality_app T.hom]
  exact basisAt_id χ hJ hZ P m T.hom p

end Identity

section Composition

local notation "P₃" => Sheaf.Torsor.restrict (J.over W.left) W.iteratedSliceBackward
  (Functor.obj (overMapPullback (b ≫ a)) P)
local notation "ρ" => NatTrans.app (Iso.hom (overMapPullbackCompSymm G a b (b ≫ a) rfl)) P

/-- Two successive restrictions of a unit agree with restriction along the composite
after transport by the composition comparison of torsors. -/
theorem pullUnit_comp_base (t : (χ.overScheme U).EquivariantUnit m P₁) :
    (χ.pullUnit b ((overMapPullback a).obj P) m (χ.pullUnit a P m t)).comp
      (restrictMap (J.over W.left) W.iteratedSliceBackward ρ) =
        χ.pullUnit (b ≫ a) P m t := by
  apply EquivariantUnit.ext
  funext T p
  erw [EquivariantUnit.comp_app, restrictMap_hom_hom_app, pullUnit_app, pullUnit_app, pullUnit_app]
  let X := W.iteratedSliceBackward.obj T
  let c : (Over.map a).obj ((Over.map b).obj X) ⟶ (Over.map (b ≫ a)).obj X :=
    Over.homMk (𝟙 X.left) (by simp)
  let i := (Over.iteratedSliceBackwardNaturalityIso a).inv.app (Over.mk (T.hom ≫ b.left))
  let j := (Over.iteratedSliceBackwardNaturalityIso b).inv.app T
  let k := (Over.iteratedSliceBackwardNaturalityIso (b ≫ a)).inv.app T
  have he : (i ≫ (Over.map a).map j ≫ c).left.left = k.left.left := by
    simp [i, j, k, c]
    rfl
  have h := unitAt_congr χ P m t (Category.assoc T.hom b.left a.left)
    (i ≫ (Over.map a).map j ≫ c) k he p
  simp only [op_comp, Functor.map_comp] at h
  erw [overMapPullbackCompSymm_hom_app_hom_hom_app, mapOrigin_def, mapOrigin_def,
    mapOrigin_def]
  exact h

private theorem basisAt_comp {Z : Scheme.{u}} (s : Z ⟶ W.left)
    (p : (P₃).sheaf.obj.obj (op (Over.mk s))) :
    basisAt χ hJ hZ P m ((s ≫ b.left) ≫ a.left)
        (mapOrigin a P (Over.mk (s ≫ b.left))
          (mapOrigin b ((overMapPullback a).obj P) (Over.mk s)
            ((ρ).hom.hom.app (op (W.iteratedSliceBackward.obj (Over.mk s))) p))) ≫
      eqToHom (congrArg (fun r ↦ (pullback r).obj L) (Category.assoc s b.left a.left)) =
      basisAt χ hJ hZ P m (s ≫ b.left ≫ a.left) (mapOrigin (b ≫ a) P (Over.mk s) p) := by
  let X := W.iteratedSliceBackward.obj (Over.mk s)
  let c : (Over.map a).obj ((Over.map b).obj X) ⟶ (Over.map (b ≫ a)).obj X :=
    Over.homMk (𝟙 X.left) (by simp)
  let i := (Over.iteratedSliceBackwardNaturalityIso a).inv.app (Over.mk (s ≫ b.left))
  let j := (Over.iteratedSliceBackwardNaturalityIso b).inv.app (Over.mk s)
  let k := (Over.iteratedSliceBackwardNaturalityIso (b ≫ a)).inv.app (Over.mk s)
  have he : (i ≫ (Over.map a).map j ≫ c).left.left = k.left.left := by
    simp [i, j, k, c]
    rfl
  have h := basisAt_congr χ hJ hZ P m (Category.assoc s b.left a.left)
    (i ≫ (Over.map a).map j ≫ c) k he p
  simp only [op_comp, Functor.map_comp] at h
  erw [overMapPullbackCompSymm_hom_app_hom_hom_app, mapOrigin_def, mapOrigin_def,
    mapOrigin_def]
  exact h

private theorem pullback_step {A B C D : Scheme.{u}} (s : A ⟶ B) (g : B ⟶ C)
    (f : C ⟶ D) (N : D.Modules) {R Q : B.Modules} {K : C.Modules}
    {t : R ⟶ Q} {u : Q ⟶ (pullback g).obj K} {v : K ⟶ (pullback f).obj N}
    {r : 𝟙_ A.Modules ⟶ (pullback s).obj R} {q : 𝟙_ A.Modules ⟶ (pullback s).obj Q}
    {k : 𝟙_ A.Modules ⟶ (pullback (s ≫ g)).obj K}
    {l : 𝟙_ A.Modules ⟶ (pullback ((s ≫ g) ≫ f)).obj N}
    {l' : 𝟙_ A.Modules ⟶ (pullback (s ≫ g ≫ f)).obj N}
    (ht : r ≫ (pullback s).map t = q)
    (hu : q ≫ (pullback s).map u = k ≫ (pullbackComp s g).inv.app K)
    (hv : k ≫ (pullback (s ≫ g)).map v = l ≫ (pullbackComp (s ≫ g) f).inv.app N)
    (hl : l ≫ eqToHom (congrArg (fun z ↦ (pullback z).obj N) (Category.assoc s g f)) = l') :
    r ≫ (pullback s).map (t ≫ u ≫ (pullback g).map v ≫ (pullbackComp g f).hom.app N) =
      l' ≫ (pullbackComp s (g ≫ f)).inv.app N := by
  simp only [Functor.map_comp]
  rw [← Category.assoc, ht, ← Category.assoc, hu, Category.assoc]
  erw [← (pullbackComp s g).inv.naturality_assoc v,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app]
  rw [← Category.assoc, hv, Category.assoc, Iso.inv_hom_id_app_assoc, ← Category.assoc, hl]

/-- Comparison for a composite agrees with transport to the iterated pullback of
the torsor followed by the two individual weight comparisons. -/
@[reassoc]
theorem weightPullbackIso_comp :
    (((χ.overScheme W).transport hJ hZ).map
      (restrictMap (J.over W.left) W.iteratedSliceBackward ρ)).app (.mk m) ≫
    (χ.weightPullbackIso hJ hZ b ((overMapPullback a).obj P) m).hom ≫
    (pullback b.left).map (χ.weightPullbackIso hJ hZ a P m).hom ≫
    (pullbackComp b.left a.left).hom.app L =
      (χ.weightPullbackIso hJ hZ (b ≫ a) P m).hom := by
  refine Hom.ext_of_coversTop hJ _ _ (P₃).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  apply (cancel_epi (basisAt χ hJ hZ ((overMapPullback (b ≫ a)).obj P) m T.hom p)).mp
  refine Eq.trans ?_ (basisAt_pullback χ hJ hZ (b ≫ a) P m T.hom p).symm
  let q := (ρ).hom.hom.app (op (W.iteratedSliceBackward.obj (Over.mk T.hom))) p
  exact pullback_step T.hom b.left a.left L
    (basisAt_transport χ hJ hZ _ m ρ T.hom p)
    (basisAt_pullback χ hJ hZ b ((overMapPullback a).obj P) m T.hom q)
    (basisAt_pullback χ hJ hZ a P m (T.hom ≫ b.left)
      (mapOrigin b ((overMapPullback a).obj P) (Over.mk T.hom) q))
    (basisAt_comp χ hJ hZ a b P m T.hom p)

/-- The composite comparison when the composite base arrow is specified by an equality. -/
@[reassoc]
theorem weightPullbackIso_comp' (c : W ⟶ U) (w : b ≫ a = c) :
    (((χ.overScheme W).transport hJ hZ).map
      (restrictMap (J.over W.left) W.iteratedSliceBackward
        ((overMapPullbackCompSymm G a b c w).hom.app P))).app (.mk m) ≫
    (χ.weightPullbackIso hJ hZ b ((overMapPullback a).obj P) m).hom ≫
    (pullback b.left).map (χ.weightPullbackIso hJ hZ a P m).hom ≫
    (pullbackComp b.left a.left).hom.app L ≫
    (pullbackCongr (congrArg Over.Hom.left w)).hom.app L =
      (χ.weightPullbackIso hJ hZ c P m).hom := by
  subst c
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  exact χ.weightPullbackIso_comp hJ hZ a b P m

end Composition

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
