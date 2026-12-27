/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.DenseOpen
public import QPainleve.AlgebraicGeometry.Blowup.Tower.IsoLocus.Basic
public import QPainleve.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import QPainleve.Geometry.Toric.BaseChange.DenseTorus
public import QPainleve.Geometry.Toric.BaseChange.Subfan

/-!
# Torus markings on toric blowup towers

Lift the zero-cone chart through all blowups supported off it. The resulting torus
is schematically dense over any coefficient ring, even after composing with a
scheme-theoretically dominant contraction. A comparison over a fan subdivision
automatically preserves the marking. Thus comparison maps between separated
models are unique and satisfy the cocycle condition whenever they exist.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.BlowupTower

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} [Nonempty Φ.cones] [Nonempty Ψ.cones]
  {Y Z : Scheme.{u}} {m n : ℕ}

local notation "T" => Spec (CommRingCat.of (affineChartRing R Φ.lattice (⊥ : PointedCone ℝ V)))
variable (P : BlowupTower (Φ.finiteFanScheme R) n Y)
  (hp : Disjoint (Set.range (Φ.zeroConeChartι R)) P.projectedCenterSupports)

/-- The marked torus inclusion on the top of a toric blowup tower whose centers
lie off the torus. Its domain uses the same character lattice as the initial fan. -/
def liftedTorusι : T ⟶ Y :=
  P.toBase.liftOfRangeSubsetIsoLocus (Φ.zeroConeChartι R) (P.subset_isoLocus_toBase hp)

/-- The original torus chart is recovered under projection. -/
@[reassoc (attr := simp)]
theorem liftedTorusι_toBase : liftedTorusι R P hp ≫ P.toBase = (Φ.zeroConeChartι R) :=
  P.toBase.liftOfRangeSubsetIsoLocus_comp _ _

/-- The marking is uniquely determined by its projection to the fan scheme. -/
theorem eq_liftedTorusι (j : T ⟶ Y) (hj : j ≫ P.toBase = Φ.zeroConeChartι R) :
    j = liftedTorusι R P hp :=
  P.toBase.eq_liftOfRangeSubsetIsoLocus _ _ hj

/-- For the empty tower the marking is the original chart. -/
@[simp]
theorem liftedTorusι_nil
    (h : Disjoint (Set.range (Φ.zeroConeChartι R))
      (BlowupTower.nil (X := Φ.finiteFanScheme R)).projectedCenterSupports) :
    liftedTorusι R .nil h = Φ.zeroConeChartι R := by
  simpa only [toBase_nil, Category.comp_id] using liftedTorusι_toBase R .nil h

/-- Projecting through the last blowup recovers the marking at the preceding stage. -/
@[reassoc (attr := simp)]
theorem liftedTorusι_snoc_blowupToBase (I : Y.IdealSheafData)
    (h : Disjoint (Set.range (Φ.zeroConeChartι R)) (P.snoc I).projectedCenterSupports) :
    liftedTorusι R (P.snoc I) h ≫ I.blowupToBase =
      liftedTorusι R P (h.mono_right (by
        rw [projectedCenterSupports_snoc]
        exact Set.subset_union_left)) := by
  apply eq_liftedTorusι
  rw [Category.assoc, ← toBase_snoc, liftedTorusι_toBase]

instance isOpenImmersion_liftedTorusι : IsOpenImmersion (liftedTorusι R P hp) := by
  unfold liftedTorusι
  infer_instance

instance quasiCompact_liftedTorusι : QuasiCompact (liftedTorusι R P hp) := by
  have : QuasiCompact (liftedTorusι R P hp ≫ P.toBase) := by
    rw [liftedTorusι_toBase]
    infer_instance
  exact QuasiCompact.of_comp _ P.toBase

instance isSchemeTheoreticallyDominant_liftedTorusι :
    IsSchemeTheoreticallyDominant (liftedTorusι R P hp) := by
  have : QuasiCompact (liftedTorusι R P hp ≫ P.toBase) := by
    rw [liftedTorusι_toBase]
    infer_instance
  have : IsSchemeTheoreticallyDominant (liftedTorusι R P hp ≫ P.toBase) := by
    rw [liftedTorusι_toBase]
    infer_instance
  exact P.isSchemeTheoreticallyDominant_of_comp_toBase _

variable (Q : BlowupTower (Ψ.finiteFanScheme R) m Z)
  (hq : Disjoint (Set.range (Ψ.zeroConeChartι R)) Q.projectedCenterSupports)

/-- Every comparison of the towers over a subdivision respects the marked torus,
even over a nonreduced base. -/
@[reassoc]
theorem IsSubdivision.liftedTorusι_comp (h : Φ.IsSubdivision Ψ)
    (f : Y ⟶ Z) (hf : f ≫ Q.toBase = P.toBase ≫ h.toFanHom.finiteFanSchemeHom R) :
    liftedTorusι R P hp ≫ f = liftedTorusι R Q hq := by
  apply eq_liftedTorusι
  rw [Category.assoc, hf, liftedTorusι_toBase_assoc]
  obtain ⟨σ⟩ := ‹Nonempty Φ.cones›
  obtain ⟨τ⟩ := ‹Nonempty Ψ.cones›
  rw [Φ.zeroConeChartι_def R (Φ.bot_mem σ.property), Ψ.zeroConeChartι_def R (Ψ.bot_mem τ.property)]
  exact h.affineChartι_comp_finiteFanSchemeHom R _ _

/-- Two maps from a contracted tower to a separated relative scheme are equal
as soon as they have the same base map and the same restriction to the torus.
A contraction need only be schematically dominant here. -/
theorem hom_ext_of_liftedTorusι {W S : Scheme.{u}} (p : Y ⟶ W) [IsSchemeTheoreticallyDominant p]
    (s : Z ⟶ S) [IsSeparated s] {f g : W ⟶ Z} (h : f ≫ s = g ≫ s)
    (hmark : liftedTorusι R P hp ≫ p ≫ f = liftedTorusι R P hp ≫ p ≫ g) : f = g := by
  exact TauCeti.ext_of_isSchemeTheoreticallyDominant (liftedTorusι R P hp ≫ p) s h
    (by simpa only [Category.assoc] using hmark)

variable {Ω : Fan i} [Nonempty Ω.cones] {C : Scheme.{u}} {a : ℕ}
    (L : BlowupTower (Ω.finiteFanScheme R) a C)
    (hl : Disjoint (Set.range (Ω.zeroConeChartι R)) L.projectedCenterSupports)

include hl in
/-- A morphism of contracted surfaces obtained by descent from a common
marked subdivision preserves the torus. The hypotheses are equations on the fan
projections and internal models. -/
theorem liftedTorusι_comp_of_commonSubdivision {W W' : Scheme.{u}}
    (h : Ω.IsSubdivision Φ) (k : Ω.IsSubdivision Ψ)
    (p : Y ⟶ W) (q : Z ⟶ W') (f : W ⟶ W')
    (g : C ⟶ Y) (hg : g ≫ P.toBase = L.toBase ≫ h.toFanHom.finiteFanSchemeHom R)
    (r : C ⟶ Z) (hr : r ≫ Q.toBase = L.toBase ≫ k.toFanHom.finiteFanSchemeHom R)
    (hf : g ≫ p ≫ f = r ≫ q) :
    liftedTorusι R P hp ≫ p ≫ f = liftedTorusι R Q hq ≫ q := by
  rw [← h.liftedTorusι_comp R L hl P hp g hg, ← k.liftedTorusι_comp R L hl Q hq r hr,
    Category.assoc, hf, Category.assoc]

/-- Comparison maps on separated marked contractions that preserve the torus
in both directions are inverse, including over a nilpotent thickening.
Both directions matter. Take the source to be a toric surface over a field
and the target the base point, with the structure map and a rational point
as the two comparison maps. The forward marking equation is automatic, but
the structure map is not invertible. -/
theorem isIso_of_liftedTorusι_comparisons {W W' S : Scheme.{u}}
    (p : Y ⟶ W) [IsSchemeTheoreticallyDominant p]
    (q : Z ⟶ W') [IsSchemeTheoreticallyDominant q]
    (s : W ⟶ S) (t : W' ⟶ S) [IsSeparated s] [IsSeparated t]
    (f : W ⟶ W') (g : W' ⟶ W) (hf : f ≫ t = s) (hg : g ≫ s = t)
    (h₁ : liftedTorusι R P hp ≫ p ≫ f = liftedTorusι R Q hq ≫ q)
    (h₂ : liftedTorusι R Q hq ≫ q ≫ g = liftedTorusι R P hp ≫ p) :
    IsIso f := by
  exact isIso_of_isSchemeTheoreticallyDominant_comparisons
    (liftedTorusι R P hp ≫ p) (liftedTorusι R Q hq ≫ q) s t f g hf hg
    (by rw [Category.assoc, h₁]) (by rw [Category.assoc, h₂])

end TauCeti.Toric.Fan
