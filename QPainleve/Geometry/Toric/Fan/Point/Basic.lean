/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import QPainleve.Geometry.Toric.BaseChange.Point.Basic
public import QPainleve.Geometry.Toric.Fan.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over
public import TauCeti.Geometry.Toric.Analytic.Cone.Orbit.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.AlgebraicGeometry.IdealSheaf.ClosedImmersion

/-!
# Distinguished points of fan schemes

The distinguished complex point of a cone defines a scheme morphism into the fan scheme.
Its membership in the open cone charts follows from Tau Ceti's localization of a face
chart at a monomial. The point is a section of the structure morphism to `Spec ℂ`
and is a closed immersion with reduced image.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Toric

/-- The complex distinguished point agrees with face evaluation after changing exponent notation. -/
@[simp]
theorem distinguishedPoint_comp_toMultiplicativeAlgEquiv
    {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (F : σ.Face) :
    (distinguishedPoint hi F).comp
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hi σ)).toAlgHom =
      facePointAlgebraHom hi F ℂ := by
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AddMonoidAlgebra.toMultiplicativeAlgEquiv_single, distinguishedPoint_apply_single,
      facePointAlgebraHom_single]
  · exact Subsingleton.elim _ _

/-- The distinguished point of a cone kills monomials positive on one of its rays. -/
theorem distinguishedPoint_top_single_eq_zero_of_pos
    {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {σ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) (r : ToricRay σ)
    (m : dualSemigroup hi σ)
    (hm : 0 < (m : N →+ ℤ) (primitiveGenerator hi hσ r)) :
    distinguishedPoint hi (⊤ : σ.Face) (MonoidAlgebra.single (ofAdd m) 1) = 0 := by
  simpa only [← distinguishedPoint_comp_toMultiplicativeAlgEquiv hi (⊤ : σ.Face),
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]
    using facePointAlgebraHom_top_single_eq_zero_of_pos ℂ hi hσ r m 1 hm

end TauCeti.Toric

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

/-- The rational point of a fan scheme given by the distinguished point of a cone in its
affine chart. -/
def distinguishedPointHom (σ : Φ.cones) : Spec (.of ℂ) ⟶ Φ.algebraicRealization :=
  Spec.map (CommRingCat.ofHom (distinguishedPoint Φ.lattice (⊤ : σ.val.Face)).toRingHom) ≫
    Φ.affineToricChartι σ

/-- The distinguished point is the composite of its affine point with the cone chart. -/
theorem distinguishedPointHom_def (σ : Φ.cones) :
    Φ.distinguishedPointHom σ =
      Spec.map (CommRingCat.ofHom (distinguishedPoint Φ.lattice (⊤ : σ.val.Face)).toRingHom) ≫
        Φ.affineToricChartι σ := (rfl)

/-- Face evaluation gives the same distinguished section under the comparison
isomorphism of the two fan realizations. -/
@[reassoc]
theorem distinguishedPointHom_comp_finiteFanSchemeComplexIso_inv (σ : Φ.cones) :
    Φ.distinguishedPointHom σ ≫ Φ.finiteFanSchemeComplexIso.inv =
      Φ.distinguishedSection (R := ℂ) σ := by
  have h := congrArg AlgHom.toRingHom
    (distinguishedPoint_comp_toMultiplicativeAlgEquiv Φ.lattice (⊤ : σ.val.Face))
  rw [Φ.distinguishedPointHom_def, Category.assoc,
    Φ.affineToricChartι_finiteFanSchemeComplexIso_inv, ← Category.assoc,
    affineToricSchemeIsoAddMonoidAlgebraSpec_hom_left, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, Φ.distinguishedSection_def]
  exact congrArg (fun f : affineChartRing ℂ Φ.lattice σ.val →+* ℂ ↦
    Spec.map (CommRingCat.ofHom f) ≫ Φ.affineChartι ℂ σ) h

/-- The comparison takes the native distinguished section to the distinguished point. -/
theorem distinguishedSection_comp_finiteFanSchemeComplexIso_hom (σ : Φ.cones) :
    Φ.distinguishedSection (R := ℂ) σ ≫ Φ.finiteFanSchemeComplexIso.hom =
      Φ.distinguishedPointHom σ := by
  rw [← Φ.distinguishedPointHom_comp_finiteFanSchemeComplexIso_inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The comparison isomorphism sends the distinguished closed point of a cone chart
to the corresponding point of the complex realization. -/
theorem finiteFanSchemeComplexIso_hom_distinguishedSection (σ : Φ.cones) :
    Φ.finiteFanSchemeComplexIso.hom
        (Φ.distinguishedSection (R := ℂ) σ (IsLocalRing.closedPoint ℂ)) =
      Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ) := by
  change (Φ.distinguishedSection (R := ℂ) σ ≫ Φ.finiteFanSchemeComplexIso.hom)
    (IsLocalRing.closedPoint ℂ) = _
  rw [Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom]

/-- The comparison isomorphism pulls the distinguished point ideal back to the
ideal of the distinguished section. -/
theorem comap_ker_distinguishedPointHom (σ : Φ.cones) :
    (Φ.distinguishedPointHom σ).ker.comap Φ.finiteFanSchemeComplexIso.hom =
      (Φ.distinguishedSection (R := ℂ) σ).ker := by
  rw [← Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom,
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion]

/-- The distinguished point attached to `σ` belongs to the chart of `τ` exactly when
`σ` is a face of `τ`. -/
theorem distinguishedPointHom_mem_range_affineToricChartι_iff (σ τ : Φ.cones)
    (x : Spec (.of ℂ)) :
    Φ.distinguishedPointHom σ x ∈ Set.range (Φ.affineToricChartι τ) ↔ σ ≤ τ := by
  let e := Φ.finiteFanSchemeComplexIso
  have hchart : e.hom '' Set.range (Φ.affineChartι ℂ τ) =
      Set.range (Φ.affineToricChartι τ) := by
    rw [← Set.range_comp]
    change Set.range (Φ.affineChartι ℂ τ ≫ e.hom) = _
    rw [Φ.affineChartι_finiteFanSchemeComplexIso_hom]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp,
      (affineToricSchemeIsoAddMonoidAlgebraSpec Φ.lattice τ).inv.left.surjective.range_comp]
  rw [← Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom, Scheme.Hom.comp_apply,
    ← hchart, e.hom.isOpenEmbedding.injective.mem_set_image]
  exact Φ.distinguishedSection_mem_range_affineChartι_iff σ τ x

/-- The distinguished point is a section of the toric structure morphism. -/
@[simp]
theorem distinguishedPointHom_comp_algebraicRealizationStructureMap (σ : Φ.cones) :
    Φ.distinguishedPointHom σ ≫ Φ.algebraicRealizationStructureMap = 𝟙 _ := by
  rw [← Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom, Category.assoc,
    Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap,
    Φ.distinguishedSection_comp_finiteFanSchemeToSpec]

/-- The distinguished point of a cone is a closed subscheme with residue field `ℂ`. -/
theorem isClosedImmersion_distinguishedPointHom (σ : Φ.cones) :
    IsClosedImmersion (Φ.distinguishedPointHom σ) := by
  rw [← Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom]
  infer_instance

/-- The distinguished point of a cone is closed. -/
theorem isClosed_singleton_distinguishedPoint (σ : Φ.cones) :
    IsClosed ({Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ)} :
      Set Φ.algebraicRealization) := by
  rw [← Φ.finiteFanSchemeComplexIso_hom_distinguishedSection, ← Set.image_singleton]
  exact Φ.finiteFanSchemeComplexIso.hom.isClosedEmbedding.isClosedMap _
    (Φ.isClosed_singleton_distinguishedSection ℂ σ)

/-- The closed immersion of a cone's distinguished point cuts out its reduced vanishing ideal. -/
theorem ker_distinguishedPointHom_eq_vanishingIdeal (σ : Φ.cones) :
    let _ := Φ.isClosedImmersion_distinguishedPointHom σ
    (Φ.distinguishedPointHom σ).ker =
      vanishingIdeal ⟨_, (Φ.distinguishedPointHom σ).isClosedEmbedding.isClosed_range⟩ := by
  dsimp only
  let p := Φ.distinguishedPointHom σ
  have := Φ.isClosedImmersion_distinguishedPointHom σ
  have hs : (p.ker.support : Set Φ.algebraicRealization) = Set.range p :=
    p.support_ker.trans p.isClosedEmbedding.isClosed_range.closure_eq
  have he : p.ker.support = ⟨_, p.isClosedEmbedding.isClosed_range⟩ :=
    SetLike.coe_injective hs
  rw [← he]
  exact p.ker_eq_vanishingIdeal_support

end TauCeti.Toric.Fan

namespace TauCeti.Toric.FanHom

variable {N N' V V' : Type} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'}

/-- A toric morphism sends the distinguished point of a source cone to that of
a target cone if the image of the source cone spans the same subspace. -/
@[reassoc]
theorem distinguishedPointHom_comp_algebraicMap_of_span_eq (f : FanHom Φ Ψ)
    (σ : Φ.cones) (τ : Ψ.cones) (hm : Set.MapsTo f.realMap σ.val τ.val)
    (hspan : Submodule.span ℝ (f.realMap '' (σ.val : Set V)) =
      Submodule.span ℝ (τ.val : Set V')) :
    Φ.distinguishedPointHom σ ≫ f.algebraicMap = Ψ.distinguishedPointHom τ := by
  rw [← Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom,
    ← Ψ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom,
    f.algebraicMap_eq_finiteFanSchemeHom,
    Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, f.distinguishedSection_comp_finiteFanSchemeHom_of_span_eq ℂ σ τ hm hspan]

end TauCeti.Toric.FanHom

namespace TauCeti.Toric.FanEquiv

variable {N N' V V' : Type} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'} (e : FanEquiv Φ Ψ)

/-- The scheme map of a fan equivalence sends the distinguished point of a cone
to the distinguished point of the image cone. -/
@[reassoc (attr := simp)]
theorem distinguishedPointHom_comp_algebraicMap (σ : Φ.cones) :
    Φ.distinguishedPointHom σ ≫ e.toFanHom.algebraicMap =
      Ψ.distinguishedPointHom (e.coneEquiv σ) := by
  rw [← Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom,
    ← Ψ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom,
    e.toFanHom.algebraicMap_eq_finiteFanSchemeHom, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, e.distinguishedSection_comp_finiteFanSchemeHom ℂ]

end TauCeti.Toric.FanEquiv
