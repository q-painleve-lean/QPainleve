/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import QPainleve.Geometry.Toric.BaseChange.Point
public import QPainleve.Geometry.Toric.Fan.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over
public import TauCeti.Geometry.Toric.Analytic.Cone.Orbit.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField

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

private theorem notMem_range_faceAffineToricSchemeMap_distinguishedPoint
    {σ τ : PointedCone ℝ V} (hσ : IsToricCone i σ) (h : τ.IsFaceOf σ) (hne : τ ≠ σ)
    (x : Spec (.of ℂ)) :
    Spec.map (CommRingCat.ofHom (distinguishedPoint Φ.lattice (⊤ : σ.Face)).toRingHom) x ∉
      Set.range (faceAffineToricSchemeMap Φ.lattice h) := by
  obtain ⟨m, hm, he⟩ := hσ.rational.exists_mem_dualSemigroup_inf_ker_eq Φ.lattice h
  have hmem : ¬ ∀ y, y ∈ (⊤ : σ.Face) → Φ.lattice.realCharacter m y = 0 := by
    intro han
    apply hne
    rw [← he]
    exact inf_eq_left.mpr fun y hy ↦ LinearMap.mem_ker.mpr (han y hy)
  -- The face chart inverts a character that vanishes at the distinguished point.
  have heval := distinguishedPoint_apply_single Φ.lattice (⊤ : σ.Face) ⟨m, hm⟩
  simp only [hmem, ite_false] at heval
  subst τ
  rw [range_faceAffineToricSchemeMap Φ.lattice hσ.fg ⟨m, hm⟩]
  intro hx
  have hy := (PrimeSpectrum.mem_basicOpen _ _).mp hx
  apply hy
  rw [Spec.map_apply]
  -- The comap on prime ideals uses the evaluation of the inverted monomial.
  change distinguishedPoint Φ.lattice (⊤ : σ.Face) (MonoidAlgebra.single (ofAdd ⟨m, hm⟩) 1) ∈
    x.asIdeal
  rw [heval]
  exact x.asIdeal.zero_mem

private theorem notMem_chart_distinguishedPointHom (σ τ : Φ.cones)
    (hστ : ¬ σ ≤ τ) (x : Spec (.of ℂ)) :
    Φ.distinguishedPointHom σ x ∉ Set.range (Φ.affineToricChartι τ) := by
  intro hx
  let p := Spec.map
    (CommRingCat.ofHom (distinguishedPoint Φ.lattice (⊤ : σ.val.Face)).toRingHom)
  have hinter : Φ.affineToricChartι σ (p x) ∈ Set.range (Φ.affineToricChartι (σ ⊓ τ)) := by
    rw [← Φ.range_affineToricChartι_inter_range_affineToricChartι]
    exact ⟨⟨_, rfl⟩, by simpa only [distinguishedPointHom_def, Scheme.Hom.comp_apply] using hx⟩
  let h := Φ.inf_isFaceOf_left σ.property τ.property
  rw [← Φ.faceAffineToricSchemeMap_comp_affineToricChartι h] at hinter
  obtain ⟨y, hy⟩ := hinter
  have hne : σ.val ⊓ τ.val ≠ σ.val := fun he ↦ hστ ((inf_eq_left.mp he : σ.val ≤ τ.val))
  exact Φ.notMem_range_faceAffineToricSchemeMap_distinguishedPoint
    (Φ.isToricCone σ.property) h hne x
      ⟨y, (Φ.affineToricChartι σ).isOpenEmbedding.injective (by
        simpa only [Scheme.Hom.comp_apply] using hy)⟩

/-- The distinguished point attached to `σ` belongs to the chart of `τ` exactly when
`σ` is a face of `τ`. -/
theorem distinguishedPointHom_mem_range_affineToricChartι_iff (σ τ : Φ.cones)
    (x : Spec (.of ℂ)) :
    Φ.distinguishedPointHom σ x ∈ Set.range (Φ.affineToricChartι τ) ↔ σ ≤ τ := by
  refine ⟨fun hx ↦ by_contra fun hn ↦ Φ.notMem_chart_distinguishedPointHom σ τ hn x hx,
    fun h ↦ ?_⟩
  let hface := Φ.isFaceOf_of_le τ.property σ.property h
  let p := Spec.map
    (CommRingCat.ofHom (distinguishedPoint Φ.lattice (⊤ : σ.val.Face)).toRingHom)
  refine ⟨faceAffineToricSchemeMap Φ.lattice hface (p x), ?_⟩
  rw [← Scheme.Hom.comp_apply, Φ.faceAffineToricSchemeMap_comp_affineToricChartι hface,
    distinguishedPointHom_def, Scheme.Hom.comp_apply]

/-- The distinguished point is a section of the toric structure morphism. -/
@[simp]
theorem distinguishedPointHom_comp_algebraicRealizationStructureMap (σ : Φ.cones) :
    Φ.distinguishedPointHom σ ≫ Φ.algebraicRealizationStructureMap = 𝟙 _ := by
  rw [Φ.distinguishedPointHom_def, Category.assoc,
    Φ.affineToricChartι_comp_algebraicRealizationStructureMap, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact (distinguishedPoint Φ.lattice (⊤ : σ.val.Face)).commutes a

/-- The distinguished point of a cone is a closed subscheme with residue field `ℂ`. -/
theorem isClosedImmersion_distinguishedPointHom (σ : Φ.cones) :
    IsClosedImmersion (Φ.distinguishedPointHom σ) :=
  isClosedImmersion_of_comp_eq_id Φ.algebraicRealizationStructureMap (Φ.distinguishedPointHom σ)
    (Φ.distinguishedPointHom_comp_algebraicRealizationStructureMap σ)

/-- The distinguished point of a cone is closed. -/
theorem isClosed_singleton_distinguishedPoint (σ : Φ.cones) :
    IsClosed ({Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ)} :
      Set Φ.algebraicRealization) := by
  let q := Φ.distinguishedPointHom σ
  have := Φ.isClosedImmersion_distinguishedPointHom σ
  have hr : Set.range q = {q (IsLocalRing.closedPoint ℂ)} :=
    Set.range_eq_singleton fun x ↦ congrArg q (Subsingleton.elim x _)
  exact hr ▸ q.isClosedEmbedding.isClosed_range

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
  classical
  let A := affineCoordinateRingMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hm
  have h (m : dualSemigroup Ψ.lattice τ.val) :
      (∀ x ∈ (⊤ : σ.val.Face), Φ.lattice.realCharacter
        (dualSemigroupMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hm m) x = 0) ↔
      (∀ y ∈ (⊤ : τ.val.Face), Ψ.lattice.realCharacter m y = 0) := by
    simp only [coe_dualSemigroupMap, Φ.lattice.realCharacter_comp Ψ.lattice f.latticeMap
      f.realMap f.map_lattice, LinearMap.comp_apply]
    let χ := Ψ.lattice.realCharacter m
    -- Top-face membership is cone membership on both sides.
    change (∀ x ∈ (σ.val : Set V), χ (f.realMap x) = 0) ↔ ∀ y ∈ (τ.val : Set V'), χ y = 0
    have hχ (s : Set V') : (∀ y ∈ s, χ y = 0) ↔ Submodule.span ℝ s ≤ LinearMap.ker χ := by
      rw [Submodule.span_le]
      exact ⟨fun h y hy ↦ LinearMap.mem_ker.mpr (h y hy),
        fun h y hy ↦ LinearMap.mem_ker.mp (h hy)⟩
    have himage : (∀ x ∈ (σ.val : Set V), χ (f.realMap x) = 0) ↔
        ∀ y ∈ f.realMap '' (σ.val : Set V), χ y = 0 := by
      constructor
      · intro hz
        exact Set.forall_mem_image.mpr fun x hx ↦ hz x hx
      · intro hz x hx
        exact Set.forall_mem_image.mp hz hx
    rw [himage, hχ, hχ, hspan]
  have he : (distinguishedPoint Φ.lattice (⊤ : σ.val.Face)).comp A =
      distinguishedPoint Ψ.lattice (⊤ : τ.val.Face) := by
    apply MonoidAlgebra.algHom_ext
    · intro m
      rw [← ofAdd_toAdd m, AlgHom.comp_apply, affineCoordinateRingMap_single,
        distinguishedPoint_apply_single, distinguishedPoint_apply_single, h]
    · exact Subsingleton.elim _ _
  rw [Fan.distinguishedPointHom_def, Fan.distinguishedPointHom_def, Category.assoc,
    f.affineToricChartι_comp_algebraicMap_of_mapsTo _ _ hm,
    affineToricSchemeMap_def, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hr : (distinguishedPoint Φ.lattice (⊤ : σ.val.Face)).toRingHom.comp A.toRingHom =
      (distinguishedPoint Ψ.lattice (⊤ : τ.val.Face)).toRingHom :=
    congrArg AlgHom.toRingHom he
  exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g) ≫ Ψ.affineToricChartι τ) hr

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
  apply e.toFanHom.distinguishedPointHom_comp_algebraicMap_of_span_eq σ _ (e.mapsTo_coneEquiv σ)
  rw [e.coneEquiv_apply_coe, PointedCone.coe_map, toFanHom_realMap]

end TauCeti.Toric.FanEquiv
