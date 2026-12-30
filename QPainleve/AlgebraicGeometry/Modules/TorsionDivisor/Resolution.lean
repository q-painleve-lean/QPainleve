/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.ExteriorPower
public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.StalkSupport
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank

/-! # The class of a torsion sheaf with a length-one bundle resolution -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} [IsIntegral X]

variable [IsNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- The torsion class of the quotient of two bundles of rank `r`
is the ratio of their determinant classes. -/
theorem FixedRank.torsionClass_cokernel {r : ℕ} {E F : FixedRank X r} (φ : E ⟶ F)
    [Mono φ.hom.hom] :
    (cokernel φ.hom.hom).torsionClass (FixedRank.genericPoint_notMem_stalkSupport_cokernel φ) =
      Additive.ofMul (LineBundleClass.mk F.obj.det / LineBundleClass.mk E.obj.det) := by
  have := mono_determinant_map_hom φ
  have he (A : FixedRank X r) : LineBundleClass.mk A.obj.det =
      LineBundleClass.mk ((determinant X r).obj A) :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible X).ι.mapIso
      (detIsoDeterminant A)⟩
  rw [← FixedRank.torsionClass_cokernel_determinant φ, he F, he E]
  exact InvertibleSheaf.torsionClass_cokernel _ _ _

/-- A torsion quotient of two vector bundles has the determinant class of
its two-term resolution. Equal ranks follow from exactness at the generic point. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.torsionClass_eq_mk_det_div_mk_det
    {E F : FiniteLocallyFreeSheaf X}
    {M : X.Modules}
    {f : E.obj ⟶ F.obj} {g : F.obj ⟶ M} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact) (hM : genericPoint X ∉ M.stalkSupport) :
    letI : Epi g := h.epi_g
    letI : M.IsQuasicoherent := h.exact.isQuasicoherent_and_isFiniteType_X₃.1
    letI : M.IsFiniteType := h.exact.isQuasicoherent_and_isFiniteType_X₃.2
    M.torsionClass hM = Additive.ofMul (LineBundleClass.mk F.det / LineBundleClass.mk E.det) := by
  have : Epi g := h.epi_g
  obtain ⟨_, _⟩ : M.IsQuasicoherent ∧ M.IsFiniteType :=
    h.exact.isQuasicoherent_and_isFiniteType_X₃
  have hr := h.rank_eq_of_notMem_stalkSupport (E := E) (F := F) hM
  let A : FixedRank X (F.rank (genericPoint X)) :=
    ⟨E, (isConstantRank_iff _ _).mpr fun x ↦ (E.rank.apply_eq_of_preconnectedSpace x _).trans hr⟩
  let B : FixedRank X (F.rank (genericPoint X)) :=
    ⟨F, (isConstantRank_iff _ _).mpr fun x ↦ F.rank.apply_eq_of_preconnectedSpace x _⟩
  let φ : A ⟶ B := ObjectProperty.homMk (ObjectProperty.homMk f)
  have : Mono φ.hom.hom := h.mono_f
  let e : M ≅ cokernel f :=
    ((cokernelIsCokernel f).coconePointUniqueUpToIso h.gIsCokernel).symm
  exact (M.torsionClass_eq_of_iso hM e).trans (FixedRank.torsionClass_cokernel φ)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
