/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.PointTorsion
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Extension
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Annihilator
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Scheme-theoretic support of an extension by a divisor line bundle

For a Cartier divisor `H = V(I)` in `X`, a closed point `p ∈ H` of ambient depth at least
two and a line bundle `L` on `H`, consider an extension
`0 ⟶ i_* L ⟶ G ⟶ κ(p) ⟶ 0`. Then `Ann(G) = I` as ideal sheaves, without passing to
radicals. This is the support calculation for an external fibre in §5.7 of the toric
roadmap, with the trivial line bundle giving the structure sheaf of the pencil member.

The result on affine opens also applies to a quotient annihilated by any thickening of
the point inside the divisor. Such a quotient only needs to be a sheaf of modules.
The proof uses annihilation of the two ends and the absence of point torsion in `i_* L`.
-/

public section

open CategoryTheory IsLocalRing
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I J : X.IdealSheafData} {S : ShortComplex X.Modules}
  {p : X} {L : InvertibleSheaf I.subscheme}

/-- The annihilator of an extension of a module on a thickened point by a line bundle on
a divisor, on every affine chart. It is enough for the divisor to have a regular equation
at the point. No finiteness of the quotient or reducedness of the divisor is needed. -/
theorem annihilator_sections_eq_of_extension_of_two_le_depth
    (hS : S.ShortExact) (e : S.X₁ ≅ (pushforward I.subschemeι).obj L.obj)
    (hIJ : I ≤ J) (hJ : (J.support : Set X) = {p}) (hQ : J.tensorSheafι S.X₃ = 0)
    {n : ℕ} (hn : maximalIdeal (X.presheaf.stalk p) ^ n ≤ J.stalkIdeal p)
    (hd : 2 ≤ depth (ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p)))
    {a : X.presheaf.stalk p} (ha : IsSMulRegular (X.presheaf.stalk p) a)
    (hi : I.stalkIdeal p = Ideal.span {a}) (U : X.affineOpens) :
    Module.annihilator Γ(X, U) Γ(S.X₂, U) = I.ideal U := by
  apply annihilator_sections_eq_of_shortExact hS _ _ _ U
  · intro V
    have := L.invertible_sections_of_isAffineOpen (V.property.preimage I.subschemeι)
    rw [(sectionsLinearEquiv e V).annihilator_eq,
      I.subschemeι.annihilator_sections_pushforward_eq_ker, I.ker_subschemeι]
  · exact (I.tensorSheafι_eq_zero_iff _).mpr fun V ↦
      (le_def.mp hIJ V).trans ((J.tensorSheafι_eq_zero_iff _).mp hQ V)
  · refine (Iso.homCongr (Iso.refl _) e).subsingleton_congr.mpr ?_
    have hp : p ∈ I.support := support_antitone hIJ (hJ.ge (Set.mem_singleton p))
    obtain ⟨y, rfl⟩ := I.range_subschemeι.ge hp
    exact I.subschemeι.subsingleton_hom_pushforward_of_two_le_depth L.obj y hd ha
      (by rw [I.ker_subschemeι, hi]) hJ.le hn (tensorSheafι_tensor_eq_zero_left hQ _)

namespace IsEffectiveCartier

/-- On every affine open, the annihilator of an extension of a residue field by a line
bundle on a Cartier divisor recovers the full ideal of the divisor. -/
theorem annihilator_sections_eq_of_skyscraper_extension
    (hI : I.IsEffectiveCartier) (hp : p ∈ I.support) (hc : IsClosed ({p} : Set X))
    (hd : 2 ≤ depth (ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p)))
    (hS : S.ShortExact) (e : S.X₁ ≅ (pushforward I.subschemeι).obj L.obj)
    (q : S.X₃ ≅ skyscraperResidueField p) (U : X.affineOpens) :
    Module.annihilator Γ(X, U) Γ(S.X₂, U) = I.ideal U := by
  obtain ⟨a, ha, hi⟩ := hI.exists_stalkIdeal_eq_span_singleton p
  have hIJ : I ≤ (X.fromSpecResidueField p).ker := by
    rw [ker_fromSpecResidueField_eq_vanishingIdeal, ← le_support_iff_le_vanishingIdeal]
    exact closure_minimal (Set.singleton_subset_iff.mpr hp) I.support.isClosed
  refine annihilator_sections_eq_of_extension_of_two_le_depth hS e hIJ
    (support_ker_fromSpecResidueField_of_isClosed hc) ?_ (n := 1)
    (by rw [pow_one, stalkIdeal_ker_fromSpecResidueField]) hd ha hi U
  rw [← cancel_mono q.hom, ← tensorSheafι_naturality,
    (tensorSheafι_skyscraperResidueField_eq_zero_iff _ _).mpr
      ((support_ker_fromSpecResidueField_of_isClosed hc).ge (Set.mem_singleton _)),
    Limits.comp_zero, Limits.zero_comp]

private theorem finite_sections_of_shortExact
    (hS : S.ShortExact) [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent] (U : X.affineOpens)
    [Module.Finite Γ(X, U) Γ(S.X₁, U)] [Module.Finite Γ(X, U) Γ(S.X₃, U)] :
    Module.Finite Γ(X, U) Γ(S.X₂, U) := by
  have := hS.epi_g
  have : S.X₂.IsQuasicoherent := (isQuasicoherent X).prop_X₂_of_shortExact hS ‹_› ‹_›
  apply Module.Finite.of_exact (f := S.f.appₗ U) (g := S.g.appₗ U)
  · rw [Modules.Hom.coe_appₗ, Modules.Hom.coe_appₗ]
    exact exact_app_of_isAffineOpen hS.exact U U.property
  · rw [Modules.Hom.coe_appₗ]
    exact S.g.app_surjective_of_epi_of_isAffineOpen U U.property

/-- The extension is quasi-coherent of finite type and its annihilator ideal sheaf is the
original Cartier ideal. Both properties needed to form the annihilator follow from the
short exact sequence, without Noetherian hypotheses. -/
theorem exists_annihilator_eq_of_skyscraper_extension
    (hI : I.IsEffectiveCartier) (hp : p ∈ I.support) (hc : IsClosed ({p} : Set X))
    (hd : 2 ≤ depth (ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p)))
    (hS : S.ShortExact) (e : S.X₁ ≅ (pushforward I.subschemeι).obj L.obj)
    (q : S.X₃ ≅ skyscraperResidueField p) :
    ∃ (hqc : S.X₂.IsQuasicoherent)
      (hf : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(S.X₂, U)),
      @Modules.annihilator X S.X₂ hqc hf = I := by
  have : IsClosedImmersion (X.fromSpecResidueField p) :=
    isClosed_singleton_iff_isClosedImmersion.mp hc
  obtain ⟨eqv⟩ :=
    Hom.nonempty_pushforward_unit_iso_skyscraperResidueField_of_subsingleton
      (X.fromSpecResidueField p)
      (default : Spec (X.residueField p))
  rw [fromSpecResidueField_apply] at eqv
  have : S.X₁.IsQuasicoherent :=
    (isQuasicoherent X).prop_of_iso e.symm inferInstance
  have : S.X₃.IsQuasicoherent :=
    (isQuasicoherent X).prop_of_iso (eqv ≪≫ q.symm)
      (isQuasicoherent_pushforward (SheafOfModules.unit _) (X.fromSpecResidueField p))
  have hqc : S.X₂.IsQuasicoherent := (isQuasicoherent X).prop_X₂_of_shortExact hS ‹_› ‹_›
  have hf (U : X.affineOpens) : Module.Finite Γ(X, U) Γ(S.X₂, U) := by
    have := finite_sections_pushforward L.obj I.subschemeι U U.property
    have := finite_sections_pushforward (SheafOfModules.unit _) (X.fromSpecResidueField p)
      U U.property
    have := Module.Finite.equiv (sectionsLinearEquiv e.symm U)
    have := Module.Finite.equiv (sectionsLinearEquiv (eqv ≪≫ q.symm) U)
    exact finite_sections_of_shortExact hS U
  refine ⟨hqc, hf, IdealSheafData.ext ?_⟩
  funext U
  rw [annihilator_ideal]
  exact hI.annihilator_sections_eq_of_skyscraper_extension hp hc hd hS e q U

/-- On a smooth scheme of dimension at least two over a field, the extension comes from a
closed subscheme exactly when that subscheme contains the entire Cartier divisor. This rules
out descent to the reduction when the divisor is nonreduced.

With only the depth bound at the point, apply
`exists_iso_pushforward_iff_ker_le_annihilator` to the finiteness proof returned by
`exists_annihilator_eq_of_skyscraper_extension` and rewrite by the resulting equality.
Here smoothness supplies the depth bound at every closed point. -/
theorem exists_iso_pushforward_iff_of_smooth_skyscraper_extension
    {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) {n : ℕ} [SmoothOfRelativeDimension n f]
    (hn : 2 ≤ n) (hI : I.IsEffectiveCartier) (hp : p ∈ I.support)
    (hc : IsClosed ({p} : Set X)) (hS : S.ShortExact)
    (e : S.X₁ ≅ (pushforward I.subschemeι).obj L.obj) (q : S.X₃ ≅ skyscraperResidueField p)
    {Z : Scheme.{u}} (j : Z ⟶ X) [IsClosedImmersion j] :
    (∃ F : Z.Modules, Nonempty (S.X₂ ≅ (pushforward j).obj F)) ↔ j.ker ≤ I := by
  obtain ⟨hs, hdim⟩ :=
    (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f n).mp inferInstance
  have := isRegularLocalRing_stalk_of_smooth f p
  have hd : 2 ≤ depth (ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p)) := by
    apply WithBot.coe_le_coe.mp
    rw [TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim, hdim p hc]
    exact_mod_cast hn
  obtain ⟨hqc, hf, he⟩ := hI.exists_annihilator_eq_of_skyscraper_extension hp hc hd hS e q
  exact (exists_iso_pushforward_iff_ker_le_annihilator hf j).trans (by rw [he])

end IsEffectiveCartier

end AlgebraicGeometry.Scheme.IdealSheafData
