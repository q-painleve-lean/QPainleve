/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Flat
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Basic
import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv
import TauCeti.Algebra.Homology.Embedding.MapExtend
import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Basic

/-! # Ordered Čech complexes and arbitrary base change

Use the full Čech complex to compare ordered Čech complexes before taking
homology. The comparison works for arbitrary changes of coefficients.
-/

public section

open CategoryTheory Limits AlgebraicGeometry ComplexShape
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (orderedCechComplex cechComplexBaseChangeIso)

universe u

namespace CategoryTheory.IsPullback

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens)
  (M : X.Modules) [M.IsQuasicoherent]
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))

include H hU in
/-- For a finite ordered family with affine nonempty intersections,
extending coefficients in the ordered Čech complex gives the ordered Čech
complex on the pulled back family up to homotopy. -/
theorem nonempty_homotopyEquiv_extendScalars_orderedCechComplex :
    Nonempty (HomotopyEquiv
      (((ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).mapHomologicalComplex
        _).obj (orderedCechComplex R U M))
      (orderedCechComplex S (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj M))) := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  let a := strictMonoCechComplexHomotopyEquiv U ((sectionsBasePresheafFunctor R).obj M)
  let b := strictMonoCechComplexHomotopyEquiv (fun i ↦ g ⁻¹ᵁ U i)
    ((sectionsBasePresheafFunctor S).obj ((Scheme.Modules.pullback g).obj M))
  let e := (F.mapHomotopyEquiv a.symm).trans
    ((HomotopyEquiv.ofIso (cechComplexBaseChangeIso H U M hU)).trans b)
  exact ⟨(HomotopyEquiv.ofIso (HomologicalComplex.mapExtendIso F _ embeddingUpNat)).trans
    (e.extend embeddingUpNat)⟩

include H hU in
/-- Transport a complex computing the ordered Čech complex along a
cartesian square. Only the comparison after this particular extension
of scalars must be a quasi-isomorphism. The pulled back opens and module
can be replaced by identified models. -/
theorem exists_quasiIso_extendScalars_orderedCechComplex
    {P : CochainComplex (ModuleCat.{u} R) ℤ} (ψ : P ⟶ orderedCechComplex R U M)
    [QuasiIso (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).map ψ)]
    {V : ι → Y.Opens} (hV : ∀ i, g ⁻¹ᵁ U i = V i)
    {N : Y.Modules} (e : (Scheme.Modules.pullback g).obj M ≅ N) :
    ∃ φ : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).obj P ⟶
      orderedCechComplex S V N, QuasiIso φ := by
  obtain ⟨a⟩ := H.nonempty_homotopyEquiv_extendScalars_orderedCechComplex U M hU
  rw [funext hV] at a
  let b := HomotopyEquiv.ofIso
    ((strictMonoCechComplexFunctor V).mapIso ((sectionsBasePresheafFunctor S).mapIso e))
  exact ⟨((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).map ψ ≫
    (a.trans (b.extend embeddingUpNat)).hom, inferInstance⟩

end CategoryTheory.IsPullback

namespace TauCeti.AlgebraicGeometry

/-- For coefficients flat along the family of opens, a bounded above flat
model remains a model under any extension of scalars. No covering hypothesis
is needed here. -/
theorem quasiIso_extendScalars_map_of_quasiIso_orderedCechComplex
    {R S : Type u} [CommRing R] [CommRing S] (r : R →+* S)
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {ι : Type u} [Finite ι] [LinearOrder ι]
    (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hM : ∀ (i : ι) (x : U i), Module.Flat R (M.presheaf.stalk x))
    {P : CochainComplex (ModuleCat.{u} R) ℤ} (b : ℤ) [P.IsStrictlyLE b]
    (hP : ∀ i, Module.Flat R (P.X i)) (ψ : P ⟶ orderedCechComplex R U M) [QuasiIso ψ] :
    QuasiIso (((ModuleCat.extendScalars r).mapHomologicalComplex _).map ψ) := by
  let c : ℤ := Nat.card ι - 1
  have := isStrictlyLE_orderedCechComplex (R := R) U M
  have := (orderedCechComplex R U M).isStrictlyLE_of_le c _ (le_max_right b c)
  have := P.isStrictlyLE_of_le b _ (le_max_left b c)
  exact CochainComplex.quasiIso_mapHomologicalComplex_extendScalars_map r ψ (max b c) hP
    (flat_orderedCechComplex_X_of_flat_stalk U M hU hM)

end TauCeti.AlgebraicGeometry
