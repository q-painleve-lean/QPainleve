/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Hom
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange
import QPainleve.Algebra.Category.CommAlgCat.Kernel.Representable
import QPainleve.LinearAlgebra.Dual.FinitePresentation

/-!
# Universal morphisms on the relative projective line

The symmetric algebra of the cokernel of the transpose carries an actual
universal morphism. Its universal property is expressed by pullback of
sheaf morphisms, over every test algebra in the universe of the base.
-/

public section

open CategoryTheory AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {E : FiniteLocallyFreeSheaf (projectiveLine R)}
  {F : (projectiveLine R).Modules}

local notation "PB(" A "," B ")" => pullback (baseChangeProjection A B)

/-- A morphism over `B` is universal if every morphism over a test algebra
is its pullback along a unique map from `B`. -/
def IsUniversalHom (E F : (projectiveLine R).Modules) (B : Type u)
    [CommRing B] [Algebra R B] (u : (PB(R,B)).obj E ⟶ (PB(R,B)).obj F) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S],
    Function.Bijective (fun φ : B →ₐ[R] S ↦
      let : Algebra B S := φ.toRingHom.toAlgebra
      let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
      let w := baseChangeProjection_comp_baseChangeProjection R B S
      modulesPullHom u (baseChangeProjection B S) (baseChangeProjection R S)
        (baseChangeProjection R S) w w)

/-- Universality is equivalent to bijectivity of pullback over every test algebra. -/
theorem isUniversalHom_iff {E F : (projectiveLine R).Modules} {B : Type u}
    [CommRing B] [Algebra R B] {u : (PB(R,B)).obj E ⟶ (PB(R,B)).obj F} :
    IsUniversalHom E F B u ↔
    ∀ (S : Type u) [CommRing S] [Algebra R S],
      Function.Bijective (fun φ : B →ₐ[R] S ↦
        let : Algebra B S := φ.toRingHom.toAlgebra
        let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
        let w := baseChangeProjection_comp_baseChangeProjection R B S
        modulesPullHom u (baseChangeProjection B S) (baseChangeProjection R S)
          (baseChangeProjection R S) w w) := Iff.rfl

/-- A morphism over a test algebra determines its unique classifying map. -/
theorem IsUniversalHom.existsUnique {E F : (projectiveLine R).Modules} {B : Type u}
    [CommRing B] [Algebra R B] {u : (PB(R,B)).obj E ⟶ (PB(R,B)).obj F}
    (h : IsUniversalHom E F B u) {S : Type u} [CommRing S] [Algebra R S]
    (m : (PB(R,S)).obj E ⟶ (PB(R,S)).obj F) :
    ∃! φ : B →ₐ[R] S,
      let : Algebra B S := φ.toRingHom.toAlgebra
      let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
      let w := baseChangeProjection_comp_baseChangeProjection R B S
      modulesPullHom u (baseChangeProjection B S) (baseChangeProjection R S)
        (baseChangeProjection R S) w w = m :=
  (Function.bijective_iff_existsUnique _).mp (isUniversalHom_iff.mp h S) m

/-- A projective presentation on a cover gives a universal morphism over the
symmetric algebra on the dual cokernel. -/
theorem exists_isUniversalHom_of_presentsPullbackHom
    {ι : Type*} {U : ι → (projectiveLine R).Opens} (hc : ⨆ i, U i = ⊤)
    {P : Type u} {Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]
    {d : P →ₗ[R] Q} (h : PresentsPullbackHom U E F d) :
    let B := SymmetricAlgebra R (Dual R P ⧸ LinearMap.range d.dualMap)
    ∃ u : (PB(R,B)).obj E.obj ⟶ (PB(R,B)).obj F, IsUniversalHom E.obj F B u := by
  intro B
  obtain ⟨_, e, -, he⟩ := h.exists_linearEquiv_modulesPullHom hc
    (fun S _ _ ↦ projectiveLine S) (fun S _ _ ↦ baseChangeProjection R S)
    (fun S _ _ ↦ isPullback_baseChangeProjection R S)
  let c := d.kerBaseChangeCorepresentableBy
  let x : LinearMap.ker (d.baseChange B) := c.homEquiv (𝟙 (CommAlgCat.of R B))
  refine ⟨e B x, isUniversalHom_iff.mpr fun S _ _ ↦ ?_⟩
  let q : (B →ₐ[R] S) ≃ LinearMap.ker (d.baseChange S) :=
    (ConcreteCategory.homEquiv (X := CommAlgCat.of R B) (Y := CommAlgCat.of R S)).symm.trans
      c.homEquiv
  suffices ∀ φ : B →ₐ[R] S,
      let : Algebra B S := φ.toRingHom.toAlgebra
      let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
      let w := baseChangeProjection_comp_baseChangeProjection R B S
      modulesPullHom (e B x) (baseChangeProjection B S) (baseChangeProjection R S)
        (baseChangeProjection R S) w w = e S (q φ) by
    exact (funext this).symm ▸ (q.trans (e S).toEquiv).bijective
  intro φ
  let : Algebra B S := φ.toRingHom.toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  refine he φ _ _ (isPullback_baseChangeProjection B S).toCommSq x (q φ) ?_
  let f : CommAlgCat.of R B ⟶ CommAlgCat.of R S := ConcreteCategory.ofHom φ
  exact congrArg Subtype.val (c.homEquiv_eq f)

/-- Zariski locally on the base, the functor of morphisms between two
bundles on the relative line has a universal morphism over a finitely
presented algebra, even at points where the dimension of Hom jumps. -/
theorem exists_isAffineOpen_isUniversalHom (R : Type u) [CommRing R]
    (E F : FiniteLocallyFreeSheaf (projectiveLine R)) (s : Spec (.of R)) :
    ∃ U : (Spec (.of R)).Opens, s ∈ U ∧ ∃ hU : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hU.fromSpec).hom.toAlgebra
      let G := FiniteLocallyFreeSheaf.pullback (baseChangeProjection R A)
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B), Algebra.FinitePresentation A B ∧
        ∃ u : (PB(A,B)).obj (G.obj E).obj ⟶ (PB(A,B)).obj (G.obj F).obj,
          IsUniversalHom (G.obj E).obj (G.obj F).obj B u := by
  obtain ⟨U, hs, hU, P, Q, d, hP, hP', hQ, hQ', h⟩ :=
    exists_isAffineOpen_presentsPullbackHom R E F s
  refine ⟨U, hs, hU, ?_⟩
  let A := Γ(Spec (.of R), U)
  have : Module.Projective A P := Module.Projective.of_free
  have : Module.Projective A Q := Module.Projective.of_free
  have := LinearMap.finitePresentation_coker_dualMap d
  let B := SymmetricAlgebra A (Dual A P ⧸ LinearMap.range d.dualMap)
  exact ⟨B, inferInstance, inferInstance, inferInstance,
    exists_isUniversalHom_of_presentsPullbackHom (iSup_coordinateOpens_eq_top A) h⟩

end TauCeti.AlgebraicGeometry.projectiveLine
