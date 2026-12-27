/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic

/-!
# Character tori and their function fields

The additive group algebra of the character lattice is the coordinate ring of a split torus.
A lattice basis identifies it with a Laurent polynomial algebra, with exponents given by the
basis coordinates. Tau Ceti's `SplitTorus.pointsMulEquiv` describes its points in these coordinates.
Monomials and pullbacks on the function field are defined intrinsically.
For free lattices, the domain instance uses Tau Ceti's `HasUniqueDiv.to_twoUniqueSums`.
For a lattice equivalence, `AddMonoidAlgebra.domCongr` and
`IsFractionRing.algEquivOfAlgEquiv` give the corresponding function field equivalence.
-/

public noncomputable section

namespace QPainleve.CharacterTorus

/-- The multivariate Laurent polynomial algebra with finitely supported integer exponents. -/
abbrev LaurentPolynomials (k : Type*) (ι : Type*) [CommSemiring k] :=
  AddMonoidAlgebra k (ι →₀ ℤ)

open TauCeti Multiplicative

section Characters

variable (k : Type*) [CommSemiring k] {A : Type*} [Semiring A] [Algebra k A]
    {K : Type*} [AddCommGroup K]

/-- Tau Ceti's point equivalence in the additive lattice convention. -/
def algHomCharEquiv (K : Type*) [AddCommGroup K] :
    (AddMonoidAlgebra k K →ₐ[k] A) ≃ (Multiplicative K →* Aˣ) :=
  (AlgEquiv.arrowCongr (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k K)
    (AlgEquiv.refl : A ≃ₐ[k] A)).trans DiagonalizableGroup.pointEquiv

@[simp]
theorem val_algHomCharEquiv (f : AddMonoidAlgebra k K →ₐ[k] A) (x : K) :
    ↑(algHomCharEquiv k K f (ofAdd x)) = f (AddMonoidAlgebra.single x 1) := by
  simp only [algHomCharEquiv, Equiv.trans_apply, AlgEquiv.arrowCongr_apply,
    AlgEquiv.refl_toAlgHom, AlgHom.id_comp, DiagonalizableGroup.pointEquiv_apply,
    DiagonalizableGroup.charOfPoint_apply_coe, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
    Function.comp_apply]
  exact congrArg f ((AlgEquiv.symm_apply_eq _).mpr
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv_single x 1).symm)

@[simp]
theorem algHomCharEquiv_symm_single (a : Multiplicative K →* Aˣ) (x : K) :
    (algHomCharEquiv k K).symm a (AddMonoidAlgebra.single x 1) = a (ofAdd x) := by
  rw [← val_algHomCharEquiv, Equiv.apply_symm_apply]

/-- Evaluation of an additive character point in multiplicative group algebra coordinates. -/
theorem algHomCharEquiv_symm_apply (a : Multiplicative K →* Aˣ) :
    (algHomCharEquiv k K).symm a = (DiagonalizableGroup.point a).comp
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k K).toAlgHom := by
  simp only [algHomCharEquiv, Equiv.symm_trans_apply, DiagonalizableGroup.pointEquiv_symm_apply,
    AlgEquiv.arrowCongr_symm, AlgEquiv.arrowCongr_apply, AlgEquiv.symm_symm, AlgEquiv.refl_symm,
    AlgEquiv.refl_toAlgHom, AlgHom.id_comp]

/-- The character of a point is specialization of the universal monomial. -/
theorem algHomCharEquiv_eq (f : AddMonoidAlgebra k K →ₐ[k] A) :
    algHomCharEquiv k K f =
      (Units.map f.toMonoidHom).comp (AddMonoidAlgebra.of k K).toHomUnits := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  rw [← ofAdd_toAdd x, val_algHomCharEquiv]
  rfl

end Characters

end QPainleve.CharacterTorus

namespace Module.Basis

universe u v w

variable {k : Type u} {B : Type v} {ι : Type w} [CommSemiring k] [AddCommGroup B] [Module ℤ B]

/-- The algebra of lattice characters in the Laurent coordinates of an integral basis. -/
def laurentPolynomialEquiv (b : Module.Basis ι ℤ B) :
    AddMonoidAlgebra k B ≃ₐ[k] QPainleve.CharacterTorus.LaurentPolynomials k ι :=
  AddMonoidAlgebra.domCongr k k b.repr.toAddEquiv

@[simp]
theorem laurentPolynomialEquiv_single (b : Module.Basis ι ℤ B) (x : B) (r : k) :
    b.laurentPolynomialEquiv (AddMonoidAlgebra.single x r) =
      AddMonoidAlgebra.single (b.repr x) r :=
  AddMonoidAlgebra.domCongr_single b.repr.toAddEquiv x r

@[simp]
theorem laurentPolynomialEquiv_symm_single (b : Module.Basis ι ℤ B) (x : ι →₀ ℤ) (r : k) :
    b.laurentPolynomialEquiv.symm (AddMonoidAlgebra.single x r) =
      AddMonoidAlgebra.single (b.repr.symm x) r := by
  apply b.laurentPolynomialEquiv.injective
  simp

/-- Transporting the lattice and its basis together leaves Laurent coordinates unchanged. -/
theorem laurentPolynomialEquiv_map {C : Type*} [AddCommGroup C] [Module ℤ C]
    (b : Module.Basis ι ℤ B) (e : B ≃ₗ[ℤ] C) :
    (AddMonoidAlgebra.domCongr k k e.toAddEquiv).trans (b.map e).laurentPolynomialEquiv =
      b.laurentPolynomialEquiv := by
  simp only [laurentPolynomialEquiv, AddMonoidAlgebra.trans_domCongr_domCongr]
  congr 1
  ext x
  simp [Module.Basis.map_repr]

end Module.Basis

namespace QPainleve.CharacterTorus

universe u v w

variable (k : Type u) (B : Type v) {C : Type w}

/-- The fraction ring of the character algebra. For a free abelian lattice this is the function
field of the character torus. -/
abbrev FunctionField [Field k] [AddCommGroup B] := FractionRing (AddMonoidAlgebra k B)

variable {B} [Field k] [AddCommGroup B]

/-- The rational function given by the character with exponent `x`, as a multiplicative map. -/
def monomial : Multiplicative B →* FunctionField k B :=
  (algebraMap (AddMonoidAlgebra k B) (FunctionField k B)).toMonoidHom.comp
    (AddMonoidAlgebra.of k B)

theorem monomial_ofAdd (x : B) :
    monomial k (Multiplicative.ofAdd x) =
      algebraMap (AddMonoidAlgebra k B) (FunctionField k B) (AddMonoidAlgebra.single x 1) := (rfl)

/-- The distinct character monomials form a linearly independent family in the function field. -/
theorem linearIndependent_monomial :
    LinearIndependent k (fun x : B ↦ monomial k (Multiplicative.ofAdd x)) := by
  let f : AddMonoidAlgebra k B →ₗ[k] FunctionField k B :=
    (IsScalarTower.toAlgHom k _ _).toLinearMap
  have h : (fun x : B ↦ monomial k (Multiplicative.ofAdd x)) =
      f ∘ AddMonoidAlgebra.basis B k := by
    funext x
    simp only [f, Function.comp_apply, AddMonoidAlgebra.basis_apply, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', monomial_ofAdd]
  rw [h]
  exact (AddMonoidAlgebra.basis B k).linearIndependent.map' f
    (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective _ _))

@[simp]
theorem monomial_ne_zero (x : B) :
    monomial k (Multiplicative.ofAdd x) ≠ (0 : FunctionField k B) := by
  rw [← map_zero (algebraMap (AddMonoidAlgebra k B) (FunctionField k B)), monomial_ofAdd]
  exact (IsFractionRing.injective _ _).ne (by simp)

/-- The binomial used in a cluster mutation is nonzero for every nonzero character exponent. -/
theorem one_add_monomial_ne_zero {x : B} (hx : x ≠ 0) :
    1 + monomial k (Multiplicative.ofAdd x) ≠ 0 := by
  rw [monomial_ofAdd, ← map_one (algebraMap (AddMonoidAlgebra k B) (FunctionField k B)),
    ← map_add, ← map_zero (algebraMap (AddMonoidAlgebra k B) (FunctionField k B))]
  intro h
  have hcoeff := congrArg (fun p : AddMonoidAlgebra k B ↦ p.coeff x)
    (IsFractionRing.injective (AddMonoidAlgebra k B) (FunctionField k B) h)
  simp [AddMonoidAlgebra.one_def, hx] at hcoeff

variable {k}

/-- Algebra maps out of the torus function field are determined by their values on characters. -/
theorem functionField_hom_ext {K : Type*} [Semiring K] [Algebra k K]
    {f g : FunctionField k B →ₐ[k] K}
    (h : ∀ x : B, f (monomial k (Multiplicative.ofAdd x)) =
      g (monomial k (Multiplicative.ofAdd x))) : f = g := by
  apply Localization.algHom_ext
  exact AddMonoidAlgebra.algHom_ext (fun x ↦ h x) (Subsingleton.elim _ _)

variable [Module ℤ B]

/-- The monomials of any integral basis determine a map out of the torus function field. -/
theorem functionField_hom_ext_basis {ι K : Type*} [CommSemiring K] [Algebra k K]
    (b : Module.Basis ι ℤ B) {f g : FunctionField k B →ₐ[k] K}
    (h : ∀ i, f (monomial k (Multiplicative.ofAdd (b i))) =
      g (monomial k (Multiplicative.ofAdd (b i)))) : f = g := by
  let e := (b.laurentPolynomialEquiv (k := k)).trans
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k (ι →₀ ℤ))
  apply Localization.algHom_ext
  apply (AlgHom.cancel_right (f := e.symm.toAlgHom) e.symm.surjective).mp
  apply WithConv.toConv_injective
  apply (TauCeti.SplitTorus.pointsMulEquiv (R := k) (A := K) (σ := ι)).injective
  funext i
  apply Units.ext
  have hsingle : e (AddMonoidAlgebra.single (b i) 1) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1 := by
    simp [e]
  simpa [← hsingle, Algebra.algHom, monomial_ofAdd] using h i

section Free

variable (k) [Module.Free ℤ B] [AddCommGroup C] [Module ℤ C] [Module.Free ℤ C]

/-- Multiplication by a nonzero natural number is injective on a free integer module. -/
lemma hasUniqueDiv_of_free_int {G : Type*} [AddCommGroup G] [Module ℤ G] [Module.Free ℤ G] :
    HasUniqueDiv G :=
  .of_isTorsionFree ℤ G

attribute [local instance] hasUniqueDiv_of_free_int

omit [Module ℤ B] [Module.Free ℤ B] [Module ℤ C] [Module.Free ℤ C] in
private theorem injective_monomialLift (f : B →+ C) (hf : Function.Injective f) :
    Function.Injective ((IsScalarTower.toAlgHom k (AddMonoidAlgebra k C) (FunctionField k C)).comp
      (AddMonoidAlgebra.mapDomainAlgHom k k f)) :=
  (IsFractionRing.injective _ _).comp (AddMonoidAlgebra.mapDomain_injective hf)

/-- An injective lattice map pulls rational functions back by transporting their exponents. -/
def functionFieldMap (f : B →+ C) (hf : Function.Injective f) :
    FunctionField k B →ₐ[k] FunctionField k C :=
  IsFractionRing.liftAlgHom (injective_monomialLift k f hf)

/-- The fraction-field map extends transport of exponents on the whole coordinate ring. -/
@[simp]
theorem functionFieldMap_algebraMap (f : B →+ C) (hf : Function.Injective f)
    (p : AddMonoidAlgebra k B) :
    functionFieldMap k f hf (algebraMap (AddMonoidAlgebra k B) (FunctionField k B) p) =
      algebraMap (AddMonoidAlgebra k C) (FunctionField k C)
        (AddMonoidAlgebra.mapDomainAlgHom k k f p) := by
  rw [functionFieldMap, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

@[simp]
theorem functionFieldMap_monomial (f : B →+ C) (hf : Function.Injective f) (x : B) :
    functionFieldMap k f hf (monomial k (Multiplicative.ofAdd x)) =
      monomial k (Multiplicative.ofAdd (f x)) := by
  simp [monomial_ofAdd]

@[simp]
theorem functionFieldMap_id :
    functionFieldMap k (AddMonoidHom.id B) Function.injective_id = AlgHom.id k _ := by
  apply functionField_hom_ext
  simp

theorem functionFieldMap_comp {D : Type*} [AddCommGroup D] [Module ℤ D] [Module.Free ℤ D]
    (f : B →+ C) (g : C →+ D) (hf : Function.Injective f) (hg : Function.Injective g) :
    functionFieldMap k (g.comp f) (hg.comp hf) =
      (functionFieldMap k g hg).comp (functionFieldMap k f hf) := by
  apply functionField_hom_ext
  simp

/-- The fraction ring equivalence induced by a lattice equivalence acts by the pullback
along its underlying additive homomorphism. -/
@[simp]
theorem algEquivOfAlgEquiv_domCongr_toAlgHom (e : B ≃+ C) :
    (IsFractionRing.algEquivOfAlgEquiv (AddMonoidAlgebra.domCongr k k e) :
      FunctionField k B ≃ₐ[k] FunctionField k C).toAlgHom =
      functionFieldMap k e.toAddMonoidHom
        (by simpa only [AddEquiv.coe_toAddMonoidHom] using e.injective) := by
  apply functionField_hom_ext
  intro x
  rw [AlgEquiv.toAlgHom_apply, functionFieldMap_monomial]
  simp [monomial_ofAdd]

end Free

end QPainleve.CharacterTorus
