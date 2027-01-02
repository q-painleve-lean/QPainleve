/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Functor

/-!
# Detecting isomorphisms on the expansion steps

Bijectivity on just one step of a single labelled factor forces a
quantum torus intertwiner to be bijective on all sections. Monomials
transport bijectivity to every translate, and those translates exhaust
the module. Thus the isomorphism criterion needs no separate assumption
on the underlying map. Empty sets of labels are allowed.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection

universe u v w

variable {R : Type u} [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

variable {I : (projectiveLine R).IdealSheafData}
    {ι : Fin 2 → Type w} {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
variable {q : Rˣ} {hI : I.support.compl =
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1)}

namespace CyclicConnection

local notation "M(" E ")" => ObjectProperty.FullSubcategory.obj (sheaf (connection E))
local notation "H(" E ")" => Γ(M(E), U)
local notation "A(" E ")" => torusAction R q hI (connection E)
local notation "V(" E "," i "," j ")" => CyclicFactor.carrier (factor E i j)
local notation "F(" E "," i "," j ")" => CyclicFactor.shift (factor E i j)
local notation "C(" E "," i "," j ")" => CyclicFactor.flag (factor E i j)
local notation "J(" i "," j ")" => Fin (r i j + 1)

open scoped Pointwise

variable (E F : CyclicConnection.{u, v, w} q hI m a r) (i : Fin 2) (j : ι i) (l : Fin (r i j + 1))

theorem step_antitone : Antitone fun n ↦ E.step i j n l := by
  simp only [step_eq_expansionStep]
  exact (C(E,i,j)).expansionStep_antitone _ l

@[simp↓] theorem iSup_step : ⨆ n, E.step i j n l = ⊤ := by
  simp only [step_eq_expansionStep]
  exact (C(E,i,j)).iSup_expansionStep _ l

@[simp↓] theorem iInf_step : ⨅ n, E.step i j n l = LinearMap.ker (E.expansion i j) := by
  simp only [step_eq_expansionStep]
  exact (C(E,i,j)).iInf_expansionStep _ l

@[simp↓] theorem iUnion_step : ⋃ n, (E.step i j n l : Set H(E)) = Set.univ := by
  rw [← Submodule.coe_iSup_of_directed _ (E.step_antitone i j l).directed_le,
    iSup_step, Submodule.top_coe]

local notation "ε" => ite (i = 0) (1 : ℤ) (-1)

/-- The signed local degree of a character gives its translation on
every ordered stage, including the reciprocal chart at infinity. -/
theorem characterAction_smul_step (n x y : ℤ) :
    (A(E)).characterAction (x, y) • E.step i j n l =
      E.step i j (n + (m i j * (ε * x) + a i j * y)) l := by
  simp only [step_eq_expansionStep]
  exact (C(E,i,j)).characterAction_smul_expansionStep (s := ε) (by split <;> simp)
    (E.expansion_mem_intertwiners_and_span_eq_top i j).1 n l x y

variable {E F}

/-- An intertwiner taking one step bijectively to the corresponding
step does so at the same flag position in every degree. -/
theorem bijOn_step_of_bijOn_step {u : H(E) →ₗ[R] H(F)}
    (hu : u ∈ A(E).intertwiners A(F)) {n : ℤ}
    (hb : Set.BijOn u (E.step i j n l) (F.step i j n l)) (k : ℤ) :
    Set.BijOn u (E.step i j k l) (F.step i j k l) := by
  obtain ⟨b, c, hd⟩ := (C(E,i,j)).flag
  let x := ε * (b * (k - n))
  let y := c * (k - n)
  have he : n + (m i j * (ε * x) + a i j * y) = k := by
    have hs : ε * x = b * (k - n) := by
      by_cases hi : i = 0 <;> simp [x, hi]
    rw [hs, ← mul_assoc, show y = c * (k - n) from rfl, ← mul_assoc, ← add_mul, hd.cyclic.bezout]
    ring
  have ht (G : CyclicConnection.{u, v, w} q hI m a r) :
      (A(G)).characterAction (x, y) '' (G.step i j n l : Set H(G)) =
        (G.step i j k l : Set H(G)) := by
    rw [← he, ← G.characterAction_smul_step]
    rfl
  have hh : u ∘ (A(E)).characterAction (x, y) = (A(F)).characterAction (x, y) ∘ u := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, Operators.characterAction_apply,
      Operators.characterAction_apply]
    exact ((A(E)).mem_intertwiners_iff_semiconj_lift _ _).mp hu _ z
  rw [← ht E, ← ht F, ← Set.bijOn_comp_iff ((A(E)).characterAction (x, y)).injective.injOn, hh]
  exact ((A(F)).characterAction (x, y)).injective.bijOn_image.comp hb

/-- A single step detects bijectivity on the entire module of sections. -/
theorem bijective_of_bijOn_step {u : H(E) →ₗ[R] H(F)}
    (hu : u ∈ A(E).intertwiners A(F)) {n : ℤ}
    (hb : Set.BijOn u (E.step i j n l) (F.step i j n l)) : Function.Bijective u := by
  have h := Set.bijOn_iUnion_of_directed
    (s := fun k ↦ (E.step i j k l : Set H(E))) (E.step_antitone i j l).directed_le
    (bijOn_step_of_bijOn_step i j l hu hb)
  rwa [iUnion_step, iUnion_step, Set.bijOn_univ] at h

/-- The isomorphism induced on a labelled punctured factor. -/
def factorEquiv (φ : E ≅ F) : V(E,i,j) ≃ₗ[R⸨X⸩] V(F,i,j) :=
  LinearEquiv.ofLinearMap (φ.hom.factorMap i j) (φ.inv.factorMap i j)
    (by rw [← comp_factorMap, φ.inv_hom_id, id_factorMap])
    (by rw [← comp_factorMap, φ.hom_inv_id, id_factorMap])

@[simp] theorem factorEquiv_apply (φ : E ≅ F) (x : V(E,i,j)) :
    factorEquiv i j φ x = φ.hom.factorMap i j x := by rfl

@[simp] theorem factorEquiv_symm_apply (φ : E ≅ F) (x : V(F,i,j)) :
    (factorEquiv i j φ).symm x = φ.inv.factorMap i j x := by rfl

/-- An isomorphism identifies the whole periodic flag on each factor. -/
theorem bijOn_factorMap_lattice (φ : E ≅ F) (n : ℤ) :
    Set.BijOn (φ.hom.factorMap i j) ((C(E,i,j)).lattice n l) ((C(F,i,j)).lattice n l) := by
  refine (factorEquiv i j φ).toEquiv.bijOn' ?_ ?_
  · exact φ.hom.mapsTo_lattice i j n l
  · exact φ.inv.mapsTo_lattice i j n l

variable (E)

/-- Without factors at one end the completed module there is trivial.
Faithfulness of expansion on a projective module forces all sections to vanish. -/
theorem subsingleton_of_isEmpty [IsEmpty (ι i)] : Subsingleton H(E) := by
  let := laurentModuleAt R M(E) i
  have := (finite_projective_laurentModule R M(E) E.connection.sheaf.property i).2
  exact ((E.decomp i).injective.comp (injective_torusExpansion R M(E) i
    (by infer_instance))).subsingleton

variable (F) (k : ∀ i j, Fin (r i j + 1) → ℤ)

local notation "S" => stepFunctor (q := q) (hI := hI) (m := m) (a := a) k
local notation "Y(" E ")" => Functor.obj S E
local notation "ff" => fullyFaithfulStepFunctor (q := q) (hI := hI) (m := m) (a := a) k

/-- An intertwiner taking all selected steps bijectively to their
counterparts lifts to a unique isomorphism. The torus map is not
assumed to be an isomorphism. -/
theorem existsUnique_iso_hom_linear_eq_iff (u : H(E) →ₗ[R] H(F)) :
    (∃! φ : E ≅ F, φ.hom.linear = u) ↔
      u ∈ A(E).intertwiners A(F) ∧
        ∀ i j l, Set.BijOn u (E.step i j (k i j l) l) (F.step i j (k i j l) l) := by
  constructor
  · rintro ⟨φ, rfl, _⟩
    refine ⟨φ.hom.mem_intertwiners, fun i j l ↦ ?_⟩
    exact OperatorsWithSubmodules.bijOn_hom_linear
      ((stepFunctor k).mapIso φ) ⟨i, j, l⟩
  · intro h
    have hu : Function.Bijective u := by
      cases isEmpty_or_nonempty (ι 0) with
      | inl he =>
        have := E.subsingleton_of_isEmpty 0
        have := F.subsingleton_of_isEmpty 0
        exact Function.bijective_of_subsingleton' u
      | inr hn =>
        obtain ⟨j⟩ := hn
        exact bijective_of_bijOn_step 0 j 0 h.1 (h.2 0 j 0)
    let e := LinearEquiv.ofBijective u hu
    have hl := (OperatorsWithSubmodules.existsUnique_iso_hom_linear_eq_iff
      (X := Y(E)) (Y := Y(F)) e).mpr ⟨h.1, fun p ↦ h.2 p.1 p.2.1 p.2.2⟩
    refine Iff.mpr ((ff).isoEquiv.existsUnique_congr ?_) hl
    intro φ
    change _ ↔ ((S).map φ.hom).linear = _
    rw [stepFunctor_map_linear]
    rfl

variable {E F}

/-- Invertibility in the category with cyclic flags is detected on the
chosen translates, even if the underlying bundle map is not known to be
invertible. -/
theorem isIso_iff_forall_bijOn_step (f : E ⟶ F) :
    IsIso f ↔ ∀ i j l,
      Set.BijOn f.linear (E.step i j (k i j l) l) (F.step i j (k i j l) l) := by
  have h := E.existsUnique_iso_hom_linear_eq_iff F k f.linear
  rw [and_iff_right f.mem_intertwiners] at h
  refine Iff.trans ?_ h
  constructor
  · intro hf
    exact ⟨asIso f, rfl, fun _ hg ↦ Iso.ext (linear_injective hg)⟩
  · rintro ⟨φ, hφ, _⟩
    rw [← linear_injective hφ]
    infer_instance

end CyclicConnection

end QPainleve.ToricQConnection
