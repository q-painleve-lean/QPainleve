/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.Index
import Mathlib.Algebra.Module.LocalizedModule.Exact
public import QPainleve.Algebra.Module.LocalizedModule.Away.Polynomial

/-!
# Localizing maps of rays

View the base and torus of each ray as polynomial modules, with the variable
acting by the circuit and the normal parameter respectively. Localization at
this common variable makes sense even for rays over different algebras.
-/

public section

open Function LinearMap Module

namespace QPainleve.ToricQConnection.LocalizedRay

variable {K R S T V W X : Type*} [Field K]
    [CommSemiring R] [Algebra K R] [CommSemiring S] [Algebra K S] [CommSemiring T] [Algebra K T]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

variable (A : LocalizedRay K R V)

/-- The normal parameter acting on the torus of a ray. -/
noncomputable def torusParameter : End K V :=
  letI := A.torusModule
  letI := A.torusTower
  Algebra.lsmul K K V A.parameter

@[simp] theorem torusParameter_apply (v : V) :
    letI := A.torusModule
    A.torusParameter v = A.parameter • v := by rfl

/-- Restriction to the torus intertwines the circuit with the parameter. -/
theorem toTorus_comp_circuitMap :
    A.toTorus ∘ₗ A.circuitMap = A.torusParameter ∘ₗ A.toTorus := by
  let := A.baseModule
  let := A.baseTower
  let := A.torusModule
  rw [A.circuitMap_eq_lsmul]
  ext x
  simp only [LinearMap.comp_apply, toTorus_apply]
  exact map_smul A.restriction A.parameter x

/-- The restriction map over the polynomial ring in the normal parameter. -/
noncomputable def polynomialRestriction :
    AEval' A.circuitMap →ₗ[Polynomial K] AEval' A.torusParameter :=
  A.toTorus.mapAEval A.toTorus_comp_circuitMap

theorem polynomialRestriction_def :
    A.polynomialRestriction = A.toTorus.mapAEval A.toTorus_comp_circuitMap := (rfl)

@[simp] theorem polynomialRestriction_apply_of (x : A.vertex 0) :
    A.polynomialRestriction (AEval'.of A.circuitMap x) =
      AEval'.of A.torusParameter (A.toTorus x) :=
  A.toTorus.mapAEval_apply_of A.toTorus_comp_circuitMap x

/-- Inverting the variable in the polynomial module of the circuit gives
the torus, regardless of the choice of parameter algebra. -/
instance isLocalizedModule_polynomialRestriction :
    IsLocalizedModule.Away Polynomial.X A.polynomialRestriction := by
  let := A.baseModule
  let := A.baseTower
  let := A.torusModule
  let := A.torusTower
  exact (IsLocalizedModule.away_X_iff_of_aeval A.parameter A.circuitMap_eq_lsmul
    (show A.torusParameter = Algebra.lsmul K K V A.parameter from rfl)
    A.polynomialRestriction A.restriction (fun x ↦ by
      rw [polynomialRestriction_apply_of, toTorus_apply])).mpr A.localized

variable (B : LocalizedRay K S W) (f : A.vertex 0 →ₗ[K] B.vertex 0)
    (hf : f ∘ₗ A.circuitMap = B.circuitMap ∘ₗ f)

private noncomputable def localizedMap :
    AEval' A.torusParameter →ₗ[Polynomial K] AEval' B.torusParameter :=
  IsLocalizedModule.map (.powers Polynomial.X) A.polynomialRestriction B.polynomialRestriction
    (f.mapAEval hf)

/-- The map of torus modules induced by a circuit-intertwining map at the base. -/
noncomputable def mapTorus : V →ₗ[K] W :=
  (AEval'.of B.torusParameter).symm.toLinearMap ∘ₗ
    (localizedMap A B f hf).restrictScalars K ∘ₗ (AEval'.of A.torusParameter).toLinearMap

/-- Localization commutes with the two restrictions to the torus. -/
@[simp↓] theorem mapTorus_toTorus (x : A.vertex 0) :
    mapTorus A B f hf (A.toTorus x) = B.toTorus (f x) := by
  have h := IsLocalizedModule.map_apply (.powers Polynomial.X) A.polynomialRestriction
    B.polynomialRestriction (f.mapAEval hf) (AEval'.of A.circuitMap x)
  rw [polynomialRestriction_apply_of, mapAEval_apply_of, polynomialRestriction_apply_of] at h
  exact congrArg (AEval'.of B.torusParameter).symm h

@[simp] theorem mapTorus_restriction (x : A.vertex 0) :
    letI := A.baseModule
    letI := A.torusModule
    letI := B.baseModule
    letI := B.torusModule
    mapTorus A B f hf (A.restriction x) = B.restriction (f x) := by
  simpa only [toTorus_apply] using mapTorus_toTorus A B f hf x

/-- The induced map intertwines the normal parameters on the torus. -/
theorem mapTorus_comp_torusParameter :
    mapTorus A B f hf ∘ₗ A.torusParameter = B.torusParameter ∘ₗ mapTorus A B f hf := by
  ext v
  have h := map_smul (localizedMap A B f hf) (Polynomial.X : Polynomial K)
    (AEval'.of A.torusParameter v)
  rw [AEval'.X_smul_of] at h
  exact (congrArg (AEval'.of B.torusParameter).symm h).trans (AEval'.of_symm_X_smul _ _)

/-- A parameter-intertwining map on the torus is determined by its values
on the restriction of the base vertex. -/
theorem mapTorus_unique {g : V →ₗ[K] W}
    (hg : g ∘ₗ A.torusParameter = B.torusParameter ∘ₗ g)
    (h : g ∘ₗ A.toTorus = B.toTorus ∘ₗ f) : g = mapTorus A B f hf := by
  have he : g.mapAEval hg = localizedMap A B f hf := by
    apply IsLocalizedModule.linearMap_ext (.powers Polynomial.X) A.polynomialRestriction
      B.polynomialRestriction
    rw [localizedMap, IsLocalizedModule.map_comp]
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (AEval'.of A.circuitMap).surjective x
    simp only [LinearMap.comp_apply, polynomialRestriction_apply_of, mapAEval_apply_of]
    exact congrArg (AEval'.of B.torusParameter) (DFunLike.congr_fun h x)
  ext v
  have hv := DFunLike.congr_fun he (AEval'.of A.torusParameter v)
  rw [mapAEval_apply_of] at hv
  exact congrArg (AEval'.of B.torusParameter).symm hv

@[simp] theorem mapTorus_id :
    mapTorus A A LinearMap.id (by rw [LinearMap.id_comp, LinearMap.comp_id]) = LinearMap.id := by
  unfold mapTorus localizedMap
  rw [mapAEval_id, IsLocalizedModule.map_id]
  rfl

@[simp] theorem mapTorus_zero :
    mapTorus A B 0 (by rw [LinearMap.zero_comp, LinearMap.comp_zero]) = 0 := by
  unfold mapTorus localizedMap
  rw [mapAEval_zero, map_zero]
  rfl

/-- Passing to the torus is additive on circuit-intertwining maps. -/
@[simp] theorem mapTorus_add (g : A.vertex 0 →ₗ[K] B.vertex 0)
    (hg : g ∘ₗ A.circuitMap = B.circuitMap ∘ₗ g) :
    mapTorus A B (f + g) (by rw [add_comp, comp_add, hf, hg]) =
      mapTorus A B f hf + mapTorus A B g hg := by
  unfold mapTorus localizedMap
  rw [mapAEval_add f hf g hg, map_add]
  rfl

/-- Scalar multiples of maps at the base induce the same scalar multiples
of maps on the torus. -/
@[simp] theorem mapTorus_smul (c : K) :
    mapTorus A B (c • f) (by rw [smul_comp, comp_smul, hf]) = c • mapTorus A B f hf := by
  unfold mapTorus localizedMap
  rw [mapAEval_smul f hf c, map_smul]
  ext v
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
    AEval.C_smul, map_smul]

/-- Passing from base maps to torus maps preserves composition. -/
theorem mapTorus_comp (C : LocalizedRay K T X) (g : B.vertex 0 →ₗ[K] C.vertex 0)
    (hg : g ∘ₗ B.circuitMap = C.circuitMap ∘ₗ g) :
    mapTorus A C (g ∘ₗ f)
      (by rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc]) =
      mapTorus B C g hg ∘ₗ mapTorus A B f hf := by
  unfold mapTorus localizedMap
  rw [mapAEval_comp f g hf hg, IsLocalizedModule.map_comp' _ _
    B.polynomialRestriction]
  rfl

/-- Membership of a base value in the image on the torus can be checked
after a finite number of circuits at the target. -/
theorem toTorus_mem_range_mapTorus_iff (y : B.vertex 0) :
    B.toTorus y ∈ range (mapTorus A B f hf) ↔
      ∃ n : ℕ, (B.circuitMap ^ n) y ∈ range f := by
  change AEval'.of B.torusParameter (B.toTorus y) ∈
    range (IsLocalizedModule.map (.powers Polynomial.X) A.polynomialRestriction
      B.polynomialRestriction (f.mapAEval hf)) ↔ _
  rw [← polynomialRestriction_apply_of, range_localizedMap_eq_localized₀_range,
    mem_localized₀_iff_of_aeval]
  simp only [of_mem_range_mapAEval_iff]

/-- A base value is killed on the torus precisely when a finite
iterate of the source circuit lies in the base kernel. -/
theorem toTorus_mem_ker_mapTorus_iff (x : A.vertex 0) :
    A.toTorus x ∈ ker (mapTorus A B f hf) ↔
      ∃ n : ℕ, (A.circuitMap ^ n) x ∈ ker f := by
  change AEval'.of A.torusParameter (A.toTorus x) ∈
    ker (IsLocalizedModule.map (.powers Polynomial.X) A.polynomialRestriction
      B.polynomialRestriction (f.mapAEval hf)) ↔ _
  rw [← polynomialRestriction_apply_of, ker_localizedMap_eq_localized₀_ker,
    mem_localized₀_iff_of_aeval]
  simp only [of_mem_ker_mapAEval_iff]

/-- A base inclusion induces an inclusion on the torus. -/
theorem injective_mapTorus (hi : Injective f) : Injective (mapTorus A B f hf) :=
  IsLocalizedModule.map_injective (.powers Polynomial.X) A.polynomialRestriction
    B.polynomialRestriction (f.mapAEval hf) ((f.mapAEval_injective_iff hf).mpr hi)

/-- A quotient at the base induces a quotient on the torus. -/
theorem surjective_mapTorus (hs : Surjective f) : Surjective (mapTorus A B f hf) :=
  IsLocalizedModule.map_surjective (.powers Polynomial.X) A.polynomialRestriction
    B.polynomialRestriction (f.mapAEval hf) ((f.mapAEval_surjective_iff hf).mpr hs)

/-- Localization carries any exact pair of circuit intertwiners to an
exact pair on the torus. -/
theorem exact_mapTorus (C : LocalizedRay K T X) (g : B.vertex 0 →ₗ[K] C.vertex 0)
    (hg : g ∘ₗ B.circuitMap = C.circuitMap ∘ₗ g) (he : Exact f g) :
    Exact (mapTorus A B f hf) (mapTorus B C g hg) :=
  IsLocalizedModule.map_exact (.powers Polynomial.X) A.polynomialRestriction
    B.polynomialRestriction C.polynomialRestriction (f.mapAEval hf) (g.mapAEval hg)
    ((f.mapAEval_exact_iff hf g hg).mpr he)

/-- Short exact data at the base, compatible with the three forward circuits.
The chains can have different lengths and parameter algebras. -/
structure BaseShortExact (A : LocalizedRay K R V) (B : LocalizedRay K S W)
    (C : LocalizedRay K T X) where
  /-- Inclusion at the base. -/
  incl : A.vertex 0 →ₗ[K] B.vertex 0
  /-- Projection at the base. -/
  proj : B.vertex 0 →ₗ[K] C.vertex 0
  /-- The first arrow is injective. -/
  injective : Injective incl
  /-- The base sequence is exact in the middle. -/
  exact : Exact incl proj
  /-- The second arrow is surjective. -/
  surjective : Surjective proj
  /-- The inclusion intertwines circuits. -/
  incl_comm : incl ∘ₗ A.circuitMap = B.circuitMap ∘ₗ incl
  /-- The projection intertwines circuits. -/
  proj_comm : proj ∘ₗ B.circuitMap = C.circuitMap ∘ₗ proj

variable {A B} {C : LocalizedRay K T X}

/-- Localization preserves a short exact sequence of base vertices. -/
theorem BaseShortExact.mapTorus_exact (e : BaseShortExact A B C) :
    Injective (mapTorus A B e.incl e.incl_comm) ∧
      Exact (mapTorus A B e.incl e.incl_comm) (mapTorus B C e.proj e.proj_comm) ∧
      Surjective (mapTorus B C e.proj e.proj_comm) :=
  ⟨injective_mapTorus A B _ _ e.injective,
    exact_mapTorus A B _ _ C _ _ e.exact, surjective_mapTorus B C _ _ e.surjective⟩

/-- For maps already given on the torus, compatibility with restriction
and the two parameter actions transports short exactness from the base. -/
theorem BaseShortExact.exact_of_comp_toTorus (e : BaseShortExact A B C)
    {i : V →ₗ[K] W} {p : W →ₗ[K] X}
    (hi : i ∘ₗ A.toTorus = B.toTorus ∘ₗ e.incl)
    (hp : p ∘ₗ B.toTorus = C.toTorus ∘ₗ e.proj)
    (hi' : i ∘ₗ A.torusParameter = B.torusParameter ∘ₗ i)
    (hp' : p ∘ₗ B.torusParameter = C.torusParameter ∘ₗ p) :
    Injective i ∧ Exact i p ∧ Surjective p := by
  rw [mapTorus_unique A B e.incl e.incl_comm hi' hi,
    mapTorus_unique B C e.proj e.proj_comm hp' hp]
  exact e.mapTorus_exact

end QPainleve.ToricQConnection.LocalizedRay
