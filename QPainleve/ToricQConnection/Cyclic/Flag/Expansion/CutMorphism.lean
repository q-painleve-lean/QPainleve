/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Algebraization
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Morphism
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Intertwiner
import QPainleve.LinearAlgebra.Pi.Semilinear
import QPainleve.ToricQConnection.Cyclic.Flag.Detection

/-!
# Morphisms across the bundles of cyclic cuts

For a fixed torus map compatible with the local shifts, the extensions to
all simultaneous cuts can be tested on a small family. Each flag position
needs to be seen just once, independently on each ray. A single cut can
test a different position in every flag at either end.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.LaurentSeries
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

variable (R : Type u) [CommRing R]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable {M N : (projectiveLine R).Modules}
    [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Finite Γ(projectiveLine R, U(R)) Γ(N, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(N, U(R))]
    {ι : Fin 2 → Type*} [∀ i, Finite (ι i)] {A B : ∀ i, ι i → Type*}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]
    [∀ i j, Module R⟦X⟧ (A i j)] [∀ i j, Module R⸨X⸩ (A i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (A i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (A i j)]
    [∀ i j, AddCommGroup (B i j)] [∀ i j, Module R (B i j)]
    [∀ i j, Module R⟦X⟧ (B i j)] [∀ i j, Module R⸨X⸩ (B i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (B i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (B i j)]
    (π : ∀ i, torusExpansionModule R M i ≃ₗ[R⸨X⸩] ∀ j, A i j)
    (ρ : ∀ i, torusExpansionModule R N i ≃ₗ[R⸨X⸩] ∀ j, B i j)
    {L : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A i j)}
    {K : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (B i j)}
    {p p' : ∀ i, ι i → Rˣ} {F : ∀ i j, A i j ≃ₗ[R] A i j} {G : ∀ i j, B i j ≃ₗ[R] B i j}
    {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {t t' : ∀ i j, Fin (r i j) → R} {d d' : ∀ i j, Fin (r i j) → ℕ}
    (D : ∀ i j, CyclicEndFlag (p i j) (F i j) (m i j) (a i j) (t i j) (d i j) (L i j))
    (E : ∀ i j, CyclicEndFlag (p' i j) (G i j) (m i j) (a i j) (t' i j) (d' i j) (K i j))

local notation "Cut(" D "," π "," k "," s ")" => cutPolynomialLattices R D π k s
local notation "V(" D "," π "," k "," s ")" =>
  ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle Cut(D,π,k,s))
local notation "e(" D "," π "," k "," s ")" => PolynomialLattices.gluedSectionsEquiv R Cut(D,π,k,s)

variable (hs : ∀ i, Function.Injective fun j ↦ (a i j : ℚ) / m i j)

local notation "blockMap(" f "," i ")" => LinearMap.comp (LinearEquiv.toLinearMap (ρ i))
  (LinearMap.comp (torusExpansionMap R i f) (LinearEquiv.toLinearMap (LinearEquiv.symm (π i))))

variable {T : Type*} (k : T → ∀ i, ι i → ℤ) (s : T → ∀ i j, Fin (r i j + 1))
    (cover : ∀ i j l, l ≠ 0 ∨ l = Fin.last (r i j) → ∃ t, s t i j = l)

include hs cover

/-- On separated slopes, extension to the test bundles is equivalent
to respecting each ray bound on its own, in every degree. -/
theorem forall_existsUnique_app_cutPolynomialLattices_iff_of_cover
    (f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R)))
    (hb : ∀ i, Function.Semiconj blockMap(f,i)
      (fun x j ↦ F i j (x j)) (fun y j ↦ G i j (y j))) :
    (∀ t, ∃! φ : V(D,π,k t,s t) ⟶ V(E,ρ,k t,s t), ∀ x,
      e(E,ρ,k t,s t) (φ.app U(R) x) = f (e(D,π,k t,s t) x)) ↔
      ∀ i j n l x, π i x j ∈ (D i j).lattice n l →
        ρ i (torusExpansionMap R i f x) j ∈ (E i j).lattice n l := by
  simp only [existsUnique_app_gluedSectionsEquiv_iff, formalLatticeEquiv_cutPolynomialLattices]
  rw [forall_comm]
  refine forall_congr' fun i ↦ ?_
  have h := forall_mem_lattice_imp_iff_of_injective_slope (D i) (E i)
    (φ := RingHom.id R⟦X⟧) rfl (fun _ _ _ ↦ algebraMap_smul _ _ _) (hs i) (hb i)
    (fun t ↦ k t i) (fun t ↦ s t i) (cover i)
  simpa only [Set.MapsTo, SetLike.mem_coe, mem_cutLattice, (π i).surjective.forall,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using h

/-- Equality of bounds on each ray is detected on the same family
of bundles, now using extension by isomorphisms. -/
theorem forall_existsUnique_iso_cutPolynomialLattices_iff_of_cover
    (f : Γ(M, U(R)) ≃ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R)))
    (hb : ∀ i, Function.Semiconj blockMap(f.toLinearMap,i)
      (fun x j ↦ F i j (x j)) (fun y j ↦ G i j (y j))) :
    (∀ t, ∃! φ : V(D,π,k t,s t) ≅ V(E,ρ,k t,s t), ∀ x,
      e(E,ρ,k t,s t) (φ.hom.app U(R) x) = f (e(D,π,k t,s t) x)) ↔
      ∀ i j n l x, π i x j ∈ (D i j).lattice n l ↔
        ρ i (torusExpansionMap R i f.toLinearMap x) j ∈ (E i j).lattice n l := by
  simp only [existsUnique_iso_gluedSectionsEquiv_iff, formalLatticeEquiv_cutPolynomialLattices]
  rw [forall_comm]
  refine forall_congr' fun i ↦ ?_
  let g := LinearEquiv.ofBijective _ (bijective_torusExpansionMap R i f)
  have h := forall_mem_lattice_iff_of_injective_slope (D i) (hs i) (E i)
    (((π i).symm.trans g).trans (ρ i)) (hb i) (fun t ↦ k t i) (fun t ↦ s t i) (cover i)
  simpa only [mem_cutLattice, (π i).surjective.forall, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, g, LinearEquiv.ofBijective_apply] using h

omit cover hs in
private theorem exists_min_succ_eq {n r : ℕ} (hr : r ≤ n + 1)
    (j : Fin (r + 1)) (hj : j ≠ 0 ∨ j = Fin.last r) :
    ∃ t : Fin (n + 1), (⟨min (t.val + 1) r, by omega⟩ : Fin (r + 1)) = j := by
  refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hj
  dsimp
  omega

omit cover
variable {q : Fin 2 → Rˣ}
    (D' : ∀ i j, CyclicEndFlag (q i) (F i j) (m i j) (a i j) (t i j) (d i j) (L i j))
    (E' : ∀ i j, CyclicEndFlag (q i) (G i j) (m i j) (a i j) (t' i j) (d' i j) (K i j))

omit hs [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Finite Γ(projectiveLine R, U(R)) Γ(N, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(N, U(R))]
    [∀ i, Finite (ι i)] in
include D' E' in
private theorem semiconj_torusExpansionMap_of_forall
    (f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R)))
    {shift : Γ(M, U(R)) → Γ(M, U(R))}
    (hF : ∀ i j x, π i (torusExpansion R M i (shift x)) j = F i j (π i (torusExpansion R M i x) j))
    (hG : ∀ i j x, ρ i (torusExpansion R N i (f (shift x))) j =
      G i j (ρ i (torusExpansion R N i (f x)) j)) (i : Fin 2) :
    Function.Semiconj blockMap(f,i) (fun x j ↦ F i j (x j)) (fun y j ↦ G i j (y j)) := by
  let σ : R⸨X⸩ →+* R⸨X⸩ := (TauCeti.LaurentSeries.rescale (q i)).toRingEquiv
  let u (j : ι i) : A i j →ₛₗ[σ] A i j :=
    { toFun := F i j, map_add' := map_add _, map_smul' := (D' i j).semilinear }
  let v (j : ι i) : B i j →ₛₗ[σ] B i j :=
    { toFun := G i j, map_add' := map_add _, map_smul' := (E' i j).semilinear }
  have hc : blockMap(f,i).comp (π i).toLinearMap =
      (ρ i).toLinearMap.comp (torusExpansionMap R i f) := by
    apply LinearMap.ext
    intro x
    simp
  have he := semiconj_iff_of_comp_torusExpansionMap R i (π := (π i).toLinearMap)
    (π i).surjective (LinearMap.piMapₛₗ u) (LinearMap.piMapₛₗ v)
    (shift := shift) (fun x ↦ by
      rw [LinearMap.coe_piMapₛₗ]
      exact funext fun j ↦ hF i j x) hc
  simp only [LinearMap.coe_piMapₛₗ] at he
  exact he.mpr (fun x ↦ funext fun j ↦ hG i j x)

variable {n : ℕ} (hr : ∀ i j, r i j ≤ n + 1)
    (b : Fin (n + 1) → ∀ i, ι i → ℤ)

include hr

local notation "step(" w "," i "," j ")" =>
  Fin.mk (n := r i j + 1) (min (Fin.val w + 1) (r i j)) (Nat.lt_succ_of_le (min_le_right _ _))

/-- If all flags have length at most `n + 1`, that many simultaneous
tests on torus sections suffice to extend a horizontal map to every
bundle of cuts. Shorter flags stay at their last stage. Position zero
is the last position one degree later, even for an empty flag. -/
theorem forall_existsUnique_app_cutPolynomialLattices_iff_forall_mem_of_length_le
    (f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R)))
    {shift : Γ(M, U(R)) → Γ(M, U(R))}
    (hF : ∀ i j x, π i (torusExpansion R M i (shift x)) j = F i j (π i (torusExpansion R M i x) j))
    (hG : ∀ i j x, ρ i (torusExpansion R N i (f (shift x))) j =
      G i j (ρ i (torusExpansion R N i (f x)) j)) :
    (∀ k s, ∃! φ : V(D',π,k,s) ⟶ V(E',ρ,k,s), ∀ x,
      e(E',ρ,k,s) (φ.app U(R) x) = f (e(D',π,k,s) x)) ↔
      ∀ w i x, (∀ j, π i (torusExpansion R M i x) j ∈ (D' i j).lattice (b w i j) step(w,i,j)) →
        ∀ j, ρ i (torusExpansion R N i (f x)) j ∈ (E' i j).lattice (b w i j) step(w,i,j) := by
  have hb := semiconj_torusExpansionMap_of_forall R π ρ D' E' f hF hG
  let v (w : Fin (n + 1)) (i : Fin 2) (j : ι i) := step(w,i,j)
  have hc := forall_existsUnique_app_cutPolynomialLattices_iff_of_cover R π ρ D' E' hs b v
    (fun i j ↦ exists_min_succ_eq (hr i j)) f hb
  have ht (w) := existsUnique_app_gluedSectionsEquiv_iff R
    Cut(D',π,b w,v w) Cut(E',ρ,b w,v w) f
  simp only [↓mapsTo_formalLatticeEquiv_iff, Set.MapsTo, SetLike.mem_coe,
    mem_cutPolynomialLattices_chart] at ht
  refine Iff.trans ?_ (forall_congr' ht)
  refine ⟨fun h w ↦ h (b w) (v w), fun h k s ↦ ?_⟩
  rw [existsUnique_app_gluedSectionsEquiv_iff]
  simp only [formalLatticeEquiv_cutPolynomialLattices, Set.MapsTo, SetLike.mem_coe, mem_cutLattice]
  exact fun i x hx j ↦ hc.mp h i j _ _ x (hx j)

/-- For an identification of torus modules, the same number of
membership equivalences detects extension by isomorphisms to every cut. -/
theorem forall_existsUnique_iso_cutPolynomialLattices_iff_forall_mem_of_length_le
    (f : Γ(M, U(R)) ≃ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R)))
    {shift : Γ(M, U(R)) → Γ(M, U(R))}
    (hF : ∀ i j x, π i (torusExpansion R M i (shift x)) j = F i j (π i (torusExpansion R M i x) j))
    (hG : ∀ i j x, ρ i (torusExpansion R N i (f (shift x))) j =
      G i j (ρ i (torusExpansion R N i (f x)) j)) :
    (∀ k s, ∃! φ : V(D',π,k,s) ≅ V(E',ρ,k,s), ∀ x,
      e(E',ρ,k,s) (φ.hom.app U(R) x) = f (e(D',π,k,s) x)) ↔
      ∀ w i x, (∀ j, π i (torusExpansion R M i x) j ∈ (D' i j).lattice (b w i j) step(w,i,j)) ↔
        ∀ j, ρ i (torusExpansion R N i (f x)) j ∈ (E' i j).lattice (b w i j) step(w,i,j) := by
  have hb := semiconj_torusExpansionMap_of_forall R π ρ D' E' f.toLinearMap hF hG
  let v (w : Fin (n + 1)) (i : Fin 2) (j : ι i) := step(w,i,j)
  have hc := forall_existsUnique_iso_cutPolynomialLattices_iff_of_cover R π ρ D' E' hs b v
    (fun i j ↦ exists_min_succ_eq (hr i j)) f hb
  have ht (w) := existsUnique_iso_gluedSectionsEquiv_iff R
    Cut(D',π,b w,v w) Cut(E',ρ,b w,v w) f
  simp only [forall_mem_formalLatticeEquiv_iff, mem_cutPolynomialLattices_chart] at ht
  refine Iff.trans ?_ (forall_congr' ht)
  refine ⟨fun h w ↦ h (b w) (v w), fun h k s ↦ ?_⟩
  rw [existsUnique_iso_gluedSectionsEquiv_iff]
  simp only [formalLatticeEquiv_cutPolynomialLattices, mem_cutLattice]
  exact fun i x ↦ forall_congr' fun j ↦ hc.mp h i j _ _ x

end QPainleve.ToricQConnection.CyclicEndFlag
