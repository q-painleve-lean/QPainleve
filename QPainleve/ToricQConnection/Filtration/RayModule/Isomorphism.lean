/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.Linear
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import QPainleve.Algebra.QuantumTorus.Ray.Grade
import QPainleve.Algebra.Module.Filtration.Diagonal.Isomorphism

/-!
# Detecting isomorphisms on simultaneous sections of ray modules

A single cut suffices at fixed grade ranks. Without any rank comparison
one can instead ask for surjectivity on the next cut. The tests allow
arbitrary coefficient rings and repeated directions.
-/

public section

open CategoryTheory Module Submodule TauCeti Function

namespace QPainleve.IntegralTorus.RayModule

universe u w

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {v : ι → L}
    {X Y : RayModule.{u, w} o h q v} (f : X ⟶ Y)

local notation "H(" Z "," c ")" => intersectionStep (step Z) c
local notation "G(" Z "," i ")" => Submodule.Subquotient (step Z i 0) (step Z i 1)

/-- An isomorphism induces a bijection on the simultaneous sections of
every cut, whether or not its diagonal is surjective. -/
theorem bijOn_intersectionStep [IsIso f] (c : ι → ℤ) :
    Set.BijOn f.linear H(X,c) H(Y,c) := by
  refine ⟨fun _ hx ↦ (mem_intersectionStep _).mpr fun i ↦
    f.mapsTo i _ (intersectionStep_le X.step i hx),
    ((isIso_iff f).mp inferInstance).1.1.injOn, fun y hy ↦ ?_⟩
  exact ⟨(inv f).linear y, (mem_intersectionStep _).mpr fun i ↦
    (inv f).mapsTo i _ (intersectionStep_le Y.step i hy), linear_apply_inv_linear_apply f y⟩

variable (hu : ∀ i, IsPrimitive (v i)) {c : ι → ℤ}
    (hy : Surjective (filtrationDiagonal Y.step (c + 1)))

include hu hy

private theorem isIso_of_bijOn_of_injective_grade
    (hx : Surjective (filtrationDiagonal X.step c))
    (hs : Set.BijOn f.linear H(X,c) H(Y,c)) (k : ι → ℤ)
    (hi : ∀ i, Surjective (Subquotient.map f.linear (f.mapsTo i (k i)) (f.mapsTo i (k i + 1))) →
      Injective (Subquotient.map f.linear (f.mapsTo i (k i)) (f.mapsTo i (k i + 1)))) :
    IsIso f := by
  have hsur (i : ι) : ∀ n, Surjective (Subquotient.map f.linear
      (f.mapsTo i n) (f.mapsTo i (n + 1))) := by
    have hlY := independentLifts_of_surjective_filtrationDiagonal
      (fun j ↦ le_inf (Y.antitone j (Int.le_add_one le_rfl)) le_rfl) hy
    have hY : Y.step i (c i) ≤ H(Y,c) ⊔ Y.step i (c i + 1) := by
      rw [intersectionStep_def]
      exact (hlY.iInf_sup_eq (Y.antitone i (Int.le_add_one le_rfl))).ge
    have ht := Subquotient.surjective_map_of_surjOn f.linear (intersectionStep_le X.step i)
      hY hs.surjOn (f.mapsTo i (c i)) (f.mapsTo i (c i + 1))
    exact (X.equivariant i).surjective_subquotient_map_of_surjective (Y.equivariant i)
      (hu i) f.intertwine (f.mapsTo i) ht
  apply (isIso_iff f).mpr
  refine f.linear.bijective_and_map_eq_of_bijOn_intersectionStep f.mapsTo
    X.antitone X.exhaustive Y.antitone (fun i ↦ by rw [Y.exhaustive i, sup_top_eq]) hx
    (fun i n ↦ (X.equivariant i).injective_subquotient_map_of_injective (Y.equivariant i)
      (hu i) f.intertwine (f.mapsTo i) (hi i (hsur i _)) n)
    (fun i n _ ↦ hsur i n) hs

/-- When source grade ranks do not exceed target grade ranks, an intertwiner
is invertible exactly when it induces a bijection on one cut. Ranks need
only be compared at closed points and on the degree-zero grades. -/
theorem isIso_iff_bijOn_intersectionStep_of_rankAtStalk_le
    (hx : Surjective (filtrationDiagonal X.step c))
    (hd : ∀ i (I : Ideal R) [I.IsMaximal],
      rankAtStalk (R := R) G(X,i) ⟨I, inferInstance⟩ ≤
        rankAtStalk (R := R) G(Y,i) ⟨I, inferInstance⟩) :
    IsIso f ↔ Set.BijOn f.linear H(X,c) H(Y,c) := by
  refine ⟨fun _ ↦ bijOn_intersectionStep f c, fun hs ↦ ?_⟩
  apply isIso_of_bijOn_of_injective_grade f hu hy hx hs 0
  intro i hsur
  let φ : G(X,i) →ₗ[R] G(Y,i) := Subquotient.map f.linear (f.mapsTo i 0) (f.mapsTo i 1)
  change Surjective φ at hsur
  change Injective φ
  have := X.finite i
  have := Y.finite i
  have := X.projective i
  have := Y.projective i
  exact (bijective_of_localized_maximal φ fun m _ ↦
    have := Module.free_of_flat_of_isLocalRing (R := Localization m.primeCompl)
      (P := LocalizedModule m.primeCompl G(X,i))
    have := Module.free_of_flat_of_isLocalRing (R := Localization m.primeCompl)
      (P := LocalizedModule m.primeCompl G(Y,i))
    OrzechProperty.bijective_of_surjective_of_finrank_le (LocalizedModule.map m.primeCompl φ)
      (LocalizedModule.map_surjective m.primeCompl φ hsur) (hd i m)).1

/-- Without comparing grade ranks, surjectivity on the next cut
supplements the bijection test. Both diagonals need only lift at
that tighter cut. -/
theorem isIso_iff_bijOn_intersectionStep_and_surjOn_intersectionStep_add_one
    (hx : Surjective (filtrationDiagonal X.step (c + 1))) :
    IsIso f ↔ Set.BijOn f.linear H(X,c) H(Y,c) ∧
      Set.SurjOn f.linear H(X,c + 1) H(Y,c + 1) := by
  refine ⟨fun _ ↦ ⟨bijOn_intersectionStep f c,
    (bijOn_intersectionStep f (c + 1)).surjOn⟩, ?_⟩
  rintro ⟨hs, ht⟩
  have ht' (i : ι) := X.antitone i (Int.le_add_one (le_refl (c i)))
  have hl : Surjective (filtrationDiagonal X.step c) := by
    rw [filtrationDiagonal_def] at hx ⊢
    exact Subquotient.surjective_pi_mkQ_of_le _ _ ht' hx
  refine isIso_of_bijOn_of_injective_grade f hu hy hl hs c fun i _ ↦
    Subquotient.injective_map_of_inf_comap_iInf_le f.linear
      (fun j ↦ f.mapsTo j (c j + 1))
      (independentLifts_of_surjective_filtrationDiagonal
        (fun j ↦ le_inf (ht' j) le_rfl) hx) ?_ (f.mapsTo i (c i))
  have hle : H(X,c) ⊓ H(Y,c + 1).comap f.linear ≤ H(X,c + 1) := by
    intro x hx'
    obtain ⟨y, hy', he⟩ := ht hx'.2
    exact hs.injOn (antitone_intersectionStep X.step X.antitone
      (show c ≤ c + 1 from fun _ ↦ Int.le_add_one le_rfl) hy') hx'.1 he ▸ hy'
  simpa only [intersectionStep_def, Pi.add_apply, Pi.one_apply] using hle

end QPainleve.IntegralTorus.RayModule
