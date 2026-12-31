/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Polynomial.Laurent.Torsion
public import TauCeti.Algebra.Module.LocalizedModule.Saturation
import QPainleve.Algebra.Module.Filtration.Orbit.LocallyFinite

/-!
# Laurent saturation does not change principal parts at a moving step

An exhaustive filtration shifted by a nonzero amount by the Laurent
variable need not be separated. In the quotient by any Laurent submodule
the induced filtration still has the same shift. Thus every torsion
class belongs to every step there. In particular a submodule and its
saturation have the same image modulo each original step.
-/

public section

open scoped nonZeroDivisors
open LaurentPolynomial LinearMap

namespace Submodule

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    {P : ℤ → Submodule K M} {b : ℤ}
    (ha : Antitone P) (hex : ⨆ j, P j = ⊤)
    (ht : ∀ j, (P j).map (Algebra.lsmul K K M (T 1 : K[T;T⁻¹])) = P (j + b))
    (hb : b ≠ 0)

variable {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    {f : M →ₗ[K[T;T⁻¹]] W} [IsLocalizedModule K[T;T⁻¹]⁰ f]
    {L : Type*} [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsLocalization K[T;T⁻¹]⁰ L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    {S U : Submodule K[T;T⁻¹] M}

section

include ha hex ht hb

/-- After taking the quotient by any Laurent submodule, a torsion class
has a representative in each step, with no bound on its denominator. -/
theorem torsion_le_map_mkQ_of_shift (S : Submodule K[T;T⁻¹] M) (n : ℤ) :
    (torsion K[T;T⁻¹] (M ⧸ S)).restrictScalars K ≤ (P n).map (S.mkQ.restrictScalars K) := by
  let f := S.mkQ.restrictScalars K
  let X := Algebra.lsmul K K (M ⧸ S) (T 1 : K[T;T⁻¹])
  have hi : Function.Injective X := (isUnit_T _).smul_bijective.injective
  have he : ⨆ j, (P j).map f = ⊤ := by
    rw [← map_iSup, hex, map_top, range_eq_top]
    exact S.mkQ_surjective
  have h (j : ℤ) : ((P j).map f).map X = (P (j + b)).map f := by
    have hc : X.comp f = f.comp (Algebra.lsmul K K M (T 1 : K[T;T⁻¹])) :=
      LinearMap.ext fun x ↦ (map_smul S.mkQ _ x).symm
    rw [← Submodule.map_comp, hc, Submodule.map_comp, ht]
  rw [← Module.End.locallyFiniteSubmodule_lsmul_T_one]
  refine (Module.End.locallyFiniteSubmodule_le_iInf_of_shift
    (F := fun j ↦ (P j).map f) (fun _ _ hle ↦ map_mono (ha hle)) he ?_ hb).trans
      (iInf_le _ n)
  intro j x
  rw [← h, ← mem_comap, comap_map_eq_of_injective hi]

/-- At each step the image of a Laurent submodule is unchanged by saturation. -/
theorem map_mkQ_saturation_eq_of_shift (S : Submodule K[T;T⁻¹] M) (n : ℤ) :
    ((saturation K[T;T⁻¹]⁰ S).restrictScalars K).map (P n).mkQ =
      (S.restrictScalars K).map (P n).mkQ := by
  refine le_antisymm ?_ (map_mono (restrictScalars_mono K ((saturation _).le_closure S)))
  rw [map_le_iff_le_comap, comap_map_mkQ, saturation_eq_comap_torsion']
  have h := comap_mono (f := S.mkQ.restrictScalars K)
    (torsion_le_map_mkQ_of_shift ha hex ht hb S n)
  rw [comap_map_eq, ker_restrictScalars, ker_mkQ] at h
  exact h

variable (h : span L (f '' S) = span L (f '' U))

include h

/-- Only the rational span matters for the principal parts at any order.
Neither submodule needs to be finitely generated. -/
theorem map_mkQ_eq_of_span_image_eq_of_shift (n : ℤ) :
    (S.restrictScalars K).map (P n).mkQ = (U.restrictScalars K).map (P n).mkQ := by
  have he : saturation K[T;T⁻¹]⁰ S = saturation K[T;T⁻¹]⁰ U := by
    rw [← comap_localized' L _ f, ← comap_localized' L _ f, localized'_eq_span,
      localized'_eq_span, h]
  rw [← map_mkQ_saturation_eq_of_shift ha hex ht hb S, he,
    map_mkQ_saturation_eq_of_shift ha hex ht hb]

/-- Equality of principal parts also identifies all the jets obtained
by imposing another lower bound on the same row. -/
theorem map_mkQ_inf_eq_of_span_image_eq_of_shift (m n : ℤ) :
    ((S.restrictScalars K) ⊓ P m).map (P n).mkQ =
      ((U.restrictScalars K) ⊓ P m).map (P n).mkQ := by
  rcases le_total m n with hmn | hnm
  · have hc : ((P m).map (P n).mkQ).comap (P n).mkQ = P m := by
      rw [comap_map_mkQ, sup_eq_right.mpr (ha hmn)]
    rw [← hc, ← map_inf_eq_map_inf_comap, ← map_inf_eq_map_inf_comap,
      map_mkQ_eq_of_span_image_eq_of_shift ha hex ht hb h]
  · have hz (V : Submodule K M) : (V ⊓ P m).map (P n).mkQ = ⊥ :=
      bot_unique ((map_mono (inf_le_right.trans (ha hnm))).trans_eq (mkQ_map_self _))
    rw [hz, hz]

end

/-- A Laurent submodule lies in the full preimage of its rational span.
The two have the same principal parts at every cut of any exhaustive
decreasing filtration shifted by a nonzero amount by the Laurent variable. -/
theorem le_and_map_mkQ_eq_of_span_image_eq {V : Submodule L W}
    (hV : span L (f '' S) = V) :
    S ≤ (V.restrictScalars K[T;T⁻¹]).comap f ∧
      ∀ {F : ℤ → Submodule K M} {c : ℤ}, Antitone F → (⨆ j, F j) = ⊤ →
        (∀ j, (F j).map (Algebra.lsmul K K M (T 1 : K[T;T⁻¹])) = F (j + c)) → c ≠ 0 →
        ∀ n : ℤ, (S.restrictScalars K).map (F n).mkQ =
          (((V.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K).map (F n).mkQ := by
  have he : S.localized' L K[T;T⁻¹]⁰ f = V := by rwa [localized'_eq_span]
  refine ⟨(localized'gi L K[T;T⁻¹]⁰ f).gc _ _ |>.mp he.le, ?_⟩
  intro F c hF hex' ht' hc n
  refine map_mkQ_eq_of_span_image_eq_of_shift (f := f) (L := L) hF hex' ht' hc ?_ n
  rw [hV, ← localized'_eq_span L K[T;T⁻¹]⁰ f]
  exact ((localized'gi L K[T;T⁻¹]⁰ f).l_u_eq V).symm

end Submodule
