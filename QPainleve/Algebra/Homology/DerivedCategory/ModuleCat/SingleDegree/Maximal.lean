/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Localization

/-! # Detecting finite projectives in one degree on closed fibres -/

public section

open CategoryTheory CategoryTheory.Limits ModuleCat TauCeti TauCeti.DerivedDeRham

universe u w

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (K : DerivedCategory (ModuleCat.{u} R)) (hb : TStructure.t.minus K)
    (hK : ∀ i, Module.FinitePresentation R ((homologyFunctor (ModuleCat R) i).obj K))

include hb hK

/-- If every closed fibre is concentrated in degree `n` and finite dimensional,
the complex is a shifted finite projective. The fibre dimensions may vary. -/
theorem exists_iso_singleFunctor_projective_of_forall_isMaximal (n : ℤ)
    (h : ∀ (I : Ideal R) [I.IsMaximal], ∃ r, (⟨I, inferInstance⟩ : PrimeSpectrum R) ∈
      K.singleDegreeHomologyRankLocus n r) :
    ∃ P : ModuleCat.{u} R, finiteProjectiveModules R P ∧
      Nonempty (K ≅ (singleFunctor _ n).obj P) := by
  have he (I : Ideal R) [I.IsMaximal] :
      (∀ i, i ≠ n → Subsingleton (LocalizedModule I.primeCompl
        ((homologyFunctor (ModuleCat R) i).obj K))) ∧
        Module.Free (Localization.AtPrime I) (LocalizedModule I.primeCompl
          ((homologyFunctor (ModuleCat R) n).obj K)) := by
    obtain ⟨r, hr⟩ := h I
    obtain ⟨hz, hf, _⟩ := (K.mem_singleDegreeHomologyRankLocus_iff_mem_freeLocus hb hK
      ⟨I, inferInstance⟩ n r).mp hr
    exact ⟨fun i hi ↦ Module.notMem_support_iff.mp (hz i hi), hf⟩
  have hz (i : ℤ) (hi : i ≠ n) : IsZero ((homologyFunctor _ i).obj K) := by
    let M := (homologyFunctor (ModuleCat R) i).obj K
    exact ModuleCat.isZero_iff_subsingleton.mpr (Module.subsingleton_of_localization_maximal
      (R := R) (fun I _ ↦ LocalizedModule I.primeCompl M)
      (fun I _ ↦ LocalizedModule.mkLinearMap I.primeCompl M) (fun I _ ↦ (he I).1 i hi))
  have := hK n
  refine (exists_iso_singleFunctor_iff (finiteProjectiveModules R) K n).mpr ⟨hz, ?_⟩
  refine finiteProjectiveModules_iff.mpr ⟨inferInstance, ?_⟩
  apply Module.projective_of_localization_maximal
  intro I hI
  exact @Module.Projective.of_free _ _ _ _ _ (he I).2

/-- A fixed rank need only be tested at maximal ideals. In particular,
perfection of the complex is a conclusion of the fibre test. -/
theorem singleDegreeProperty_iff_forall_isMaximal (n : ℤ) (r : ℕ) :
    singleDegreeProperty R n r K ↔
      ∀ (I : Ideal R) [I.IsMaximal], (⟨I, inferInstance⟩ : PrimeSpectrum R) ∈
        K.singleDegreeHomologyRankLocus n r := by
  rw [singleDegreeProperty_def]
  refine ⟨fun h I _ ↦ ?_, fun h ↦ ?_⟩
  · rw [h.2]
    trivial
  obtain ⟨P, hP, ⟨e⟩⟩ := K.exists_iso_singleFunctor_projective_of_forall_isMaximal hb hK n
    fun I _ ↦ ⟨r, h I⟩
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hP
  have hp := (ModuleCat.isPerfect_single P n).of_iso e.symm
  refine ⟨hp, Set.eq_univ_of_forall fun p ↦ ?_⟩
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ p.isPrime.ne_top
  exact ((PrimeSpectrum.le_iff_specializes p ⟨I, inferInstance⟩).mp hle).mem_open
    (K.isOpen_singleDegreeHomologyRankLocus hp n r) (h I)

end DerivedCategory
