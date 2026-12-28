/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.CategoryTheory.Sites.Descent.Quotient
import QPainleve.CategoryTheory.Subobject.Quotient
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc
public import TauCeti.CategoryTheory.Subobject.Limits
import QPainleve.CategoryTheory.Subobject.Image
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

/-!
# Effective descent of quasi-coherent filtration steps

We descend the quotient maps, then take the kernel. Every pullback preserves
epimorphisms, so the pairwise comparison of images supplies compatible quotient
maps even on nonflat refinements. Flatness of the original covering maps is used
only to recover the local subobjects from the global kernel.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

universe u

namespace AlgebraicGeometry.Scheme.Modules

local notation "img(" f ", " U ")" =>
  imageSubobject (CategoryTheory.Functor.map (pullback f) (Subobject.arrow U))

section Detection

variable {Y : Scheme.{u}} {M : Y.Modules} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {U V : Subobject M}

include hf

/-- Subobject containment is detected by the images of the inclusions on a cover.
Members of the cover need not individually be flat. -/
theorem le_of_pulled_le (h : ∀ j, imageSubobject ((pullback (f j)).map U.arrow) ≤
    imageSubobject ((pullback (f j)).map V.arrow)) : U ≤ V := by
  suffices he : U.arrow ≫ cokernel.π V.arrow = 0 by
    simpa using le_kernelSubobject _ _ he
  refine Scheme.Modules.Hom.ext_of_fpqc _ _ f hf fun j ↦ ?_
  rw [Functor.map_comp, Functor.map_zero]
  have hz : (img(f j, V)).arrow ≫ (pullback (f j)).map (cokernel.π V.arrow) = 0 :=
    imageSubobject_arrow_comp_eq_zero (by rw [← Functor.map_comp, cokernel.condition,
      Functor.map_zero])
  exact comp_eq_zero_of_imageSubobject_le (h j) hz

/-- Subobjects agree if their images agree fpqc locally. -/
theorem eq_of_pulled_eq (h : ∀ j, imageSubobject ((pullback (f j)).map U.arrow) =
    imageSubobject ((pullback (f j)).map V.arrow)) : U = V :=
  le_antisymm (le_of_pulled_le f hf fun j ↦ (h j).le)
    (le_of_pulled_le f hf fun j ↦ (h j).ge)

/-- A family of subobjects is exhaustive if its images are exhaustive on an fpqc cover. -/
theorem iSup_eq_top_of_pulled_eq_top {D : Type*} (V : D → Subobject M)
    (h : ∀ j, (⨆ s, imageSubobject ((pullback (f j)).map (V s).arrow)) = ⊤) : (⨆ s, V s) = ⊤ := by
  apply top_unique
  apply le_of_pulled_le f hf
  intro j
  exact (le_top.trans (h j).ge).trans
    (((pullback (f j)).monotone_imageSubobject_map_arrow M).le_map_iSup (s := V))

/-- A specified subobject is the intersection if its images are the
intersections of the corresponding images on the covering family. -/
theorem eq_iInf_of_pulled_eq_iInf {L : Type*} (A : L → Subobject M)
    (W : Subobject M)
    (h : ∀ j, img(f j, W) = ⨅ i, img(f j, A i)) : W = ⨅ i, A i := by
  apply le_antisymm
  · exact le_iInf fun i ↦ le_of_pulled_le f hf fun j ↦
      (h j).le.trans (iInf_le _ i)
  · apply le_of_pulled_le f hf
    intro j
    rw [h]
    exact ((pullback (f j)).monotone_imageSubobject_map_arrow M).map_iInf_le

/-- A family of subobjects is separated if its images are separated on an fpqc cover. -/
theorem iInf_eq_bot_of_pulled_eq_bot {D : Type*} (V : D → Subobject M)
    (h : ∀ j, (⨅ s, imageSubobject ((pullback (f j)).map (V s).arrow)) = ⊥) : (⨅ s, V s) = ⊥ := by
  refine (eq_iInf_of_pulled_eq_iInf f hf V ⊥ fun j ↦ ?_).symm
  simpa only [Subobject.bot_arrow, Functor.map_zero, imageSubobject_zero] using (h j).symm

/-- A map carries one subobject into another exactly when it does so on
the images over a cover. -/
theorem factors_iff_pulled {N : Y.Modules} {U : Subobject M} {V : Subobject N} (a : M ⟶ N) :
    V.Factors (U.arrow ≫ a) ↔
      ∀ j, (pulled (f j) V).Factors ((pulled (f j) U).arrow ≫ (pullback (f j)).map a) := by
  refine ⟨fun h j ↦ pulled_factors (f j) h, fun h ↦ ?_⟩
  rw [← imageSubobject_le_iff_factors, ← Subobject.exists_eq_imageSubobject]
  apply le_of_pulled_le f hf
  intro j
  rw [← pulled_eq_imageSubobject, ← pulled_eq_imageSubobject, pulled_exists,
    Subobject.exists_eq_imageSubobject, imageSubobject_le_iff_factors]
  exact h j

/-- Equality after transport by an isomorphism can be tested locally. -/
theorem mapIso_iff_pulled {N : Y.Modules} (e : M ≅ N)
    (U : Subobject M) (V : Subobject N) :
    Subobject.mapIsoToOrderIso e U = V ↔ ∀ j,
      Subobject.mapIsoToOrderIso ((pullback (f j)).mapIso e) (pulled (f j) U) =
        pulled (f j) V := by
  simp only [← pulled_mapIso]
  simp only [pulled_eq_imageSubobject]
  exact ⟨fun h j ↦ by rw [h], eq_of_pulled_eq f hf⟩

end Detection

/-- Pulling a subobject around either side of a commutative square gives the same
subobject under the canonical pullback comparison, without a flatness assumption. -/
theorem pulled_commSq {Y T U V : Scheme.{u}} {M : Y.Modules} (W : Subobject M)
    {p : T ⟶ U} {q : T ⟶ V} {g : U ⟶ Y} {h : V ⟶ Y} (s : CommSq p q g h) :
    Subobject.mapIsoToOrderIso ((pullbackCompIsoOfCommSq s).app M) (pulled p (pulled g W)) =
      pulled q (pulled h W) := by
  rw [pulled_eq_imageSubobject g W, pulled_eq_imageSubobject h W,
    pulled_eq_imageSubobject p, pulled_eq_imageSubobject q]
  exact (Functor.imageSubobject_map_comp_of_iso (pullbackCompIsoOfCommSq s) W.arrow).trans
    (Functor.imageSubobject_map_imageSubobject_arrow (pullback q)
      ((pullback h).map W.arrow)).symm

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*} {T : I → Scheme.{u}}
    (f : ∀ i, T i ⟶ Y) (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    (U : ∀ i, Subobject ((pullback (f i)).obj M))

local notation "p₁" => fun i j ↦ Limits.pullback.fst (f i) (f j)
local notation "p₂" => fun i j ↦ Limits.pullback.snd (f i) (f j)
local notation "H" => fun i j ↦ IsPullback.of_hasPullback (f i) (f j)

/-- The two images agree on every pairwise overlap after the canonical identification
of the two pullbacks of the ambient module. -/
def SubobjectsAgree : Prop :=
  ∀ i j, Subobject.mapIsoToOrderIso
    ((pullbackCompIsoOfCommSq ((H) i j).toCommSq).app M) (img((p₁) i j, U i)) =
      img((p₂) i j, U j)

/-- The overlap criterion uses the pullback comparison on each fibre product. -/
theorem subobjectsAgree_iff :
    SubobjectsAgree f U ↔ ∀ i j, Subobject.mapIsoToOrderIso
      ((pullbackCompIsoOfCommSq ((H) i j).toCommSq).app M) (img((p₁) i j, U i)) =
        img((p₂) i j, U j) := Iff.rfl

/-- Images of a global subobject agree on every overlap, even without flatness. -/
theorem subobjectsAgree_pulled (V : Subobject M) :
    SubobjectsAgree f (fun i ↦ img(f i, V)) := by
  intro i j
  have h := pulled_commSq V ((H) i j).toCommSq
  simp only [pulled_eq_imageSubobject] at h
  exact h

/-- To match the recomputed intersections it suffices to compare them
on both projections of every overlap. -/
theorem subobjectsAgree_iInf_of_comparison {L : Type*} (A : L → Subobject M)
    (hl : ∀ j k, img((p₁) j k, ⨅ i, img(f j, A i)) = ⨅ i, img((p₁) j k, img(f j, A i)))
    (hr : ∀ j k, img((p₂) j k, ⨅ i, img(f k, A i)) = ⨅ i, img((p₂) j k, img(f k, A i))) :
    SubobjectsAgree f (M := M) (fun j ↦ ⨅ i, img(f j, A i)) := by
  rw [subobjectsAgree_iff]
  intro j k
  rw [hl, hr, OrderIso.map_iInf]
  exact iInf_congr fun i ↦ (subobjectsAgree_iff f _).mp (subobjectsAgree_pulled f (A i)) j k

include hf

/-- The quotients by the given quasi-coherent steps glue to a globally defined
map to a quasi-coherent module. -/
theorem exists_step_quotient [M.IsQuasicoherent] (hu : ∀ i, (U i : (T i).Modules).IsQuasicoherent)
    (h : SubobjectsAgree f U) :
    ∃ (N : Y.Modules) (_ : N.IsQuasicoherent) (g : M ⟶ N), ∀ i,
      ∃ e : (pullback (f i)).obj N ≅ cokernel (U i).arrow,
        (pullback (f i)).map g ≫ e.hom = cokernel.π (U i).arrow := by
  let A : QuasicoherentSheaf Y := ⟨M, inferInstance⟩
  let Q : ∀ i, QuasicoherentSheaf (T i) := fun i ↦
    ⟨cokernel (U i).arrow, isQuasicoherent_cokernel (U i).arrow⟩
  let π : ∀ i, (qcohPseudofunctor.map (f i).op.toLoc).toFunctor.obj A ⟶ Q i :=
    fun i ↦ ⟨cokernel.π (U i).arrow⟩
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor f hf
  have he : ∀ i ⦃Z : Scheme.{u}⦄ (p : Z ⟶ T i),
      Epi ((qcohPseudofunctor.map p.op.toLoc).toFunctor.map (π i)) := by
    intro i Z p
    exact (ObjectProperty.ι _).epi_of_epi_map
      (inferInstanceAs (Epi ((pullback p).map (cokernel.π (U i).arrow))))
  have ht := fun i j ↦ Functor.exists_map_cokernel_of_image_le
    (pullback ((p₁) i j)) (pullback ((p₂) i j)) (U i) (U j)
    ((pullbackCompIsoOfCommSq ((H) i j).toCommSq).app M).hom (by
      rw [← Subobject.exists_obj_imageSubobject, Subobject.exists_iso_map]
      exact (h i j).le)
  obtain ⟨N, g, hg⟩ := Pseudofunctor.exists_glue_quotients
    (F := qcohPseudofunctor) (f := f) (M := A) (Q := Q) π he
    (a := p₁) (b := p₂) H (fun i j ↦ by
      obtain ⟨t, ht⟩ := ht i j
      refine ⟨⟨t⟩, ?_⟩
      apply InducedCategory.hom_ext
      exact ht.trans (congrArg (· ≫ (pullback ((p₂) i j)).map (cokernel.π (U j).arrow))
        (qcohPseudofunctor_toDescentData_obj_hom f (i := i) (j := j) ((H) i j).toCommSq A).symm))
  refine ⟨N.obj, N.property, g.hom, fun i ↦ ?_⟩
  obtain ⟨e, he⟩ := hg i
  exact ⟨(ObjectProperty.ι _).mapIso e, congrArg InducedCategory.Hom.hom he⟩

/-- A compatible family of quasi-coherent filtration steps on a flat fpqc covering
family glues to a unique quasi-coherent subobject of the ambient module. -/
theorem existsUnique_subobject_of_subobjectsAgree [M.IsQuasicoherent] [∀ i, Flat (f i)]
    (hu : ∀ i, (U i : (T i).Modules).IsQuasicoherent) (h : SubobjectsAgree f U) :
    ∃! V : Subobject M, (V : Y.Modules).IsQuasicoherent ∧ ∀ i, img(f i, V) = U i := by
  obtain ⟨N, hN, g, hg⟩ := exists_step_quotient f hf U hu h
  have hc : ∀ i, img(f i, kernelSubobject g) = U i := by
    intro i
    obtain ⟨e, he⟩ := hg i
    rw [imageSubobject_mono, Functor.mk_map_kernelSubobject, ← kernelSubobject_comp_mono _ e.hom]
    refine (congrArg (fun p ↦ kernelSubobject p) he).trans ?_
    simp
  refine ⟨kernelSubobject g, ⟨?_, hc⟩, fun V hV ↦ eq_of_pulled_eq f hf fun i ↦
    (hV.2 i).trans (hc i).symm⟩
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (kernelSubobjectIso g).symm (isQuasicoherent_kernel g)

/-- Detect quasi-coherence of a subobject inside a quasi-coherent sheaf. -/
theorem isQuasicoherent_of_pulled [M.IsQuasicoherent] [∀ i, Flat (f i)] (V : Subobject M)
    (h : ∀ i, (pulled (f i) V : (T i).Modules).IsQuasicoherent) :
    (V : Y.Modules).IsQuasicoherent := by
  simp only [pulled_eq_imageSubobject] at h
  obtain ⟨_, ⟨hv, he⟩, _⟩ := existsUnique_subobject_of_subobjectsAgree f hf _ h
    (subobjectsAgree_pulled f V)
  rwa [eq_of_pulled_eq f hf he] at hv

/-- Matching quasi-coherent intersections give the global intersection,
without any finiteness assumption on the number of subobjects. -/
theorem iInf_of_subobjectsAgree [M.IsQuasicoherent] [∀ j, Flat (f j)]
    {L : Type*} (A : L → Subobject M)
    (hq : ∀ j, ((⨅ i, img(f j, A i) : Subobject _) : (T j).Modules).IsQuasicoherent)
    (h : SubobjectsAgree f (M := M) (fun j ↦ ⨅ i, img(f j, A i))) :
    ((⨅ i, A i : Subobject M) : Y.Modules).IsQuasicoherent ∧
      ∀ j, img(f j, ⨅ i, A i) = ⨅ i, img(f j, A i) := by
  obtain ⟨W, hw, _⟩ := existsUnique_subobject_of_subobjectsAgree f hf _ hq h
  rw [← eq_iInf_of_pulled_eq_iInf f hf A W hw.2]
  exact hw

/-- A family of quasi-coherent steps comes from a global quasi-coherent step exactly
when its images coincide over the pairwise overlaps of a flat fpqc covering family. -/
theorem existsUnique_subobject_iff [M.IsQuasicoherent] [∀ i, Flat (f i)]
    (hu : ∀ i, (U i : (T i).Modules).IsQuasicoherent) :
    (∃! V : Subobject M, (V : Y.Modules).IsQuasicoherent ∧ ∀ i, img(f i, V) = U i) ↔
      SubobjectsAgree f U := by
  refine ⟨?_, existsUnique_subobject_of_subobjectsAgree f hf U hu⟩
  rintro ⟨V, ⟨_, hV⟩, _⟩
  rw [← funext hV]
  exact subobjectsAgree_pulled f V

end AlgebraicGeometry.Scheme.Modules
