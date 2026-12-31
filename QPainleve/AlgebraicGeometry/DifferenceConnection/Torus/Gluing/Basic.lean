/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Gluing.Morphisms
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Extension
import QPainleve.Algebra.Module.LinearMap.Adjoin
import QPainleve.AlgebraicGeometry.DifferenceConnection.HorizontalSections
import QPainleve.LinearAlgebra.DirectSum.Gluing.Adjacent

/-!
# Horizontal maps from two cuts of a gluing

On an affine chart the generic shift need only identify the two legs of a
valley. It may have poles on the chart, and the valley need not be the full
intersection in the generic fibre. The second leg of the source must span
the generic fibre to recover horizontality. The reverse construction only
tests preservation of the first leg.
-/

public section

open CategoryTheory AlgebraicGeometry QPainleve.DirectSum QPainleve.DirectSum.Gluing

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

attribute [local instance] Scheme.Modules.sectionsBaseModule Scheme.algebraOfOver

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    {A B : RationalDifferenceConnection σ} {U : X.Opens} [Nonempty U]
    {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    {K K' : Type*} [AddCommGroup K] [Module R K] [AddCommGroup K'] [Module R K']

local notation "H" => A.bundle.obj.presheaf.obj (Opposite.op U)
local notation "H'" => B.bundle.obj.presheaf.obj (Opposite.op U)
local notation "a" => A.bundle.sectionsToGenericFiber U
local notation "b" => B.bundle.sectionsToGenericFiber U
local notation "F" => A.toFrobeniusModule.obj.frobenius
local notation "G" => B.toFrobeniusModule.obj.frobenius

variable {q : Rˣ}
variable {l r : K →ₗ[R] Γ(A.bundle.obj, U)} {l' r' : K' →ₗ[R] Γ(B.bundle.obj, U)}
    {Z : (Module.End R Γ(A.bundle.obj, U))ˣ} {C : (Module.End R K)ˣ}
    {Z' : (Module.End R Γ(B.bundle.obj, U))ˣ} {C' : (Module.End R K')ˣ}
    {hu : ∀ x, Z.val (l x) = l (C.val x)}
    {hv : ∀ x, Z.val (r x) = (q : R) • r (C.val x)}
    {hu' : ∀ x, Z'.val (l' x) = l' (C'.val x)}
    {hv' : ∀ x, Z'.val (r' x) = (q : R) • r' (C'.val x)}

local notation "V" => (fun _ : ℤ ↦ ↥H)
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "V'" => (fun _ : ℤ ↦ ↥H')
local notation "L'" => (fun _ : ℤ ↦ l')
local notation "D'" => (fun _ : ℤ ↦ r')
local notation "ι" => vertex V id (· + 1) L D
local notation "ι'" => vertex V' id (· + 1) L' D'
local notation "P" => vertexSpan V id (· + 1) L D
local notation "Q" => vertexSpan V' id (· + 1) L' D'
local notation "p" => q.gluingOperators l r Z hu hv
local notation "p'" => q.gluingOperators l' r' Z' hu' hv'
local notation "I" => QPainleve.IntegralTorus.Operators.intertwiners (p) (p')
local notation "J" => (Functor.obj (toWithRationalHom σ) A ⟶ Functor.obj (toWithRationalHom σ) B)

variable (z : Γ(X, U)ˣ) (hz : ∀ s, Z.val s = z.val • s) (hz' : ∀ s, Z'.val s = z.val • s)
    (ha : ∀ x, A.bundle.sectionsToGenericFiber U (l x) =
      A.toFrobeniusModule.obj.frobenius (A.bundle.sectionsToGenericFiber U (r x)))
    (hb : ∀ x, B.bundle.sectionsToGenericFiber U (l' x) =
      B.toFrobeniusModule.obj.frobenius (B.bundle.sectionsToGenericFiber U (r' x)))

variable (A B)

include hb in
/-- The generic shift identifies the kernels of the two legs. Thus
each vertex embeds, even for a redundant presentation of the valley. -/
theorem vertex_injective_of_frobenius (i : ℤ) : Function.Injective (ι' i) := by
  refine (forall_vertex_injective_iff_ker_eq V' id (· + 1) L' D'
    (fun j ↦ lt_add_one j) Function.injective_id (add_left_injective 1)).mpr ?_ i
  intro j
  change LinearMap.ker l' = LinearMap.ker r'
  ext x
  have hi := B.bundle.sectionsToGenericFiber_injective U
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hi.eq_iff, ← hi.eq_iff, hb, map_zero]
  exact map_eq_zero_iff _ B.frobenius_bijective.injective

section

variable (hU : IsAffineOpen U)

include hz hz' ha hb hU in
/-- Preserving the two cuts at zero induces a unique rational horizontal
map agreeing with the intertwiner on every vertex. No edge map is
assumed injective or surjective. -/
theorem existsUnique_fiberMap_of_gluingIntertwiner (g : I)
    (hgen : Algebra.adjoin R {z.val, (z⁻¹).val} = ⊤)
    (hs : Submodule.span X.functionField (Set.range (fun x ↦ a (r x))) = ⊤)
    (hL : (P (Set.Iic 0)).map g.val ≤ Q (Set.Iic 0))
    (hR : (P (Set.Ici 0)).map g.val ≤ Q (Set.Ici 0)) :
    ∃! φ : J, ∀ s, ∃ t, (WithRationalHom.fiberMap φ).hom (a s) = b t ∧
      ∀ i, g.val (ι i s) = ι' i t := by
  have hi := B.vertex_injective_of_frobenius hb
  obtain ⟨f, ⟨hf, hx⟩, -⟩ :=
    q.existsUnique_vertexMap_of_map_Iic_le_of_map_Ici_le l r l' r' Z Z' hu hv hu' hv'
      (hi 0) g hL hR
  have := Scheme.Modules.isScalarTower_sectionsBaseModule R A.bundle.obj U
  have := Scheme.Modules.isScalarTower_sectionsBaseModule R B.bundle.obj U
  let m : H →ₗ[Γ(X, U)] H' :=
    { f.toAddMonoidHom with
      map_smul' := f.map_smul_of_adjoin_unit_eq_top z hgen fun s ↦ by
        rw [← hz, ← hz', hx] }
  obtain ⟨ψ, hψ, huψ⟩ := existsUnique_genericFiber_map_of_sections hU m
  have hc : ψ.hom.hom.comp F = (G).comp ψ.hom.hom := by
    apply LinearMap.ext_on_range hs
    intro x
    have he := congrArg g.val (vertex_left_eq_vertex_right V id (· + 1) L D 0 x)
    simp only [hf, id_eq] at he
    obtain ⟨y, hy⟩ := (vertex_eq_vertex_add_one_iff V' L' D' 0 (hi 0) (hi 1) _ _).mp he
    obtain ⟨e, e'⟩ := Prod.mk.inj (show (l' y, r' y) = (f (l x), f (r x)) from hy)
    change ψ.hom (F (a (r x))) = G (ψ.hom (a (r x)))
    rw [← ha, hψ, hψ]
    change b (f (l x)) = G (b (f (r x)))
    rw [← e, ← e', hb]
  have he := (A.comm_iff_semiconj_frobenius B ψ).mpr (DFunLike.congr_fun hc)
  refine ⟨WithRationalHom.homMk ψ he, fun s ↦ ⟨f s, ?_, fun i ↦ hf i s⟩, ?_⟩
  · erw [WithRationalHom.fiberMap_homMk]
    exact hψ s
  intro η hη
  apply WithRationalHom.hom_ext
  erw [WithRationalHom.fiberMap_homMk]
  apply huψ
  intro s
  obtain ⟨t, ht, h⟩ := hη s
  have et : t = f s := hi 0
    ((h 0).symm.trans (hf 0 s))
  exact ht.trans (congrArg (b) et)

include hU in
/-- A rational horizontal map acting on every vertex lifts to a regular
map with that action exactly when it preserves the missing lattices.
It suffices for one target vertex to embed. -/
theorem existsUnique_app_vertex_iff_forall_notMem
    {g : Gluing V id (· + 1) L D → Gluing V' id (· + 1) L' D'}
    {j : ℤ} (hj : Function.Injective (ι' j)) (φ : J)
    (hφ : ∀ s, ∃ t, (WithRationalHom.fiberMap φ).hom (a s) = b t ∧
      ∀ i, g (ι i s) = ι' i t) :
    (∃! f : A ⟶ B, ∀ i s, g (ι i s) = ι' i (f.hom.hom.hom.app U s)) ↔
      ∀ x ∉ U, ∀ v ∈ A.bundle.localLattice x,
        (WithRationalHom.fiberMap φ).hom v ∈ B.bundle.localLattice x := by
  choose T hT h using hφ
  rw [← existsUnique_app_eq_iff_forall_notMem φ hU hT]
  apply existsUnique_congr
  intro f
  exact ⟨fun hf s ↦ hj ((hf j s).symm.trans (h s j)), fun hf i s ↦ by rw [hf, h]⟩

end

include hz hz' ha hb in
/-- For a rational horizontal map defined on the chart, compatibility
with the first leg alone characterizes extension to the gluing. The
extension acts by the given map at every vertex and preserves all spans. -/
theorem existsUnique_gluingIntertwiner_iff_mapsTo
    (φ : J) {f : H →ₗ[R] H'}
    (hφ : ∀ s, (WithRationalHom.fiberMap φ).hom (a s) = b (f s)) :
    (∃! g : I, (∀ i s, g.val (ι i s) = ι' i (f s)) ∧ ∀ S, (P S).map g.val ≤ Q S) ↔
      Set.MapsTo f (Set.range l) (Set.range l') := by
  constructor
  · rintro ⟨g, ⟨hf, -⟩, -⟩
    have hi := B.vertex_injective_of_frobenius hb 0
    exact mapsTo_range_of_vertex 0 g.val (fun _ ↦ f) hf
      ((LinearMap.ker_eq_bot.mpr hi).le.trans bot_le)
  intro hm
  refine q.existsUnique_gluingIntertwiner l r l' r' Z Z' hu hv hu' hv' f ?_ ?_
  · intro s
    apply B.bundle.sectionsToGenericFiber_injective U
    erw [hz, hz', ← hφ, map_smulₛₗ, map_smul, hφ, map_smulₛₗ]
    rfl
  · intro x
    obtain ⟨y, e⟩ := hm (Set.mem_range_self x)
    refine ⟨y, e, ?_⟩
    have hc := (A.comm_iff_semiconj_frobenius B _).mp (WithRationalHom.comm φ)
    apply B.bundle.sectionsToGenericFiber_injective U
    apply B.frobenius_bijective.injective
    erw [← hb, e, ← hφ, ha, hc, hφ]

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
