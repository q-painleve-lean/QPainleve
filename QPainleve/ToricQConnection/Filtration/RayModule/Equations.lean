/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.Restriction
public import QPainleve.Algebra.Module.Filtration.Intersection.Defect
import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner

/-!
# Linear equations for morphisms of ray modules

A single linear map records the two partial intertwining equations.
Restriction identifies the morphism module with its kernel, with no
choice of bases and without assuming the kernel commutes with base change.
-/

public noncomputable section

open scoped Pointwise
open CategoryTheory Module Submodule TauCeti Function LinearMap.GeneralLinearGroup

namespace QPainleve.IntegralTorus.RayModule

universe u w

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {v : ι → L}
    (X Y : RayModule.{u, w} o h q v)

variable {u₀ : L} {m : Dual ℤ L} (hm : m u₀ = 1) (c : ι → ℤ)

local notation "H(" Z "," t ")" => intersectionStep (step Z) t
local notation "p(" Z ")" => rayOperatorEquiv o h q hm (action Z)
local notation "β" => o.intersectionForm u₀
local notation "a" => m ∘ v
local notation "bF" => β ∘ v
local notation "D(" t ")" => H(X,c ⊔ (c - t))
local notation "W(" t ")" => H(Y,c ⊓ (c + t))
local notation "A" => H(X,c) →ₗ[R] H(Y,c)
local notation "B" => (D(a) →ₗ[R] W(a)) × (D(bF) →ₗ[R] W(bF))

/-- The two commutation equations, with separate bounds for each operator. -/
def homEquations : A →ₗ[R] B :=
  (intersectionStepDefect (b := a) (T := p(X).X.val) (S := p(Y).X.val)
    X.antitone Y.antitone
    (fun i n ↦ by
      have hmap := (X.equivariant i).X_smul X.action hm (n - a i)
      simp only [Function.comp_apply, sub_add_cancel] at hmap
      rw [← hmap]
      exact comap_map_eq_of_injective (toLinearEquiv p(X).X).injective _)
    (fun i n ↦ ((Y.equivariant i).X_smul Y.action hm n).le) c c).prod
  (intersectionStepDefect (b := bF) (T := p(X).F.val) (S := p(Y).F.val)
    X.antitone Y.antitone
    (fun i n ↦ by
      have hmap := (X.equivariant i).F_smul X.action hm (n - bF i)
      simp only [Function.comp_apply, sub_add_cancel] at hmap
      rw [← hmap]
      exact comap_map_eq_of_injective (toLinearEquiv p(X).F).injective _)
    (fun i n ↦ ((Y.equivariant i).F_smul Y.action hm n).le) c c)

local notation "Δ" => homEquations X Y hm c

theorem homEquations_def : Δ =
    (intersectionStepDefect (b := a) (T := p(X).X.val) (S := p(Y).X.val)
      X.antitone Y.antitone
      (fun i n ↦ by
        have hmap := (X.equivariant i).X_smul X.action hm (n - a i)
        simp only [Function.comp_apply, sub_add_cancel] at hmap
        rw [← hmap]
        exact comap_map_eq_of_injective (toLinearEquiv p(X).X).injective _)
      (fun i n ↦ ((Y.equivariant i).X_smul Y.action hm n).le) c c).prod
    (intersectionStepDefect (b := bF) (T := p(X).F.val) (S := p(Y).F.val)
      X.antitone Y.antitone
      (fun i n ↦ by
        have hmap := (X.equivariant i).F_smul X.action hm (n - bF i)
        simp only [Function.comp_apply, sub_add_cancel] at hmap
        rw [← hmap]
        exact comap_map_eq_of_injective (toLinearEquiv p(X).F).injective _)
      (fun i n ↦ ((Y.equivariant i).F_smul Y.action hm n).le) c c) := by rfl

/-- Evaluate the coordinate-operator equation in the ambient module. -/
@[simp] theorem coe_homEquations_fst_apply (f : A) (x : D(a)) :
    ((Δ f).1 x).val =
      (f ⟨p(X).X • x.val, (inf_comap_intersectionStep X.antitone (fun i n ↦ by
        have hmap := (X.equivariant i).X_smul X.action hm (n - a i)
        simp only [Function.comp_apply, sub_add_cancel] at hmap
        rw [← hmap]
        exact comap_map_eq_of_injective (toLinearEquiv p(X).X).injective _) c).ge
        x.prop |>.2⟩).val -
        p(Y).X •
          (f ⟨x.val, antitone_intersectionStep X.step X.antitone le_sup_left x.prop⟩).val := by
  rw [homEquations_def, LinearMap.prod_apply]
  exact coe_intersectionStepDefect_apply _ _ _ _ _ _ f x

/-- Evaluate the shift-operator equation in the ambient module. -/
@[simp] theorem coe_homEquations_snd_apply (f : A) (x : D(bF)) :
    ((Δ f).2 x).val =
      (f ⟨p(X).F • x.val, (inf_comap_intersectionStep X.antitone (fun i n ↦ by
        have hmap := (X.equivariant i).F_smul X.action hm (n - bF i)
        simp only [Function.comp_apply, sub_add_cancel] at hmap
        rw [← hmap]
        exact comap_map_eq_of_injective (toLinearEquiv p(X).F).injective _) c).ge
        x.prop |>.2⟩).val -
        p(Y).F •
          (f ⟨x.val, antitone_intersectionStep X.step X.antitone le_sup_left x.prop⟩).val := by
  rw [homEquations_def, LinearMap.prod_apply]
  exact coe_intersectionStepDefect_apply _ _ _ _ _ _ f x

/-- At every cut, solutions of the equations are precisely the partial intertwiners. -/
theorem mem_ker_homEquations_iff (f : A) :
    f ∈ LinearMap.ker (Δ) ↔
      (∀ x y : H(X,c), p(X).X • x.val = y.val → (f y).val = p(Y).X • (f x).val) ∧
        ∀ x y : H(X,c), p(X).F • x.val = y.val → (f y).val = p(Y).F • (f x).val := by
  rw [homEquations_def, LinearMap.ker_prod, mem_inf]
  erw [mem_ker_intersectionStepDefect_iff, mem_ker_intersectionStepDefect_iff]
  rfl

/-- Every restricted morphism satisfies both equations, even at cuts
that do not generate the ambient module. -/
theorem restrictHom_mem_ker_homEquations (g : X ⟶ Y) :
    restrictHom X Y c g ∈ LinearMap.ker (Δ) := by
  rw [mem_ker_homEquations_iff]
  obtain ⟨hX, hF⟩ :=
    (semiconj_rayOperatorEquiv_iff X.action Y.action g.linear hm).mpr g.intertwine
  constructor
  · intro x y heq
    rw [coe_restrictHom_apply, coe_restrictHom_apply, ← heq, hX]
  · intro x y heq
    rw [coe_restrictHom_apply, coe_restrictHom_apply, ← heq, hF]

/-- The identity map on any cut solves the intertwining equations. -/
theorem id_mem_ker_homEquations :
    (LinearMap.id : H(X,c) →ₗ[R] H(X,c)) ∈ LinearMap.ker (homEquations X X hm c) := by
  rw [← restrictHom_id c]
  exact restrictHom_mem_ker_homEquations X X hm c (𝟙 X)

/-- Solutions of the intertwining equations at a fixed cut are closed under
composition, with no looseness hypothesis on the cut. -/
theorem comp_mem_ker_homEquations {Z : RayModule.{u, w} o h q v}
    {f : H(X,c) →ₗ[R] H(Y,c)} {g : H(Y,c) →ₗ[R] H(Z,c)}
    (hf : f ∈ LinearMap.ker (homEquations X Y hm c))
    (hg : g ∈ LinearMap.ker (homEquations Y Z hm c)) :
    g.comp f ∈ LinearMap.ker (homEquations X Z hm c) := by
  rw [mem_ker_homEquations_iff] at hf hg ⊢
  exact ⟨fun x y heq ↦ hg.1 (f x) (f y) (hf.1 x y heq).symm,
    fun x y heq ↦ hg.2 (f x) (f y) (hf.2 x y heq).symm⟩

variable [Finite ι] (hv : Injective v) (hu : ∀ i, IsPrimitive (v i))
    (hb : ∀ i : ι, o.intersectionForm u₀ (v i) ≠ 0)
    {d e : ι → ℤ} (hs : Surjective (filtrationDiagonal X.step d))
    (hc : c ≤ e) (hx : c ≤ e + m ∘ v) (hd : e ⊔ (e + o.intersectionForm u₀ ∘ v) ≤ d)

/-- Morphisms are linearly identified with the kernel by restriction
once the source cut has enough room for both shifts. -/
def homEquivKer : (X ⟶ Y) ≃ₗ[R] LinearMap.ker (Δ) := by
  refine LinearEquiv.ofBijective ((restrictHom X Y c).codRestrict _
    (restrictHom_mem_ker_homEquations X Y hm c)) ?_
  rw [bijective_iff_existsUnique]
  intro f
  simp only [Subtype.ext_iff, LinearMap.codRestrict_apply]
  exact (existsUnique_restrictHom_eq_iff X Y hm hv hu hb hs hc hx hd f.val).mpr
    ((mem_ker_homEquations_iff X Y hm c f.val).mp f.prop)

@[simp] theorem homEquivKer_apply (g : X ⟶ Y) :
    (homEquivKer X Y hm c hv hu hb hs hc hx hd g).val = restrictHom X Y c g := by rfl

@[simp] theorem restrictHom_homEquivKer_symm (f : LinearMap.ker (Δ)) :
    restrictHom X Y c ((homEquivKer X Y hm c hv hu hb hs hc hx hd).symm f) = f.val := by
  rw [← homEquivKer_apply X Y hm c hv hu hb hs hc hx hd, LinearEquiv.apply_symm_apply]

include hm hv hu hb hs hc hx hd in
/-- Restriction to a cut with room for both shifts is injective on morphisms. -/
theorem restrictHom_injective : Injective (restrictHom X Y c) :=
  fun _ _ h ↦ (homEquivKer X Y hm c hv hu hb hs hc hx hd).injective (Subtype.ext h)

include hv hu hb hs hc hx hd in
/-- The image of restriction on a sufficiently loose cut is exactly the kernel
of the two intertwining equations. -/
theorem range_restrictHom :
    LinearMap.range (restrictHom X Y c) = LinearMap.ker (Δ) :=
  le_antisymm
    (by rintro _ ⟨g, rfl⟩; exact restrictHom_mem_ker_homEquations X Y hm c g)
    fun f hf ↦ ⟨(homEquivKer X Y hm c hv hu hb hs hc hx hd).symm ⟨f, hf⟩,
      restrictHom_homEquivKer_symm X Y hm c hv hu hb hs hc hx hd ⟨f, hf⟩⟩

end QPainleve.IntegralTorus.RayModule
