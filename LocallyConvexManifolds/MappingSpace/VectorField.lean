/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexManifolds.MappingSpace.Ck
public import LocallyConvexManifolds.VectorField.LieAlgebra

/-!
# Smooth sections along the identity are smooth vector fields

The space `Γ_f` of smooth sections of `TM` along a map `f : M → M` (`SecSm`) is the model space
of the manifold of mappings `C^∞(M, M)` at `f` ([GN26, 4.2.1]). For `f = id` its elements are the
smooth vector fields on `M`: both are given by fiber coordinates `u : M → E` in the preferred
charts, and the two smoothness conditions agree.

## Main results

* `SecSm.mem_vecSubmodule`, `SmoothVectorField.mem_sectionSubmoduleCk`: the fiber coordinates of
  the smooth sections along the identity are those of the smooth vector fields.
* `SecSm.toVectorField`: the linear equivalence `Γ_id ≃ₗ[ℝ] V(M)`.

## Implementation notes

The map `f` is a continuous map with `f x = x` for all `x`, instead of the identity itself, so
that the statements apply to the identity of a group of diffeomorphisms without rewriting.

## References

* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis

namespace LocallyConvex.Manifolds

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [MBManifold E M]
  {f : C(M, M)}

open SmoothVectorField

/-- Along the identity, the local representative of a section in the charts `j`, `i` is the
local representative of the vector field in the chart `i`, composed with the transition map. -/
theorem localCoord_eq_localRep (hf : ∀ x, f x = x) (j i : atlas E M) (u : M → E) {x : E}
    (hx : x ∈ chartDomOpens f j i) :
    localCoord f j i u x = localRep i (fieldOf u) ((i.1 ∘ j.1.symm) x) := by
  have hs : j.1.symm x ∈ i.1.source := by
    have := (mem_chartDomOpens.1 hx).2
    rwa [hf] at this
  change tangentCoordChange (prefChart (f (j.1.symm x))) i (f (j.1.symm x)) (u (j.1.symm x)) =
    tangentCoordChange (prefChart (i.1.symm (i.1 (j.1.symm x)))) i
      (i.1.symm (i.1 (j.1.symm x))) (u (i.1.symm (i.1 (j.1.symm x))))
  rw [hf, i.1.left_inv hs]

/-- The fiber coordinates of a smooth vector field are those of a `C^ℓ` section along the
identity, for every `ℓ`. -/
theorem SmoothVectorField.mem_sectionSubmoduleCk (hf : ∀ x, f x = x) {u : M → E}
    (hu : u ∈ vecSubmodule E M) (ℓ : ℕ) : u ∈ sectionSubmoduleCk E E ℓ f := fun j i ↦ by
  have hsub : (chartDomOpens f j i : Set E) ⊆ j.1.target ∩ j.1.symm ⁻¹' i.1.source :=
    fun x hx ↦ by
      have h := mem_chartDomOpens.1 hx
      rw [hf] at h
      exact h
  have hmaps : MapsTo (i.1 ∘ j.1.symm) (chartDomOpens f j i : Set E) i.1.target :=
    fun x hx ↦ i.1.map_source (hsub hx).2
  exact ContDiffMBOn.congr_of_isOpen (chartDomOpens f j i).isOpen
    (fun x hx ↦ (localCoord_eq_localRep hf j i u hx).symm)
    (ContDiffMBOn.comp (g := localRep i (fieldOf u)) (f := i.1 ∘ j.1.symm)
      (chartDomOpens f j i).isOpen i.1.open_target (hu i ℓ)
      ((smoothMBOn_transition' j i ℓ).mono hsub) hmaps)

/-- The fiber coordinates of a smooth section along the identity are those of a smooth vector
field. -/
theorem SmoothVectorField.mem_vecSubmodule_of_forall (hf : ∀ x, f x = x) {u : M → E}
    (hu : ∀ ℓ, u ∈ sectionSubmoduleCk E E ℓ f) : u ∈ vecSubmodule E M := fun i ℓ ↦ by
  have hdom : ∀ y ∈ i.1.target, y ∈ chartDomOpens f i i := fun y hy ↦
    mem_chartDomOpens.2 ⟨hy, by rw [hf]; exact i.1.map_target hy⟩
  refine ContDiffMBOn.congr_of_isOpen i.1.open_target (fun y hy ↦ ?_)
    ((hu ℓ i i).mono fun y hy ↦ hdom y hy)
  rw [localCoord_eq_localRep hf i i u (hdom y hy), Function.comp_apply, i.1.right_inv hy]

namespace SecSm

/-- The fiber coordinates of a smooth section along the identity are those of a smooth vector
field. -/
theorem mem_vecSubmodule (hf : ∀ x, f x = x) (u : SecSm E E f) : ⇑u ∈ vecSubmodule E M :=
  SmoothVectorField.mem_vecSubmodule_of_forall hf fun ℓ ↦
    (Submodule.mem_iInf _).1
      (u : (⨅ ℓ : ℕ, sectionSubmoduleCk E E ℓ f : Submodule ℝ (M → E))).2 ℓ

/-- **Smooth sections of `TM` along the identity are the smooth vector fields**, as a linear
equivalence `Γ_id ≃ₗ[ℝ] V(M)`: both are given by their fiber coordinates in the preferred
charts. -/
def toVectorField (hf : ∀ x, f x = x) : SecSm E E f ≃ₗ[ℝ] SmoothVectorField E M where
  toFun u := ofVec u (mem_vecSubmodule hf u)
  invFun X := mk X.vec fun ℓ ↦ SmoothVectorField.mem_sectionSubmoduleCk hf X.vec_mem ℓ
  left_inv _ := SecSm.ext fun _ ↦ rfl
  right_inv _ := ext_of_vec fun _ ↦ rfl
  map_add' _ _ := ext_of_vec fun _ ↦ rfl
  map_smul' _ _ := ext_of_vec fun _ ↦ rfl

@[simp]
theorem vec_toVectorField (hf : ∀ x, f x = x) (u : SecSm E E f) (x : M) :
    (toVectorField hf u).vec x = u x :=
  rfl

@[simp]
theorem toVectorField_symm_apply (hf : ∀ x, f x = x) (X : SmoothVectorField E M) (x : M) :
    (toVectorField hf).symm X x = X.vec x :=
  rfl

end SecSm

end LocallyConvex.Manifolds
