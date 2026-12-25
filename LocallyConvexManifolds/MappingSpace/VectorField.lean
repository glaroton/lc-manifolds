/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexManifolds.MappingSpace.Ck
public import LocallyConvexManifolds.VectorField.Topology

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
* `SecSm.toVectorFieldCLE`: it is a homeomorphism, for the topology of `Γ_id` as a model space
  and the compact-open `C^∞` topology of `V(M)`.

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

/-- The local representative of a section along the identity in the charts `i`, `i` restricts to
the local representative of the vector field in the chart `i`. -/
theorem repMap_toVectorField (hf : ∀ x, f x = x) (ℓ : ℕ) (i : atlas E M)
    (h : chartTargetOpens i ≤ chartDomOpens f i i) (u : SecSm E E f) :
    repMap ℓ i (toVectorField hf u) =
      ContDiffMBMap.restrictCLM h (SecCk.coordFun (i, i) (toCkL ℓ u)) := by
  ext y
  by_cases hy : y ∈ chartTargetOpens i
  · rw [repMap_apply _ _ _ hy, ContDiffMBMap.restrictCLM_apply _ _ hy,
      SecCk.coordFun_apply _ _ (h hy)]
    change _ = localCoord f i i u y
    rw [localCoord_eq_localRep hf i i u (h hy), Function.comp_apply, i.1.right_inv hy]
    rfl
  · rw [ContDiffMBMap.apply_of_notMem _ hy, ContDiffMBMap.apply_of_notMem _ hy]

/-- The local representative of a smooth vector field in the charts `j`, `i`, as a section along
the identity, is the pullback of its local representative in the chart `i` along the transition
map. -/
theorem coordFun_toVectorField_symm (hf : ∀ x, f x = x) (ℓ : ℕ) (j i : atlas E M)
    (hθ : ContDiffMBOn ℓ (i.1 ∘ j.1.symm) (chartDomOpens f j i))
    (hm : MapsTo (i.1 ∘ j.1.symm) (chartDomOpens f j i) (chartTargetOpens i))
    (X : SmoothVectorField E M) :
    SecCk.coordFun (j, i) (toCkL ℓ ((toVectorField hf).symm X)) =
      ContDiffMBMap.compRightOfContDiff hθ hm (repMap ℓ i X) := by
  ext x
  by_cases hx : x ∈ chartDomOpens f j i
  · rw [SecCk.coordFun_apply _ _ hx, ContDiffMBMap.compRightOfContDiff_apply _ _ _ hx,
      repMap_apply _ _ _ (hm hx)]
    change localCoord f j i X.vec x = _
    rw [localCoord_eq_localRep hf j i X.vec hx, fieldOf_vec]
  · rw [ContDiffMBMap.apply_of_notMem _ hx, ContDiffMBMap.apply_of_notMem _ hx]

/-- **`Γ_id ≅ V(M)` as locally convex spaces**: the identification of the smooth sections of `TM`
along the identity with the smooth vector fields is a homeomorphism, for the topology of `Γ_id`
(the local representatives in all pairs of charts, [GN26, 4.1.30]) and the compact-open `C^∞`
topology of `V(M)`. -/
noncomputable def toVectorFieldCLE (hf : ∀ x, f x = x) :
    SecSm E E f ≃L[ℝ] SmoothVectorField E M where
  toLinearEquiv := toVectorField hf
  continuous_toFun := SmoothVectorField.continuous_iff.2 fun ℓ i ↦ by
    have h : chartTargetOpens i ≤ chartDomOpens f i i := fun y hy ↦
      mem_chartDomOpens.2 ⟨hy, by rw [hf]; exact i.1.map_target hy⟩
    have hc : Continuous fun u : SecSm E E f ↦
        ContDiffMBMap.restrictCLM h (SecCk.coordFun (i, i) (toCkL ℓ u)) :=
      (ContDiffMBMap.restrictCLM h).continuous.comp
        ((SecCk.coordCLM (i, i)).continuous.comp (toCkCLM ℓ).continuous)
    exact hc.congr fun u ↦ (repMap_toVectorField hf ℓ i h u).symm
  continuous_invFun := (Topology.IsEmbedding.continuous_iff
    (SecSm.isEmbedding_toPi (H := E) (E := E) (f := f))).2 <|
    continuous_pi fun ℓ ↦ SecCk.continuous_iff.2 fun a ↦ by
      obtain ⟨j, i⟩ := a
      have hsub : (chartDomOpens f j i : Set E) ⊆ j.1.target ∩ j.1.symm ⁻¹' i.1.source :=
        fun x hx ↦ by
          have h := mem_chartDomOpens.1 hx
          rw [hf] at h
          exact h
      have hm : MapsTo (i.1 ∘ j.1.symm) (chartDomOpens f j i) (chartTargetOpens i) :=
        fun x hx ↦ i.1.map_source (hsub hx).2
      have hθ : ContDiffMBOn ℓ (i.1 ∘ j.1.symm) (chartDomOpens f j i) :=
        (smoothMBOn_transition' j i ℓ).mono hsub
      have hc : Continuous fun X : SmoothVectorField E M ↦
          ContDiffMBMap.compRightOfContDiff hθ hm (repMap ℓ i X) :=
        (ContDiffMBMap.compRightOfContDiffCLM hθ hm).continuous.comp (repCLM ℓ i).continuous
      exact hc.congr fun X ↦ (coordFun_toVectorField_symm hf ℓ j i hθ hm X).symm

@[simp]
theorem coe_toVectorFieldCLE (hf : ∀ x, f x = x) :
    ⇑(toVectorFieldCLE (E := E) hf) = toVectorField hf :=
  rfl

end SecSm

end LocallyConvex.Manifolds
