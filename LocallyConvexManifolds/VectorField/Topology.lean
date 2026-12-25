/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexManifolds.VectorField.LieAlgebra
public import LocallyConvexAnalysis.MappingSpace.CkSuperposition

/-!
# The compact-open `C^∞` topology on the smooth vector fields

The space `V(M)` of smooth vector fields on a manifold `M` modeled on a locally convex space `E`
is a locally convex space with the compact-open `C^∞` topology: the initial topology with respect
to the local representatives `X ↦ X_i ∈ C^ℓ(i.target, E)` in all charts `i` of `M` and for all
`ℓ`, each `C^ℓ(i.target, E)` in its compact-open `C^ℓ` topology. This is the description of the
topology of the smooth sections of a vector bundle by local trivializations
([GN26, Definition 4.1.25 and Proposition 4.1.26]), for the tangent bundle.

## Main definitions

* `SmoothVectorField.repMap ℓ i X`: the local representative of `X` in the chart `i`, as an
  element of `C^ℓ(i.target, E)`; `SmoothVectorField.repCLM`, as a continuous linear map.
* The instances `TopologicalSpace`, `IsTopologicalAddGroup`, `ContinuousSMul ℝ`,
  `LocallyConvexSpace ℝ` and `T2Space` on `SmoothVectorField E M`.

## Main results

* `SmoothVectorField.isEmbedding_toPi`: `V(M)` embeds in the product of the spaces of local
  representatives.
* `SmoothVectorField.continuous_iff`: a map into `V(M)` is continuous if and only if all its
  local representatives are.
* `SmoothVectorField.continuous_vec`: the evaluation `X ↦ X(x)` is continuous.

## Implementation notes

The space `C^ℓ(U, E)` of lc-analysis (`ContDiffMBMap`) consists of maps `E → E` that vanish
outside `U`, so the local representative is extended by `0` outside the target of the chart.

No statement is made here on the continuity of the bracket. In the local representatives it is
`dY · X - dX · Y`, and the composition is jointly continuous in the compact-open `C^ℓ` topologies
only under hypotheses on `M` (such as local compactness).

## References

* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open Set Filter TopologicalSpace
open scoped Topology
open LocallyConvex.Analysis

namespace LocallyConvex.Manifolds

universe u v

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [MBManifold E M]

namespace SmoothVectorField

/-- The target of a chart, as an open subset of the model space. -/
def chartTargetOpens (i : atlas E M) : Opens E := ⟨i.1.target, i.1.open_target⟩

omit [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [T2Space E] [MBManifold E M] in
theorem mem_chartTargetOpens {i : atlas E M} {y : E} :
    y ∈ chartTargetOpens i ↔ y ∈ i.1.target :=
  Iff.rfl

/-- The local representative of a smooth vector field in the chart `i`, as an element of
`C^ℓ(i.target, E)` (extended by `0` outside the target of the chart). -/
noncomputable def repMap (ℓ : ℕ) (i : atlas E M) (X : SmoothVectorField E M) :
    ContDiffMBMap E ℓ (chartTargetOpens i) :=
  ContDiffMBMap.mk (i.1.target.indicator (localRep i X))
    (ContDiffMBOn.congr_of_isOpen i.1.open_target (fun _ hy ↦ (indicator_of_mem hy _).symm)
      (X.smoothMBOn_localRep i ℓ))
    fun _ hy ↦ indicator_of_notMem hy _

/-- On the target of the chart, `repMap` is the local representative. -/
theorem repMap_apply (ℓ : ℕ) (i : atlas E M) (X : SmoothVectorField E M) {y : E}
    (hy : y ∈ i.1.target) : repMap ℓ i X y = localRep i X y :=
  indicator_of_mem hy _

/-- The local representatives, as a linear map. -/
noncomputable def repL (ℓ : ℕ) (i : atlas E M) :
    SmoothVectorField E M →ₗ[ℝ] ContDiffMBMap E ℓ (chartTargetOpens i) where
  toFun := repMap ℓ i
  map_add' X Y := by
    ext y
    by_cases hy : y ∈ i.1.target
    · simp only [ContDiffMBMap.coe_add, Pi.add_apply, repMap_apply _ _ _ hy]
      exact localRep_add X Y i hy
    · simp [ContDiffMBMap.apply_of_notMem _ (show y ∉ chartTargetOpens i from hy)]
  map_smul' c X := by
    ext y
    by_cases hy : y ∈ i.1.target
    · simp only [ContDiffMBMap.coe_smul, Pi.smul_apply, repMap_apply _ _ _ hy, RingHom.id_apply]
      exact localRep_smul c X i hy
    · simp [ContDiffMBMap.apply_of_notMem _ (show y ∉ chartTargetOpens i from hy)]

/-- All the local representatives, of all orders. -/
noncomputable def toPi : SmoothVectorField E M →ₗ[ℝ]
    ∀ a : ℕ × atlas E M, ContDiffMBMap E a.1 (chartTargetOpens a.2) :=
  LinearMap.pi fun a ↦ repL a.1 a.2

/-- The value of a vector field at `x` is its local representative in the preferred chart. -/
theorem repMap_chartAt (ℓ : ℕ) (X : SmoothVectorField E M) (x : M) :
    repMap ℓ (prefChart x) X (chartAt E x x) = X.vec x := by
  rw [repMap_apply _ _ _ ((chartAt E x).map_source (mem_chart_source E x))]
  exact localRep_chartAt X.isVectorField x

/-- The local representatives separate the smooth vector fields. -/
theorem toPi_injective : Function.Injective (toPi (E := E) (M := M)) := fun X Y h ↦
  ext_of_vec fun x ↦ by
    have h1 := congrArg (fun φ ↦ φ (0, prefChart x) (chartAt E x x)) h
    change repMap 0 (prefChart x) X _ = repMap 0 (prefChart x) Y _ at h1
    rwa [repMap_chartAt, repMap_chartAt] at h1

/-- **The compact-open `C^∞` topology of `V(M)`**: the initial topology with respect to the local
representatives in all charts, each in the compact-open `C^ℓ` topology, for all `ℓ`
([GN26, Definition 4.1.25 and Proposition 4.1.26]). -/
noncomputable instance : TopologicalSpace (SmoothVectorField E M) := .induced toPi inferInstance

/-- `V(M)` embeds in the product of the spaces of local representatives. -/
theorem isEmbedding_toPi : Topology.IsEmbedding (toPi (E := E) (M := M)) :=
  ⟨⟨rfl⟩, toPi_injective⟩

/-- `V(M)` is a topological vector space. -/
instance : IsTopologicalAddGroup (SmoothVectorField E M) := isTopologicalAddGroup_induced toPi

/-- `V(M)` is a topological vector space. -/
instance : ContinuousSMul ℝ (SmoothVectorField E M) := continuousSMul_induced toPi

/-- `V(M)` is locally convex. -/
instance : LocallyConvexSpace ℝ (SmoothVectorField E M) := LocallyConvexSpace.induced toPi

/-- `V(M)` is Hausdorff. -/
instance : T2Space (SmoothVectorField E M) := isEmbedding_toPi.t2Space

/-- The local representatives are continuous linear. -/
noncomputable def repCLM (ℓ : ℕ) (i : atlas E M) :
    SmoothVectorField E M →L[ℝ] ContDiffMBMap E ℓ (chartTargetOpens i) :=
  ⟨repL ℓ i, (continuous_apply (ℓ, i)).comp
    (continuous_induced_dom : Continuous (toPi (E := E) (M := M)))⟩

@[simp]
theorem repCLM_apply (ℓ : ℕ) (i : atlas E M) (X : SmoothVectorField E M) :
    repCLM ℓ i X = repMap ℓ i X :=
  rfl

/-- A map into `V(M)` is continuous if and only if all its local representatives are. -/
theorem continuous_iff {P : Type*} [TopologicalSpace P] {ψ : P → SmoothVectorField E M} :
    Continuous ψ ↔ ∀ (ℓ : ℕ) (i : atlas E M), Continuous fun p ↦ repMap ℓ i (ψ p) :=
  ⟨fun h ℓ i ↦ (repCLM ℓ i).continuous.comp h, fun h ↦ continuous_induced_rng.2
    (continuous_pi fun a ↦ h a.1 a.2)⟩

/-- The evaluation `X ↦ X(x)`, in the fiber coordinates of the preferred chart, is continuous. -/
theorem continuous_vec (x : M) : Continuous fun X : SmoothVectorField E M ↦ X.vec x := by
  have hx : chartAt E x x ∈ chartTargetOpens (prefChart x) :=
    (chartAt E x).map_source (mem_chart_source E x)
  have h : Continuous fun X : SmoothVectorField E M ↦ repMap 0 (prefChart x) X (chartAt E x x) :=
    ((continuous_eval_const ((⟨chartAt E x x, hx⟩, Fin.elim0) :
      chartTargetOpens (prefChart x) × (Fin 0 → E))).comp
      (ContDiffMBMap.continuous_iteratedD 0 (Nat.zero_le 0))).comp
      (repCLM 0 (prefChart x)).continuous
  exact h.congr fun X ↦ repMap_chartAt 0 X x

end SmoothVectorField

end LocallyConvex.Manifolds
