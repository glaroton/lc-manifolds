/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexManifolds.Metric.Finsler
public import LocallyConvexAnalysis.Calculus.Integral.Basic
public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Finsler seminorms and weak integrals

A Finsler seminorm `μ` on a locally convex space is a continuous sublinear functional. By the
Hahn–Banach theorem it is the supremum of the continuous linear functionals below it, and the
supremum is attained at every point (`FinslerSeminorm.exists_clm_le_eq`). Consequently
`μ(∫ₐᵇ γ) ≤ ∫ₐᵇ μ(γ t) dt` for weak integrals (`FinslerSeminorm.le_integral`), with no
completeness of the space and no symmetry of `μ`.

## Main results

* `FinslerSeminorm.exists_clm_le_eq`: for each `z` there is a continuous linear functional
  `φ ≤ μ` with `φ z = μ z`.
* `FinslerSeminorm.le_integral`: `μ(y) ≤ ∫ₐᵇ μ(γ t) dt` if `y` is the weak integral of the
  continuous curve `γ` on `[a, b]`.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
open LocallyConvex.Analysis

noncomputable section

namespace LocallyConvex.Manifolds

namespace FinslerSeminorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  (μ : FinslerSeminorm E)

/-- **Hahn–Banach for Finsler seminorms**: for each `z` there is a continuous linear functional
`φ ≤ μ` with `φ z = μ z`. Continuity comes from `-μ(-v) ≤ φ v ≤ μ v`. -/
theorem exists_clm_le_eq (z : E) : ∃ φ : E →L[ℝ] ℝ, (∀ v, φ v ≤ μ v) ∧ φ z = μ z := by
  obtain ⟨g, hg, hgz⟩ : ∃ g : E →ₗ[ℝ] ℝ, (∀ v, g v ≤ μ v) ∧ g z = μ z := by
    by_cases hz : z = 0
    · exact ⟨0, fun v ↦ μ.nonneg v, by simp [hz]⟩
    set f := LinearPMap.mkSpanSingleton (σ := RingHom.id ℝ) z (μ z) hz
    have hf : ∀ x : f.domain, f x ≤ μ x := by
      rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, smul_eq_mul]
      rcases le_or_gt 0 c with hc | hc
      · rw [μ.smul_eq hc]
      · exact (mul_nonpos_of_nonpos_of_nonneg hc.le (μ.nonneg z)).trans (μ.nonneg _)
    obtain ⟨g, hgf, hgN⟩ := exists_extension_of_le_sublinear f μ
      (fun c hc x ↦ μ.smul_eq hc.le x) μ.add_le hf
    refine ⟨g, hgN, ?_⟩
    rw [hgf ⟨z, Submodule.mem_span_singleton_self z⟩]
    exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _
  have hlow : ∀ v, -μ (-v) ≤ g v := fun v ↦ by
    have := hg (-v)
    rw [map_neg] at this
    linarith
  have h0 : ContinuousAt g 0 := by
    have hup : Tendsto (fun v ↦ μ v) (𝓝 0) (𝓝 0) := by
      simpa using μ.continuous.tendsto 0
    have hdown : Tendsto (fun v ↦ -μ (-v)) (𝓝 0) (𝓝 0) := by
      simpa using ((μ.continuous.comp continuous_neg).tendsto 0).neg
    rw [ContinuousAt, _root_.map_zero g]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hdown hup hlow hg
  exact ⟨⟨g, continuous_of_continuousAt_zero g h0⟩, hg, hgz⟩

/-- **`μ(∫ γ) ≤ ∫ μ(γ)`** for weak integrals of continuous curves. No completeness of `E` and no
symmetry of `μ` are needed. -/
theorem le_integral {γ : ℝ → E} {a b : ℝ} {y : E} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (h : HasWeakIntegral γ a b y) : μ y ≤ ∫ t in a..b, μ (γ t) := by
  obtain ⟨φ, hφ, hφy⟩ := μ.exists_clm_le_eq y
  rw [← hφy, h φ]
  exact intervalIntegral.integral_mono_on hab
    ((φ.continuous.comp_continuousOn hγ).intervalIntegrable_of_Icc hab)
    ((μ.continuous.comp_continuousOn hγ).intervalIntegrable_of_Icc hab) fun t _ ↦ hφ _

end FinslerSeminorm

end LocallyConvex.Manifolds
