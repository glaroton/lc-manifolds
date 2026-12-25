/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexManifolds.MappingSpace.Diffeomorphism.Inverse
public import LocallyConvexManifolds.MappingSpace.CompositionMap
public import LocallyConvexManifolds.Manifold.VaryingAtlasRestrict

/-!
# Inversion and composition of `C^ℓ`-diffeomorphisms, of finite order

Let `K` be a compact manifold with a local addition and `Diff_{C^ℓ}(K)` the set of
`C^ℓ`-diffeomorphisms of `K`, an open subset of the manifold `C^ℓ(K, K)` for `ℓ ≥ 1`
(`CkMap.isOpen_setOf_isDiffeo`). We prove the finite-order statements of
[GN26, Proposition 13.1.10(a), (b)]: for all `k`,

* the inversion `Diff_{C^{ℓ+k}}(K) → Diff_{C^ℓ}(K)` is `C^k`;
* the composition `Diff_{C^{ℓ+k}}(K) × Diff_{C^ℓ}(K) → Diff_{C^ℓ}(K)` is `C^k`.

There is a loss of derivatives: `Diff_{C^ℓ}(K)` is not a Lie group for finite `ℓ`, and only for
`ℓ = ∞` the two maps are smooth on the same manifold. For finite `ℓ ≥ 1` it is a topological
group with smooth right translations ([GN26, Proposition 13.1.10(c), (d)]).

## Main definitions

* `diffeosCk H K ℓ`: the set `Diff_{C^ℓ}(K)`; `LocalAddition.diffeoAtlasCk`: its manifold
  structure as an open subset of `C^ℓ(K, K)`, for `ℓ ≥ 1`.
* `CkMap.IsDiffeo.inv`: the inverse of a `C^ℓ`-diffeomorphism; `CkMap.ofLe`: a `C^m` map as a
  `C^ℓ` map, for `ℓ ≤ m`.

## Main results

* `LocalAddition.contMDiffOn_invCk`: **[GN26, Proposition 13.1.10(a)]**, the inversion
  `Diff_{C^{ℓ+k}}(K) → C^ℓ(K, K)` is `C^k`; `LocalAddition.contMDiffOn_invCk_diffeos`: with
  values in `Diff_{C^ℓ}(K)`.
* `LocalAddition.contMDiffOn_compCk_diffeos`: **[GN26, Proposition 13.1.10(b)]**, the
  composition is `C^k`.
* `LocalAddition.smooth_compRight_diffeos`: **[GN26, Proposition 13.1.10(c)]**, the right
  translations of `Diff_{C^ℓ}(K)` are smooth.
* `isTopologicalGroup_diffeosCk`: **[GN26, Proposition 13.1.10(d)]**, `Diff_{C^ℓ}(K)` is a
  topological group.

## Implementation notes

By the exponential law, the inversion is `C^k` as soon as `(γ, y) ↦ γ⁻¹(y)` is `C^{k,ℓ}` on
`Diff_{C^{ℓ+k}}(K) × K`. The evaluation `(γ, x) ↦ γ(x)` is `C^{ℓ+k,ℓ+k}` there, and
[GN26, Lemma 13.1.8] of finite order (`ContMDiffMB₂.inverse_of_le`) applies. The composition
is [GN26, Proposition 13.1.2(a)] (`LocalAddition.contMDiffOn_comp`) on open subsets.

## References

* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open Set
open LocallyConvex.Analysis

noncomputable section

universe u

namespace LocallyConvex.Manifolds

variable {H : Type u} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  {K : Type u} [TopologicalSpace K] [ChartedSpace H K] [MBManifold H K]

namespace CkMap

omit [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  [MBManifold H K] in
/-- A `C^m` map as a `C^ℓ` map, for `ℓ ≤ m`. -/
def ofLe {ℓ m : ℕ} (γ : CkMap H H m K K) (h : ℓ ≤ m) : CkMap H H ℓ K K :=
  ⟨γ, ⟨γ.contMDiffMB.1, fun x hx ↦ (γ.contMDiffMB.2 x hx).of_le h⟩⟩

omit [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  [MBManifold H K] in
@[simp]
theorem ofLe_apply {ℓ m : ℕ} (γ : CkMap H H m K K) (h : ℓ ≤ m) (x : K) : γ.ofLe h x = γ x :=
  rfl

variable {ℓ : ℕ}

/-- The inverse of a `C^ℓ`-diffeomorphism. -/
def IsDiffeo.inv {γ : CkMap H H ℓ K K} (h : γ.IsDiffeo) : CkMap H H ℓ K K :=
  Classical.choose h

omit [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  [MBManifold H K] in
theorem IsDiffeo.inv_apply_apply {γ : CkMap H H ℓ K K} (h : γ.IsDiffeo) (x : K) :
    h.inv (γ x) = x :=
  (Classical.choose_spec h).1 x

omit [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  [MBManifold H K] in
theorem IsDiffeo.apply_inv_apply {γ : CkMap H H ℓ K K} (h : γ.IsDiffeo) (y : K) :
    γ (h.inv y) = y :=
  (Classical.choose_spec h).2 y

omit [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  [MBManifold H K] in
/-- A `C^m`-diffeomorphism is a `C^ℓ`-diffeomorphism, for `ℓ ≤ m`. -/
theorem IsDiffeo.ofLe {m : ℕ} {γ : CkMap H H m K K} (h : γ.IsDiffeo) (hm : ℓ ≤ m) :
    (γ.ofLe hm).IsDiffeo :=
  ⟨h.inv.ofLe hm, h.inv_apply_apply, h.apply_inv_apply⟩

end CkMap

variable (H K) in
/-- **The set `Diff_{C^ℓ}(K)`** of `C^ℓ`-diffeomorphisms of `K`
([GN26, Proposition 13.1.10]). -/
abbrev diffeosCk (ℓ : ℕ) : Set (CkMap H H ℓ K K) := {γ | γ.IsDiffeo}

variable [CompactSpace K] [T2Space K]

namespace LocalAddition

variable (A : LocalAddition H K)

/-- **The manifold structure of `Diff_{C^ℓ}(K)`**, `ℓ ≥ 1`: the restriction of the atlas of
`C^ℓ(K, K)` to the open set of `C^ℓ`-diffeomorphisms ([GN26, Proposition 13.1.10]). -/
abbrev diffeoAtlasCk {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : VaryingAtlas.{u, _, _} (diffeosCk H K ℓ) :=
  (A.mappingAtlasCk (H := H) (M := K) (ℓ := ℓ)).restrict (diffeosCk H K ℓ)
    (CkMap.isOpen_setOf_isDiffeo hℓ)

/-- **[GN26, Proposition 13.1.10(a)]**: the inversion `Diff_{C^{ℓ+k}}(K) → C^ℓ(K, K)`,
`γ ↦ γ⁻¹`, is `C^k`, for `ℓ + k ≥ 1`. -/
theorem contMDiffOn_invCk {ℓ k : ℕ} (hℓk : 1 ≤ ℓ + k) :
    (A.diffeoAtlasCk hℓk).ContMDiffOn (A.mappingAtlasCk (H := H) (M := K) (ℓ := ℓ)) k
      (fun γ : diffeosCk H K (ℓ + k) ↦ (CkMap.IsDiffeo.inv γ.2).ofLe (Nat.le_add_right ℓ k))
      univ := by
  refine A.contMDiffOn_mappingAtlasCk_iff.2 ?_
  rcases isEmpty_or_nonempty K with hK | hK
  · intro _ y
    exact isEmptyElim y
  have := finiteDimensional_of_compactSpace (H := H) K
  exact ContMDiffMB₂.inverse_of_le (n := ℓ + k)
    (f := fun q : diffeosCk H K (ℓ + k) × K ↦ q.1.1 q.2)
    (g := fun q : diffeosCk H K (ℓ + k) × K ↦ CkMap.IsDiffeo.inv q.1.2 q.2)
    ((A.contMDiffMB₂_eval (H := H) (M := K) (ℓ := ℓ + k) (ℓ + k)).restrict
      (CkMap.isOpen_setOf_isDiffeo hℓk))
    (fun γ ↦ γ.1.contMDiffMB.of_le_self hℓk)
    (fun γ ↦ (CkMap.IsDiffeo.inv γ.2).contMDiffMB.of_le_self hℓk)
    (fun γ x ↦ CkMap.IsDiffeo.inv_apply_apply γ.2 x)
    (fun γ y ↦ CkMap.IsDiffeo.apply_inv_apply γ.2 y) (Nat.add_comm k ℓ).le

/-- **[GN26, Proposition 13.1.10(a)]**: the inversion `Diff_{C^{ℓ+k}}(K) → Diff_{C^ℓ}(K)` is
`C^k`, for `ℓ ≥ 1`. -/
theorem contMDiffOn_invCk_diffeos {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) :
    (A.diffeoAtlasCk (hℓ.trans (Nat.le_add_right ℓ k))).ContMDiffOn (A.diffeoAtlasCk hℓ) k
      (fun γ : diffeosCk H K (ℓ + k) ↦ (⟨(CkMap.IsDiffeo.inv γ.2).ofLe (Nat.le_add_right ℓ k),
        (CkMap.IsDiffeo.symm (CkMap.IsDiffeo.inv_apply_apply γ.2)
          (CkMap.IsDiffeo.apply_inv_apply γ.2)).ofLe (Nat.le_add_right ℓ k)⟩ :
        diffeosCk H K ℓ)) univ :=
  ((A.mappingAtlasCk (H := H) (M := K) (ℓ := ℓ)).contMDiffOn_restrict_iff
    (CkMap.isOpen_setOf_isDiffeo hℓ)).2 (A.contMDiffOn_invCk (hℓ.trans (Nat.le_add_right ℓ k)))

/-- **[GN26, Proposition 13.1.10(b)]**: the composition
`Diff_{C^{ℓ+k}}(K) × Diff_{C^ℓ}(K) → C^ℓ(K, K)`, `(γ, η) ↦ γ ∘ η`, is `C^k`, for `ℓ ≥ 1`. -/
theorem contMDiffOn_compCk {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) :
    ((A.diffeoAtlasCk (hℓ.trans (Nat.le_add_right ℓ k))).prod (A.diffeoAtlasCk hℓ)).ContMDiffOn
      (A.mappingAtlasCk (H := H) (M := K) (ℓ := ℓ)) k
      (fun p : diffeosCk H K (ℓ + k) × diffeosCk H K ℓ ↦
        CkMap.comp p.1.1 p.2.1 (Nat.le_add_right ℓ k)) univ := by
  set M₁ := A.mappingAtlasCk (H := H) (M := K) (ℓ := ℓ + k)
  set M₂ := A.mappingAtlasCk (H := H) (M := K) (ℓ := ℓ)
  have hv₁ := VaryingAtlas.smooth_val M₁
    (CkMap.isOpen_setOf_isDiffeo (hℓ.trans (Nat.le_add_right ℓ k)))
  have hv₂ := VaryingAtlas.smooth_val M₂ (CkMap.isOpen_setOf_isDiffeo hℓ)
  have hpair : ((A.diffeoAtlasCk (hℓ.trans (Nat.le_add_right ℓ k))).prod
      (A.diffeoAtlasCk hℓ)).Smooth (M₁.prod M₂)
      (fun p : diffeosCk H K (ℓ + k) × diffeosCk H K ℓ ↦
        ((p.1 : CkMap H H (ℓ + k) K K), (p.2 : CkMap H H ℓ K K))) :=
    VaryingAtlas.Smooth.prodMk (hv₁.comp (VaryingAtlas.smooth_fst _ _))
      (hv₂.comp (VaryingAtlas.smooth_snd _ _))
  exact (LocalAddition.contMDiffOn_comp A A k ℓ).comp isOpen_univ isOpen_univ (hpair k)
    (mapsTo_univ _ _)

/-- **[GN26, Proposition 13.1.10(b)]**: the composition
`Diff_{C^{ℓ+k}}(K) × Diff_{C^ℓ}(K) → Diff_{C^ℓ}(K)` is `C^k`, for `ℓ ≥ 1`. -/
theorem contMDiffOn_compCk_diffeos {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) :
    ((A.diffeoAtlasCk (hℓ.trans (Nat.le_add_right ℓ k))).prod (A.diffeoAtlasCk hℓ)).ContMDiffOn
      (A.diffeoAtlasCk hℓ) k
      (fun p : diffeosCk H K (ℓ + k) × diffeosCk H K ℓ ↦
        (⟨CkMap.comp p.1.1 p.2.1 (Nat.le_add_right ℓ k),
          (p.1.2.ofLe (Nat.le_add_right ℓ k)).comp p.2.2⟩ : diffeosCk H K ℓ)) univ :=
  ((A.mappingAtlasCk (H := H) (M := K) (ℓ := ℓ)).contMDiffOn_restrict_iff
    (CkMap.isOpen_setOf_isDiffeo hℓ)).2 (A.contMDiffOn_compCk hℓ)

/-- **[GN26, Proposition 13.1.10(c)]**: for `γ ∈ Diff_{C^ℓ}(K)`, the right translation
`ρ_γ : Diff_{C^ℓ}(K) → Diff_{C^ℓ}(K)`, `η ↦ η ∘ γ`, is smooth, for `ℓ ≥ 1`. -/
theorem smooth_compRight_diffeos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (γ : diffeosCk H K ℓ) :
    (A.diffeoAtlasCk hℓ).Smooth (A.diffeoAtlasCk hℓ)
      (fun η : diffeosCk H K ℓ ↦
        (⟨CkMap.comp η.1 γ.1 le_rfl, η.2.comp γ.2⟩ : diffeosCk H K ℓ)) := fun k ↦ by
  have h : (A.diffeoAtlasCk hℓ).ContMDiffOn (A.mappingAtlasCk (H := H) (M := K) (ℓ := ℓ)) k
      (fun η : diffeosCk H K ℓ ↦ CkMap.comp η.1 γ.1 le_rfl) univ :=
    ((LocalAddition.smooth_compRight (AM := A) γ.1) k).comp isOpen_univ isOpen_univ
      (VaryingAtlas.smooth_val (A.mappingAtlasCk (H := H) (M := K) (ℓ := ℓ))
        (CkMap.isOpen_setOf_isDiffeo hℓ) k) (mapsTo_univ _ _)
  exact ((A.mappingAtlasCk (H := H) (M := K) (ℓ := ℓ)).contMDiffOn_restrict_iff
    (CkMap.isOpen_setOf_isDiffeo hℓ)).2 h

end LocalAddition

/-! ### `Diff_{C^ℓ}(K)` is a topological group -/

omit [CompactSpace K] [T2Space K] in
/-- `Diff_{C^ℓ}(K)` is a group under composition. -/
instance {ℓ : ℕ} : Group (diffeosCk H K ℓ) where
  mul γ η := ⟨CkMap.comp γ.1 η.1 le_rfl, γ.2.comp η.2⟩
  one := ⟨⟨id, smoothMBMOn_id isOpen_univ ℓ⟩, CkMap.isDiffeo_id⟩
  inv γ := ⟨CkMap.IsDiffeo.inv γ.2, CkMap.IsDiffeo.symm
    (CkMap.IsDiffeo.inv_apply_apply γ.2) (CkMap.IsDiffeo.apply_inv_apply γ.2)⟩
  mul_assoc _ _ _ := Subtype.ext (CkMap.ext fun _ ↦ rfl)
  one_mul _ := Subtype.ext (CkMap.ext fun _ ↦ rfl)
  mul_one _ := Subtype.ext (CkMap.ext fun _ ↦ rfl)
  inv_mul_cancel γ := Subtype.ext (CkMap.ext fun x ↦ CkMap.IsDiffeo.inv_apply_apply γ.2 x)

omit [CompactSpace K] [T2Space K] in
@[simp]
theorem diffeosCk_coe_mul {ℓ : ℕ} (γ η : diffeosCk H K ℓ) :
    ((γ * η : diffeosCk H K ℓ) : CkMap H H ℓ K K) = CkMap.comp γ.1 η.1 le_rfl :=
  rfl

omit [CompactSpace K] [T2Space K] in
@[simp]
theorem diffeosCk_coe_inv {ℓ : ℕ} (γ : diffeosCk H K ℓ) :
    ((γ⁻¹ : diffeosCk H K ℓ) : CkMap H H ℓ K K) = CkMap.IsDiffeo.inv γ.2 :=
  rfl

/-- **[GN26, Proposition 13.1.10(d)]**: `Diff_{C^ℓ}(K)` is a topological group for the
compact-open `C^ℓ` topology, for `ℓ ≥ 1` and `K` compact with a local addition: composition and
inversion are `C^0` by (a) and (b). -/
theorem isTopologicalGroup_diffeosCk (A : LocalAddition H K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsTopologicalGroup (diffeosCk H K ℓ) where
  continuous_mul := continuousOn_univ.1 (A.contMDiffOn_compCk_diffeos (k := 0) hℓ).1
  continuous_inv := continuousOn_univ.1 (A.contMDiffOn_invCk_diffeos (k := 0) hℓ).1

end LocallyConvex.Manifolds
