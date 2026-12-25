/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexManifolds.DifferentialForm.LieDerivative
public import Mathlib.Algebra.Lie.Basic

/-!
# The Lie algebra `V(M)` of smooth vector fields

The smooth vector fields on a manifold `M` modeled on a locally convex space form a real Lie
algebra `V(M)` with the pointwise operations and the Lie bracket of vector fields
([GN26, Theorem 3.4.13]). Here `V(M)` is the type
`SmoothVectorField E M`, and this file gives its instances `AddCommGroup`, `Module ℝ`, `LieRing`
and `LieAlgebra ℝ`.

## Main definitions

* `SmoothVectorField.vecSubmodule E M`: the fiber coordinates `u : M → E`, in the preferred
  charts, of the smooth vector fields, as a submodule of `M → E`.
* `SmoothVectorField.ofVec`: the smooth vector field with given fiber coordinates.
* `SmoothVectorField.vecLinearEquiv`: `V(M) ≃ₗ[ℝ] vecSubmodule E M`.
* The instances `LieRing (SmoothVectorField E M)` and `LieAlgebra ℝ (SmoothVectorField E M)`.

## Main results

* `localBracket_add_right`, `localBracket_smul_right`: the local bracket is bilinear.
* `SmoothVectorField.vec_lie`: `⁅X, Y⁆(x)` is the local bracket `dỸ · X̃ − dX̃ · Ỹ` of the local
  representatives in the preferred chart at `x`.
* `SmoothVectorField.localRep_lie`: the same in every chart of the atlas.

## Implementation notes

* The vector space structure is transported from `M → E` through the fiber coordinates
  `X ↦ X.vec`, `X(x) = ⟨x, X.vec x⟩`. The tangent space at `x` is identified with `E` by the
  preferred chart at `x`, and the operations are pointwise in these coordinates; in another chart
  `i` they are pointwise too, since the tangent coordinate changes are linear
  (`SmoothVectorField.localRep_add`, `localRep_smul`).
* No topology is put on `V(M)` in this file.

## References

* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis

namespace LocallyConvex.Manifolds

universe u v

/-! ### Bilinearity of the local bracket -/

section Local

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- The local bracket is additive in the second field. -/
theorem localBracket_add_right {X Y Z : E → E} {U : Set E} (hU : IsOpen U)
    (hX : ContDiffMBOn 1 X U) (hY : ContDiffMBOn 1 Y U) (hZ : ContDiffMBOn 1 Z U) {y : E}
    (hy : y ∈ U) :
    localBracket X (fun z ↦ Y z + Z z) y = localBracket X Y y + localBracket X Z y := by
  have h := ((hY.hasDirDerivAt (k := 0) hy (X y)).add (hZ.hasDirDerivAt (k := 0) hy (X y))).dMB_eq
  simp only [localBracket]
  rw [h, hX.dMB_add hU hy]
  abel

omit [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E] in
/-- The local bracket is homogeneous in the second field. -/
theorem localBracket_smul_right {X Y : E → E} {U : Set E} (hX : ContDiffMBOn 1 X U)
    (hY : ContDiffMBOn 1 Y U) {y : E} (hy : y ∈ U) (c : ℝ) :
    localBracket X (fun z ↦ c • Y z) y = c • localBracket X Y y := by
  have h := ((hY.hasDirDerivAt (k := 0) hy (X y)).const_smul c).dMB_eq
  simp only [localBracket]
  rw [h, hX.dMB_smul hy, smul_sub]

end Local

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [MBManifold E M]

namespace SmoothVectorField

/-! ### Fiber coordinates -/

/-- The vector field with fiber coordinates `u`, in the preferred charts. -/
def fieldOf (u : M → E) (x : M) : TangentBundle E M := ⟨x, u x⟩

theorem localRep_fieldOf (u : M → E) (i : atlas E M) (y : E) :
    localRep i (fieldOf u) y =
      tangentCoordChange (prefChart (i.1.symm y)) i (i.1.symm y) (u (i.1.symm y)) :=
  rfl

/-- A vector field is given by its fiber coordinates. -/
theorem fieldOf_vec (X : SmoothVectorField E M) : fieldOf X.vec = X.toFun := by
  funext x
  have h := X.isVectorField x
  unfold fieldOf vec
  generalize X.toFun x = p at h ⊢
  obtain ⟨q, a⟩ := p
  change q = x at h
  subst h
  rfl

/-- A smooth vector field is determined by its fiber coordinates. -/
theorem ext_of_vec {X Y : SmoothVectorField E M} (h : ∀ x, X.vec x = Y.vec x) : X = Y := by
  have hfun : X.toFun = Y.toFun := by
    rw [← fieldOf_vec X, ← fieldOf_vec Y, show X.vec = Y.vec from funext h]
  obtain ⟨X, hX, sX⟩ := X
  obtain ⟨Y, hY, sY⟩ := Y
  change X = Y at hfun
  subst hfun
  rfl

/-- The local representatives are additive in the fiber coordinates. -/
theorem localRep_fieldOf_add (u w : M → E) (i : atlas E M) {y : E} (hy : y ∈ i.1.target) :
    localRep i (fieldOf (u + w)) y = localRep i (fieldOf u) y + localRep i (fieldOf w) y := by
  set x := i.1.symm y
  have hxi : x ∈ i.1.source := i.1.map_target hy
  have hmem : (prefChart x).1 x ∈ (prefChart x).1.target ∩ (prefChart x).1.symm ⁻¹' i.1.source :=
    ⟨(prefChart x).1.map_source (mem_chart_source E x),
      by simp [(prefChart x).1.left_inv (mem_chart_source E x), hxi]⟩
  exact (smoothMBOn_transition' (prefChart x) i 1).dMB_add
    (isOpen_transition_domain (prefChart x) i) hmem (u x) (w x)

/-- The local representatives are homogeneous in the fiber coordinates. -/
theorem localRep_fieldOf_smul (c : ℝ) (u : M → E) (i : atlas E M) {y : E}
    (hy : y ∈ i.1.target) :
    localRep i (fieldOf (c • u)) y = c • localRep i (fieldOf u) y := by
  set x := i.1.symm y
  have hxi : x ∈ i.1.source := i.1.map_target hy
  have hmem : (prefChart x).1 x ∈ (prefChart x).1.target ∩ (prefChart x).1.symm ⁻¹' i.1.source :=
    ⟨(prefChart x).1.map_source (mem_chart_source E x),
      by simp [(prefChart x).1.left_inv (mem_chart_source E x), hxi]⟩
  exact (smoothMBOn_transition' (prefChart x) i 1).dMB_smul hmem c (u x)

variable (E M) in
/-- The fiber coordinates of the smooth vector fields: the maps `u : M → E` such that
`x ↦ ⟨x, u x⟩` has smooth local representatives in all charts. -/
def vecSubmodule : Submodule ℝ (M → E) where
  carrier := {u | ∀ i : atlas E M, SmoothMBOn (localRep i (fieldOf u)) i.1.target}
  add_mem' {u w} hu hw i k :=
    ContDiffMBOn.congr_of_isOpen i.1.open_target
      (fun y hy ↦ (localRep_fieldOf_add u w i hy).symm)
      ((hu i k).add i.1.open_target (hw i k))
  zero_mem' i k := by
    refine ContDiffMBOn.congr_of_isOpen i.1.open_target (fun y hy ↦ ?_)
      (contDiffMBOn_const k (0 : E) _)
    have h := localRep_fieldOf_smul (0 : ℝ) (0 : M → E) i hy
    rw [zero_smul, zero_smul] at h
    exact h.symm
  smul_mem' c u hu i k :=
    ContDiffMBOn.congr_of_isOpen i.1.open_target
      (fun y hy ↦ (localRep_fieldOf_smul c u i hy).symm)
      ((hu i k).const_smul i.1.open_target c)

theorem vec_mem (X : SmoothVectorField E M) : X.vec ∈ vecSubmodule E M := fun i ↦ by
  rw [fieldOf_vec]
  exact X.smoothMBOn_localRep i

/-- The smooth vector field with fiber coordinates `u`. -/
def ofVec (u : M → E) (hu : u ∈ vecSubmodule E M) : SmoothVectorField E M where
  toFun := fieldOf u
  isVectorField _ := rfl
  smooth k := contMDiffMB_of_localRep (fun _ ↦ rfl) fun x ↦ hu (prefChart x) k

@[simp]
theorem vec_ofVec (u : M → E) (hu : u ∈ vecSubmodule E M) : (ofVec u hu).vec = u :=
  rfl

/-! ### The vector space structure -/

theorem vec_injective : Function.Injective (vec : SmoothVectorField E M → M → E) :=
  fun _ _ h ↦ ext_of_vec fun x ↦ congrFun h x

instance : Zero (SmoothVectorField E M) := ⟨ofVec 0 (vecSubmodule E M).zero_mem⟩

instance : Add (SmoothVectorField E M) :=
  ⟨fun X Y ↦ ofVec (X.vec + Y.vec) ((vecSubmodule E M).add_mem X.vec_mem Y.vec_mem)⟩

instance : Neg (SmoothVectorField E M) :=
  ⟨fun X ↦ ofVec (-X.vec) ((vecSubmodule E M).neg_mem X.vec_mem)⟩

instance : Sub (SmoothVectorField E M) :=
  ⟨fun X Y ↦ ofVec (X.vec - Y.vec) ((vecSubmodule E M).sub_mem X.vec_mem Y.vec_mem)⟩

instance : SMul ℝ (SmoothVectorField E M) :=
  ⟨fun c X ↦ ofVec (c • X.vec) ((vecSubmodule E M).smul_mem c X.vec_mem)⟩

instance : SMul ℕ (SmoothVectorField E M) :=
  ⟨fun n X ↦ ofVec (n • X.vec) (nsmul_mem X.vec_mem n)⟩

instance : SMul ℤ (SmoothVectorField E M) :=
  ⟨fun n X ↦ ofVec (n • X.vec) (zsmul_mem X.vec_mem n)⟩

@[simp]
theorem vec_add (X Y : SmoothVectorField E M) : (X + Y).vec = X.vec + Y.vec :=
  rfl

@[simp]
theorem vec_zero : (0 : SmoothVectorField E M).vec = 0 :=
  rfl

@[simp]
theorem vec_neg (X : SmoothVectorField E M) : (-X).vec = -X.vec :=
  rfl

@[simp]
theorem vec_sub (X Y : SmoothVectorField E M) : (X - Y).vec = X.vec - Y.vec :=
  rfl

@[simp]
theorem vec_smul (c : ℝ) (X : SmoothVectorField E M) : (c • X).vec = c • X.vec :=
  rfl

/-- The operations of `V(M)` are pointwise in the fiber coordinates. -/
instance : AddCommGroup (SmoothVectorField E M) :=
  vec_injective.addCommGroup vec rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The fiber coordinates, as an additive map. -/
def vecAddHom : SmoothVectorField E M →+ (M → E) where
  toFun := vec
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The operations of `V(M)` are pointwise in the fiber coordinates. -/
instance : Module ℝ (SmoothVectorField E M) :=
  vec_injective.module ℝ vecAddHom fun _ _ ↦ rfl

/-- `V(M)` and the fiber coordinates of smooth vector fields, as a linear equivalence. -/
def vecLinearEquiv : SmoothVectorField E M ≃ₗ[ℝ] vecSubmodule E M where
  toFun X := ⟨X.vec, X.vec_mem⟩
  invFun u := ofVec u.1 u.2
  left_inv _ := ext_of_vec fun _ ↦ rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In every chart, the local representative of a sum is the sum of the local
representatives. -/
theorem localRep_add (X Y : SmoothVectorField E M) (i : atlas E M) {y : E}
    (hy : y ∈ i.1.target) :
    localRep i (X + Y : SmoothVectorField E M) y = localRep i X y + localRep i Y y := by
  have h := localRep_fieldOf_add X.vec Y.vec i hy
  rwa [← vec_add, fieldOf_vec, fieldOf_vec, fieldOf_vec] at h

/-- In every chart, the local representative of `c • X` is `c` times that of `X`. -/
theorem localRep_smul (c : ℝ) (X : SmoothVectorField E M) (i : atlas E M) {y : E}
    (hy : y ∈ i.1.target) :
    localRep i (c • X : SmoothVectorField E M) y = c • localRep i X y := by
  have h := localRep_fieldOf_smul c X.vec i hy
  rwa [← vec_smul, fieldOf_vec, fieldOf_vec] at h

/-! ### The Lie bracket -/

theorem vec_bracket (X Y : SmoothVectorField E M) (x : M) :
    (X.bracket Y).vec x =
      localBracket (localRep (prefChart x) X) (localRep (prefChart x) Y) (chartAt E x x) :=
  rfl

theorem bracket_swap (X Y : SmoothVectorField E M) : Y.bracket X = -X.bracket Y :=
  ext_of_vec fun x ↦ by
    rw [vec_neg, Pi.neg_apply, vec_bracket, vec_bracket, localBracket_swap]

theorem bracket_add_right (X Y Z : SmoothVectorField E M) :
    X.bracket (Y + Z) = X.bracket Y + X.bracket Z :=
  ext_of_vec fun x ↦ by
    have hx : chartAt E x x ∈ (prefChart x).1.target :=
      (chartAt E x).map_source (mem_chart_source E x)
    have hev : localRep (prefChart x) (Y + Z : SmoothVectorField E M) =ᶠ[𝓝 (chartAt E x x)]
        fun z ↦ localRep (prefChart x) Y z + localRep (prefChart x) Z z :=
      Filter.eventuallyEq_of_mem ((prefChart x).1.open_target.mem_nhds hx)
        fun z hz ↦ localRep_add Y Z (prefChart x) hz
    change localBracket (localRep (prefChart x) X)
        (localRep (prefChart x) (Y + Z : SmoothVectorField E M)) (chartAt E x x) =
      localBracket (localRep (prefChart x) X) (localRep (prefChart x) Y) (chartAt E x x) +
        localBracket (localRep (prefChart x) X) (localRep (prefChart x) Z) (chartAt E x x)
    rw [localBracket_congr_right hev]
    exact localBracket_add_right (prefChart x).1.open_target
      (X.smoothMBOn_localRep _ 1) (Y.smoothMBOn_localRep _ 1) (Z.smoothMBOn_localRep _ 1) hx

theorem bracket_smul_right (c : ℝ) (X Y : SmoothVectorField E M) :
    X.bracket (c • Y) = c • X.bracket Y :=
  ext_of_vec fun x ↦ by
    have hx : chartAt E x x ∈ (prefChart x).1.target :=
      (chartAt E x).map_source (mem_chart_source E x)
    have hev : localRep (prefChart x) (c • Y : SmoothVectorField E M) =ᶠ[𝓝 (chartAt E x x)]
        fun z ↦ c • localRep (prefChart x) Y z :=
      Filter.eventuallyEq_of_mem ((prefChart x).1.open_target.mem_nhds hx)
        fun z hz ↦ localRep_smul c Y (prefChart x) hz
    change localBracket (localRep (prefChart x) X)
        (localRep (prefChart x) (c • Y : SmoothVectorField E M)) (chartAt E x x) =
      c • localBracket (localRep (prefChart x) X) (localRep (prefChart x) Y) (chartAt E x x)
    rw [localBracket_congr_right hev]
    exact localBracket_smul_right (X.smoothMBOn_localRep _ 1) (Y.smoothMBOn_localRep _ 1) hx c

theorem bracket_neg_right (X Y : SmoothVectorField E M) : X.bracket (-Y) = -X.bracket Y := by
  have h := bracket_smul_right (-1) X Y
  rwa [neg_one_smul, neg_one_smul] at h

theorem bracket_add_left (X Y Z : SmoothVectorField E M) :
    (X + Y).bracket Z = X.bracket Z + Y.bracket Z := by
  rw [bracket_swap Z (X + Y), bracket_add_right, bracket_swap Z X, bracket_swap Z Y]
  abel

theorem bracket_self (X : SmoothVectorField E M) : X.bracket X = 0 :=
  ext_of_vec fun x ↦ by
    rw [vec_bracket, vec_zero, Pi.zero_apply, localBracket, sub_self]

/-- **The Jacobi identity** in `V(M)`. -/
theorem bracket_jacobi (X Y Z : SmoothVectorField E M) :
    X.bracket (Y.bracket Z) + Y.bracket (Z.bracket X) + Z.bracket (X.bracket Y) = 0 :=
  ext_of_vec fun x ↦
    lieBracket_jacobi X.isVectorField Y.isVectorField Z.isVectorField (X.smooth 2) (Y.smooth 2)
      (Z.smooth 2) x

/-- **The Lie ring `V(M)`** of smooth vector fields ([GN26, Theorem 3.4.13(b)]). -/
noncomputable instance : LieRing (SmoothVectorField E M) where
  bracket X Y := X.bracket Y
  add_lie := bracket_add_left
  lie_add := bracket_add_right
  lie_self := bracket_self
  leibniz_lie X Y Z := by
    change X.bracket (Y.bracket Z) = (X.bracket Y).bracket Z + Y.bracket (X.bracket Z)
    have h := bracket_jacobi X Y Z
    rw [bracket_swap X Z, bracket_neg_right, bracket_swap (X.bracket Y) Z] at h
    rw [← sub_eq_zero, ← h]
    abel

/-- **The Lie algebra `V(M)`** of smooth vector fields ([GN26, Theorem 3.4.13(b)]). -/
noncomputable instance : LieAlgebra ℝ (SmoothVectorField E M) where
  lie_smul c X Y := bracket_smul_right c X Y

theorem lie_def (X Y : SmoothVectorField E M) : ⁅X, Y⁆ = X.bracket Y :=
  rfl

/-- `⁅X, Y⁆(x)` is the local bracket `dỸ · X̃ − dX̃ · Ỹ` in the preferred chart at `x`. -/
theorem vec_lie (X Y : SmoothVectorField E M) (x : M) :
    (⁅X, Y⁆ : SmoothVectorField E M).vec x =
      localBracket (localRep (prefChart x) X) (localRep (prefChart x) Y) (chartAt E x x) :=
  rfl

/-- In every chart, the local representative of `⁅X, Y⁆` is the local bracket of the local
representatives. -/
theorem localRep_lie (X Y : SmoothVectorField E M) (i : atlas E M) {y : E}
    (hy : y ∈ i.1.target) :
    localRep i (⁅X, Y⁆ : SmoothVectorField E M) y =
      localBracket (localRep i X) (localRep i Y) y :=
  localRep_bracket X Y i hy

end SmoothVectorField

end LocallyConvex.Manifolds
