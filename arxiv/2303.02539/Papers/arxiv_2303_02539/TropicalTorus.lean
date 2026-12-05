module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Barnhill, Ruriko Yoshida, Keiji
   Miura, "Maximum Inscribed and Minimum Enclosing Tropical Balls of Tropical Polytopes and
   Applications to Volume Estimation and Uniform Sampling", arXiv:2303.02539,
   https://arxiv.org/abs/2303.02539. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tropical Projective Torus, Generalized Hilbert Metric, and Tropical Convexity

This module develops the foundational carriers and geometry of the tropical projective torus
$\mathbb{R}^e / \mathbb{R}\mathbf{1}$ under standard Lean axioms, covering max-plus and min-plus
tropical semiring and matrix operations, coordinate charts, the generalized Hilbert projective
metric and tropical balls, tropical convexity, tropical polytopes, minimal vertex sets, diameter,
and nearest-point tropical projection.

## Main declarations

* `Papers.arxiv_2303_02539.tropSMul`, `Papers.arxiv_2303_02539.tropVecAdd`,
  `Papers.arxiv_2303_02539.tropLinComb`
* `Papers.arxiv_2303_02539.allOnes`, `Papers.arxiv_2303_02539.diagSubmodule`,
  `Papers.arxiv_2303_02539.TropProjTorus`, `Papers.arxiv_2303_02539.mkProj`,
  `Papers.arxiv_2303_02539.normVec`, `Papers.arxiv_2303_02539.chartLinearEquiv`,
  `Papers.arxiv_2303_02539.chartContinuousLinearEquiv`,
  `Papers.arxiv_2303_02539.finrank_tropProjTorus`
* `Papers.arxiv_2303_02539.rawTropDist`, `Papers.arxiv_2303_02539.tropDist`,
  `Papers.arxiv_2303_02539.tropBall`, `Papers.arxiv_2303_02539.openTropBall`,
  `Papers.arxiv_2303_02539.IsMinEnclosingBall`, `Papers.arxiv_2303_02539.IsMaxInscribedBall`
* `Papers.arxiv_2303_02539.IsTropConvex`, `Papers.arxiv_2303_02539.tconv`,
  `Papers.arxiv_2303_02539.IsTropicalPolytope`, `Papers.arxiv_2303_02539.IsMinVertexSet`,
  `Papers.arxiv_2303_02539.IsPolytrope`, `Papers.arxiv_2303_02539.isGreatest_tropDist_tconv`,
  `Papers.arxiv_2303_02539.tropProj`

## Source correspondence

* Section 2, tropical arithmetic, scalar multiplication, vector addition, and matrix operations:
  `maxTropical_trop_add`, `maxTropical_trop_mul`, `minTropical_trop_add`, `minTropical_trop_mul`,
  `maxTropical_matrix_add_apply`, `maxTropical_matrix_mul_apply`, `tropSMul`, `tropVecAdd`,
  `tropLinComb`.
* Section 2, tropical projective torus $\mathbb{R}^e / \mathbb{R}\mathbf{1}$:
  `TropProjTorus`, `mkProj`, `normVec`, `chartLinearEquiv`, `chartContinuousLinearEquiv`.
* `\label{eq:tropmetric}`, `\eqref{eq:maxhyperp2}`, `\eqref{eq:maxhyperp3}`,
  `\label{df:tropicalball}`: `rawTropDist`, `tropDist`, `tropDist_eq_sup_offDiag`,
  `tropDist_eq_sup_abs_lt`, `tropBall`, `openTropBall`, `IsMinEnclosingBall`,
  `IsMaxInscribedBall`.
* `\label{def:polytope}`, `\eqref{eq:tropproj}`:
  `IsTropConvex`, `tconv`, `IsTropicalPolytope`, `IsMinVertexSet`, `IsPolytrope`,
  `isGreatest_tropDist_tconv`, `tropProj`, `tropProj_mem_tconv`, `tropDist_tropProj_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_02539

/-! ### 1. Tropical Semiring, Vector, and Matrix Operations -/

/-- Addition in the max-plus tropical semiring `MaxTropical (WithBot ℝ)` takes the maximum. -/
theorem maxTropical_trop_add (x y : WithBot ℝ) :
    MaxTropical.trop x + MaxTropical.trop y = MaxTropical.trop (max x y) := rfl

/-- Multiplication in the max-plus tropical semiring `MaxTropical (WithBot ℝ)` adds values. -/
theorem maxTropical_trop_mul (x y : WithBot ℝ) :
    MaxTropical.trop x * MaxTropical.trop y = MaxTropical.trop (x + y) := rfl

/-- Addition in the min-plus tropical semiring `MinTropical (WithTop ℝ)` takes the minimum. -/
theorem minTropical_trop_add (x y : WithTop ℝ) :
    MinTropical.trop x + MinTropical.trop y = MinTropical.trop (min x y) := rfl

/-- Multiplication in the min-plus tropical semiring `MinTropical (WithTop ℝ)` adds values. -/
theorem minTropical_trop_mul (x y : WithTop ℝ) :
    MinTropical.trop x * MinTropical.trop y = MinTropical.trop (x + y) := rfl

/-- Entrywise max-plus tropical matrix addition `(A + B) i j = A i j + B i j`. -/
theorem maxTropical_matrix_add_apply {k₁ k₂ : Type*}
    (A B : Matrix k₁ k₂ (MaxTropical (WithBot ℝ))) (i : k₁) (j : k₂) :
    (A + B) i j =
      MaxTropical.trop (max (MaxTropical.untrop (A i j)) (MaxTropical.untrop (B i j))) := by
  simp [Matrix.add_apply]

/-- Entrywise max-plus tropical matrix multiplication `(A * C) i j = ∑ l, A i l * C l j`. -/
theorem maxTropical_matrix_mul_apply {k₁ k₂ k₃ : Type*} [Fintype k₂]
    (A : Matrix k₁ k₂ (MaxTropical (WithBot ℝ)))
    (C : Matrix k₂ k₃ (MaxTropical (WithBot ℝ))) (i : k₁) (j : k₃) :
    (A * C) i j = ∑ l : k₂, A i l * C l j := Matrix.mul_apply

/-- Real-coordinate max-plus tropical scalar multiplication `(a ⊙ v)_i = a + v_i` on `Fin e → ℝ`. -/
def tropSMul {e : ℕ} (a : ℝ) (v : Fin e → ℝ) : Fin e → ℝ := fun i ↦ a + v i

theorem tropSMul_def {e : ℕ} (a : ℝ) (v : Fin e → ℝ) : tropSMul a v = fun i ↦ a + v i := rfl

@[simp, grind =]
theorem tropSMul_apply {e : ℕ} (a : ℝ) (v : Fin e → ℝ) (i : Fin e) : tropSMul a v i = a + v i := rfl

@[simp]
theorem tropSMul_zero {e : ℕ} (v : Fin e → ℝ) : tropSMul 0 v = v := by ext i; simp

theorem tropSMul_add {e : ℕ} (a b : ℝ) (v : Fin e → ℝ) :
    tropSMul (a + b) v = tropSMul a (tropSMul b v) := by ext i; simp [add_assoc]

/-- Real-coordinate max-plus tropical vector addition `(v ⊕ w)_i = max (v_i) (w_i)` on
`Fin e → ℝ`. -/
def tropVecAdd {e : ℕ} (v w : Fin e → ℝ) : Fin e → ℝ := v ⊔ w

theorem tropVecAdd_def {e : ℕ} (v w : Fin e → ℝ) : tropVecAdd v w = v ⊔ w := rfl

@[simp, grind =]
theorem tropVecAdd_apply {e : ℕ} (v w : Fin e → ℝ) (i : Fin e) :
    tropVecAdd v w i = max (v i) (w i) := rfl

theorem tropVecAdd_comm {e : ℕ} (v w : Fin e → ℝ) : tropVecAdd v w = tropVecAdd w v := sup_comm v w

theorem tropVecAdd_assoc {e : ℕ} (u v w : Fin e → ℝ) :
    tropVecAdd (tropVecAdd u v) w = tropVecAdd u (tropVecAdd v w) := sup_assoc u v w

@[simp]
theorem tropVecAdd_idem {e : ℕ} (v : Fin e → ℝ) : tropVecAdd v v = v := sup_idem v

theorem tropSMul_tropVecAdd {e : ℕ} (a : ℝ) (v w : Fin e → ℝ) :
    tropSMul a (tropVecAdd v w) = tropVecAdd (tropSMul a v) (tropSMul a w) := by
  ext i; simp [add_max]

/-- Real-coordinate max-plus tropical linear combination `bigoplus_{l ∈ s} a_l ⊙ v^l` on
`Fin e → ℝ` for a nonempty finite index set `s`. -/
def tropLinComb {e : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (v : ι → Fin e → ℝ) : Fin e → ℝ :=
  fun i ↦ s.sup' hs (fun l ↦ a l + v l i)

theorem tropLinComb_def {e : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (v : ι → Fin e → ℝ) :
    tropLinComb s hs a v = fun i ↦ s.sup' hs (fun l ↦ a l + v l i) := rfl

@[simp, grind =]
theorem tropLinComb_apply {e : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (v : ι → Fin e → ℝ) (i : Fin e) :
    tropLinComb s hs a v i = s.sup' hs (fun l ↦ a l + v l i) := rfl

@[simp]
theorem tropLinComb_singleton {e : ℕ} {ι : Type*} (l : ι) (a : ι → ℝ) (v : ι → Fin e → ℝ) :
    tropLinComb ({l} : Finset ι) (Finset.singleton_nonempty l) a v = tropSMul (a l) (v l) := by
  ext i; simp

/-- Embedding `Fin e → ℝ` into `Fin e → MaxTropical (WithBot ℝ)` via coordinatewise `trop ∘ coe`. -/
def toMaxTropVec {e : ℕ} (v : Fin e → ℝ) : Fin e → MaxTropical (WithBot ℝ) :=
  fun i ↦ MaxTropical.trop (v i : WithBot ℝ)

@[simp, grind =]
theorem toMaxTropVec_apply {e : ℕ} (v : Fin e → ℝ) (i : Fin e) :
    toMaxTropVec v i = MaxTropical.trop (v i : WithBot ℝ) := rfl

/-- Compatibility of `tropSMul` with scalar multiplication in `MaxTropical (WithBot ℝ)`. -/
theorem toMaxTropVec_tropSMul {e : ℕ} (a : ℝ) (v : Fin e → ℝ) (i : Fin e) :
    toMaxTropVec (tropSMul a v) i = MaxTropical.trop (a : WithBot ℝ) * toMaxTropVec v i := by
  apply MaxTropical.untrop_injective; simp [WithBot.coe_add]

/-- Compatibility of `tropVecAdd` with pointwise addition in `Fin e → MaxTropical (WithBot ℝ)`. -/
theorem toMaxTropVec_tropVecAdd {e : ℕ} (v w : Fin e → ℝ) :
    toMaxTropVec (tropVecAdd v w) = toMaxTropVec v + toMaxTropVec w := by
  ext i; apply MaxTropical.untrop_injective; simp

/-- Compatibility of `tropLinComb` with finite sums in `Fin e → MaxTropical (WithBot ℝ)`. -/
theorem toMaxTropVec_tropLinComb {e : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (v : ι → Fin e → ℝ) (i : Fin e) :
    toMaxTropVec (tropLinComb s hs a v) i =
      ∑ l ∈ s, MaxTropical.trop (a l : WithBot ℝ) * toMaxTropVec (v l) i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton l =>
    rw [Finset.sum_singleton, tropLinComb_singleton]; exact toMaxTropVec_tropSMul (a l) (v l) i
  | cons l t hlt ht ih =>
    rw [toMaxTropVec_apply, tropLinComb_apply, Finset.sup'_cons ht, Finset.sum_cons]
    have hih :
        MaxTropical.trop ((t.sup' ht (fun m ↦ a m + v m i) : ℝ) : WithBot ℝ) =
          ∑ m ∈ t, MaxTropical.trop (a m : WithBot ℝ) * toMaxTropVec (v m) i := by simpa using ih
    have hmax :
        MaxTropical.trop (((a l + v l i) ⊔ t.sup' ht (fun m ↦ a m + v m i) : ℝ) : WithBot ℝ) =
          MaxTropical.trop ((a l + v l i : ℝ) : WithBot ℝ) +
            MaxTropical.trop ((t.sup' ht (fun m ↦ a m + v m i) : ℝ) : WithBot ℝ) := by
      apply MaxTropical.untrop_injective; simp
    rw [hmax, hih]; congr 1

/-! ### 2. Tropical Projective Torus `TropProjTorus e = ℝ^e / ℝ1` & Coordinate Charts -/

/-- The all-ones vector `1 = (1, ..., 1)` in `Fin e → ℝ`. -/
def allOnes (e : ℕ) : Fin e → ℝ := fun _ ↦ 1

theorem allOnes_def (e : ℕ) : allOnes e = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem allOnes_apply {e : ℕ} (i : Fin e) : allOnes e i = 1 := rfl

/-- Coordinate formula for scalar multiples of `allOnes e`. -/
theorem smul_allOnes_apply {e : ℕ} (c : ℝ) (i : Fin e) : (c • allOnes e) i = c := by simp

/-- The diagonal line `ℝ · 1` spanned by `allOnes e` inside `Fin e → ℝ`. -/
def diagSubmodule (e : ℕ) : Submodule ℝ (Fin e → ℝ) := Submodule.span ℝ {allOnes e}

theorem diagSubmodule_def (e : ℕ) : diagSubmodule e = Submodule.span ℝ {allOnes e} := rfl

theorem mem_diagSubmodule_iff {e : ℕ} {v : Fin e → ℝ} :
    v ∈ diagSubmodule e ↔ ∃ c : ℝ, c • allOnes e = v := Submodule.mem_span_singleton

theorem allOnes_mem_diagSubmodule (e : ℕ) : allOnes e ∈ diagSubmodule e :=
  Submodule.subset_span (Set.mem_singleton (allOnes e))

/-- The tropical projective torus `ℝ^e / ℝ1`, defined as the quotient module of `Fin e → ℝ` by
`diagSubmodule e`. -/
abbrev TropProjTorus (e : ℕ) : Type := (Fin e → ℝ) ⧸ diagSubmodule e

/-- Canonical quotient linear map `ℝ^e →ₗ[ℝ] ℝ^e / ℝ1` onto `TropProjTorus e`. -/
def mkProj {e : ℕ} : (Fin e → ℝ) →ₗ[ℝ] TropProjTorus e := Submodule.mkQ (diagSubmodule e)

theorem mkProj_def {e : ℕ} :
    (mkProj : (Fin e → ℝ) →ₗ[ℝ] TropProjTorus e) = Submodule.mkQ (diagSubmodule e) := rfl

theorem mkProj_surjective {e : ℕ} : Function.Surjective (mkProj : (Fin e → ℝ) → TropProjTorus e) :=
  Submodule.mkQ_surjective (diagSubmodule e)

@[simp]
theorem mkProj_allOnes (e : ℕ) : mkProj (allOnes e) = 0 :=
  (Submodule.Quotient.mk_eq_zero (diagSubmodule e)).mpr (allOnes_mem_diagSubmodule e)

/-- Scalar multiples of `allOnes e` project to `0` in `TropProjTorus e`. -/
theorem mkProj_smul_allOnes {e : ℕ} (c : ℝ) : mkProj (c • allOnes e) = 0 := by
  rw [map_smul, mkProj_allOnes, smul_zero]

/-- Adding a scalar multiple of `allOnes e` leaves the projection in `TropProjTorus e`
unchanged. -/
theorem mkProj_add_smul_allOnes {e : ℕ} (v : Fin e → ℝ) (c : ℝ) :
    mkProj (v + c • allOnes e) = mkProj v := by rw [map_add, mkProj_smul_allOnes, add_zero]

@[simp]
theorem mkProj_tropSMul {e : ℕ} (a : ℝ) (v : Fin e → ℝ) : mkProj (tropSMul a v) = mkProj v := by
  rw [show tropSMul a v = v + a • allOnes e from funext fun i ↦ by simp [add_comm]]
  exact mkProj_add_smul_allOnes v a

/-- Two vectors in `Fin e → ℝ` project to the same point in `TropProjTorus e` if and only if they
differ by a uniform real additive constant. -/
theorem mkProj_eq_mkProj_iff {e : ℕ} {x y : Fin e → ℝ} :
    mkProj x = mkProj y ↔ ∃ c : ℝ, ∀ i : Fin e, x i = y i + c := by
  rw [mkProj_def, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    mem_diagSubmodule_iff]
  constructor
  · rintro ⟨c, hc⟩; refine ⟨c, fun i ↦ ?_⟩
    have hi := congr_fun hc i
    simp only [Pi.smul_apply, allOnes_apply, smul_eq_mul, mul_one, Pi.sub_apply] at hi; linarith
  · rintro ⟨c, hc⟩; refine ⟨c, funext fun i ↦ ?_⟩
    have hi := hc i; simp only [Pi.smul_apply, allOnes_apply, smul_eq_mul, mul_one, Pi.sub_apply]
    linarith

/-- Normalized representative linear map `TropProjTorus e →ₗ[ℝ] (Fin e → ℝ)` sending `[v]` to the
unique representative `i ↦ v i - v 0` with zeroth coordinate `0`. -/
def normVec {e : ℕ} [NeZero e] : TropProjTorus e →ₗ[ℝ] (Fin e → ℝ) :=
  Submodule.liftQ (diagSubmodule e)
    { toFun := fun v i ↦ v i - v 0
      map_add' := fun _ _ ↦ by ext i; simp [add_sub_add_comm]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_sub] }
    (by
      rw [diagSubmodule_def, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext i; simp)

@[simp, grind =]
theorem normVec_mkProj {e : ℕ} [NeZero e] (v : Fin e → ℝ) :
    normVec (mkProj v) = fun i ↦ v i - v 0 := rfl

theorem normVec_mkProj_apply {e : ℕ} [NeZero e] (v : Fin e → ℝ) (i : Fin e) :
    normVec (mkProj v) i = v i - v 0 := rfl

@[simp]
theorem normVec_zero_apply {e : ℕ} [NeZero e] (x : TropProjTorus e) : normVec x 0 = 0 := by
  obtain ⟨v, rfl⟩ := mkProj_surjective x; simp

@[simp]
theorem mkProj_normVec {e : ℕ} [NeZero e] (x : TropProjTorus e) : mkProj (normVec x) = x := by
  obtain ⟨v, rfl⟩ := mkProj_surjective x
  rw [mkProj_eq_mkProj_iff]; exact ⟨-v 0, fun i ↦ by simp [sub_eq_add_neg]⟩

theorem normVec_injective {e : ℕ} [NeZero e] :
    Function.Injective (normVec : TropProjTorus e → (Fin e → ℝ)) :=
  Function.LeftInverse.injective mkProj_normVec

theorem continuous_mkProj {e : ℕ} : Continuous (mkProj : (Fin e → ℝ) → TropProjTorus e) :=
  (diagSubmodule e).continuous_mkQ

theorem isOpenQuotientMap_mkProj {e : ℕ} :
    IsOpenQuotientMap (mkProj : (Fin e → ℝ) → TropProjTorus e) :=
  (diagSubmodule e).isOpenQuotientMap_mkQ

theorem continuous_normVec {e : ℕ} [NeZero e] :
    Continuous (normVec : TropProjTorus e → (Fin e → ℝ)) :=
  continuous_quot_lift _ (continuous_pi fun i ↦ (continuous_apply i).sub (continuous_apply 0))

/-- Linear isomorphism `TropProjTorus (d + 1) ≃ₗ[ℝ] (Fin d → ℝ)` given by dropping the normalized
zeroth coordinate (`i ↦ normVec x i.succ`) with inverse `y ↦ mkProj (Fin.cons 0 y)`. -/
def chartLinearEquiv (d : ℕ) : TropProjTorus (d + 1) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := normVec x i.succ
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  invFun y := mkProj (Fin.cons 0 y)
  left_inv x := by
    obtain ⟨v, rfl⟩ := mkProj_surjective x; rw [mkProj_eq_mkProj_iff]
    exact ⟨-v 0, fun j ↦ Fin.cases (by simp) (fun i ↦ by simp [sub_eq_add_neg]) j⟩
  right_inv y := by ext i; simp

@[simp, grind =]
theorem chartLinearEquiv_apply {d : ℕ} (x : TropProjTorus (d + 1)) (i : Fin d) :
    chartLinearEquiv d x i = normVec x i.succ := rfl

@[simp, grind =]
theorem chartLinearEquiv_symm_apply {d : ℕ} (y : Fin d → ℝ) :
    (chartLinearEquiv d).symm y = mkProj (Fin.cons 0 y) := rfl

/-- Topological linear isomorphism `TropProjTorus (d + 1) ≃L[ℝ] (Fin d → ℝ)` identifying the
quotient topology on `TropProjTorus (d + 1)` with standard Euclidean space `ℝ^d`. -/
def chartContinuousLinearEquiv (d : ℕ) : TropProjTorus (d + 1) ≃L[ℝ] (Fin d → ℝ) where
  toLinearEquiv := chartLinearEquiv d
  continuous_toFun := continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_normVec
  continuous_invFun := continuous_mkProj.comp (continuous_pi fun j ↦
    Fin.cases (by simpa using continuous_const) (fun i ↦ by simpa using continuous_apply i) j)

@[simp]
theorem chartContinuousLinearEquiv_apply {d : ℕ} (x : TropProjTorus (d + 1)) :
    chartContinuousLinearEquiv d x = chartLinearEquiv d x := rfl

@[simp]
theorem chartContinuousLinearEquiv_symm_apply {d : ℕ} (y : Fin d → ℝ) :
    (chartContinuousLinearEquiv d).symm y = mkProj (Fin.cons 0 y) := rfl

/-- The real vector space dimension of `TropProjTorus e` for `e ≥ 1` equals `e - 1`. -/
theorem finrank_tropProjTorus (e : ℕ) [NeZero e] :
    Module.finrank ℝ (TropProjTorus e) = e - 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
  have hdim : Module.finrank ℝ (TropProjTorus (d + 1)) = d := by
    rw [(chartLinearEquiv d).finrank_eq, Module.finrank_fin_fun]
  rw [hdim, Nat.succ_sub_one]

/-! ### 3. Generalized Hilbert Projective Metric `tropDist` & Tropical Balls -/

/-- The generalized Hilbert projective pseudometric on `Fin e → ℝ`:
`max_i (v i - w i) - min_i (v i - w i)`. -/
noncomputable def rawTropDist {e : ℕ} [NeZero e] (v w : Fin e → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - w i) -
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - w i)

theorem rawTropDist_def {e : ℕ} [NeZero e] (v w : Fin e → ℝ) :
    rawTropDist v w = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - w i) -
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - w i) := rfl

theorem coord_diff_le_rawTropDist {e : ℕ} [NeZero e] (v w : Fin e → ℝ) (i j : Fin e) :
    (v i - w i) - (v j - w j) ≤ rawTropDist v w := by
  have hi := Finset.le_sup' (fun k ↦ v k - w k) (Finset.mem_univ i)
  have hj := Finset.inf'_le (fun k ↦ v k - w k) (Finset.mem_univ j)
  rw [rawTropDist_def]; linarith

theorem rawTropDist_le_iff {e : ℕ} [NeZero e] {v w : Fin e → ℝ} {r : ℝ} :
    rawTropDist v w ≤ r ↔ ∀ i j : Fin e, (v i - w i) - (v j - w j) ≤ r := by
  constructor
  · exact fun hr i j ↦ (coord_diff_le_rawTropDist v w i j).trans hr
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin e ↦ v k - w k)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin e ↦ v k - w k)
    rw [rawTropDist_def, hi, hj]; exact h i j

theorem rawTropDist_lt_iff {e : ℕ} [NeZero e] {v w : Fin e → ℝ} {r : ℝ} :
    rawTropDist v w < r ↔ ∀ i j : Fin e, (v i - w i) - (v j - w j) < r := by
  constructor
  · exact fun hr i j ↦ (coord_diff_le_rawTropDist v w i j).trans_lt hr
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin e ↦ v k - w k)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin e ↦ v k - w k)
    rw [rawTropDist_def, hi, hj]; exact h i j

theorem rawTropDist_nonneg {e : ℕ} [NeZero e] (v w : Fin e → ℝ) : 0 ≤ rawTropDist v w := by
  have h := coord_diff_le_rawTropDist v w 0 0; linarith

@[simp]
theorem rawTropDist_self {e : ℕ} [NeZero e] (v : Fin e → ℝ) : rawTropDist v v = 0 :=
  le_antisymm (rawTropDist_le_iff.mpr fun _ _ ↦ by linarith) (rawTropDist_nonneg v v)

theorem rawTropDist_comm {e : ℕ} [NeZero e] (v w : Fin e → ℝ) :
    rawTropDist v w = rawTropDist w v := by
  apply le_antisymm <;> rw [rawTropDist_le_iff] <;> intro i j
  · have h := coord_diff_le_rawTropDist w v j i; linarith
  · have h := coord_diff_le_rawTropDist v w j i; linarith

theorem rawTropDist_triangle {e : ℕ} [NeZero e] (u v w : Fin e → ℝ) :
    rawTropDist u w ≤ rawTropDist u v + rawTropDist v w := by
  rw [rawTropDist_le_iff]; intro i j
  have h1 := coord_diff_le_rawTropDist u v i j
  have h2 := coord_diff_le_rawTropDist v w i j; linarith

private theorem rawTropDist_shift {e : ℕ} [NeZero e] {v₁ v₂ w₁ w₂ : Fin e → ℝ}
    (hv : ∀ i, v₁ i = v₂ i + (v₁ 0 - v₂ 0)) (hw : ∀ i, w₁ i = w₂ i + (w₁ 0 - w₂ 0)) :
    rawTropDist v₁ w₁ = rawTropDist v₂ w₂ := by
  apply le_antisymm <;> rw [rawTropDist_le_iff] <;> intro i j
  · have h := coord_diff_le_rawTropDist v₂ w₂ i j
    have hvi := hv i; have hvj := hv j; have hwi := hw i; have hwj := hw j; linarith
  · have h := coord_diff_le_rawTropDist v₁ w₁ i j
    have hvi := hv i; have hvj := hv j; have hwi := hw i; have hwj := hw j; linarith

/-- The generalized Hilbert projective metric `d_tr` on `TropProjTorus e`. -/
noncomputable def tropDist {e : ℕ} [NeZero e] (x y : TropProjTorus e) : ℝ :=
  rawTropDist (normVec x) (normVec y)

theorem tropDist_def {e : ℕ} [NeZero e] (x y : TropProjTorus e) :
    tropDist x y = rawTropDist (normVec x) (normVec y) := rfl

theorem tropDist_eq_rawTropDist_normVec {e : ℕ} [NeZero e] (x y : TropProjTorus e) :
    tropDist x y = rawTropDist (normVec x) (normVec y) := rfl

@[simp, grind =]
theorem tropDist_mkProj {e : ℕ} [NeZero e] (v w : Fin e → ℝ) :
    tropDist (mkProj v) (mkProj w) = rawTropDist v w := by
  rw [tropDist_def]
  apply rawTropDist_shift <;> intro i <;> rw [normVec_mkProj_apply, normVec_mkProj_apply] <;> ring

theorem tropDist_nonneg {e : ℕ} [NeZero e] (x y : TropProjTorus e) : 0 ≤ tropDist x y :=
  rawTropDist_nonneg (normVec x) (normVec y)

@[simp]
theorem tropDist_self {e : ℕ} [NeZero e] (x : TropProjTorus e) : tropDist x x = 0 :=
  rawTropDist_self (normVec x)

/-- Positivity and definiteness of `tropDist`: `tropDist x y = 0 ↔ x = y`. -/
@[simp]
theorem tropDist_eq_zero_iff {e : ℕ} [NeZero e] {x y : TropProjTorus e} :
    tropDist x y = 0 ↔ x = y := by
  obtain ⟨v, rfl⟩ := mkProj_surjective x; obtain ⟨w, rfl⟩ := mkProj_surjective y
  rw [tropDist_mkProj]; constructor
  · intro h; have hle := rawTropDist_le_iff.mp h.le; rw [mkProj_eq_mkProj_iff]
    refine ⟨v 0 - w 0, fun i ↦ ?_⟩; have h1 := hle i 0; have h2 := hle 0 i; linarith
  · rintro h; rw [← tropDist_mkProj, h, tropDist_self]

theorem tropDist_comm {e : ℕ} [NeZero e] (x y : TropProjTorus e) : tropDist x y = tropDist y x :=
  rawTropDist_comm (normVec x) (normVec y)

theorem tropDist_triangle {e : ℕ} [NeZero e] (x y z : TropProjTorus e) :
    tropDist x z ≤ tropDist x y + tropDist y z :=
  rawTropDist_triangle (normVec x) (normVec y) (normVec z)

@[simp]
theorem tropDist_add_right {e : ℕ} [NeZero e] (x y z : TropProjTorus e) :
    tropDist (x + z) (y + z) = tropDist x y := by
  obtain ⟨u, rfl⟩ := mkProj_surjective x; obtain ⟨v, rfl⟩ := mkProj_surjective y
  obtain ⟨w, rfl⟩ := mkProj_surjective z
  rw [← map_add, ← map_add, tropDist_mkProj, tropDist_mkProj]
  apply le_antisymm <;> rw [rawTropDist_le_iff] <;> intro i j
  · have h := coord_diff_le_rawTropDist u v i j; simp only [Pi.add_apply]; linarith
  · have h := coord_diff_le_rawTropDist (u + w) (v + w) i j; simp only [Pi.add_apply] at h
    linarith

@[simp]
theorem tropDist_add_left {e : ℕ} [NeZero e] (z x y : TropProjTorus e) :
    tropDist (z + x) (z + y) = tropDist x y := by
  rw [add_comm z x, add_comm z y, tropDist_add_right]

@[simp]
theorem tropDist_neg {e : ℕ} [NeZero e] (x y : TropProjTorus e) :
    tropDist (-x) (-y) = tropDist x y := by
  have h := tropDist_add_right (-x) (-y) (x + y)
  have hx : -x + (x + y) = y := neg_add_cancel_left x y
  have hy : -y + (x + y) = x := by abel
  rw [hx, hy, tropDist_comm] at h; exact h.symm

/-- Homogeneous scaling of the generalized Hilbert projective metric under scalar multiplication. -/
theorem tropDist_smul {e : ℕ} [NeZero e] (c : ℝ) (x y : TropProjTorus e) :
    tropDist (c • x) (c • y) = |c| * tropDist x y := by
  obtain ⟨v, rfl⟩ := mkProj_surjective x; obtain ⟨w, rfl⟩ := mkProj_surjective y
  rw [← map_smul, ← map_smul, tropDist_mkProj, tropDist_mkProj]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [abs_of_neg hc]; apply le_antisymm
    · rw [rawTropDist_le_iff]; intro i j
      have hm := mul_le_mul_of_nonpos_left (coord_diff_le_rawTropDist v w j i) hc.le
      simp only [Pi.smul_apply, smul_eq_mul]; linarith
    · have hpos : 0 < -c := neg_pos.mpr hc
      rw [← le_div_iff₀' hpos, rawTropDist_le_iff]; intro i j
      have h := coord_diff_le_rawTropDist (c • v) (c • w) j i
      simp only [Pi.smul_apply, smul_eq_mul] at h; rw [le_div_iff₀' hpos]; linarith
  · simp only [abs_zero, zero_mul, zero_smul]; exact rawTropDist_self 0
  · rw [abs_of_pos hc]; apply le_antisymm
    · rw [rawTropDist_le_iff]; intro i j
      have hm := mul_le_mul_of_nonneg_left (coord_diff_le_rawTropDist v w i j) hc.le
      simp only [Pi.smul_apply, smul_eq_mul]; linarith
    · rw [← le_div_iff₀' hc, rawTropDist_le_iff]; intro i j
      have h := coord_diff_le_rawTropDist (c • v) (c • w) i j
      simp only [Pi.smul_apply, smul_eq_mul] at h; rw [le_div_iff₀' hc]; linarith

/-- Nonemptiness of `(Finset.univ : Finset (Fin e)).offDiag` for `2 ≤ e`. -/
theorem offDiag_univ_nonempty {e : ℕ} (he : 2 ≤ e) :
    (Finset.univ : Finset (Fin e)).offDiag.Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
    fun h ↦ by have hv : (0 : ℕ) = 1 := congr_arg Fin.val h; omega⟩⟩

/-- Off-diagonal maximum formula for `rawTropDist` when `2 ≤ e`. -/
theorem rawTropDist_eq_sup_offDiag {e : ℕ} [NeZero e] (he : 2 ≤ e) (v w : Fin e → ℝ) :
    rawTropDist v w =
      (Finset.univ : Finset (Fin e)).offDiag.sup' (offDiag_univ_nonempty he)
        (fun p ↦ v p.1 - w p.1 - v p.2 + w p.2) := by
  apply le_antisymm
  · rw [rawTropDist_le_iff]; intro i j; by_cases hij : i = j
    · subst hij
      have h01 : ((⟨0, by omega⟩ : Fin e), (⟨1, by omega⟩ : Fin e)) ∈
          (Finset.univ : Finset (Fin e)).offDiag := Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _, fun h ↦ by have hv : (0 : ℕ) = 1 := congr_arg Fin.val h; omega⟩
      have h10 : ((⟨1, by omega⟩ : Fin e), (⟨0, by omega⟩ : Fin e)) ∈
          (Finset.univ : Finset (Fin e)).offDiag := Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _, fun h ↦ by have hv : (1 : ℕ) = 0 := congr_arg Fin.val h; omega⟩
      have ha := Finset.le_sup' (fun p : Fin e × Fin e ↦ v p.1 - w p.1 - v p.2 + w p.2) h01
      have hb := Finset.le_sup' (fun p : Fin e × Fin e ↦ v p.1 - w p.1 - v p.2 + w p.2) h10
      dsimp only at ha hb; linarith
    · have hmem : (i, j) ∈ (Finset.univ : Finset (Fin e)).offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
      have ha := Finset.le_sup' (fun p : Fin e × Fin e ↦ v p.1 - w p.1 - v p.2 + w p.2) hmem
      dsimp only at ha; linarith
  · rw [Finset.sup'_le_iff]; intro p _
    have h := coord_diff_le_rawTropDist v w p.1 p.2; linarith

/-- Off-diagonal maximum formula for `tropDist` when `2 ≤ e`. -/
theorem tropDist_eq_sup_offDiag {e : ℕ} [NeZero e] (he : 2 ≤ e) (x y : TropProjTorus e) :
    tropDist x y =
      (Finset.univ : Finset (Fin e)).offDiag.sup' (offDiag_univ_nonempty he)
        (fun p ↦ normVec x p.1 - normVec y p.1 - normVec x p.2 + normVec y p.2) :=
  rawTropDist_eq_sup_offDiag he (normVec x) (normVec y)

/-- Nonemptiness of strict upper-triangular pairs `{p : Fin e × Fin e | p.1 < p.2}` for `2 ≤ e`. -/
theorem upperTriPairs_nonempty {e : ℕ} (he : 2 ≤ e) :
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin e × Fin e ↦ p.1 < p.2)).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Nat.zero_lt_one⟩⟩

/-- Upper-triangular absolute-difference formula for `rawTropDist` when `2 ≤ e`. -/
theorem rawTropDist_eq_sup_abs_lt {e : ℕ} [NeZero e] (he : 2 ≤ e) (v w : Fin e → ℝ) :
    rawTropDist v w =
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin e × Fin e ↦ p.1 < p.2)).sup'
        (upperTriPairs_nonempty he) (fun p ↦ |v p.1 - w p.1 - v p.2 + w p.2|) := by
  rw [rawTropDist_eq_sup_offDiag he]; apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro p hp
    rcases lt_or_gt_of_ne (Finset.mem_offDiag.mp hp).2.2 with hlt | hgt
    · have hmem : p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin e × Fin e ↦ q.1 < q.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩
      exact (le_abs_self _).trans
        (Finset.le_sup' (fun q : Fin e × Fin e ↦ |v q.1 - w q.1 - v q.2 + w q.2|) hmem)
    · have hmem : (p.2, p.1) ∈
          (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin e × Fin e ↦ q.1 < q.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgt⟩
      have hle := Finset.le_sup' (fun q : Fin e × Fin e ↦ |v q.1 - w q.1 - v q.2 + w q.2|) hmem
      dsimp only at hle
      have habs : v p.1 - w p.1 - v p.2 + w p.2 ≤ |v p.2 - w p.2 - v p.1 + w p.1| := by
        have := neg_le_abs (v p.2 - w p.2 - v p.1 + w p.1); linarith
      exact habs.trans hle
  · rw [Finset.sup'_le_iff]; intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hmem12 : p ∈ (Finset.univ : Finset (Fin e)).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, ne_of_lt hlt⟩
    have hmem21 : (p.2, p.1) ∈ (Finset.univ : Finset (Fin e)).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, ne_of_gt hlt⟩
    have ha := Finset.le_sup' (fun q : Fin e × Fin e ↦ v q.1 - w q.1 - v q.2 + w q.2) hmem12
    have hb := Finset.le_sup' (fun q : Fin e × Fin e ↦ v q.1 - w q.1 - v q.2 + w q.2) hmem21
    dsimp only at ha hb; exact abs_le.mpr ⟨by linarith, ha⟩

/-- Upper-triangular absolute-difference formula for `tropDist` when `2 ≤ e`. -/
theorem tropDist_eq_sup_abs_lt {e : ℕ} [NeZero e] (he : 2 ≤ e) (x y : TropProjTorus e) :
    tropDist x y =
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin e × Fin e ↦ p.1 < p.2)).sup'
        (upperTriPairs_nonempty he)
        (fun p ↦ |normVec x p.1 - normVec y p.1 - normVec x p.2 + normVec y p.2|) :=
  rawTropDist_eq_sup_abs_lt he (normVec x) (normVec y)

/-- Lower Lipschitz bound comparing the chart `ℓ_∞`-norm on `Fin d → ℝ` against `tropDist`. -/
theorem norm_chartLinearEquiv_sub_le_tropDist {d : ℕ} (x y : TropProjTorus (d + 1)) :
    ‖chartLinearEquiv d x - chartLinearEquiv d y‖ ≤ tropDist x y := by
  rw [pi_norm_le_iff_of_nonneg (tropDist_nonneg x y)]; intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, chartLinearEquiv_apply, chartLinearEquiv_apply, abs_le]
  constructor
  · have h := coord_diff_le_rawTropDist (normVec x) (normVec y) 0 i.succ
    simp only [normVec_zero_apply, sub_zero] at h; rw [tropDist_def]; linarith
  · have h := coord_diff_le_rawTropDist (normVec x) (normVec y) i.succ 0
    simp only [normVec_zero_apply, sub_zero] at h; rw [tropDist_def]; linarith

/-- Upper Lipschitz bound comparing `tropDist` against twice the chart `ℓ_∞`-norm on `Fin d → ℝ`. -/
theorem tropDist_le_two_mul_norm_chartLinearEquiv_sub {d : ℕ} (x y : TropProjTorus (d + 1)) :
    tropDist x y ≤ 2 * ‖chartLinearEquiv d x - chartLinearEquiv d y‖ := by
  rw [tropDist_def, rawTropDist_le_iff]; intro i j
  have bound_coord : ∀ k : Fin (d + 1),
      |normVec x k - normVec y k| ≤ ‖chartLinearEquiv d x - chartLinearEquiv d y‖ := fun k ↦
    Fin.cases (by simp only [normVec_zero_apply, sub_self, abs_zero]; exact norm_nonneg _)
      (fun m ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (chartLinearEquiv d x -
        chartLinearEquiv d y) m) k
  have hi := (le_abs_self _).trans (bound_coord i)
  have hj := (neg_le_abs _).trans (bound_coord j); linarith

private theorem continuous_finset_sup'_apply {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hit ht ih =>
    simpa only [Finset.sup'_cons ht] using (hf i (Finset.mem_cons_self i t)).max
      (ih (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)))

private theorem continuous_finset_inf'_apply {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.inf' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hit ht ih =>
    simpa only [Finset.inf'_cons ht] using (hf i (Finset.mem_cons_self i t)).min
      (ih (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)))

/-- Continuity of `tropDist` on `TropProjTorus e × TropProjTorus e`. -/
theorem continuous_tropDist {e : ℕ} [NeZero e] :
    Continuous (fun p : TropProjTorus e × TropProjTorus e ↦ tropDist p.1 p.2) := by
  have hsup : Continuous (fun q : (Fin e → ℝ) × (Fin e → ℝ) ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q.1 i - q.2 i)) :=
    continuous_finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      ((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd)
  have hinf : Continuous (fun q : (Fin e → ℝ) × (Fin e → ℝ) ↦
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ q.1 i - q.2 i)) :=
    continuous_finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      ((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd)
  exact (hsup.sub hinf).comp (continuous_normVec.prodMap continuous_normVec)

/-- Closed tropical ball `B_l(x₀) = {y | d_tr(x₀, y) ≤ l}` in `TropProjTorus e`. -/
def tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) : Set (TropProjTorus e) :=
  {y | tropDist x₀ y ≤ l}

/-- Open tropical ball `{y | d_tr(x₀, y) < l}` in `TropProjTorus e`. -/
def openTropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) : Set (TropProjTorus e) :=
  {y | tropDist x₀ y < l}

theorem tropBall_def {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) :
    tropBall x₀ l = {y | tropDist x₀ y ≤ l} := rfl

theorem openTropBall_def {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) :
    openTropBall x₀ l = {y | tropDist x₀ y < l} := rfl

@[simp, grind =]
theorem mem_tropBall_iff {e : ℕ} [NeZero e] {x₀ y : TropProjTorus e} {l : ℝ} :
    y ∈ tropBall x₀ l ↔ tropDist x₀ y ≤ l := Iff.rfl

@[simp, grind =]
theorem mem_openTropBall_iff {e : ℕ} [NeZero e] {x₀ y : TropProjTorus e} {l : ℝ} :
    y ∈ openTropBall x₀ l ↔ tropDist x₀ y < l := Iff.rfl

theorem center_mem_tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ} (hl : 0 ≤ l) :
    x₀ ∈ tropBall x₀ l := by simpa using hl

theorem center_mem_openTropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ} (hl : 0 < l) :
    x₀ ∈ openTropBall x₀ l := by simpa using hl

theorem openTropBall_subset_tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) :
    openTropBall x₀ l ⊆ tropBall x₀ l :=
  fun _ hy ↦ mem_tropBall_iff.mpr (mem_openTropBall_iff.mp hy).le

/-- Every closed tropical ball `tropBall x₀ l` is closed in `TropProjTorus e`. -/
theorem isClosed_tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) :
    IsClosed (tropBall x₀ l) :=
  isClosed_le (continuous_tropDist.comp (continuous_const.prodMk continuous_id)) continuous_const

/-- Every open tropical ball `openTropBall x₀ l` is open in `TropProjTorus e`. -/
theorem isOpen_openTropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) :
    IsOpen (openTropBall x₀ l) :=
  isOpen_lt (continuous_tropDist.comp (continuous_const.prodMk continuous_id)) continuous_const

/-- Every closed tropical ball `tropBall x₀ l` is compact in `TropProjTorus e`. -/
theorem isCompact_tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) :
    IsCompact (tropBall x₀ l) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
  have hpre : IsCompact ((chartContinuousLinearEquiv d) ⁻¹'
      Metric.closedBall (chartLinearEquiv d x₀) l) :=
    (chartContinuousLinearEquiv d).toHomeomorph.isCompact_preimage.mpr
      (isCompact_closedBall (chartLinearEquiv d x₀) l)
  refine hpre.of_isClosed_subset (isClosed_tropBall x₀ l) fun y hy ↦ ?_
  rw [Set.mem_preimage, chartContinuousLinearEquiv_apply, Metric.mem_closedBall, dist_eq_norm,
    norm_sub_rev]
  exact (norm_chartLinearEquiv_sub_le_tropDist x₀ y).trans (mem_tropBall_iff.mp hy)

/-- Classical `ℝ`-convexity of every closed tropical ball `tropBall x₀ l`. -/
theorem convex_tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) :
    Convex ℝ (tropBall x₀ l) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_tropBall_iff, tropDist_def, rawTropDist_le_iff] at hy₁ hy₂ ⊢
  intro i j; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ha' := mul_le_mul_of_nonneg_left (hy₁ i j) ha
  have hb' := mul_le_mul_of_nonneg_left (hy₂ i j) hb
  have hlhs : normVec x₀ i - (a * normVec y₁ i + b * normVec y₂ i) -
      (normVec x₀ j - (a * normVec y₁ j + b * normVec y₂ j)) =
      (a + b) * (normVec x₀ i - normVec x₀ j) -
        (a * (normVec y₁ i - normVec y₁ j) + b * (normVec y₂ i - normVec y₂ j)) := by
    rw [hab, one_mul]; ring
  have hrhs : l = a * l + b * l := by rw [← add_mul, hab, one_mul]
  linarith

/-- Classical `ℝ`-convexity of every open tropical ball `openTropBall x₀ l`. -/
theorem convex_openTropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) :
    Convex ℝ (openTropBall x₀ l) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_openTropBall_iff] at hy₁ hy₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_smul, zero_add] at hab ⊢; rwa [hab, one_smul]
  · rw [tropDist_def, rawTropDist_lt_iff] at hy₁ hy₂ ⊢; intro i j
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ha' := mul_lt_mul_of_pos_left (hy₁ i j) ha_pos
    have hb' := mul_le_mul_of_nonneg_left (hy₂ i j).le hb
    have hlhs : normVec x₀ i - (a * normVec y₁ i + b * normVec y₂ i) -
        (normVec x₀ j - (a * normVec y₁ j + b * normVec y₂ j)) =
        (a + b) * (normVec x₀ i - normVec x₀ j) -
          (a * (normVec y₁ i - normVec y₁ j) + b * (normVec y₂ i - normVec y₂ j)) := by
      rw [hab, one_mul]; ring
    have hrhs : l = a * l + b * l := by rw [← add_mul, hab, one_mul]
    linarith

/-- For `2 ≤ e`, the topological interior of `tropBall x₀ l` equals `openTropBall x₀ l`. -/
theorem interior_tropBall_eq_openTropBall {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (x₀ : TropProjTorus e) (l : ℝ) :
    interior (tropBall x₀ l) = openTropBall x₀ l := by
  apply Set.Subset.antisymm
  · intro y hy; obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
    rw [mem_openTropBall_iff]; by_contra hnot; push Not at hnot
    have heq : tropDist x₀ y = l := le_antisymm (mem_tropBall_iff.mp (interior_subset hy)) hnot
    have hnhds : (chartContinuousLinearEquiv d).symm ⁻¹' tropBall x₀ l ∈
        nhds (chartContinuousLinearEquiv d y) :=
      (chartContinuousLinearEquiv d).symm.continuous.continuousAt (by
        rw [(chartContinuousLinearEquiv d).symm_apply_apply]; exact mem_interior_iff_mem_nhds.mp hy)
    rw [Metric.mem_nhds_iff] at hnhds; obtain ⟨ε, hε, hsub⟩ := hnhds
    rw [tropDist_eq_sup_offDiag he] at heq
    obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_sup' (offDiag_univ_nonempty he)
      (fun q : Fin (d + 1) × Fin (d + 1) ↦
        normVec x₀ q.1 - normVec y q.1 - normVec x₀ q.2 + normVec y q.2)
    have hij_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hij_eq : normVec x₀ p.1 - normVec y p.1 - normVec x₀ p.2 + normVec y p.2 = l := by linarith
    let δ : ℝ := ε / 3; have hδ : 0 < δ := by positivity
    let w : Fin (d + 1) → ℝ := fun k ↦
      normVec y k + (if k = p.2 then δ else if k = p.1 then -δ else 0)
    let z : TropProjTorus (d + 1) := mkProj w
    have hz_ball_chart : chartContinuousLinearEquiv d z ∈
        Metric.ball (chartContinuousLinearEquiv d y) ε := by
      rw [Metric.mem_ball, dist_eq_norm, chartContinuousLinearEquiv_apply,
        chartContinuousLinearEquiv_apply, pi_norm_lt_iff hε]
      intro m; rw [Pi.sub_apply, Real.norm_eq_abs, chartLinearEquiv_apply, chartLinearEquiv_apply]
      simp only [z, normVec_mkProj_apply, w]
      have h1 : |(normVec y m.succ + (if m.succ = p.2 then δ else if m.succ = p.1 then -δ else 0) -
            (normVec y 0 + (if (0 : Fin (d + 1)) = p.2 then δ
              else if (0 : Fin (d + 1)) = p.1 then -δ else 0))) -
          normVec y m.succ| ≤ 2 * δ := by
        simp only [normVec_zero_apply, zero_add]
        split_ifs <;> (rw [abs_le]; constructor <;> linarith)
      exact h1.trans_lt (by dsimp [δ]; linarith)
    have hz_mem : tropDist x₀ z ≤ l := by
      have hz_pre := hsub hz_ball_chart
      rwa [Set.mem_preimage, (chartContinuousLinearEquiv d).symm_apply_apply] at hz_pre
    have hz_raw : rawTropDist (normVec x₀) w ≤ l := by rwa [← tropDist_mkProj, mkProj_normVec]
    have hcoord := coord_diff_le_rawTropDist (normVec x₀) w p.1 p.2
    have hwp1 : w p.1 = normVec y p.1 - δ := by simp [w, hij_ne, sub_eq_add_neg]
    have hwp2 : w p.2 = normVec y p.2 + δ := by simp [w]
    rw [hwp1, hwp2] at hcoord; linarith
  · exact interior_maximal (openTropBall_subset_tropBall x₀ l) (isOpen_openTropBall x₀ l)

/-- For `2 ≤ e` and `0 < l`, the interior of `tropBall x₀ l` is nonempty. -/
theorem interior_tropBall_nonempty {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (x₀ : TropProjTorus e) {l : ℝ} (hl : 0 < l) : (interior (tropBall x₀ l)).Nonempty := by
  rw [interior_tropBall_eq_openTropBall he]; exact ⟨x₀, center_mem_openTropBall x₀ hl⟩

/-- For positive radius `0 < l`, the closure of `openTropBall x₀ l` equals `tropBall x₀ l`. -/
theorem closure_openTropBall_eq_tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e)
    {l : ℝ} (hl : 0 < l) : closure (openTropBall x₀ l) = tropBall x₀ l := by
  apply Set.Subset.antisymm
  · exact closure_minimal (openTropBall_subset_tropBall x₀ l) (isClosed_tropBall x₀ l)
  · intro y hy; rw [mem_tropBall_iff] at hy
    let seq : ℕ → TropProjTorus e := fun n ↦ x₀ + ((n : ℝ) / ((n : ℝ) + 1)) • (y - x₀)
    have hmem : ∀ n, seq n ∈ openTropBall x₀ l := by
      intro n; rw [mem_openTropBall_iff]
      have hdist : tropDist x₀ (seq n) = ((n : ℝ) / ((n : ℝ) + 1)) * tropDist x₀ y := by
        dsimp [seq]
        rw [show tropDist x₀ (x₀ + ((n : ℝ) / ((n : ℝ) + 1)) • (y - x₀)) =
            tropDist 0 (((n : ℝ) / ((n : ℝ) + 1)) • (y - x₀)) by
          simpa [add_zero] using tropDist_add_left x₀ 0 (((n : ℝ) / ((n : ℝ) + 1)) • (y - x₀))]
        nth_rw 1 [show (0 : TropProjTorus e) = ((n : ℝ) / ((n : ℝ) + 1)) • 0 from
          (smul_zero _).symm]
        rw [tropDist_smul, abs_of_nonneg (by positivity)]
        have h2 := tropDist_add_right 0 (y - x₀) x₀
        simp only [zero_add, sub_add_cancel] at h2; rw [← h2]
      rw [hdist]
      have hfrac_lt : (n : ℝ) / ((n : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      calc ((n : ℝ) / ((n : ℝ) + 1)) * tropDist x₀ y
          ≤ ((n : ℝ) / ((n : ℝ) + 1)) * l := mul_le_mul_of_nonneg_left hy (by positivity)
        _ < 1 * l := mul_lt_mul_of_pos_right hfrac_lt hl
        _ = l := one_mul l
    have htend : Filter.Tendsto seq Filter.atTop (nhds y) := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
          Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop hnat
      have hcoef : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1))
          Filter.atTop (nhds (1 : ℝ)) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 1))
            Filter.atTop (nhds ((1 : ℝ) - 0)) := tendsto_const_nhds.sub hinv
        simpa [sub_zero] using h1.congr fun n ↦ by
          have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpos]; ring
      simpa [seq] using tendsto_const_nhds.add (hcoef.smul_const (y - x₀)) (a := x₀)
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Predicate stating that `tropBall y₀ r` is a minimum enclosing tropical ball of `P`. -/
def IsMinEnclosingBall {e : ℕ} [NeZero e] (P : Set (TropProjTorus e))
    (y₀ : TropProjTorus e) (r : ℝ) : Prop :=
  0 ≤ r ∧ P ⊆ tropBall y₀ r ∧
    ∀ (y : TropProjTorus e) (r' : ℝ), 0 ≤ r' → P ⊆ tropBall y r' → r ≤ r'

theorem isMinEnclosingBall_iff {e : ℕ} [NeZero e] {P : Set (TropProjTorus e)}
    {y₀ : TropProjTorus e} {r : ℝ} :
    IsMinEnclosingBall P y₀ r ↔ 0 ≤ r ∧ P ⊆ tropBall y₀ r ∧
      ∀ (y : TropProjTorus e) (r' : ℝ), 0 ≤ r' → P ⊆ tropBall y r' → r ≤ r' := Iff.rfl

/-- Predicate stating that `tropBall x₀ R` is a maximum inscribed tropical ball of `P`. -/
def IsMaxInscribedBall {e : ℕ} [NeZero e] (P : Set (TropProjTorus e))
    (x₀ : TropProjTorus e) (R : ℝ) : Prop :=
  0 < R ∧ tropBall x₀ R ⊆ P ∧
    ∀ (x : TropProjTorus e) (R' : ℝ), 0 < R' → tropBall x R' ⊆ P → R' ≤ R

theorem isMaxInscribedBall_iff {e : ℕ} [NeZero e] {P : Set (TropProjTorus e)}
    {x₀ : TropProjTorus e} {R : ℝ} :
    IsMaxInscribedBall P x₀ R ↔ 0 < R ∧ tropBall x₀ R ⊆ P ∧
      ∀ (x : TropProjTorus e) (R' : ℝ), 0 < R' → tropBall x R' ⊆ P → R' ≤ R := Iff.rfl

/-! ### 4. Tropical Convexity, `tconv`, Polytropes, Diameter & Nearest-Point Projection -/

/-- A subset `S ⊆ TropProjTorus e` is tropically convex (in the max-plus algebra) if it is closed
under all tropical linear combinations `a ⊙ v ⊕ b ⊙ w` of representatives of points in `S`. -/
def IsTropConvex {e : ℕ} (S : Set (TropProjTorus e)) : Prop :=
  ∀ (a b : ℝ) (v w : Fin e → ℝ),
    mkProj v ∈ S → mkProj w ∈ S → mkProj (tropVecAdd (tropSMul a v) (tropSMul b w)) ∈ S

theorem isTropConvex_def {e : ℕ} (S : Set (TropProjTorus e)) :
    IsTropConvex S ↔ ∀ (a b : ℝ) (v w : Fin e → ℝ),
      mkProj v ∈ S → mkProj w ∈ S → mkProj (tropVecAdd (tropSMul a v) (tropSMul b w)) ∈ S :=
  Iff.rfl

/-- Tropical convexity is equivalent to closure of `mkProj ⁻¹' S` under coordinatewise `⊔`. -/
theorem isTropConvex_iff_sup_closed {e : ℕ} {S : Set (TropProjTorus e)} :
    IsTropConvex S ↔ ∀ v w : Fin e → ℝ, mkProj v ∈ S → mkProj w ∈ S → mkProj (v ⊔ w) ∈ S := by
  constructor
  · intro hS v w hv hw; simpa [tropVecAdd_def] using hS 0 0 v w hv hw
  · intro hsup a b v w hv hw
    exact hsup (tropSMul a v) (tropSMul b w) (by rwa [mkProj_tropSMul]) (by rwa [mkProj_tropSMul])

theorem isTropConvex_empty (e : ℕ) : IsTropConvex (∅ : Set (TropProjTorus e)) :=
  fun _ _ _ _ hv _ ↦ False.elim hv

theorem isTropConvex_univ (e : ℕ) : IsTropConvex (Set.univ : Set (TropProjTorus e)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Arbitrary intersections of tropically convex sets are tropically convex. -/
theorem isTropConvex_sInter {e : ℕ} {ℱ : Set (Set (TropProjTorus e))}
    (hℱ : ∀ S ∈ ℱ, IsTropConvex S) : IsTropConvex (⋂₀ ℱ) :=
  fun a b v w hv hw S hS ↦ hℱ S hS a b v w (hv S hS) (hw S hS)

/-- Indexed intersections of tropically convex sets are tropically convex. -/
theorem isTropConvex_iInter {e : ℕ} {ι : Sort*} {F : ι → Set (TropProjTorus e)}
    (hF : ∀ i, IsTropConvex (F i)) : IsTropConvex (⋂ i, F i) := by
  intro a b v w hv hw; rw [Set.mem_iInter] at hv hw ⊢; exact fun i ↦ hF i a b v w (hv i) (hw i)

/-- Every closed tropical ball `tropBall x₀ l` is tropically convex. -/
theorem isTropConvex_tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) :
    IsTropConvex (tropBall x₀ l) := by
  rw [isTropConvex_iff_sup_closed]; obtain ⟨u₀, rfl⟩ := mkProj_surjective x₀
  intro v w hv hw; rw [mem_tropBall_iff, tropDist_mkProj, rawTropDist_le_iff] at hv hw ⊢
  intro i j; simp only [Pi.sup_apply]
  have hvi := hv i j; have hwi := hw i j
  rcases le_total (v j) (w j) with hj | hj
  · rw [max_eq_right hj]; have := le_max_right (v i) (w i); linarith
  · rw [max_eq_left hj]; have := le_max_left (v i) (w i); linarith

/-- Tropical ball inclusion stability under tropical linear combinations. -/
theorem tropBall_subset_of_isTropConvex {e : ℕ} [NeZero e] {S : Set (TropProjTorus e)}
    (hS : IsTropConvex S) {v w : Fin e → ℝ} {r : ℝ} (a b : ℝ)
    (hv : tropBall (mkProj v) r ⊆ S) (hw : tropBall (mkProj w) r ⊆ S) :
    tropBall (mkProj (tropVecAdd (tropSMul a v) (tropSMul b w))) r ⊆ S := by
  intro y hy; obtain ⟨z, rfl⟩ := mkProj_surjective y
  rw [mem_tropBall_iff, tropDist_mkProj] at hy
  let u : Fin e → ℝ := tropVecAdd (tropSMul a v) (tropSMul b w)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ z k - u k)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ z k - u k)
  have hMm : M - m ≤ r := by rwa [rawTropDist_comm, rawTropDist_def] at hy
  let v' : Fin e → ℝ := fun k ↦ min (z k - a) (v k + M)
  let w' : Fin e → ℝ := fun k ↦ min (z k - b) (w k + M)
  have hm_le_M : m ≤ M := (Finset.inf'_le (fun k ↦ z k - u k) (Finset.mem_univ 0)).trans
    (Finset.le_sup' (fun k ↦ z k - u k) (Finset.mem_univ 0))
  have half_ball : ∀ (a₀ : ℝ) (v₀ : Fin e → ℝ), (∀ k, a₀ + v₀ k ≤ u k) →
      mkProj (fun k ↦ min (z k - a₀) (v₀ k + M)) ∈ tropBall (mkProj v₀) r := by
    intro a₀ v₀ hle; rw [mem_tropBall_iff, tropDist_mkProj, rawTropDist_comm, rawTropDist_le_iff]
    intro i j
    have hi : min (z i - a₀) (v₀ i + M) - v₀ i ≤ M := by
      have := min_le_right (z i - a₀) (v₀ i + M); linarith
    have hm_le : m ≤ z j - u j := Finset.inf'_le (fun k ↦ z k - u k) (Finset.mem_univ j)
    have hmin : m + v₀ j ≤ min (z j - a₀) (v₀ j + M) :=
      le_min (by linarith [hle j]) (by linarith)
    linarith
  have hv'_ball := half_ball a v (fun k ↦ le_max_left _ _)
  have hw'_ball := half_ball b w (fun k ↦ le_max_right _ _)
  have hcomb_eq : tropVecAdd (tropSMul a v') (tropSMul b w') = z := by
    ext k; simp only [tropVecAdd_apply, tropSMul_apply, v', w']
    have hzk_le : z k - u k ≤ M := Finset.le_sup' (fun q ↦ z q - u q) (Finset.mem_univ k)
    rcases le_total (a + v k) (b + w k) with hcase | hcase
    · rw [show u k = b + w k from max_eq_right hcase] at hzk_le
      have hw_min : min (z k - b) (w k + M) = z k - b := min_eq_left (by linarith)
      rw [hw_min, show b + (z k - b) = z k by ring]
      exact max_eq_right (by have := min_le_left (z k - a) (v k + M); linarith)
    · rw [show u k = a + v k from max_eq_left hcase] at hzk_le
      have hv_min : min (z k - a) (v k + M) = z k - a := min_eq_left (by linarith)
      rw [hv_min, show a + (z k - a) = z k by ring]
      exact max_eq_left (by have := min_le_left (z k - b) (w k + M); linarith)
  rw [← hcomb_eq]; exact hS a b v' w' (hv hv'_ball) (hw hw'_ball)

/-- The topological interior of a tropically convex set in `TropProjTorus e` is tropically
convex. -/
theorem IsTropConvex.interior {e : ℕ} {S : Set (TropProjTorus e)} (hS : IsTropConvex S) :
    IsTropConvex (_root_.interior S) := by
  rcases eq_or_ne e 0 with rfl | he0
  · have : Subsingleton (TropProjTorus 0) := ⟨fun x y ↦ by
      obtain ⟨v, rfl⟩ := mkProj_surjective x; obtain ⟨w, rfl⟩ := mkProj_surjective y
      exact congr_arg mkProj (Subsingleton.elim v w)⟩
    intro a b v w hv _
    rwa [Subsingleton.elim (mkProj (tropVecAdd (tropSMul a v) (tropSMul b w))) (mkProj v)]
  · have : NeZero e := ⟨he0⟩; obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he0
    intro a b v w hv hw
    have get_ball : ∀ x ∈ _root_.interior S, ∃ ε > 0, tropBall x ε ⊆ S := by
      intro x hx
      have hx_nhds : (chartContinuousLinearEquiv d).symm ⁻¹' S ∈
          nhds (chartContinuousLinearEquiv d x) :=
        (chartContinuousLinearEquiv d).symm.continuous.continuousAt (by
          rw [(chartContinuousLinearEquiv d).symm_apply_apply]
          exact mem_interior_iff_mem_nhds.mp hx)
      rw [Metric.mem_nhds_iff] at hx_nhds; obtain ⟨ε, hε, hsub⟩ := hx_nhds
      refine ⟨ε / 2, half_pos hε, fun y hy ↦ ?_⟩
      have hdist : dist (chartContinuousLinearEquiv d y) (chartContinuousLinearEquiv d x) < ε := by
        rw [dist_eq_norm, norm_sub_rev, chartContinuousLinearEquiv_apply,
          chartContinuousLinearEquiv_apply]
        exact ((norm_chartLinearEquiv_sub_le_tropDist x y).trans (mem_tropBall_iff.mp hy)).trans_lt
          (half_lt_self hε)
      have hpre := hsub hdist
      rwa [Set.mem_preimage, (chartContinuousLinearEquiv d).symm_apply_apply] at hpre
    obtain ⟨r₁, hr₁, hsub₁⟩ := get_ball (mkProj v) hv
    obtain ⟨r₂, hr₂, hsub₂⟩ := get_ball (mkProj w) hw
    let r := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
    have hv_ball : tropBall (mkProj v) r ⊆ S := fun y hy ↦
      hsub₁ (mem_tropBall_iff.mpr ((mem_tropBall_iff.mp hy).trans (min_le_left _ _)))
    have hw_ball : tropBall (mkProj w) r ⊆ S := fun y hy ↦
      hsub₂ (mem_tropBall_iff.mpr ((mem_tropBall_iff.mp hy).trans (min_le_right _ _)))
    have hcomb := (openTropBall_subset_tropBall _ r).trans
      (tropBall_subset_of_isTropConvex hS a b hv_ball hw_ball)
    exact interior_maximal hcomb (isOpen_openTropBall _ r) (center_mem_openTropBall _ hr)

/-- The topological closure of a tropically convex set in `TropProjTorus e` is tropically
convex. -/
theorem IsTropConvex.closure {e : ℕ} {S : Set (TropProjTorus e)} (hS : IsTropConvex S) :
    IsTropConvex (_root_.closure S) := by
  rw [isTropConvex_iff_sup_closed]; intro v w hv hw
  have hpre_v : v ∈ _root_.closure (mkProj ⁻¹' S) := by
    rw [← isOpenQuotientMap_mkProj.isOpenMap.preimage_closure_eq_closure_preimage continuous_mkProj]
    exact hv
  have hpre_w : w ∈ _root_.closure (mkProj ⁻¹' S) := by
    rw [← isOpenQuotientMap_mkProj.isOpenMap.preimage_closure_eq_closure_preimage continuous_mkProj]
    exact hw
  have hprod : (v, w) ∈ _root_.closure ((mkProj ⁻¹' S) ×ˢ (mkProj ⁻¹' S)) := by
    rw [closure_prod_eq]; exact ⟨hpre_v, hpre_w⟩
  have hcont : Continuous (fun p : (Fin e → ℝ) × (Fin e → ℝ) ↦ mkProj (p.1 ⊔ p.2)) :=
    continuous_mkProj.comp (continuous_fst.sup continuous_snd)
  have hmaps : Set.MapsTo (fun p : (Fin e → ℝ) × (Fin e → ℝ) ↦ mkProj (p.1 ⊔ p.2))
      ((mkProj ⁻¹' S) ×ˢ (mkProj ⁻¹' S)) S :=
    fun p hp ↦ isTropConvex_iff_sup_closed.mp hS p.1 p.2 hp.1 hp.2
  exact hmaps.closure hcont hprod

/-- The tropical convex hull `tconv V` of a finite set of points `V` in `TropProjTorus e`. -/
def tconv {e : ℕ} (V : Finset (TropProjTorus e)) : Set (TropProjTorus e) :=
  ⋂₀ {S : Set (TropProjTorus e) | IsTropConvex S ∧ (V : Set (TropProjTorus e)) ⊆ S}

theorem tconv_def {e : ℕ} (V : Finset (TropProjTorus e)) :
    tconv V = ⋂₀ {S : Set (TropProjTorus e) | IsTropConvex S ∧ (V : Set (TropProjTorus e)) ⊆ S} :=
  rfl

@[simp]
theorem tconv_empty (e : ℕ) : tconv (∅ : Finset (TropProjTorus e)) = ∅ := by
  apply Set.Subset.antisymm
  · intro x hx; exact hx ∅ ⟨isTropConvex_empty e, by simp⟩
  · exact Set.empty_subset _

theorem subset_tconv {e : ℕ} (V : Finset (TropProjTorus e)) :
    (V : Set (TropProjTorus e)) ⊆ tconv V := fun _ hx _ hS ↦ hS.2 hx

theorem mem_tconv_of_mem {e : ℕ} {V : Finset (TropProjTorus e)} {x : TropProjTorus e} (hx : x ∈ V) :
    x ∈ tconv V := subset_tconv V hx

theorem isTropConvex_tconv {e : ℕ} (V : Finset (TropProjTorus e)) : IsTropConvex (tconv V) :=
  isTropConvex_sInter fun _ hS ↦ hS.1

theorem tconv_minimal {e : ℕ} {V : Finset (TropProjTorus e)} {S : Set (TropProjTorus e)}
    (hS : IsTropConvex S) (hVS : (V : Set (TropProjTorus e)) ⊆ S) : tconv V ⊆ S :=
  fun _ hx ↦ hx S ⟨hS, hVS⟩

theorem tconv_mono {e : ℕ} {V₁ V₂ : Finset (TropProjTorus e)} (h : V₁ ⊆ V₂) :
    tconv V₁ ⊆ tconv V₂ :=
  tconv_minimal (isTropConvex_tconv V₂) ((Finset.coe_subset.mpr h).trans (subset_tconv V₂))

/-- Closure of `tconv V` under arbitrary finite tropical linear combinations. -/
theorem mkProj_tropLinComb_mem_of_isTropConvex {e : ℕ} {S : Set (TropProjTorus e)}
    (hS : IsTropConvex S) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (v : ι → Fin e → ℝ) (hv : ∀ l ∈ s, mkProj (v l) ∈ S) :
    mkProj (tropLinComb s hs a v) ∈ S := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton l =>
    rw [tropLinComb_singleton, mkProj_tropSMul]; exact hv l (Finset.mem_singleton_self l)
  | cons l t hlt ht ih =>
    have hcomb : tropLinComb (Finset.cons l t hlt) (Finset.cons_nonempty hlt) a v =
        tropVecAdd (tropSMul (a l) (v l)) (tropSMul 0 (tropLinComb t ht a v)) := by
      ext i; simp only [tropLinComb_apply, tropVecAdd_apply, tropSMul_apply, zero_add]
      exact Finset.sup'_cons ht (fun m ↦ a m + v m i)
    rw [hcomb]
    exact hS (a l) 0 (v l) (tropLinComb t ht a v) (hv l (Finset.mem_cons_self l t))
      (ih (fun m hm ↦ hv m (Finset.mem_cons_of_mem hm)))

/-- Idempotence of the tropical convex hull on finite subsets. -/
theorem tconv_subset_iff {e : ℕ} {W V : Finset (TropProjTorus e)} :
    tconv W ⊆ tconv V ↔ (W : Set (TropProjTorus e)) ⊆ tconv V :=
  ⟨(subset_tconv W).trans, tconv_minimal (isTropConvex_tconv V)⟩

private lemma sup'_const_add {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ℝ) (f : ι → ℝ) :
    c + s.sup' hs f = s.sup' hs (fun q ↦ c + f q) := by
  apply le_antisymm
  · obtain ⟨q₀, hq₀, heq⟩ := Finset.exists_mem_eq_sup' hs f
    rw [heq]; exact Finset.le_sup' (fun q ↦ c + f q) hq₀
  · rw [Finset.sup'_le_iff]; intro q hq; linarith [Finset.le_sup' f hq]

/-- For any nonempty finite vertex set `V` and representative lift `rep` on `V`, `tconv V` equals
the set of all tropical linear combinations of `(rep u)_{u ∈ V}`. -/
theorem mem_tconv_iff_exists_tropLinComb_rep {e : ℕ} {V : Finset (TropProjTorus e)}
    (hV : V.Nonempty) {rep : TropProjTorus e → (Fin e → ℝ)}
    (hrep : ∀ u ∈ V, mkProj (rep u) = u) {x : TropProjTorus e} :
    x ∈ tconv V ↔ ∃ a : TropProjTorus e → ℝ, x = mkProj (tropLinComb V hV a rep) := by
  let L : Set (TropProjTorus e) :=
    {y | ∃ a : TropProjTorus e → ℝ, y = mkProj (tropLinComb V hV a rep)}
  have hL_conv : IsTropConvex L := by
    intro α β v w ⟨a₁, hv⟩ ⟨a₂, hw⟩
    rw [mkProj_eq_mkProj_iff] at hv hw; obtain ⟨c₁, hc₁⟩ := hv; obtain ⟨c₂, hc₂⟩ := hw
    refine ⟨fun u ↦ max (α + c₁ + a₁ u) (β + c₂ + a₂ u), congr_arg mkProj (funext fun i ↦ ?_)⟩
    simp only [tropVecAdd_apply, tropSMul_apply, tropLinComb_apply, hc₁ i, hc₂ i]
    rw [show α + (V.sup' hV (fun u ↦ a₁ u + rep u i) + c₁) =
        (α + c₁) + V.sup' hV (fun u ↦ a₁ u + rep u i) by ring, sup'_const_add]
    rw [show β + (V.sup' hV (fun u ↦ a₂ u + rep u i) + c₂) =
        (β + c₂) + V.sup' hV (fun u ↦ a₂ u + rep u i) by ring, sup'_const_add]
    apply le_antisymm
    · refine max_le (Finset.sup'_le _ _ fun u hu ↦ ?_) (Finset.sup'_le _ _ fun u hu ↦ ?_)
      · have := Finset.le_sup' (fun q ↦ max (α + c₁ + a₁ q) (β + c₂ + a₂ q) + rep q i) hu
        have := le_max_left (α + c₁ + a₁ u) (β + c₂ + a₂ u); linarith
      · have := Finset.le_sup' (fun q ↦ max (α + c₁ + a₁ q) (β + c₂ + a₂ q) + rep q i) hu
        have := le_max_right (α + c₁ + a₁ u) (β + c₂ + a₂ u); linarith
    · rw [Finset.sup'_le_iff]; intro u hu
      rcases le_total (α + c₁ + a₁ u) (β + c₂ + a₂ u) with hle | hle
      · rw [max_eq_right hle]
        have hsup := Finset.le_sup' (fun q ↦ β + c₂ + a₂ q + rep q i) hu
        have heq : (V.sup' hV fun q ↦ β + c₂ + a₂ q + rep q i) =
            V.sup' hV fun q ↦ β + c₂ + (a₂ q + rep q i) :=
          Finset.sup'_congr hV rfl fun _ _ ↦ add_assoc _ _ _
        rw [heq] at hsup; exact hsup.trans (le_max_right _ _)
      · rw [max_eq_left hle]
        have hsup := Finset.le_sup' (fun q ↦ α + c₁ + a₁ q + rep q i) hu
        have heq : (V.sup' hV fun q ↦ α + c₁ + a₁ q + rep q i) =
            V.sup' hV fun q ↦ α + c₁ + (a₁ q + rep q i) :=
          Finset.sup'_congr hV rfl fun _ _ ↦ add_assoc _ _ _
        rw [heq] at hsup; exact hsup.trans (le_max_left _ _)
  have hVL : (V : Set (TropProjTorus e)) ⊆ L := by
    intro u₀ hu₀; classical
    rcases eq_or_ne e 0 with rfl | he0
    · refine ⟨fun _ ↦ 0, ?_⟩
      obtain ⟨z₁, rfl⟩ := mkProj_surjective u₀; exact congr_arg mkProj (Subsingleton.elim z₁ _)
    · have : NeZero e := ⟨he0⟩
      let M : ℝ := V.sup' hV (fun u ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ rep u i - rep u₀ i))
      refine ⟨fun u ↦ if u = u₀ then M else 0, ?_⟩
      have heq_vec : tropLinComb V hV (fun u ↦ if u = u₀ then M else 0) rep =
          tropSMul M (rep u₀) := by
        ext i; rw [tropLinComb_apply, tropSMul_apply]; apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro u hu; by_cases huu₀ : u = u₀
          · subst huu₀; simp
          · simp only [huu₀, ↓reduceIte, zero_add]
            have h1 := Finset.le_sup' (fun k ↦ rep u k - rep u₀ k) (Finset.mem_univ i)
            have h2 := Finset.le_sup'
              (fun q ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ rep q k - rep u₀ k)) hu
            linarith
        · exact by simpa only [↓reduceIte] using
            Finset.le_sup' (fun u ↦ (if u = u₀ then M else 0) + rep u i) hu₀
      rw [heq_vec, mkProj_tropSMul, hrep u₀ hu₀]
  exact ⟨fun hx ↦ tconv_minimal hL_conv hVL hx, fun ⟨a, ha⟩ ↦
    ha ▸ mkProj_tropLinComb_mem_of_isTropConvex (isTropConvex_tconv V) V hV a rep
      (fun u hu ↦ by rw [hrep u hu]; exact mem_tconv_of_mem hu)⟩

/-- Characterization of `tconv V` for `[NeZero e]` as all tropical linear combinations using
`normVec`. -/
theorem mem_tconv_iff_exists_tropLinComb {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    (hV : V.Nonempty) {x : TropProjTorus e} :
    x ∈ tconv V ↔ ∃ a : TropProjTorus e → ℝ, x = mkProj (tropLinComb V hV a normVec) :=
  mem_tconv_iff_exists_tropLinComb_rep hV (fun u _ ↦ mkProj_normVec u)

/-- A subset `P ⊆ TropProjTorus e` is a tropical polytope if `P = tconv V` for a nonempty finite
set `V`. -/
def IsTropicalPolytope {e : ℕ} (P : Set (TropProjTorus e)) : Prop :=
  ∃ V : Finset (TropProjTorus e), V.Nonempty ∧ P = tconv V

theorem isTropicalPolytope_iff {e : ℕ} {P : Set (TropProjTorus e)} :
    IsTropicalPolytope P ↔ ∃ V : Finset (TropProjTorus e), V.Nonempty ∧ P = tconv V := Iff.rfl

theorem IsTropicalPolytope.isTropConvex {e : ℕ} {P : Set (TropProjTorus e)}
    (hP : IsTropicalPolytope P) : IsTropConvex P := by
  obtain ⟨V, -, rfl⟩ := hP; exact isTropConvex_tconv V

theorem IsTropicalPolytope.nonempty {e : ℕ} {P : Set (TropProjTorus e)}
    (hP : IsTropicalPolytope P) : P.Nonempty := by
  obtain ⟨V, ⟨u, hu⟩, rfl⟩ := hP; exact ⟨u, mem_tconv_of_mem hu⟩

/-- `V'` is a minimum generating vertex set of `P` if `tconv V' = P` and no smaller finite set
generates `P`. -/
def IsMinVertexSet {e : ℕ} (V' : Finset (TropProjTorus e)) (P : Set (TropProjTorus e)) : Prop :=
  tconv V' = P ∧ ∀ W : Finset (TropProjTorus e), tconv W = P → V'.card ≤ W.card

theorem isMinVertexSet_iff {e : ℕ} {V' : Finset (TropProjTorus e)} {P : Set (TropProjTorus e)} :
    IsMinVertexSet V' P ↔
      tconv V' = P ∧ ∀ W : Finset (TropProjTorus e), tconv W = P → V'.card ≤ W.card := Iff.rfl

private theorem exists_inclusion_minimal_tconv {e : ℕ} [DecidableEq (TropProjTorus e)] :
    ∀ n : ℕ, ∀ V : Finset (TropProjTorus e), V.card ≤ n → V.Nonempty →
      ∃ V' ⊆ V, V'.Nonempty ∧ tconv V' = tconv V ∧
        ∀ u ∈ V', u ∉ tconv (V'.erase u) := by
  intro n; induction n with
  | zero => intro V hcard hV; have := hV.card_pos; omega
  | succ n ih =>
    intro V hcard hV; by_cases hmin : ∀ u ∈ V, u ∉ tconv (V.erase u)
    · exact ⟨V, Finset.Subset.rfl, hV, rfl, hmin⟩
    · push Not at hmin; obtain ⟨u, huV, hu_mem⟩ := hmin
      have hne_erase : (V.erase u).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he, tconv_empty] at hu_mem; exact hu_mem
      have hcard_erase : (V.erase u).card ≤ n := by
        have hlt := Finset.card_erase_lt_of_mem huV; omega
      obtain ⟨V', hV'sub, hV'ne, hV'eq, hV'min⟩ := ih (V.erase u) hcard_erase hne_erase
      refine ⟨V', hV'sub.trans (Finset.erase_subset u V), hV'ne, ?_, hV'min⟩
      rw [hV'eq]; apply Set.Subset.antisymm (tconv_mono (Finset.erase_subset u V))
      rw [tconv_subset_iff]; intro x hx; by_cases hxu : x = u
      · subst hxu; exact hu_mem
      · exact mem_tconv_of_mem (Finset.mem_erase.mpr ⟨hxu, hx⟩)

private theorem normVec_eq_tropLinComb_of_mem_tconv {e : ℕ} [NeZero e]
    {S : Finset (TropProjTorus e)} (hS : S.Nonempty) {z : TropProjTorus e} (hz : z ∈ tconv S) :
    ∃ f : TropProjTorus e → ℝ, ∀ i : Fin e, normVec z i = tropLinComb S hS f normVec i := by
  rw [mem_tconv_iff_exists_tropLinComb hS] at hz; obtain ⟨f₀, hf₀⟩ := hz
  rw [← mkProj_normVec z, mkProj_eq_mkProj_iff] at hf₀; obtain ⟨c, hc⟩ := hf₀
  refine ⟨fun s ↦ f₀ s + c, fun i ↦ ?_⟩
  rw [hc i, tropLinComb_apply, tropLinComb_apply, add_comm _ c, sup'_const_add]
  exact Finset.sup'_congr hS rfl fun s _ ↦ (add_assoc c (f₀ s) (normVec s i)).symm.trans
    (by rw [add_comm c (f₀ s)])

private theorem mem_generating_of_not_mem_tconv_erase {e : ℕ} [DecidableEq (TropProjTorus e)]
    {V' W : Finset (TropProjTorus e)} (hV'ne : V'.Nonempty) (heq : tconv V' = tconv W)
    {u : TropProjTorus e} (hu : u ∈ V') (hu_ext : u ∉ tconv (V'.erase u)) : u ∈ W := by
  have hWne : W.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    have hu_in : u ∈ tconv V' := mem_tconv_of_mem hu
    rw [heq, he, tconv_empty] at hu_in; exact hu_in
  rcases eq_or_ne e 0 with rfl | he0
  · obtain ⟨w, hw⟩ := hWne
    have : Subsingleton (TropProjTorus 0) := ⟨fun x y ↦ by
      obtain ⟨v, rfl⟩ := mkProj_surjective x; obtain ⟨z, rfl⟩ := mkProj_surjective y
      exact congr_arg mkProj (Subsingleton.elim v z)⟩
    rwa [Subsingleton.elim u w]
  · have : NeZero e := ⟨he0⟩
    obtain ⟨a, ha_eq⟩ := normVec_eq_tropLinComb_of_mem_tconv hWne (heq ▸ mem_tconv_of_mem hu)
    have hb_exists : ∀ w ∈ W, ∃ b : TropProjTorus e → ℝ,
        ∀ i : Fin e, normVec w i = tropLinComb V' hV'ne b normVec i := fun w hw ↦
      normVec_eq_tropLinComb_of_mem_tconv hV'ne (heq.symm ▸ mem_tconv_of_mem hw)
    choose b hb using hb_exists
    let c : TropProjTorus e → ℝ := fun v ↦
      W.sup' hWne (fun w ↦ if hw : w ∈ W then a w + b w hw v else 0)
    have hnorm_u : ∀ i : Fin e, normVec u i = tropLinComb V' hV'ne c normVec i := fun i ↦ by
      rw [ha_eq i, tropLinComb_apply, tropLinComb_apply]; apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro w hw; rw [hb w hw i, tropLinComb_apply]
        obtain ⟨v₀, hv₀, hvmax⟩ := Finset.exists_mem_eq_sup' hV'ne (fun v ↦ b w hw v + normVec v i)
        rw [hvmax]
        have hwc : a w + b w hw v₀ ≤ c v₀ := by
          simpa [hw] using Finset.le_sup' (fun q ↦ if hq : q ∈ W then a q + b q hq v₀ else 0) hw
        linarith [Finset.le_sup' (fun v ↦ c v + normVec v i) hv₀]
      · rw [Finset.sup'_le_iff]; intro v hv
        obtain ⟨w₀, hw₀, hcw⟩ := Finset.exists_mem_eq_sup' hWne
          (fun w ↦ if hw : w ∈ W then a w + b w hw v else 0)
        have hc_eq : c v = a w₀ + b w₀ hw₀ v := by simpa [hw₀] using hcw
        have h1 : b w₀ hw₀ v + normVec v i ≤ normVec w₀ i := by
          rw [hb w₀ hw₀ i, tropLinComb_apply]
          exact Finset.le_sup' (fun q ↦ b w₀ hw₀ q + normVec q i) hv
        linarith [Finset.le_sup' (fun w ↦ a w + normVec w i) hw₀]
    have hcu_le : c u ≤ 0 := by
      have h1 : c u + normVec u 0 ≤ V'.sup' hV'ne (fun v ↦ c v + normVec v 0) :=
        Finset.le_sup' (fun v ↦ c v + normVec v 0) hu
      have h2 := hnorm_u 0; rw [tropLinComb_apply] at h2; linarith
    have hcu_eq : c u = 0 := by
      by_contra hne; have hcu_lt : c u < 0 := lt_of_le_of_ne hcu_le hne
      have h_erase_ne : (V'.erase u).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have hV'sing : V' = {u} := by
          ext v; rw [Finset.mem_singleton]; constructor
          · intro hv; by_contra hvne
            exact Finset.notMem_empty v (he ▸ Finset.mem_erase.mpr ⟨hvne, hv⟩)
          · rintro rfl; exact hu
        have h0 := hnorm_u 0
        simp only [tropLinComb_apply, hV'sing, Finset.sup'_singleton, normVec_zero_apply,
          add_zero] at h0
        linarith
      have hnorm_erase : ∀ i : Fin e,
          normVec u i = tropLinComb (V'.erase u) h_erase_ne c normVec i := fun i ↦ by
        rw [hnorm_u i, tropLinComb_apply, tropLinComb_apply]; apply le_antisymm
        · obtain ⟨v₀, hv₀, hmax⟩ := Finset.exists_mem_eq_sup' hV'ne (fun v ↦ c v + normVec v i)
          rw [hmax]; have hv₀_ne : v₀ ≠ u := by
            rintro rfl; have h0 := hnorm_u i; rw [tropLinComb_apply, hmax] at h0; linarith
          exact Finset.le_sup' (fun v ↦ c v + normVec v i) (Finset.mem_erase.mpr ⟨hv₀_ne, hv₀⟩)
        · rw [Finset.sup'_le_iff]; intro v hv
          exact Finset.le_sup' (fun q ↦ c q + normVec q i) (Finset.erase_subset u V' hv)
      have hu_mem_erase : u ∈ tconv (V'.erase u) := by
        rw [mem_tconv_iff_exists_tropLinComb h_erase_ne]; refine ⟨c, ?_⟩
        calc u = mkProj (normVec u) := (mkProj_normVec u).symm
          _ = mkProj (tropLinComb (V'.erase u) h_erase_ne c normVec) :=
              congr_arg mkProj (funext hnorm_erase)
      exact hu_ext hu_mem_erase
    obtain ⟨w₀, hw₀, hcw⟩ := Finset.exists_mem_eq_sup' hWne
      (fun w ↦ if hw : w ∈ W then a w + b w hw u else 0)
    have hsum_zero : a w₀ + b w₀ hw₀ u = 0 := by
      have hc_eq : c u = a w₀ + b w₀ hw₀ u := by simpa [hw₀] using hcw
      linarith
    have hu_eq_w₀ : u = w₀ := by
      rw [← mkProj_normVec u, ← mkProj_normVec w₀, mkProj_eq_mkProj_iff]
      refine ⟨a w₀, fun i ↦ ?_⟩
      have h1 : a w₀ + normVec w₀ i ≤ normVec u i := by
        rw [ha_eq i, tropLinComb_apply]; exact Finset.le_sup' (fun w ↦ a w + normVec w i) hw₀
      have h2 : b w₀ hw₀ u + normVec u i ≤ normVec w₀ i := by
        rw [hb w₀ hw₀ i, tropLinComb_apply]
        exact Finset.le_sup' (fun v ↦ b w₀ hw₀ v + normVec v i) hu
      linarith
    rwa [hu_eq_w₀]

/-- Every nonempty finite vertex set `V` contains a nonempty subset `V' ⊆ V` that is a minimum
generating vertex set of `tconv V`. -/
theorem IsTropicalPolytope.exists_subset_isMinVertexSet {e : ℕ}
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) :
    ∃ V' ⊆ V, V'.Nonempty ∧ IsMinVertexSet V' (tconv V) := by
  classical
  obtain ⟨V', hV'sub, hV'ne, hV'eq, hV'min⟩ :=
    exists_inclusion_minimal_tconv V.card V le_rfl hV
  refine ⟨V', hV'sub, hV'ne, hV'eq, fun W hW ↦ Finset.card_le_card fun u hu ↦
    mem_generating_of_not_mem_tconv_erase hV'ne (hV'eq.trans hW.symm) hu (hV'min u hu)⟩

/-- A polytrope is a tropical polytope that is also classically `ℝ`-convex. -/
def IsPolytrope {e : ℕ} (P : Set (TropProjTorus e)) : Prop := IsTropicalPolytope P ∧ Convex ℝ P

theorem isPolytrope_iff {e : ℕ} {P : Set (TropProjTorus e)} :
    IsPolytrope P ↔ IsTropicalPolytope P ∧ Convex ℝ P := Iff.rfl

/-- Diameter upper bound for tropical polytopes. -/
theorem tropDist_le_sup_of_mem_tconv {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    (hV : V.Nonempty) {x y : TropProjTorus e} (hx : x ∈ tconv V) (hy : y ∈ tconv V) :
    tropDist x y ≤ (V ×ˢ V).sup' (Finset.Nonempty.product hV hV) (fun p ↦ tropDist p.1 p.2) := by
  rw [mem_tconv_iff_exists_tropLinComb hV] at hx hy
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  rw [tropDist_mkProj, rawTropDist_le_iff]; intro i j; simp only [tropLinComb_apply]
  obtain ⟨u, hu, hiu⟩ := Finset.exists_mem_eq_sup' hV (fun q ↦ a q + normVec q i)
  obtain ⟨v, hv, hjv⟩ := Finset.exists_mem_eq_sup' hV (fun q ↦ b q + normVec q j)
  rw [hiu, hjv]
  have hau := Finset.le_sup' (fun q ↦ a q + normVec q j) hu
  have hbv := Finset.le_sup' (fun q ↦ b q + normVec q i) hv
  have hdist_uv : (normVec u i - normVec v i) - (normVec u j - normVec v j) ≤ tropDist u v :=
    coord_diff_le_rawTropDist (normVec u) (normVec v) i j
  have hp_mem : (u, v) ∈ V ×ˢ V := Finset.mem_product.mpr ⟨hu, hv⟩
  have hsup := Finset.le_sup' (fun p : TropProjTorus e × TropProjTorus e ↦ tropDist p.1 p.2) hp_mem
  linarith

/-- Diameter equality for tropical polytopes: the maximum generalized Hilbert distance between
points in `tconv V` is attained at a pair of vertices in `V`. -/
theorem isGreatest_tropDist_tconv {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    (hV : V.Nonempty) :
    IsGreatest {r : ℝ | ∃ x ∈ tconv V, ∃ y ∈ tconv V, tropDist x y = r}
      ((V ×ˢ V).sup' (Finset.Nonempty.product hV hV) (fun p ↦ tropDist p.1 p.2)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.Nonempty.product hV hV)
      (fun p : TropProjTorus e × TropProjTorus e ↦ tropDist p.1 p.2)
    rw [Finset.mem_product] at hp
    exact ⟨p.1, mem_tconv_of_mem hp.1, p.2, mem_tconv_of_mem hp.2, hmax.symm⟩
  · rintro r ⟨x, hx, y, hy, rfl⟩
    exact tropDist_le_sup_of_mem_tconv hV hx hy

/-- Nearest-point tropical projection `π_P(x) = ⨁_{v ∈ V} λ_v ⊙ v` with
`λ_v = min_j (x_j - v_j)` onto `tconv V`. -/
noncomputable def tropProj {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) (hV : V.Nonempty)
    (x : TropProjTorus e) : TropProjTorus e :=
  mkProj (tropLinComb V hV
    (fun v ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ normVec x j - normVec v j)) normVec)

/-- Representative independence of `tropProj`. -/
theorem tropProj_eq_of_rep {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) (hV : V.Nonempty)
    {x : TropProjTorus e} {rx : Fin e → ℝ} (hrx : mkProj rx = x)
    {rep : TropProjTorus e → (Fin e → ℝ)} (hrep : ∀ v ∈ V, mkProj (rep v) = v) :
    tropProj V hV x = mkProj (tropLinComb V hV
      (fun v ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ rx j - rep v j)) rep) := by
  have hx_shift : ∀ j, rx j = normVec x j + rx 0 := fun j ↦ by
    have := normVec_mkProj_apply rx j; rw [hrx] at this; linarith
  have hv_shift : ∀ v ∈ V, ∀ j, rep v j = normVec v j + rep v 0 := fun v hv j ↦ by
    have := normVec_mkProj_apply (rep v) j; rw [hrep v hv] at this; linarith
  have hinf_eq : ∀ v ∈ V,
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ normVec x j - normVec v j) =
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ rx j - rep v j) + (rep v 0 - rx 0) := by
    intro v hv; apply le_antisymm
    · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ rx j - rep v j)
      rw [hj₀]; have hle := Finset.inf'_le (fun k ↦ normVec x k - normVec v k) (Finset.mem_univ j₀)
      have hxj := hx_shift j₀; have hvj := hv_shift v hv j₀; linarith
    · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ normVec x j - normVec v j)
      rw [hj₀]; have hle := Finset.inf'_le (fun k ↦ rx k - rep v k) (Finset.mem_univ j₀)
      have hxj := hx_shift j₀; have hvj := hv_shift v hv j₀; linarith
  rw [tropProj, mkProj_eq_mkProj_iff]; refine ⟨-rx 0, fun i ↦ ?_⟩
  simp only [tropLinComb_apply]; apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro v hv
    have hle := Finset.le_sup' (fun q ↦
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ rx j - rep q j) + rep q i) hv
    have h1 := hinf_eq v hv; have hvi := hv_shift v hv i; linarith
  · obtain ⟨v₀, hv₀, hvmax⟩ := Finset.exists_mem_eq_sup' hV (fun v ↦
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ rx j - rep v j) + rep v i)
    have hle := Finset.le_sup' (fun q ↦
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ normVec x j - normVec q j) + normVec q i) hv₀
    have h1 := hinf_eq v₀ hv₀; have hvi := hv_shift v₀ hv₀ i; linarith

/-- The tropical projection `tropProj V hV x` lies in `tconv V`. -/
theorem tropProj_mem_tconv {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) (hV : V.Nonempty)
    (x : TropProjTorus e) : tropProj V hV x ∈ tconv V := by
  rw [mem_tconv_iff_exists_tropLinComb hV]; exact ⟨_, rfl⟩

/-- Nearest-point optimality of `tropProj V hV x` in `tropDist`: for every `y ∈ tconv V`,
`tropDist x (tropProj V hV x) ≤ tropDist x y`. -/
theorem tropDist_tropProj_le {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) (hV : V.Nonempty)
    (x : TropProjTorus e) {y : TropProjTorus e} (hy : y ∈ tconv V) :
    tropDist x (tropProj V hV x) ≤ tropDist x y := by
  rw [mem_tconv_iff_exists_tropLinComb hV] at hy; obtain ⟨a, rfl⟩ := hy
  let lam : TropProjTorus e → ℝ := fun v ↦
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ normVec x j - normVec v j)
  let p : Fin e → ℝ := tropLinComb V hV lam normVec
  let q : Fin e → ℝ := tropLinComb V hV a normVec
  change tropDist x (mkProj p) ≤ tropDist x (mkProj q)
  rw [← mkProj_normVec x, tropDist_mkProj, tropDist_mkProj, rawTropDist_le_iff]; intro i j
  have hp_le_x : ∀ k : Fin e, p k ≤ normVec x k := fun k ↦ by
    change V.sup' hV (fun v ↦ lam v + normVec v k) ≤ normVec x k
    rw [Finset.sup'_le_iff]; intro v _
    have hle := Finset.inf'_le (fun m ↦ normVec x m - normVec v m) (Finset.mem_univ k)
    dsimp [lam]; linarith
  obtain ⟨v₀, hv₀, hqi⟩ := Finset.exists_mem_eq_sup' hV (fun v ↦ a v + normVec v i)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k ↦ normVec x k - normVec v₀ k)
  have hpi_ge : lam v₀ + normVec v₀ i ≤ p i :=
    Finset.le_sup' (fun v ↦ lam v + normVec v i) hv₀
  have hqj₀_ge : a v₀ + normVec v₀ j₀ ≤ q j₀ :=
    Finset.le_sup' (fun v ↦ a v + normVec v j₀) hv₀
  have hqi_eq : q i = a v₀ + normVec v₀ i := hqi
  have hlam_eq : lam v₀ = normVec x j₀ - normVec v₀ j₀ := hj₀
  have h_xpj : 0 ≤ normVec x j - p j := by linarith [hp_le_x j]
  have h_raw_q := coord_diff_le_rawTropDist (normVec x) q i j₀
  linarith

/-- Characterization of `tropProj V hV x = x` as `x ∈ tconv V`. -/
theorem tropProj_eq_self_iff {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) (hV : V.Nonempty)
    {x : TropProjTorus e} : tropProj V hV x = x ↔ x ∈ tconv V := by
  constructor
  · intro h; rw [← h]; exact tropProj_mem_tconv V hV x
  · intro hx; have hle := tropDist_tropProj_le V hV x hx; rw [tropDist_self] at hle
    exact (tropDist_eq_zero_iff.mp (le_antisymm hle (tropDist_nonneg x _))).symm

/-- Coordinate minimum characterization of membership in `tconv V`. -/
theorem mem_tconv_iff_forall_coord_exists_min {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    (hV : V.Nonempty) {u : Fin e → ℝ} :
    mkProj u ∈ tconv V ↔
      ∀ i : Fin e, ∃ v ∈ V,
        u i - normVec v i = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u j - normVec v j) := by
  let lam : TropProjTorus e → ℝ := fun v ↦
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u j - normVec v j)
  have hproj : tropProj V hV (mkProj u) = mkProj (tropLinComb V hV lam normVec) :=
    tropProj_eq_of_rep V hV rfl (fun v _ ↦ mkProj_normVec v)
  have hle_all : ∀ i : Fin e, tropLinComb V hV lam normVec i ≤ u i := fun i ↦ by
    rw [tropLinComb_apply, Finset.sup'_le_iff]; intro v _
    have := Finset.inf'_le (fun j ↦ u j - normVec v j) (Finset.mem_univ i)
    dsimp [lam]; linarith
  constructor
  · intro hu i; rw [← tropProj_eq_self_iff V hV, hproj, mkProj_eq_mkProj_iff] at hu
    obtain ⟨c, hc⟩ := hu
    have hc_le : c ≤ 0 := by have h0 := hc 0; have := hle_all 0; linarith
    have hc_ge : 0 ≤ c := by
      obtain ⟨v, hv_mem, hv⟩ := Finset.exists_mem_eq_sup' hV (fun q ↦ lam q + normVec q 0)
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ u j - normVec v j)
      have hj₀_hc := hc j₀
      have hj₀_le : lam v + normVec v j₀ ≤ tropLinComb V hV lam normVec j₀ :=
        Finset.le_sup' (fun q ↦ lam q + normVec q j₀) hv_mem
      have hlam_v : lam v = u j₀ - normVec v j₀ := hj₀
      linarith
    have hi_eq : tropLinComb V hV lam normVec i = u i := by linarith [hc i]
    rw [tropLinComb_apply] at hi_eq
    obtain ⟨v, hv, hvi⟩ := Finset.exists_mem_eq_sup' hV (fun q ↦ lam q + normVec q i)
    refine ⟨v, hv, ?_⟩; change u i - normVec v i = lam v; linarith
  · intro hmin
    have heq_vec : tropLinComb V hV lam normVec = u := by
      ext i; apply le_antisymm (hle_all i); obtain ⟨v, hv, hvi⟩ := hmin i
      have hle := Finset.le_sup' (fun q ↦ lam q + normVec q i) hv
      change u i - normVec v i = lam v at hvi; rw [tropLinComb_apply]; linarith
    rw [← tropProj_eq_self_iff V hV, hproj, heq_vec]

/-- Every tropical polytope `tconv V` is closed in `TropProjTorus e`. -/
theorem isClosed_tconv {e : ℕ} (V : Finset (TropProjTorus e)) : IsClosed (tconv V) := by
  rcases eq_or_ne e 0 with rfl | he0
  · exact isClosed_discrete _
  · have : NeZero e := ⟨he0⟩
    rcases V.eq_empty_or_nonempty with rfl | hV
    · simp [isClosed_empty]
    · have hpre_closed : IsClosed (mkProj ⁻¹' tconv V) := by
        have hpre_eq : mkProj ⁻¹' tconv V =
            ⋂ i : Fin e, ⋃ v ∈ V, {u : Fin e → ℝ |
              u i - normVec v i =
                Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u j - normVec v j)} := by
          ext u; simp [mem_tconv_iff_forall_coord_exists_min hV]
        rw [hpre_eq]
        refine isClosed_iInter fun i ↦ Set.Finite.isClosed_biUnion V.finite_toSet fun v _ ↦
          isClosed_eq ?_ ?_
        · exact (continuous_apply i).sub continuous_const
        · exact continuous_finset_inf'_apply Finset.univ_nonempty fun j _ ↦
            (continuous_apply j).sub continuous_const
      exact (isOpenQuotientMap_mkProj.isQuotientMap.isClosed_preimage).mp hpre_closed

/-- Every tropical polytope `tconv V` is compact in `TropProjTorus e`. -/
theorem isCompact_tconv {e : ℕ} (V : Finset (TropProjTorus e)) : IsCompact (tconv V) := by
  rcases eq_or_ne e 0 with rfl | he0
  · have : Finite (TropProjTorus 0) :=
      Finite.of_injective (fun x ↦ ()) (fun x y _ ↦ by
        obtain ⟨v, rfl⟩ := mkProj_surjective x; obtain ⟨w, rfl⟩ := mkProj_surjective y
        exact congr_arg mkProj (Subsingleton.elim v w))
    exact Set.Finite.isCompact (Set.toFinite _)
  · have : NeZero e := ⟨he0⟩
    by_cases hV : V.Nonempty
    · have hv₀_ex := hV
      obtain ⟨v₀, hv₀⟩ := hv₀_ex
      let D : ℝ := (V ×ˢ V).sup' (Finset.Nonempty.product hV hV) (fun p ↦ tropDist p.1 p.2)
      have hsub : tconv V ⊆ tropBall v₀ D := fun y hy ↦
        mem_tropBall_iff.mpr (tropDist_le_sup_of_mem_tconv hV (mem_tconv_of_mem hv₀) hy)
      exact (isCompact_tropBall v₀ D).of_isClosed_subset (isClosed_tconv V) hsub
    · rw [Finset.not_nonempty_iff_eq_empty.mp hV, tconv_empty]; exact isCompact_empty

end Papers.arxiv_2303_02539
