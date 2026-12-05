module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianzhou Luo, Dingchuan Yang, Ke Wei,
   "Improved Complexity Analysis of the Sinkhorn and Greenkhorn Algorithms for Optimal
   Transport", arXiv:2305.14939, https://arxiv.org/abs/2305.14939. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14939.Defs
public import Papers.arxiv_2305_14939.KantorovichAndPinsker
public import Papers.arxiv_2305_14939.RoundingAndCostBounds
public import Papers.arxiv_2305_14939.GreenkhornOneStep
public import Papers.arxiv_2305_14939.GreenkhornComplexity
public import Papers.arxiv_2305_14939.SinkhornZeroMarginals

/-!
# Zero-Marginal Support Reduction for the Greenkhorn Algorithm

This module formalizes Remark 3.9: when the probability marginals `a`
and `b` contain zero entries, starting from `(u_0, v_0) = (a, b)` with convention `ρ(0, 0) = 0`,
Greenkhorn never updates zero coordinates (`(u_k)_i = 0` when `a_i = 0`, `(v_k)_j = 0` when
`b_j = 0`), the rows and columns outside `supp(a) × supp(b)` remain identically zero, the
restriction to `supp(a) × supp(b)` forms a valid greedy Greenkhorn sequence for the reduced
positive-marginal problem `\eqref{entroKantilde}`, and the `ε`-accuracy arithmetic complexity
`O(max(‖C̃‖_∞^2 n^2 log n / ε^2, ‖C̃‖_∞ n^2 log n / ε))` holds after rounding.

## Main declarations

* `Papers.arxiv_2305_14939.greenkhorn_zero_marginal_reduction`: support invariance and
  equivalence of restricted Greenkhorn iterates with `greenkhornGreedyStep` on
  `{i // 0 < a i} × {j // 0 < b j}` (Remark 3.9).
* `Papers.arxiv_2305_14939.greenkhorn_zero_marginal_complexity`: end-to-end `ε`-accuracy
  complexity of Greenkhorn when `a` and `b` may have zero entries (Remark 3.9).

## Source correspondence

* Section 3, Remark 3.9: all results in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_14939

section GreenkhornZeroMarginals

variable {ι κ : Type*}

private theorem sum_mul_eq_subtype_pos_gk [Fintype ι] {a u f : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i = 0 → u i = 0) :
    ∑ i, f i * u i = ∑ i : {i : ι // 0 < a i}, f i.1 * u i.1 := by
  classical
  have hs := Fintype.sum_subtype_add_sum_subtype (fun i : ι ↦ 0 < a i) (fun i ↦ f i * u i)
  have hz : ∑ i : {i : ι // ¬0 < a i}, f i.1 * u i.1 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hu i.1 (le_antisymm (not_lt.mp i.2) (ha i.1))]
  linarith

private theorem greenkhornUV_support_invariant [Fintype ι] [Fintype κ]
    {a : ι → ℝ} (ha : IsProbVec a) {b : κ → ℝ} (hb : IsProbVec b)
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) (k : ℕ) :
    have : Nonempty ι := ha.nonempty
    have : Nonempty κ := hb.nonempty
    (∀ i, a i = 0 → (greenkhornUV K a b k).1 i = 0) ∧
    (∀ i, 0 < a i → 0 < (greenkhornUV K a b k).1 i) ∧
    (∀ j, b j = 0 → (greenkhornUV K a b k).2 j = 0) ∧
    (∀ j, 0 < b j → 0 < (greenkhornUV K a b k).2 j) := by
  classical
  have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
  let ιPos := {i : ι // 0 < a i}; let κPos := {j : κ // 0 < b j}
  obtain ⟨ha_nonneg, _⟩ := (isProbVec_iff a).1 ha; obtain ⟨hb_nonneg, _⟩ := (isProbVec_iff b).1 hb
  have hne_ιPos : Nonempty ιPos :=
    ((isPosProbVec_iff (fun i : ιPos ↦ a i.1)).2
      ⟨fun i ↦ i.2, subtype_pos_sum_eq_one_sk ha⟩).nonempty
  have hne_κPos : Nonempty κPos :=
    ((isPosProbVec_iff (fun j : κPos ↦ b j.1)).2
      ⟨fun j ↦ j.2, subtype_pos_sum_eq_one_sk hb⟩).nonempty
  induction k with
  | zero =>
    exact ⟨fun i hai ↦ by simp [greenkhornUV_zero, hai],
      fun i hai ↦ by simp [greenkhornUV_zero, hai],
      fun j hbj ↦ by simp [greenkhornUV_zero, hbj],
      fun j hbj ↦ by simp [greenkhornUV_zero, hbj]⟩
  | succ d ih =>
    obtain ⟨hu0, hupos, hv0, hvpos⟩ := ih
    let uv := greenkhornUV K a b d; let P := diagScalingMat K uv.1 uv.2
    let I := greenkhornRowIdx a P; let J := greenkhornColIdx b P
    by_cases hcond : scalarKL (a I) (rowSums P I) > scalarKL (b J) (colSums P J)
    · have hstep : greenkhornUV K a b (d + 1) =
          (Function.update uv.1 I (K.sinkhornUpdate a uv.2 I), uv.2) := by
        rw [greenkhornUV_succ]; exact greenkhornStep_row K a b uv hcond
      refine ⟨fun i hai ↦ ?_, fun i hai ↦ ?_, fun j hbj ↦ ?_, fun j hbj ↦ ?_⟩
      · rw [hstep]; dsimp only; by_cases hi : i = I
        · rw [hi, Function.update_self, Matrix.sinkhornUpdate_apply, ← hi, hai, zero_div]
        · rw [Function.update_of_ne hi]; exact hu0 i hai
      · rw [hstep]; dsimp only; by_cases hi : i = I
        · rw [hi, Function.update_self, Matrix.sinkhornUpdate_apply, Matrix.mulVec, dotProduct]
          refine div_pos (hi ▸ hai) ?_; obtain ⟨j₀⟩ := hne_κPos
          refine lt_of_lt_of_le (mul_pos (hK I j₀.1) (hvpos j₀.1 j₀.2))
            (Finset.single_le_sum (f := fun j ↦ K I j * uv.2 j) (fun j _ ↦ ?_)
              (Finset.mem_univ j₀.1))
          rcases eq_or_lt_of_le (hb_nonneg j) with hbj0 | hbjpos
          · rw [hv0 j hbj0.symm, mul_zero]
          · exact mul_nonneg (hK I j).le (hvpos j hbjpos).le
        · rw [Function.update_of_ne hi]; exact hupos i hai
      · rw [hstep]; exact hv0 j hbj
      · rw [hstep]; exact hvpos j hbj
    · have hstep : greenkhornUV K a b (d + 1) =
          (uv.1, Function.update uv.2 J (K.transpose.sinkhornUpdate b uv.1 J)) := by
        rw [greenkhornUV_succ]; exact greenkhornStep_col K a b uv hcond
      refine ⟨fun i hai ↦ ?_, fun i hai ↦ ?_, fun j hbj ↦ ?_, fun j hbj ↦ ?_⟩
      · rw [hstep]; exact hu0 i hai
      · rw [hstep]; exact hupos i hai
      · rw [hstep]; dsimp only; by_cases hj : j = J
        · rw [hj, Function.update_self, Matrix.sinkhornUpdate_apply, ← hj, hbj, zero_div]
        · rw [Function.update_of_ne hj]; exact hv0 j hbj
      · rw [hstep]; dsimp only; by_cases hj : j = J
        · rw [hj, Function.update_self, Matrix.sinkhornUpdate_apply, Matrix.mulVec, dotProduct]
          simp only [Matrix.transpose_apply]; refine div_pos (hj ▸ hbj) ?_; obtain ⟨i₀⟩ := hne_ιPos
          refine lt_of_lt_of_le (mul_pos (hK i₀.1 J) (hupos i₀.1 i₀.2))
            (Finset.single_le_sum (f := fun i ↦ K i J * uv.1 i) (fun i _ ↦ ?_)
              (Finset.mem_univ i₀.1))
          rcases eq_or_lt_of_le (ha_nonneg i) with hai0 | haipos
          · rw [hu0 i hai0.symm, mul_zero]
          · exact mul_nonneg (hK i J).le (hupos i haipos).le
        · rw [Function.update_of_ne hj]; exact hvpos j hbj

/-- Zero-marginal support reduction for the Greenkhorn algorithm (Remark 3.9): when `a` and `b`
have zero entries, `(u_k)_i = 0` whenever `a_i = 0`
and `(v_k)_j = 0` whenever `b_j = 0` for all `k ≥ 0`, the marginal error equals that of the
positive-support restriction `{i // 0 < a i} × {j // 0 < b j}`, and each step `(u_{k+1}, v_{k+1})`
restricted to the positive support is a valid greedy Greenkhorn coordinate-scaling step
`greenkhornGreedyStep` on the positive-support subproblem. -/
theorem greenkhorn_zero_marginal_reduction [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {a : ι → ℝ} (ha : IsProbVec a) {b : κ → ℝ} (hb : IsProbVec b)
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) :
    have : Nonempty ι := ha.nonempty
    have : Nonempty κ := hb.nonempty
    let ιPos := {i : ι // 0 < a i}
    let κPos := {j : κ // 0 < b j}
    let a_sub : ιPos → ℝ := fun i ↦ a i.1
    let b_sub : κPos → ℝ := fun j ↦ b j.1
    let K_sub : Matrix ιPos κPos ℝ := Matrix.of fun i j ↦ K i.1 j.1
    IsPosProbVec a_sub ∧
      IsPosProbVec b_sub ∧
      (∀ k : ℕ,
        (∀ i, a i = 0 → (greenkhornUV K a b k).1 i = 0) ∧
        (∀ i, 0 < a i → 0 < (greenkhornUV K a b k).1 i) ∧
        (∀ j, b j = 0 → (greenkhornUV K a b k).2 j = 0) ∧
        (∀ j, 0 < b j → 0 < (greenkhornUV K a b k).2 j) ∧
        (∀ i j, a i = 0 ∨ b j = 0 → greenkhornPlanAt K a b k i j = 0)) ∧
      (∀ k : ℕ,
        let u_sub : ιPos → ℝ := fun i ↦ (greenkhornUV K a b k).1 i.1
        let v_sub : κPos → ℝ := fun j ↦ (greenkhornUV K a b k).2 j.1
        let P_sub := diagScalingMat K_sub u_sub v_sub
        marginalError (greenkhornPlanAt K a b k) a b = marginalError P_sub a_sub b_sub ∧
        (∃ (I₀ : ιPos) (J₀ : κPos),
          (∀ i : ιPos, scalarKL (a_sub i) (rowSums P_sub i) ≤
            scalarKL (a_sub I₀) (rowSums P_sub I₀)) ∧
          (∀ j : κPos, scalarKL (b_sub j) (colSums P_sub j) ≤
            scalarKL (b_sub J₀) (colSums P_sub J₀)) ∧
          (fun i : ιPos ↦ (greenkhornUV K a b (k + 1)).1 i.1,
            fun j : κPos ↦ (greenkhornUV K a b (k + 1)).2 j.1) =
            greenkhornGreedyStep K_sub a_sub b_sub I₀ J₀ u_sub v_sub)) := by
  classical
  have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
  let ιPos := {i : ι // 0 < a i}; let κPos := {j : κ // 0 < b j}
  let a_sub : ιPos → ℝ := fun i ↦ a i.1; let b_sub : κPos → ℝ := fun j ↦ b j.1
  let K_sub : Matrix ιPos κPos ℝ := Matrix.of fun i j ↦ K i.1 j.1
  obtain ⟨ha_nonneg, _⟩ := (isProbVec_iff a).1 ha; obtain ⟨hb_nonneg, _⟩ := (isProbVec_iff b).1 hb
  have ha_sub_pos : IsPosProbVec a_sub :=
    (isPosProbVec_iff _).2 ⟨fun i ↦ i.2, subtype_pos_sum_eq_one_sk ha⟩
  have hb_sub_pos : IsPosProbVec b_sub :=
    (isPosProbVec_iff _).2 ⟨fun j ↦ j.2, subtype_pos_sum_eq_one_sk hb⟩
  have : Nonempty ιPos := ha_sub_pos.nonempty; have : Nonempty κPos := hb_sub_pos.nonempty
  have hsupp (k : ℕ) := greenkhornUV_support_invariant ha hb hK k
  refine ⟨ha_sub_pos, hb_sub_pos, fun k ↦ ?_, fun k ↦ ?_⟩
  · refine ⟨(hsupp k).1, (hsupp k).2.1, (hsupp k).2.2.1, (hsupp k).2.2.2, fun i j hij ↦ ?_⟩
    simp only [greenkhornPlanAt_apply]
    rcases hij with hai | hbj
    · simp [(hsupp k).1 i hai]
    · simp [(hsupp k).2.2.1 j hbj]
  · intro u_sub v_sub P_sub
    have hrow_eq : ∀ i : ιPos, rowSums (greenkhornPlanAt K a b k) i.1 = rowSums P_sub i :=
      fun i ↦ by
      simp only [rowSums_apply, greenkhornPlanAt_apply, P_sub, diagScalingMat_apply,
        Matrix.of_apply, u_sub, v_sub]
      rw [sum_mul_eq_subtype_pos_gk hb_nonneg (hsupp k).2.2.1]
    have hcol_eq : ∀ j : κPos, colSums (greenkhornPlanAt K a b k) j.1 = colSums P_sub j :=
      fun j ↦ by
      simp only [colSums_apply, greenkhornPlanAt_apply, P_sub, diagScalingMat_apply,
        Matrix.of_apply, u_sub, v_sub]
      have hcomm : ∑ i, (greenkhornUV K a b k).1 i * K i j.1 * (greenkhornUV K a b k).2 j.1 =
          ∑ i, (K i j.1 * (greenkhornUV K a b k).2 j.1) * (greenkhornUV K a b k).1 i :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcomm, sum_mul_eq_subtype_pos_gk ha_nonneg (hsupp k).1]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have herr_eq :
        marginalError (greenkhornPlanAt K a b k) a b = marginalError P_sub a_sub b_sub := by
      rw [marginalError_def, marginalError_def, l1NormVec_def, l1NormVec_def,
        l1NormVec_def, l1NormVec_def]
      have hrow_split := Fintype.sum_subtype_add_sum_subtype (fun i : ι ↦ 0 < a i)
        (fun i ↦ |rowSums (greenkhornPlanAt K a b k) i - a i|)
      have hrow_zero : ∑ i : {i : ι // ¬0 < a i},
          |rowSums (greenkhornPlanAt K a b k) i.1 - a i.1| = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hai : a i.1 = 0 := le_antisymm (not_lt.mp i.2) (ha_nonneg i.1)
          simp [hai, (hsupp k).1 i.1 hai]
      have hrow_pos_eq : ∑ i : ιPos, |rowSums (greenkhornPlanAt K a b k) i.1 - a i.1| =
          ∑ i : ιPos, |rowSums P_sub i - a_sub i| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hrow_eq i]
      have hcol_split := Fintype.sum_subtype_add_sum_subtype (fun j : κ ↦ 0 < b j)
        (fun j ↦ |colSums (greenkhornPlanAt K a b k) j - b j|)
      have hcol_zero : ∑ j : {j : κ // ¬0 < b j},
          |colSums (greenkhornPlanAt K a b k) j.1 - b j.1| = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hbj : b j.1 = 0 := le_antisymm (not_lt.mp j.2) (hb_nonneg j.1)
          simp [hbj, (hsupp k).2.2.1 j.1 hbj]
      have hcol_pos_eq : ∑ j : κPos, |colSums (greenkhornPlanAt K a b k) j.1 - b j.1| =
          ∑ j : κPos, |colSums P_sub j - b_sub j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hcol_eq j]
      linarith
    let uv := greenkhornUV K a b k; let Pk := greenkhornPlanAt K a b k
    have hPk_eq_diag : Pk = diagScalingMat K uv.1 uv.2 :=
      Matrix.ext fun i j ↦ by simp [Pk, uv, greenkhornPlanAt_apply, diagScalingMat_apply]
    let I := greenkhornRowIdx a Pk; let J := greenkhornColIdx b Pk
    have hrow_zero_of : ∀ i, a i = 0 → rowSums Pk i = 0 := fun i hai ↦ by
      rw [rowSums_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Pk, greenkhornPlanAt_apply, (hsupp k).1 i hai]
    have hcol_zero_of : ∀ j, b j = 0 → colSums Pk j = 0 := fun j hbj ↦ by
      rw [colSums_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [Pk, greenkhornPlanAt_apply, (hsupp k).2.2.1 j hbj]
    have hP_pos : ∀ (i : ιPos) (j : κPos), 0 < P_sub i j := fun i j ↦ by
      simp only [P_sub, diagScalingMat_apply, Matrix.of_apply, u_sub, v_sub]
      exact mul_pos (mul_pos ((hsupp k).2.1 i.1 i.2) (hK i.1 j.1)) ((hsupp k).2.2.2 j.1 j.2)
    have hrow_kl_nonneg : ∀ i : ιPos, 0 ≤ scalarKL (a_sub i) (rowSums P_sub i) := fun i ↦ by
      rw [rowSums_apply]; let j₀ := Classical.arbitrary κPos
      exact scalarKL_nonneg i.2.le (lt_of_lt_of_le (hP_pos i j₀)
        (Finset.single_le_sum (fun j _ ↦ (hP_pos i j).le) (Finset.mem_univ j₀)))
    have hcol_kl_nonneg : ∀ j : κPos, 0 ≤ scalarKL (b_sub j) (colSums P_sub j) := fun j ↦ by
      rw [colSums_apply]; let i₀ := Classical.arbitrary ιPos
      exact scalarKL_nonneg j.2.le (lt_of_lt_of_le (hP_pos i₀ j)
        (Finset.single_le_sum (fun i _ ↦ (hP_pos i j).le) (Finset.mem_univ i₀)))
    have hI_pos : 0 < a I ∨ (∀ i : ιPos, scalarKL (a_sub i) (rowSums P_sub i) = 0) := by
      rcases eq_or_lt_of_le (ha_nonneg I) with hI0 | hIpos
      · right; intro i; have hle := greenkhornRowIdx_spec a Pk i.1
        have hzero : scalarKL (a I) (rowSums Pk I) = 0 := by
          rw [hI0.symm, hrow_zero_of I hI0.symm, scalarKL_self]
        rw [hrow_eq i] at hle; exact le_antisymm (hle.trans_eq hzero) (hrow_kl_nonneg i)
      · exact Or.inl hIpos
    have hJ_pos : 0 < b J ∨ (∀ j : κPos, scalarKL (b_sub j) (colSums P_sub j) = 0) := by
      rcases eq_or_lt_of_le (hb_nonneg J) with hJ0 | hJpos
      · right; intro j; have hle := greenkhornColIdx_spec b Pk j.1
        have hzero : scalarKL (b J) (colSums Pk J) = 0 := by
          rw [hJ0.symm, hcol_zero_of J hJ0.symm, scalarKL_self]
        rw [hcol_eq j] at hle; exact le_antisymm (hle.trans_eq hzero) (hcol_kl_nonneg j)
      · exact Or.inl hJpos
    obtain ⟨I₀, hI₀_spec, hI₀_max⟩ : ∃ I₀ : ιPos, (∀ h : 0 < a I, I₀ = ⟨I, h⟩) ∧
        (∀ i : ιPos, scalarKL (a_sub i) (rowSums P_sub i) ≤
          scalarKL (a_sub I₀) (rowSums P_sub I₀)) := by
      by_cases hI : 0 < a I
      · refine ⟨⟨I, hI⟩, fun _ ↦ rfl, fun i ↦ ?_⟩
        rw [← hrow_eq i, ← hrow_eq ⟨I, hI⟩]; exact greenkhornRowIdx_spec a Pk i.1
      · rcases hI_pos with hIpos | hall0
        · exact absurd hIpos hI
        · exact ⟨Classical.arbitrary ιPos, fun h ↦ absurd h hI, fun i ↦ by rw [hall0 i, hall0 _]⟩
    obtain ⟨J₀, hJ₀_spec, hJ₀_max⟩ : ∃ J₀ : κPos, (∀ h : 0 < b J, J₀ = ⟨J, h⟩) ∧
        (∀ j : κPos, scalarKL (b_sub j) (colSums P_sub j) ≤
          scalarKL (b_sub J₀) (colSums P_sub J₀)) := by
      by_cases hJ : 0 < b J
      · refine ⟨⟨J, hJ⟩, fun _ ↦ rfl, fun j ↦ ?_⟩
        rw [← hcol_eq j, ← hcol_eq ⟨J, hJ⟩]; exact greenkhornColIdx_spec b Pk j.1
      · rcases hJ_pos with hJpos | hall0
        · exact absurd hJpos hJ
        · exact ⟨Classical.arbitrary κPos, fun h ↦ absurd h hJ, fun j ↦ by rw [hall0 j, hall0 _]⟩
    have hrow_max_eq : scalarKL (a I) (rowSums Pk I) = scalarKL (a_sub I₀) (rowSums P_sub I₀) := by
      by_cases hI : 0 < a I
      · rw [hI₀_spec hI, ← hrow_eq ⟨I, hI⟩]
      · have hI0 : a I = 0 := le_antisymm (not_lt.mp hI) (ha_nonneg I)
        rcases hI_pos with hIpos | hall0
        · exact absurd hIpos hI
        · rw [hall0 I₀, hI0, hrow_zero_of I hI0, scalarKL_self]
    have hcol_max_eq : scalarKL (b J) (colSums Pk J) = scalarKL (b_sub J₀) (colSums P_sub J₀) := by
      by_cases hJ : 0 < b J
      · rw [hJ₀_spec hJ, ← hcol_eq ⟨J, hJ⟩]
      · have hJ0 : b J = 0 := le_antisymm (not_lt.mp hJ) (hb_nonneg J)
        rcases hJ_pos with hJpos | hall0
        · exact absurd hJpos hJ
        · rw [hall0 J₀, hJ0, hcol_zero_of J hJ0, scalarKL_self]
    refine ⟨herr_eq, I₀, J₀, hI₀_max, hJ₀_max, ?_⟩
    rw [greenkhornGreedyStep_def]
    by_cases hcond_Pk : scalarKL (a I) (rowSums Pk I) > scalarKL (b J) (colSums Pk J)
    · have hcond_diag : scalarKL (a (greenkhornRowIdx a (diagScalingMat K uv.1 uv.2)))
          (rowSums (diagScalingMat K uv.1 uv.2)
            (greenkhornRowIdx a (diagScalingMat K uv.1 uv.2))) >
          scalarKL (b (greenkhornColIdx b (diagScalingMat K uv.1 uv.2)))
            (colSums (diagScalingMat K uv.1 uv.2)
              (greenkhornColIdx b (diagScalingMat K uv.1 uv.2))) := by
        simpa only [I, J, ← hPk_eq_diag] using hcond_Pk
      have hcond' : scalarKL (a_sub I₀) (rowSums P_sub I₀) >
          scalarKL (b_sub J₀) (colSums P_sub J₀) := by
        rw [← hrow_max_eq, ← hcol_max_eq]; exact hcond_Pk
      have hI_pos' : 0 < a I := by
        by_contra hle; have hI0 : a I = 0 := le_antisymm (not_lt.mp hle) (ha_nonneg I)
        have h0 : scalarKL (a I) (rowSums Pk I) = 0 := by
          rw [hI0, hrow_zero_of I hI0, scalarKL_self]
        by_cases hJ : 0 < b J
        · have hnn := hcol_kl_nonneg J₀; rw [← hcol_max_eq] at hnn; linarith
        · have hJ0 : b J = 0 := le_antisymm (not_lt.mp hJ) (hb_nonneg J)
          have h0J : scalarKL (b J) (colSums Pk J) = 0 := by
            rw [hJ0, hcol_zero_of J hJ0, scalarKL_self]
          linarith
      have hI₀_eq : I₀ = ⟨I, hI_pos'⟩ := hI₀_spec hI_pos'
      have hstep : greenkhornUV K a b (k + 1) =
          (Function.update uv.1 I (K.sinkhornUpdate a uv.2 I), uv.2) := by
        rw [greenkhornUV_succ]; simpa only [uv, I, ← hPk_eq_diag] using
          greenkhornStep_row K a b (greenkhornUV K a b k) hcond_diag
      split_ifs with hif
      · ext i
        · dsimp only; rw [hstep]; dsimp only
          rcases eq_or_ne i I₀ with hi_eq | hi
          · have hi_val : I₀.1 = I := congr_arg Subtype.val hI₀_eq
            rw [hi_eq, hi_val, Function.update_self, Function.update_self]
            simp only [Matrix.sinkhornUpdate_apply, Matrix.mulVec, dotProduct]
            rw [sum_mul_eq_subtype_pos_gk hb_nonneg (hsupp k).2.2.1]
            simp only [Matrix.of_apply, v_sub, hi_val]
          · have hi_ne : i.1 ≠ I :=
              fun h ↦ hi (Subtype.ext (h.trans (congr_arg Subtype.val hI₀_eq).symm))
            rw [Function.update_of_ne hi_ne, Function.update_of_ne hi]
        · dsimp only; rw [hstep]
      · exact absurd hcond' hif
    · have hcond_diag : ¬scalarKL (a (greenkhornRowIdx a (diagScalingMat K uv.1 uv.2)))
          (rowSums (diagScalingMat K uv.1 uv.2)
            (greenkhornRowIdx a (diagScalingMat K uv.1 uv.2))) >
          scalarKL (b (greenkhornColIdx b (diagScalingMat K uv.1 uv.2)))
            (colSums (diagScalingMat K uv.1 uv.2)
              (greenkhornColIdx b (diagScalingMat K uv.1 uv.2))) := by
        simpa only [I, J, ← hPk_eq_diag] using hcond_Pk
      have hcond' : ¬scalarKL (a_sub I₀) (rowSums P_sub I₀) >
          scalarKL (b_sub J₀) (colSums P_sub J₀) := by
        rw [← hrow_max_eq, ← hcol_max_eq]; exact hcond_Pk
      have hstep : greenkhornUV K a b (k + 1) =
          (uv.1, Function.update uv.2 J (K.transpose.sinkhornUpdate b uv.1 J)) := by
        rw [greenkhornUV_succ]; simpa only [uv, J, ← hPk_eq_diag] using
          greenkhornStep_col K a b (greenkhornUV K a b k) hcond_diag
      split_ifs with hif
      · exact absurd hif hcond'
      by_cases hJ : 0 < b J
      · have hJ₀_eq : J₀ = ⟨J, hJ⟩ := hJ₀_spec hJ; ext j
        · dsimp only; rw [hstep]
        · dsimp only; rw [hstep]; dsimp only
          rcases eq_or_ne j J₀ with hj_eq | hj
          · have hj_val : J₀.1 = J := congr_arg Subtype.val hJ₀_eq
            rw [hj_eq, hj_val, Function.update_self, Function.update_self]
            simp only [Matrix.sinkhornUpdate_apply, Matrix.transpose_apply, Matrix.mulVec,
              dotProduct]
            rw [sum_mul_eq_subtype_pos_gk ha_nonneg (hsupp k).1]
            simp only [Matrix.of_apply, u_sub, hj_val]
          · have hj_ne : j.1 ≠ J :=
              fun h ↦ hj (Subtype.ext (h.trans (congr_arg Subtype.val hJ₀_eq).symm))
            rw [Function.update_of_ne hj_ne, Function.update_of_ne hj]
      · have hJ0 : b J = 0 := le_antisymm (not_lt.mp hJ) (hb_nonneg J)
        have hJ₀_ne : ∀ j : κPos, j.1 ≠ J := fun j hj ↦ by
          have hpos := j.2; rw [hj, hJ0] at hpos; exact lt_irrefl 0 hpos
        have hall0_col : ∀ j : κPos, scalarKL (b_sub j) (colSums P_sub j) = 0 := by
          rcases hJ_pos with hJpos | hall0
          · exact absurd hJpos hJ
          · exact hall0
        have hb_sub_J₀ : b_sub J₀ = colSums P_sub J₀ := by
          have h0 := hall0_col J₀; by_contra hne
          have hpos_col : 0 < colSums P_sub J₀ := by
            rw [colSums_apply]; let i₀ := Classical.arbitrary ιPos
            exact lt_of_lt_of_le (hP_pos i₀ J₀)
              (Finset.single_le_sum (fun i _ ↦ (hP_pos i J₀).le) (Finset.mem_univ i₀))
          rw [scalarKL_def] at h0
          have hdiv_ne : colSums P_sub J₀ / b_sub J₀ ≠ 1 :=
            fun h1 ↦ hne ((div_eq_one_iff_eq J₀.2.ne').mp h1).symm
          have hlog := Real.log_lt_sub_one_of_pos (div_pos hpos_col J₀.2) hdiv_ne
          have hinv : Real.log (b_sub J₀ / colSums P_sub J₀) =
              -Real.log (colSums P_sub J₀ / b_sub J₀) := by
            rw [Real.log_div J₀.2.ne' hpos_col.ne', Real.log_div hpos_col.ne' J₀.2.ne']; ring
          have hJ₀ne : b_sub J₀ ≠ 0 := J₀.2.ne'
          have hmul : b_sub J₀ * (colSums P_sub J₀ / b_sub J₀ - 1) =
              colSums P_sub J₀ - b_sub J₀ := by field_simp
          have hlt : b_sub J₀ * (-(colSums P_sub J₀ / b_sub J₀ - 1)) <
              b_sub J₀ * (-Real.log (colSums P_sub J₀ / b_sub J₀)) :=
            mul_lt_mul_of_pos_left (neg_lt_neg hlog) J₀.2
          rw [hinv] at h0; dsimp [b_sub] at *; linarith [hmul, hlt]
        have hupd_id : K_sub.transpose.sinkhornUpdate b_sub u_sub J₀ = v_sub J₀ := by
          simp only [Matrix.sinkhornUpdate_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
          have hcol_prod : colSums P_sub J₀ = (∑ i : ιPos, K_sub i J₀ * u_sub i) * v_sub J₀ := by
            simp only [colSums_apply, P_sub, diagScalingMat_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hsum_pos : 0 < ∑ i : ιPos, K_sub i J₀ * u_sub i := by
            let i₀ := Classical.arbitrary ιPos
            refine lt_of_lt_of_le (mul_pos (hK i₀.1 J₀.1) ((hsupp k).2.1 i₀.1 i₀.2))
              (Finset.single_le_sum (f := fun i : ιPos ↦ K_sub i J₀ * u_sub i)
                (fun i _ ↦ mul_nonneg (hK i.1 J₀.1).le ((hsupp k).2.1 i.1 i.2).le)
                (Finset.mem_univ i₀))
          rw [hb_sub_J₀, hcol_prod, mul_div_cancel_left₀ _ hsum_pos.ne']
        ext j
        · dsimp only; rw [hstep]
        · dsimp only; rw [hstep]; dsimp only; rw [Function.update_of_ne (hJ₀_ne j)]
          rcases eq_or_ne j J₀ with rfl | hj
          · rw [Function.update_self, hupd_id]
          · rw [Function.update_of_ne hj]

/-- End-to-end `ε`-accuracy complexity of the Greenkhorn algorithm when `a` and `b` may contain zero
entries (Remark 3.9). -/
theorem greenkhorn_zero_marginal_complexity {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {a b : Fin n → ℝ} (ha : IsProbVec a) (hb : IsProbVec b)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {Pstar : Matrix (Fin n) (Fin n) ℝ} (hPstar : IsKantorovichOptimal C a b Pstar)
    {M ε γ δ : ℝ} (hMpos : 0 < M) (hε : 0 < ε)
    (hM_ge : ∀ (i : {i : Fin n // 0 < a i}) (j : {j : Fin n // 0 < b j}), C i.1 j.1 ≤ M)
    (hγ_eq : γ = ε / (6 * Real.log n))
    (hδ_eq : δ = min 1 (ε / (8 * M))) :
    let iterBound :=
      2 * max (Nat.ceil (2688 * M ^ 2 * (n : ℝ) * Real.log n / ε ^ 2))
            (Nat.ceil (336 * M * (n : ℝ) * Real.log n / ε)) +
        2 * Nat.ceil (24 * M * (n : ℝ) * Real.log n / ε)
    ∃ k < iterBound,
      IsTransportPlan a b (roundMatrix (greenkhornPlanAt (gibbsKernel C γ) a b k) a b) ∧
      matInner C (roundMatrix (greenkhornPlanAt (gibbsKernel C γ) a b k) a b) ≤
        matInner C Pstar + ε ∧
      k * n ≤ iterBound * n := by
  classical
  intro iterBound
  let ιPos := {i : Fin n // 0 < a i}; let κPos := {j : Fin n // 0 < b j}
  let a_sub : ιPos → ℝ := fun i ↦ a i.1; let b_sub : κPos → ℝ := fun j ↦ b j.1
  let C_sub : Matrix ιPos κPos ℝ := Matrix.of fun i j ↦ C i.1 j.1
  let K := gibbsKernel C γ
  let Pstar_sub : Matrix ιPos κPos ℝ := Matrix.of fun i j ↦ Pstar i.1 j.1
  obtain ⟨ha_nn, ha_sum⟩ := (isProbVec_iff a).1 ha; obtain ⟨hb_nn, hb_sum⟩ := (isProbVec_iff b).1 hb
  obtain ⟨ha_sub, hb_sub, hsupp_all, hstep_all⟩ :=
    greenkhorn_zero_marginal_reduction ha hb (gibbsKernel_pos C γ)
  have : Nonempty ιPos := ha_sub.nonempty; have : Nonempty κPos := hb_sub.nonempty
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  have hδ_pos : 0 < δ := by rw [hδ_eq]; exact lt_min zero_lt_one (div_pos hε (by positivity))
  have hiN : Fintype.card ιPos ≤ n :=
    (Fintype.card_subtype_le (fun i : Fin n ↦ 0 < a i)).trans_eq (Fintype.card_fin n)
  have hjN : Fintype.card κPos ≤ n :=
    (Fintype.card_subtype_le (fun j : Fin n ↦ 0 < b j)).trans_eq (Fintype.card_fin n)
  have hCsub_le_M : linftyNormMat C_sub ≤ M := by
    rw [linftyNormMat_def]; refine Finset.sup'_le _ _ fun p _ ↦ ?_
    simp only [C_sub, Matrix.of_apply, abs_of_nonneg (hC p.1.1 p.2.1)]
    exact hM_ge p.1 p.2
  have hKsub : (Matrix.of fun (i : ιPos) (j : κPos) ↦ gibbsKernel C γ i.1 j.1) =
      gibbsKernel C_sub γ :=
    Matrix.ext fun i j ↦ by simp [gibbsKernel_apply, C_sub]
  let uv_sub : ℕ → (ιPos → ℝ) × (κPos → ℝ) := fun k ↦
    (fun i : ιPos ↦ (greenkhornUV K a b k).1 i.1, fun j : κPos ↦ (greenkhornUV K a b k).2 j.1)
  have huv_sub0 : uv_sub 0 = (a_sub, b_sub) :=
    Prod.ext (funext fun i ↦ by simp [uv_sub, greenkhornUV_zero, a_sub])
      (funext fun j ↦ by simp [uv_sub, greenkhornUV_zero, b_sub])
  obtain ⟨hiter0, hiter_pos⟩ := greenkhornSeq_iteration_bound hiN hjN ha_sub hb_sub
    (C := C_sub) (fun i j ↦ hC i.1 j.1) hγ_pos hδ_pos uv_sub huv_sub0 fun k ↦ by
      obtain ⟨_, I₀, J₀, hI₀, hJ₀, hst⟩ := hstep_all k
      refine ⟨I₀, J₀, ?_, ?_, ?_⟩
      · intro i; dsimp only [uv_sub, a_sub, K] at *; rw [← hKsub]; exact hI₀ i
      · intro j; dsimp only [uv_sub, b_sub, K] at *; rw [← hKsub]; exact hJ₀ j
      · dsimp only [uv_sub, a_sub, b_sub, K] at *; rw [← hKsub]; exact hst
  have hbound_ge :
      2 * Nat.ceil (56 * (n : ℝ) * linftyNormMat C_sub / (γ * δ)) +
        2 * Nat.ceil (4 * (n : ℝ) * linftyNormMat C_sub / γ) ≤ iterBound := by
    have hM0 : M ≠ 0 := hMpos.ne'; have hlog0 : Real.log n ≠ 0 := hlog_pos.ne'
    have hε0 : ε ≠ 0 := hε.ne'; have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hterm2 : 4 * (n : ℝ) * M / γ = 24 * M * (n : ℝ) * Real.log n / ε := by
      rw [hγ_eq]; field_simp; ring
    have hterm1 : 56 * (n : ℝ) * M / (γ * δ) ≤
        max (2688 * M ^ 2 * (n : ℝ) * Real.log n / ε ^ 2)
          (336 * M * (n : ℝ) * Real.log n / ε) := by
      rw [hδ_eq]
      rcases le_total 1 (ε / (8 * M)) with hmin | hmin
      · rw [min_eq_left hmin]
        have h1 : 56 * (n : ℝ) * M / (γ * 1) = 336 * M * (n : ℝ) * Real.log n / ε := by
          rw [hγ_eq]; field_simp; ring
        rw [h1]; exact le_max_right _ _
      · rw [min_eq_right hmin]
        have h1 : 56 * (n : ℝ) * M / (γ * (ε / (8 * M))) =
            2688 * M ^ 2 * (n : ℝ) * Real.log n / ε ^ 2 := by
          rw [hγ_eq]; field_simp; ring
        rw [h1]; exact le_max_left _ _
    have hc1 : Nat.ceil (56 * (n : ℝ) * linftyNormMat C_sub / (γ * δ)) ≤
        max (Nat.ceil (2688 * M ^ 2 * (n : ℝ) * Real.log n / ε ^ 2))
          (Nat.ceil (336 * M * (n : ℝ) * Real.log n / ε)) := by
      have hmono : 56 * (n : ℝ) * linftyNormMat C_sub / (γ * δ) ≤ 56 * (n : ℝ) * M / (γ * δ) := by
        gcongr
      calc Nat.ceil (56 * (n : ℝ) * linftyNormMat C_sub / (γ * δ))
          ≤ Nat.ceil (max (2688 * M ^ 2 * (n : ℝ) * Real.log n / ε ^ 2)
              (336 * M * (n : ℝ) * Real.log n / ε)) := Nat.ceil_mono (hmono.trans hterm1)
        _ = _ := by
            rcases le_total (2688 * M ^ 2 * (n : ℝ) * Real.log n / ε ^ 2)
                (336 * M * (n : ℝ) * Real.log n / ε) with hle | hle
            · rw [max_eq_right hle, max_eq_right (Nat.ceil_mono hle)]
            · rw [max_eq_left hle, max_eq_left (Nat.ceil_mono hle)]
    have hc2 : Nat.ceil (4 * (n : ℝ) * linftyNormMat C_sub / γ) ≤
        Nat.ceil (24 * M * (n : ℝ) * Real.log n / ε) := by
      rw [← hterm2]; apply Nat.ceil_mono; gcongr
    dsimp [iterBound]; omega
  obtain ⟨k, hk_lt, hk_err⟩ : ∃ k < iterBound,
      marginalError (diagScalingMat (gibbsKernel C_sub γ) (uv_sub k).1 (uv_sub k).2)
        a_sub b_sub ≤ δ := by
    rcases eq_or_lt_of_le (linftyNormMat_nonneg C_sub) with hC0 | hCpos
    · have hpos_b : 0 < iterBound := by
        have h1 : 1 ≤ Nat.ceil (24 * M * (n : ℝ) * Real.log n / ε) :=
          Nat.ceil_pos.mpr (by positivity)
        dsimp [iterBound]; omega
      exact ⟨0, hpos_b, (hiter0 hC0.symm).trans_le hδ_pos.le⟩
    · obtain ⟨k, hk_lt, hk_err⟩ := hiter_pos hCpos
      exact ⟨k, lt_of_lt_of_le hk_lt hbound_ge, hk_err⟩
  obtain ⟨_, hu_kpos, _, hv_kpos, hPk_zero⟩ := hsupp_all k
  let Pk := greenkhornPlanAt K a b k
  let B_sub := diagScalingMat (gibbsKernel C_sub γ) (uv_sub k).1 (uv_sub k).2
  have hPk_nn : ∀ i j, 0 ≤ Pk i j := by
    intro i j; dsimp only [Pk]; rcases eq_or_lt_of_le (ha_nn i) with hai0 | haipos
    · rw [hPk_zero i j (Or.inl hai0.symm)]
    · rcases eq_or_lt_of_le (hb_nn j) with hbj0 | hbjpos
      · rw [hPk_zero i j (Or.inr hbj0.symm)]
      · simp only [greenkhornPlanAt_apply]
        exact (mul_pos (mul_pos (hu_kpos i haipos) (gibbsKernel_pos C γ i j))
          (hv_kpos j hbjpos)).le
  have hPk_sub_eq : (Matrix.of fun (i : ιPos) (j : κPos) ↦ Pk i.1 j.1) = B_sub := by
    ext i j; simp only [Pk, B_sub, uv_sub, Matrix.of_apply, greenkhornPlanAt_apply,
      diagScalingMat_apply, ← hKsub, K]
  have hplan := roundMatrix_isTransportPlan ha_nn hb_nn (ha_sum.trans hb_sum.symm) hPk_nn
  obtain ⟨_, _, hround_inner⟩ := roundMatrix_zero_support_eq ha hb hPk_nn hPk_zero C
  rw [hPk_sub_eq] at hround_inner
  have hPstar_sub : IsKantorovichOptimal C_sub a_sub b_sub Pstar_sub :=
    (sinkhorn_zero_marginal_kantorovich_iff ha_nn hb_nn C
      ((isKantorovichOptimal_iff _ _ _ _).1 hPstar).1).mp hPstar
  have hbase := diagScaling_rounding_cost_bound_rect ha_sub hb_sub C_sub hγ_pos hPstar_sub
    (fun i ↦ hu_kpos i.1 i.2) (fun j ↦ hv_kpos j.1 j.2)
  dsimp only [B_sub] at hround_inner hk_err
  dsimp only at hbase
  have hB_sum : l1NormMat B_sub = ∑ i : ιPos, ∑ j : κPos, B_sub i j :=
    l1NormMat_eq_sum_of_nonneg fun i j ↦ by
      dsimp [B_sub]; rw [diagScalingMat_apply]
      exact (mul_pos (mul_pos (hu_kpos i.1 i.2) (gibbsKernel_pos C_sub γ i j))
        (hv_kpos j.1 j.2)).le
  obtain ⟨_, ha_sub_sum⟩ := (isPosProbVec_iff a_sub).1 ha_sub
  obtain ⟨_, hb_sub_sum⟩ := (isPosProbVec_iff b_sub).1 hb_sub
  have h2B : 2 * l1NormMat B_sub ≤ 2 + marginalError B_sub a_sub b_sub := by
    have hrow : l1NormMat B_sub ≤ 1 + l1NormVec (fun i ↦ rowSums B_sub i - a_sub i) := by
      have h1 : l1NormMat B_sub = (∑ i, a_sub i) + ∑ i, (rowSums B_sub i - a_sub i) := by
        rw [hB_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [rowSums_apply]; ring
      have h2 : ∑ i, (rowSums B_sub i - a_sub i) ≤
          l1NormVec (fun i ↦ rowSums B_sub i - a_sub i) := by
        rw [l1NormVec_def]; exact Finset.sum_le_sum fun i _ ↦ le_abs_self _
      linarith
    have hcol : l1NormMat B_sub ≤ 1 + l1NormVec (fun j ↦ colSums B_sub j - b_sub j) := by
      have h1 : l1NormMat B_sub = (∑ j, b_sub j) + ∑ j, (colSums B_sub j - b_sub j) := by
        rw [hB_sum, Finset.sum_comm (f := fun i j ↦ B_sub i j), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [colSums_apply]; ring
      have h2 : ∑ j, (colSums B_sub j - b_sub j) ≤
          l1NormVec (fun j ↦ colSums B_sub j - b_sub j) := by
        rw [l1NormVec_def]; exact Finset.sum_le_sum fun j _ ↦ le_abs_self _
      linarith
    rw [marginalError_def]; linarith
  have hlog_card : Real.log (Fintype.card ιPos * Fintype.card κPos) ≤ 2 * Real.log n := by
    have hpos_prod : (0 : ℝ) < (Fintype.card ιPos : ℝ) * (Fintype.card κPos : ℝ) := by
      have : 1 ≤ Fintype.card ιPos := Fintype.card_pos
      have : 1 ≤ Fintype.card κPos := Fintype.card_pos
      positivity
    have hle_nsq : (Fintype.card ιPos : ℝ) * (Fintype.card κPos : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc (Fintype.card ιPos : ℝ) * (Fintype.card κPos : ℝ)
          ≤ (n : ℝ) * (n : ℝ) := mul_le_mul (Nat.cast_le.mpr hiN) (Nat.cast_le.mpr hjN)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (n : ℝ) ^ 2 := by ring
    calc Real.log (Fintype.card ιPos * Fintype.card κPos)
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hpos_prod hle_nsq
      _ = 2 * Real.log n := by rw [Real.log_pow]; ring
  have herr_le1 : marginalError B_sub a_sub b_sub ≤ 1 := hk_err.trans (hδ_eq ▸ min_le_left _ _)
  have herr_le_eps : marginalError B_sub a_sub b_sub ≤ ε / (8 * M) :=
    hk_err.trans (hδ_eq ▸ min_le_right _ _)
  have hterm1 :
      γ * l1NormMat B_sub * Real.log (Fintype.card ιPos * Fintype.card κPos) ≤ ε / 2 := by
    have hB_nn : 0 ≤ l1NormMat B_sub := l1NormMat_nonneg B_sub
    calc γ * l1NormMat B_sub * Real.log (Fintype.card ιPos * Fintype.card κPos)
        ≤ γ * l1NormMat B_sub * (2 * Real.log n) :=
          mul_le_mul_of_nonneg_left hlog_card (mul_nonneg hγ_pos.le hB_nn)
      _ = (2 * l1NormMat B_sub) * γ * Real.log n := by ring
      _ ≤ (2 + marginalError B_sub a_sub b_sub) * γ * Real.log n := by gcongr
      _ ≤ (2 + 1) * γ * Real.log n := by gcongr
      _ = ε / 2 := by rw [hγ_eq]; have hlog0 : Real.log n ≠ 0 := hlog_pos.ne'; field_simp; ring
  have hterm2 : 4 * marginalError B_sub a_sub b_sub * linftyNormMat C_sub ≤ ε / 2 := by
    have hCsub_nn : 0 ≤ linftyNormMat C_sub := linftyNormMat_nonneg C_sub
    calc 4 * marginalError B_sub a_sub b_sub * linftyNormMat C_sub
        ≤ 4 * (ε / (8 * M)) * M := by gcongr
      _ = ε / 2 := by have hM0 : M ≠ 0 := hMpos.ne'; field_simp; ring
  have hPstar_cost := (isTransportPlan_zero_support ha_nn hb_nn
    ((isKantorovichOptimal_iff _ _ _ _).1 hPstar).1 C).2.2
  have hcost : matInner C (roundMatrix Pk a b) ≤ matInner C Pstar + ε := by
    linarith
  exact ⟨k, hk_lt, hplan, hcost, Nat.mul_le_mul_right _ hk_lt.le⟩

end GreenkhornZeroMarginals

end Papers.arxiv_2305_14939
