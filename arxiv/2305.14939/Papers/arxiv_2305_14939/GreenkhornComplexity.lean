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
public import Papers.arxiv_2305_14939.DualTransformsAndEquicontinuity
public import Papers.arxiv_2305_14939.SinkhornOneStepAndGap
public import Papers.arxiv_2305_14939.GreenkhornOneStep

/-!
# Dual Suboptimality Gap and Complexity Bounds for the Greenkhorn Algorithm

This module formalizes the existence of a shifted optimal dual pair bounded by `2 ‖C‖_∞`
(Lemma 3.5), the linear dual suboptimality gap bound `T_k ≤ 2 ‖C‖_∞ E_k` (Lemma 3.6), the
initial dual suboptimality gap bound `T_0 ≤ 4 ‖C‖_∞` (Lemma 3.7), and the iteration and
arithmetic complexity bounds of the vanilla Greenkhorn algorithm (Theorem 3.8) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_14939.exists_bounded_optimal_dual`: existence of an optimal dual pair
  `(f^*, g^*)` with `max(‖f^* - γ log a‖_∞, ‖g^* - γ log b‖_∞) ≤ 2 ‖C‖_∞` (Lemma 3.5).
* `Papers.arxiv_2305_14939.greenkhorn_dual_gap_le`: dual suboptimality gap bound
  `h(f^*, g^*) - h(f_k, g_k) ≤ 2 ‖C‖_∞ (‖a - P_k 1‖₁ + ‖b - P_kᵀ 1‖₁)` (Lemma 3.6).
* `Papers.arxiv_2305_14939.greenkhorn_initial_dual_gap_le`: initial dual gap bound
  `h(f^*, g^*) - h(γ log a, γ log b) ≤ 4 ‖C‖_∞` (Lemma 3.7).
* `Papers.arxiv_2305_14939.greenkhornSeq_iteration_bound`,
  `Papers.arxiv_2305_14939.greenkhorn_iteration_bound`,
  `Papers.arxiv_2305_14939.greenkhorn_eps_complexity`: iteration and arithmetic complexity
  bounds for Greenkhorn with arbitrary tie-breaking and canonical tie-breaking (Theorem 3.8).

## Source correspondence

* Section 3: all
  results in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_14939

section BoundedOptimalDualAndGap

variable {ι κ : Type*}

/-- Existence of a shifted optimal dual pair `(f^*, g^*)` bounded in `ℓ_∞` around
`(γ log a, γ log b)` by `2 ‖C‖_∞` (Lemma 3.5). -/
theorem exists_bounded_optimal_dual [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} (ha : IsPosProbVec a) {b : κ → ℝ} (hb : IsPosProbVec b)
    {γ : ℝ} (hγ : 0 < γ) :
    have : Nonempty ι := ha.nonempty
    have : Nonempty κ := hb.nonempty
    ∃ (fstar : ι → ℝ) (gstar : κ → ℝ),
      (∀ f g, entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ fstar gstar) ∧
      max (linftyNormVec (fun i ↦ fstar i - γ * Real.log (a i)))
          (linftyNormVec (fun j ↦ gstar j - γ * Real.log (b j))) ≤
        2 * linftyNormMat C := by
  have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
  have hγ0 : γ ≠ 0 := hγ.ne'
  obtain ⟨ha_pos, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, hb_sum⟩ := (isPosProbVec_iff b).1 hb
  obtain ⟨ftilde, gtilde, hopt_tilde, _⟩ := exists_entropicDualOptimal ha hb C hγ
  obtain ⟨_, hgtilde_opt⟩ := optimal_dual_cTransform_fixed C ha_pos hb_pos hγ hopt_tilde
  let Ptilde : Matrix ι κ ℝ := Matrix.of fun i j ↦ Real.exp ((ftilde i + gtilde j - C i j) / γ)
  have hPtilde_sum : ∑ i, ∑ j, Ptilde i j = 1 := by
    have hcol : ∀ j, ∑ i, Ptilde i j = b j := fun j ↦ by
      simp only [Ptilde, Matrix.of_apply]; rw [hgtilde_opt]
      exact sum_exp_add_cTransform_div_eq C hb_pos hγ0 ftilde j
    calc ∑ i, ∑ j, Ptilde i j = ∑ j, ∑ i, Ptilde i j := Finset.sum_comm
      _ = ∑ j, b j := Finset.sum_congr rfl fun j _ ↦ hcol j
      _ = 1 := hb_sum
  have hab_sum : ∑ i, ∑ j, a i * b j = 1 := by
    simp only [← Finset.mul_sum, hb_sum, mul_one, ha_sum]
  have hPtilde_eq : ∀ i j, Ptilde i j =
      Real.exp (((ftilde i - γ * Real.log (a i)) +
        (gtilde j - γ * Real.log (b j)) - C i j) / γ) * (a i * b j) := by
    intro i j; simp only [Ptilde, Matrix.of_apply]
    have hexp : ((ftilde i - γ * Real.log (a i)) + (gtilde j - γ * Real.log (b j)) - C i j) / γ =
        (ftilde i + gtilde j - C i j) / γ - Real.log (a i) - Real.log (b j) := by field_simp; ring
    rw [hexp, Real.exp_sub, Real.exp_sub, Real.exp_log (ha_pos i), Real.exp_log (hb_pos j)]
    have hai0 : a i ≠ 0 := (ha_pos i).ne'; have hbj0 : b j ≠ 0 := (hb_pos j).ne'; field_simp
  have hexists_ge : ∃ s t,
      0 ≤ (ftilde s - γ * Real.log (a s)) + (gtilde t - γ * Real.log (b t)) := by
    by_contra hno; push Not at hno
    have hlt : ∑ i, ∑ j, Ptilde i j < ∑ i, ∑ j, a i * b j := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
      rw [hPtilde_eq i j]
      have harg : ((ftilde i - γ * Real.log (a i)) +
          (gtilde j - γ * Real.log (b j)) - C i j) / γ < 0 :=
        div_neg_of_neg_of_pos (by linarith [hno i j, hC i j]) hγ
      exact mul_lt_of_lt_one_left (mul_pos (ha_pos i) (hb_pos j)) (Real.exp_lt_one_iff.mpr harg)
    linarith
  have hexists_le : ∃ s' t',
      (ftilde s' - γ * Real.log (a s')) + (gtilde t' - γ * Real.log (b t')) ≤ linftyNormMat C := by
    by_contra hno; push Not at hno
    have hlt : ∑ i, ∑ j, a i * b j < ∑ i, ∑ j, Ptilde i j := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
      rw [hPtilde_eq i j]
      have hCij : C i j ≤ linftyNormMat C := (le_abs_self _).trans (abs_le_linftyNormMat C i j)
      have harg : 0 < ((ftilde i - γ * Real.log (a i)) +
          (gtilde j - γ * Real.log (b j)) - C i j) / γ := div_pos (by linarith [hno i j]) hγ
      exact lt_mul_of_one_lt_left (mul_pos (ha_pos i) (hb_pos j)) (Real.one_lt_exp_iff.mpr harg)
    linarith
  obtain ⟨s, t, hst⟩ := hexists_ge; obtain ⟨s', t', hst'⟩ := hexists_le
  let η : ℝ := linftyNormMat C - (ftilde s - γ * Real.log (a s))
  let fstar : ι → ℝ := fun i ↦ ftilde i + η
  let gstar : κ → ℝ := fun j ↦ gtilde j - η
  have hobj_eq : entropicDualObj C a b γ fstar gstar = entropicDualObj C a b γ ftilde gtilde := by
    rw [entropicDualObj_def, entropicDualObj_def]
    have h1 : ∑ i, fstar i * a i = (∑ i, ftilde i * a i) + η := by
      simp only [fstar, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum, mul_one]
    have h2 : ∑ j, gstar j * b j = (∑ j, gtilde j * b j) - η := by
      simp only [gstar, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hb_sum, mul_one]
    have h3 : ∑ i, ∑ j, Real.exp ((fstar i + gstar j - C i j) / γ) =
        ∑ i, ∑ j, Real.exp ((ftilde i + gtilde j - C i j) / γ) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        congr 2; dsimp [fstar, gstar]; ring
    simp only [h1, h2, h3]; ring
  have hopt : ∀ f g, entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ fstar gstar :=
    fun f g ↦ (hopt_tilde f g).trans_eq hobj_eq.symm
  obtain ⟨hosc_f, hosc_g⟩ := optimal_dual_oscillation_le hC ha_pos hb_pos hγ hopt
  let df : ι → ℝ := fun i ↦ fstar i - γ * Real.log (a i)
  let dg : κ → ℝ := fun j ↦ gstar j - γ * Real.log (b j)
  have hM_nonneg : 0 ≤ linftyNormMat C := linftyNormMat_nonneg C
  have hdfs : df s = linftyNormMat C := by dsimp [df, fstar, η]; ring
  have hsum_fg : ∀ i j, df i + dg j =
      (ftilde i - γ * Real.log (a i)) + (gtilde j - γ * Real.log (b j)) := fun i j ↦ by
    dsimp [df, dg, fstar, gstar]; ring
  have hdf_le : linftyNormVec df ≤ 2 * linftyNormMat C := by
    rw [linftyNormVec_le_iff]; intro i; rw [abs_le]
    have h1 := le_vecMax df i; have h2 := vecMin_le df s
    have h3 := le_vecMax df s; have h4 := vecMin_le df i; constructor <;> linarith
  have hdfs'_nonneg : 0 ≤ df s' := by
    have h1 := le_vecMax df s; have h2 := vecMin_le df s'; linarith
  have hdgt'_upper : dg t' ≤ linftyNormMat C := by have h := hsum_fg s' t'; linarith
  have hdgt_lower : -linftyNormMat C ≤ dg t := by have h := hsum_fg s t; linarith
  have hdg_le : linftyNormVec dg ≤ 2 * linftyNormMat C := by
    rw [linftyNormVec_le_iff]; intro j; rw [abs_le]
    have h1 := le_vecMax dg j; have h2 := vecMin_le dg t'
    have h3 := le_vecMax dg t; have h4 := vecMin_le dg j; constructor <;> linarith
  exact ⟨fstar, gstar, hopt, max_le hdf_le hdg_le⟩

private theorem greenkhorn_dual_linfty_le_init [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {C : Matrix ι κ ℝ} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) {γ : ℝ} (hγ : 0 < γ)
    {fstar : ι → ℝ} {gstar : κ → ℝ}
    (hopt : ∀ f g, entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ fstar gstar)
    (k : ℕ) :
    let K := gibbsKernel C γ
    max (linftyNormVec (fun i ↦ (greenkhornDualAt K a b γ k).1 i - fstar i))
        (linftyNormVec (fun j ↦ (greenkhornDualAt K a b γ k).2 j - gstar j)) ≤
      max (linftyNormVec (fun i ↦ fstar i - γ * Real.log (a i)))
        (linftyNormVec (fun j ↦ gstar j - γ * Real.log (b j))) := by
  induction k with
  | zero =>
    have hf0 : linftyNormVec (fun i ↦ (greenkhornDualAt (gibbsKernel C γ) a b γ 0).1 i - fstar i) =
        linftyNormVec (fun i ↦ fstar i - γ * Real.log (a i)) := by
      rw [linftyNormVec_def, linftyNormVec_def]; congr 1; ext i
      simp [greenkhornDualAt_fst, greenkhornUV_zero, abs_sub_comm]
    have hg0 : linftyNormVec (fun j ↦ (greenkhornDualAt (gibbsKernel C γ) a b γ 0).2 j - gstar j) =
        linftyNormVec (fun j ↦ gstar j - γ * Real.log (b j)) := by
      rw [linftyNormVec_def, linftyNormVec_def]; congr 1; ext j
      simp [greenkhornDualAt_snd, greenkhornUV_zero, abs_sub_comm]
    dsimp only; rw [hf0, hg0]
  | succ d ih => exact (greenkhorn_linfty_nonincreasing ha hb hγ hopt d).trans ih

private theorem sum_sub_mul_sub_le [Fintype ι] (fopt fk a r : ι → ℝ) {D : ℝ}
    (hf : ∀ i, |fk i - fopt i| ≤ D) :
    ∑ i, (fopt i - fk i) * (a i - r i) ≤ D * l1NormVec (fun i ↦ r i - a i) := by
  rw [l1NormVec_def, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : |fopt i - fk i| ≤ D := by rw [abs_sub_comm]; exact hf i
  calc _ ≤ |(fopt i - fk i) * (a i - r i)| := le_abs_self _
    _ = |fopt i - fk i| * |r i - a i| := by rw [abs_mul, abs_sub_comm (a i) (r i)]
    _ ≤ D * |r i - a i| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- Dual suboptimality gap bound for the Greenkhorn algorithm (Lemma 3.6):
`h(f^*, g^*) - h(f_k, g_k) ≤ 2 ‖C‖_∞ (‖a - P_k 1‖₁ + ‖b - P_kᵀ 1‖₁)`. -/
theorem greenkhorn_dual_gap_le [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} (ha : IsPosProbVec a) {b : κ → ℝ} (hb : IsPosProbVec b)
    {γ : ℝ} (hγ : 0 < γ) {fstar : ι → ℝ} {gstar : κ → ℝ}
    (hopt : ∀ f g, entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ fstar gstar)
    (k : ℕ) :
    have : Nonempty ι := ha.nonempty
    have : Nonempty κ := hb.nonempty
    entropicDualObj C a b γ fstar gstar -
        entropicDualObj C a b γ
          (greenkhornDualAt (gibbsKernel C γ) a b γ k).1
          (greenkhornDualAt (gibbsKernel C γ) a b γ k).2 ≤
      2 * linftyNormMat C * marginalError (greenkhornPlanAt (gibbsKernel C γ) a b k) a b := by
  have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
  have hγ0 : γ ≠ 0 := hγ.ne'
  obtain ⟨ha_pos, _⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, _⟩ := (isPosProbVec_iff b).1 hb
  obtain ⟨fopt, gopt, hopt', hbound⟩ := exists_bounded_optimal_dual hC ha hb hγ
  have hval_eq : entropicDualObj C a b γ fstar gstar = entropicDualObj C a b γ fopt gopt :=
    le_antisymm (hopt' fstar gstar) (hopt fopt gopt)
  let K := gibbsKernel C γ
  let Pk := greenkhornPlanAt K a b k
  let fk := (greenkhornDualAt K a b γ k).1
  let gk := (greenkhornDualAt K a b γ k).2
  obtain ⟨hu, hv⟩ := greenkhornUV_pos (gibbsKernel_pos C γ) ha_pos hb_pos k
  have hPk_eq : Pk = Matrix.of fun i j ↦ Real.exp ((fk i + gk j - C i j) / γ) := by
    ext i j; simp only [Pk, greenkhornPlanAt_apply, Matrix.of_apply, fk, gk, greenkhornDualAt_fst,
      greenkhornDualAt_snd, K, gibbsKernel_apply]
    have hexp : (γ * Real.log ((greenkhornUV (gibbsKernel C γ) a b k).1 i) +
          γ * Real.log ((greenkhornUV (gibbsKernel C γ) a b k).2 j) - C i j) / γ =
        Real.log ((greenkhornUV (gibbsKernel C γ) a b k).1 i) + (-C i j / γ) +
          Real.log ((greenkhornUV (gibbsKernel C γ) a b k).2 j) := by field_simp; ring
    rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log (hu i), Real.exp_log (hv j)]
  have hgap := entropicDualObj_sub_le_linear C a b hγ fopt fk gopt gk
  rw [← hPk_eq] at hgap
  have hlinfty_k := (greenkhorn_dual_linfty_le_init ha_pos hb_pos hγ hopt' k).trans hbound
  have hrow_sum := sum_sub_mul_sub_le fopt fk a (rowSums Pk) fun i ↦
    (abs_le_linftyNormVec (fun i' ↦ fk i' - fopt i') i).trans ((le_max_left _ _).trans hlinfty_k)
  have hcol_sum := sum_sub_mul_sub_le gopt gk b (colSums Pk) fun j ↦
    (abs_le_linftyNormVec (fun j' ↦ gk j' - gopt j') j).trans ((le_max_right _ _).trans hlinfty_k)
  change entropicDualObj C a b γ fstar gstar - entropicDualObj C a b γ fk gk ≤
    2 * linftyNormMat C * marginalError Pk a b
  rw [hval_eq, marginalError_def]; linarith [hgap, hrow_sum, hcol_sum]

private theorem sum_sub_mul_le_of_prob [Fintype ι] {a : ι → ℝ} (ha : IsPosProbVec a)
    (fopt f0 : ι → ℝ) {D : ℝ} (hf : ∀ i, |fopt i - f0 i| ≤ D) :
    ∑ i, (fopt i - f0 i) * a i ≤ D := by
  obtain ⟨ha_pos, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  calc ∑ i, (fopt i - f0 i) * a i
      ≤ ∑ i, D * a i := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hf i)) (ha_pos i).le
    _ = D * ∑ i, a i := by rw [← Finset.mul_sum]
    _ = D := by rw [ha_sum, mul_one]

/-- Initial dual suboptimality gap bound for `(f_0, g_0) = (γ log a, γ log b)` (Lemma 3.7):
`h(f^*, g^*) - h(γ log a, γ log b) ≤ 4 ‖C‖_∞`. -/
theorem greenkhorn_initial_dual_gap_le [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} (ha : IsPosProbVec a) {b : κ → ℝ} (hb : IsPosProbVec b)
    {γ : ℝ} (hγ : 0 < γ) {fstar : ι → ℝ} {gstar : κ → ℝ}
    (hopt : ∀ f g, entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ fstar gstar) :
    have : Nonempty ι := ha.nonempty
    have : Nonempty κ := hb.nonempty
    entropicDualObj C a b γ fstar gstar -
        entropicDualObj C a b γ (fun i ↦ γ * Real.log (a i)) (fun j ↦ γ * Real.log (b j)) ≤
      4 * linftyNormMat C := by
  have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
  have hγ0 : γ ≠ 0 := hγ.ne'
  obtain ⟨ha_pos, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, hb_sum⟩ := (isPosProbVec_iff b).1 hb
  obtain ⟨fopt, gopt, hopt', hbound⟩ := exists_bounded_optimal_dual hC ha hb hγ
  have hval_eq : entropicDualObj C a b γ fstar gstar = entropicDualObj C a b γ fopt gopt :=
    le_antisymm (hopt' fstar gstar) (hopt fopt gopt)
  obtain ⟨_, hg_opt⟩ := optimal_dual_cTransform_fixed C ha_pos hb_pos hγ hopt'
  have hexp_opt : ∑ i, ∑ j, Real.exp ((fopt i + gopt j - C i j) / γ) = 1 := by
    have hcol : ∀ j, ∑ i, Real.exp ((fopt i + gopt j - C i j) / γ) = b j := fun j ↦ by
      rw [hg_opt]; exact sum_exp_add_cTransform_div_eq C hb_pos hγ0 fopt j
    rw [Finset.sum_comm]; simp only [hcol, hb_sum]
  have hexp_init : ∑ i, ∑ j,
      Real.exp ((γ * Real.log (a i) + γ * Real.log (b j) - C i j) / γ) ≤ 1 := by
    have hab : ∑ i, ∑ j, a i * b j = 1 := by simp only [← Finset.mul_sum, hb_sum, mul_one, ha_sum]
    calc _ ≤ ∑ i, ∑ j, a i * b j := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hexp : (γ * Real.log (a i) + γ * Real.log (b j) - C i j) / γ =
              Real.log (a i) + (-C i j / γ) + Real.log (b j) := by field_simp; ring
          rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log (ha_pos i), Real.exp_log (hb_pos j)]
          have hle1 : Real.exp (-C i j / γ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hC i j)) hγ.le)
          calc a i * Real.exp (-C i j / γ) * b j
              ≤ a i * 1 * b j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 (ha_pos i).le)
                  (hb_pos j).le
            _ = a i * b j := by ring
      _ = 1 := hab
  have hlin_a := sum_sub_mul_le_of_prob ha fopt (fun i ↦ γ * Real.log (a i)) fun i ↦
    (abs_le_linftyNormVec (fun i' ↦ fopt i' - γ * Real.log (a i')) i).trans
      ((le_max_left _ _).trans hbound)
  have hlin_b := sum_sub_mul_le_of_prob hb gopt (fun j ↦ γ * Real.log (b j)) fun j ↦
    (abs_le_linftyNormVec (fun j' ↦ gopt j' - γ * Real.log (b j')) j).trans
      ((le_max_right _ _).trans hbound)
  rw [hval_eq, entropicDualObj_def, entropicDualObj_def, hexp_opt]
  have hsub_a : (∑ i, fopt i * a i) - (∑ i, (γ * Real.log (a i)) * a i) =
      ∑ i, (fopt i - γ * Real.log (a i)) * a i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsub_b : (∑ j, gopt j * b j) - (∑ j, (γ * Real.log (b j)) * b j) =
      ∑ j, (gopt j - γ * Real.log (b j)) * b j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hgamma_diff : -γ * 1 + γ * ∑ i, ∑ j,
      Real.exp ((γ * Real.log (a i) + γ * Real.log (b j) - C i j) / γ) ≤ 0 := by
    nlinarith [hexp_init, hγ]
  linarith [hsub_a, hsub_b, hlin_a, hlin_b, hgamma_diff]

end BoundedOptimalDualAndGap

section GreenkhornIterationComplexity

variable {ι κ : Type*}

private theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬p x)).card = s.card := by
  have h : ∀ x, (if p x then 1 else 0) + (if ¬p x then 1 else 0) = 1 := fun x ↦ by
    by_cases hx : p x <;> simp [hx]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib, h, Finset.sum_const, smul_eq_mul,
    mul_one]

private theorem div_min_eq_max {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) :
    x / min a b = max (x / a) (x / b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_left (div_le_div_of_nonneg_left hx ha hab)]
  · rw [min_eq_right hba, max_eq_right (div_le_div_of_nonneg_left hx hb hba)]

private theorem ceil_max_eq (x y : ℝ) : Nat.ceil (max x y) = max (Nat.ceil x) (Nat.ceil y) := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, max_eq_right (Nat.ceil_mono hxy)]
  · rw [max_eq_left hyx, max_eq_left (Nat.ceil_mono hyx)]

private theorem tele_sub (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f k - f (k + 1)) = f 0 - f m := by
  induction m with | zero => simp | succ d ih => rw [Finset.sum_range_succ, ih]; ring

/-- Iteration complexity bound for any rectangular greedy Greenkhorn sequence (Algorithm 3 with
arbitrary tie-breaking, Theorem 3.8 `\label{G_iternumber}`). -/
theorem greenkhornSeq_iteration_bound [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : ℕ} (hiN : Fintype.card ι ≤ N) (hjN : Fintype.card κ ≤ N)
    {a : ι → ℝ} (ha : IsPosProbVec a) {b : κ → ℝ} (hb : IsPosProbVec b)
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (uv : ℕ → (ι → ℝ) × (κ → ℝ))
    (huv0 : uv 0 = (a, b))
    (hstep : ∀ k : ℕ, ∃ (I : ι) (J : κ),
      (∀ i, scalarKL (a i) (rowSums (diagScalingMat (gibbsKernel C γ) (uv k).1 (uv k).2) i) ≤
        scalarKL (a I) (rowSums (diagScalingMat (gibbsKernel C γ) (uv k).1 (uv k).2) I)) ∧
      (∀ j, scalarKL (b j) (colSums (diagScalingMat (gibbsKernel C γ) (uv k).1 (uv k).2) j) ≤
        scalarKL (b J) (colSums (diagScalingMat (gibbsKernel C γ) (uv k).1 (uv k).2) J)) ∧
      uv (k + 1) = greenkhornGreedyStep (gibbsKernel C γ) a b I J (uv k).1 (uv k).2) :
    have : Nonempty ι := ha.nonempty
    have : Nonempty κ := hb.nonempty
    let K := gibbsKernel C γ
    (linftyNormMat C = 0 →
        marginalError (diagScalingMat K (uv 0).1 (uv 0).2) a b = 0) ∧
    (0 < linftyNormMat C →
        ∃ k < 2 * Nat.ceil (56 * (N : ℝ) * linftyNormMat C / (γ * δ)) +
              2 * Nat.ceil (4 * (N : ℝ) * linftyNormMat C / γ),
          marginalError (diagScalingMat K (uv k).1 (uv k).2) a b ≤ δ) := by
  have : Nonempty ι := ha.nonempty; have : Nonempty κ := hb.nonempty
  have hN1 : 1 ≤ N := le_trans Fintype.card_pos hiN
  have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨ha_pos, _⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, _⟩ := (isPosProbVec_iff b).1 hb
  obtain ⟨fopt, gopt, hopt, hbound⟩ := exists_bounded_optimal_dual hC ha hb hγ
  let K := gibbsKernel C γ
  have huv_pos : ∀ k, (∀ i, 0 < (uv k).1 i) ∧ (∀ j, 0 < (uv k).2 j) := by
    intro k; induction k with
    | zero => rw [huv0]; exact ⟨ha_pos, hb_pos⟩
    | succ d ih =>
      obtain ⟨I, J, _, _, hst⟩ := hstep d
      rw [hst]; exact greenkhornGreedyStep_pos (gibbsKernel_pos C γ) ha_pos hb_pos ih.1 ih.2 I J
  let fk : ℕ → ι → ℝ := fun k i ↦ γ * Real.log ((uv k).1 i)
  let gk : ℕ → κ → ℝ := fun k j ↦ γ * Real.log ((uv k).2 j)
  let Pk : ℕ → Matrix ι κ ℝ := fun k ↦ diagScalingMat K (uv k).1 (uv k).2
  let T : ℕ → ℝ := fun k ↦ entropicDualObj C a b γ fopt gopt - entropicDualObj C a b γ (fk k) (gk k)
  let E : ℕ → ℝ := fun k ↦ marginalError (Pk k) a b
  let inS1 : ℕ → Prop := fun k ↦
    1 < klDivVec a (rowSums (Pk k)) ∨ 1 < klDivVec b (colSums (Pk k))
  have hT_nonneg : ∀ k, 0 ≤ T k := fun k ↦ sub_nonneg.mpr (hopt _ _)
  have hT0_le : T 0 ≤ 4 * linftyNormMat C := by
    have hinit := greenkhorn_initial_dual_gap_le hC ha hb hγ hopt
    have hf0 : fk 0 = fun i ↦ γ * Real.log (a i) := funext fun i ↦ by simp [fk, huv0]
    have hg0 : gk 0 = fun j ↦ γ * Real.log (b j) := funext fun j ↦ by simp [gk, huv0]
    dsimp [T]; rw [hf0, hg0]; exact hinit
  have hlinfty_k : ∀ k,
      max (linftyNormVec (fun i ↦ fk k i - fopt i))
          (linftyNormVec (fun j ↦ gk k j - gopt j)) ≤ 2 * linftyNormMat C := by
    intro k; induction k with
    | zero =>
      have hf0 : linftyNormVec (fun i ↦ fk 0 i - fopt i) =
          linftyNormVec (fun i ↦ fopt i - γ * Real.log (a i)) := by
        rw [linftyNormVec_def, linftyNormVec_def]; congr 1; ext i; simp [fk, huv0, abs_sub_comm]
      have hg0 : linftyNormVec (fun j ↦ gk 0 j - gopt j) =
          linftyNormVec (fun j ↦ gopt j - γ * Real.log (b j)) := by
        rw [linftyNormVec_def, linftyNormVec_def]; congr 1; ext j; simp [gk, huv0, abs_sub_comm]
      rw [hf0, hg0]; exact hbound
    | succ d ih =>
      obtain ⟨I, J, _, _, hst⟩ := hstep d
      have hnon := greenkhornGreedyStep_linfty_nonincreasing ha_pos hb_pos hγ hopt
        (huv_pos d).1 (huv_pos d).2 I J
      have hf1 : fk (d + 1) =
          fun i ↦ γ * Real.log ((greenkhornGreedyStep K a b I J (uv d).1 (uv d).2).1 i) :=
        funext fun i ↦ by simp [fk, hst, K]
      have hg1 : gk (d + 1) =
          fun j ↦ γ * Real.log ((greenkhornGreedyStep K a b I J (uv d).1 (uv d).2).2 j) :=
        funext fun j ↦ by simp [gk, hst, K]
      rw [hf1, hg1]; exact hnon.trans ih
  have hT_gap : ∀ k, T k ≤ 2 * linftyNormMat C * E k := by
    intro k; have hγ0 : γ ≠ 0 := hγ.ne'
    have hPk_eq : Pk k = Matrix.of fun i j ↦ Real.exp ((fk k i + gk k j - C i j) / γ) := by
      ext i j; simp only [Pk, diagScalingMat_apply, Matrix.of_apply, fk, gk, K, gibbsKernel_apply]
      have hexp : (γ * Real.log ((uv k).1 i) + γ * Real.log ((uv k).2 j) - C i j) / γ =
          Real.log ((uv k).1 i) + (-C i j / γ) + Real.log ((uv k).2 j) := by field_simp; ring
      rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log ((huv_pos k).1 i),
        Real.exp_log ((huv_pos k).2 j)]
    have hgap := entropicDualObj_sub_le_linear C a b hγ fopt (fk k) gopt (gk k)
    rw [← hPk_eq] at hgap
    have hrow_sum := sum_sub_mul_sub_le fopt (fk k) a (rowSums (Pk k)) fun i ↦
      (abs_le_linftyNormVec (fun i' ↦ fk k i' - fopt i') i).trans
        ((le_max_left _ _).trans (hlinfty_k k))
    have hcol_sum := sum_sub_mul_sub_le gopt (gk k) b (colSums (Pk k)) fun j ↦
      (abs_le_linftyNormVec (fun j' ↦ gk k j' - gopt j') j).trans
        ((le_max_right _ _).trans (hlinfty_k k))
    dsimp [T, E]; rw [marginalError_def]; linarith [hgap, hrow_sum, hcol_sum]
  have hT_step_S1 : ∀ k, inS1 k → γ / (N : ℝ) ≤ T k - T (k + 1) := by
    intro k hk; obtain ⟨I, J, hI, hJ, hst⟩ := hstep k
    have himp := greenkhornGreedyStep_one_step_improve_gt_one C ha_pos hb_pos hγ
      (huv_pos k).1 (huv_pos k).2 hiN hjN I J hI hJ hk
    have hf1 : fk (k + 1) =
        fun i ↦ γ * Real.log ((greenkhornGreedyStep K a b I J (uv k).1 (uv k).2).1 i) :=
      funext fun i ↦ by simp [fk, hst, K]
    have hg1 : gk (k + 1) =
        fun j ↦ γ * Real.log ((greenkhornGreedyStep K a b I J (uv k).1 (uv k).2).2 j) :=
      funext fun j ↦ by simp [gk, hst, K]
    have hdiff : T k - T (k + 1) =
        entropicDualObj C a b γ (fk (k + 1)) (gk (k + 1)) -
          entropicDualObj C a b γ (fk k) (gk k) := by dsimp [T]; ring
    rw [hf1, hg1] at hdiff; dsimp only at himp; linarith
  have hT_step_S2 : ∀ k, ¬inS1 k → (γ / (28 * (N : ℝ))) * E k ^ 2 ≤ T k - T (k + 1) := by
    intro k hk; obtain ⟨I, J, hI, hJ, hst⟩ := hstep k
    have hle : max (klDivVec a (rowSums (Pk k))) (klDivVec b (colSums (Pk k))) ≤ 1 := by
      rw [max_le_iff]; constructor
      · by_contra hgt; exact hk (Or.inl (not_le.mp hgt))
      · by_contra hgt; exact hk (Or.inr (not_le.mp hgt))
    have himp := greenkhornGreedyStep_one_step_improve_le_one C ha hb hγ
      (huv_pos k).1 (huv_pos k).2 hiN hjN I J hI hJ hle
    have hf1 : fk (k + 1) =
        fun i ↦ γ * Real.log ((greenkhornGreedyStep K a b I J (uv k).1 (uv k).2).1 i) :=
      funext fun i ↦ by simp [fk, hst, K]
    have hg1 : gk (k + 1) =
        fun j ↦ γ * Real.log ((greenkhornGreedyStep K a b I J (uv k).1 (uv k).2).2 j) :=
      funext fun j ↦ by simp [gk, hst, K]
    have hdiff : T k - T (k + 1) =
        entropicDualObj C a b γ (fk (k + 1)) (gk (k + 1)) -
          entropicDualObj C a b γ (fk k) (gk k) := by dsimp [T]; ring
    rw [hf1, hg1] at hdiff; dsimp only [E, Pk] at himp ⊢; linarith
  have hT_step_nonneg : ∀ k, 0 ≤ T k - T (k + 1) := fun k ↦ by
    by_cases hk : inS1 k
    · exact (div_nonneg hγ.le hn_pos.le).trans (hT_step_S1 k hk)
    · exact (mul_nonneg (div_nonneg hγ.le (by positivity)) (sq_nonneg _)).trans (hT_step_S2 k hk)
  have hT_anti : ∀ k₁ k₂, k₁ ≤ k₂ → T k₂ ≤ T k₁ := by
    intro k₁ k₂ hle; induction hle with
    | refl => exact le_rfl
    | @step m _ ih => linarith [hT_step_nonneg m]
  refine ⟨?_, ?_⟩
  · intro hC0
    have hT0_eq : T 0 = 0 := le_antisymm (by linarith [hT0_le, hC0]) (hT_nonneg 0)
    have hT1_eq : T 1 = 0 :=
      le_antisymm (by linarith [hT_anti 0 1 (by omega), hT0_eq]) (hT_nonneg 1)
    have hnotS1 : ¬inS1 0 := fun h0 ↦ by
      have hpos : 0 < γ / (N : ℝ) := div_pos hγ hn_pos; linarith [hT_step_S1 0 h0]
    have hE0_sq : (γ / (28 * (N : ℝ))) * E 0 ^ 2 ≤ 0 := by linarith [hT_step_S2 0 hnotS1]
    exact sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hE0_sq (div_pos hγ (by positivity))) (sq_nonneg _))
  · intro hCpos
    let M : ℝ := linftyNormMat C
    let N₁ : ℕ := Nat.ceil (56 * (N : ℝ) * M / (γ * δ))
    let N₂ : ℕ := Nat.ceil (4 * (N : ℝ) * M / γ)
    let B : ℕ := 2 * N₁ + 2 * N₂
    have hN₁_pos : 1 ≤ N₁ :=
      Nat.ceil_pos.mpr (div_pos (mul_pos (mul_pos (by norm_num) hn_pos) hCpos) (mul_pos hγ hδ))
    have hN₂_pos : 1 ≤ N₂ :=
      Nat.ceil_pos.mpr (div_pos (mul_pos (mul_pos (by norm_num) hn_pos) hCpos) hγ)
    have hS1_card_le : ∀ m : ℕ, ((Finset.range m).filter inS1).card ≤ N₂ := by
      intro m; let S₁ := (Finset.range m).filter inS1
      have hsum_le : (S₁.card : ℝ) * (γ / (N : ℝ)) ≤ 4 * M := by
        calc _ = ∑ _k ∈ S₁, (γ / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ S₁, (T k - T (k + 1)) :=
              Finset.sum_le_sum fun k hk ↦ hT_step_S1 k (Finset.mem_filter.mp hk).2
          _ ≤ ∑ k ∈ Finset.range m, (T k - T (k + 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun k _ _ ↦ hT_step_nonneg k
          _ = T 0 - T m := tele_sub T m
          _ ≤ T 0 := sub_le_self _ (hT_nonneg m)
          _ ≤ 4 * M := hT0_le
      have hcard_real : (S₁.card : ℝ) ≤ 4 * (N : ℝ) * M / γ := by
        rw [le_div_iff₀ hγ]
        have h1 : (S₁.card : ℝ) * (γ / (N : ℝ)) * (N : ℝ) ≤ 4 * M * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_le hn_pos.le
        have hn0 : (N : ℝ) ≠ 0 := hn_pos.ne'
        have h2 : (S₁.card : ℝ) * (γ / (N : ℝ)) * (N : ℝ) = (S₁.card : ℝ) * γ := by field_simp
        linarith
      exact Nat.cast_le.mp (hcard_real.trans (Nat.le_ceil _))
    by_contra hno; push Not at hno
    have hE_gt : ∀ k < B, δ < E k := fun k hk ↦ hno k hk
    have hT_pos : ∀ k < B, 0 < T k := fun k hk ↦ by
      by_cases hkS1 : inS1 k
      · have hpos : 0 < γ / (N : ℝ) := div_pos hγ hn_pos
        linarith [hT_step_S1 k hkS1, hT_nonneg (k + 1)]
      · have hpos : 0 < (γ / (28 * (N : ℝ))) * E k ^ 2 :=
          mul_pos (div_pos hγ (by positivity)) (sq_pos_of_pos (lt_trans hδ (hE_gt k hk)))
        linarith [hT_step_S2 k hkS1, hT_nonneg (k + 1)]
    let k₀ : ℕ := N₁ + N₂
    have hk₀_lt_B : k₀ < B := by omega
    let S₁ := (Finset.range k₀).filter inS1
    let S₂ := (Finset.range k₀).filter (fun k ↦ ¬inS1 k)
    have hS_split : S₁.card + S₂.card = k₀ := by
      have h := card_filter_add_card_filter_not (Finset.range k₀) inS1; rwa [Finset.card_range] at h
    have hS₂_ge : N₁ ≤ S₂.card := by have h1 : S₁.card ≤ N₂ := hS1_card_le k₀; omega
    have hinv_S₂ : ∀ k ∈ S₂, γ / (112 * (N : ℝ) * M ^ 2) ≤ (T (k + 1))⁻¹ - (T k)⁻¹ := by
      intro k hk; obtain ⟨hk_range, hk_notS1⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hk_range
      have hTk : 0 < T k := hT_pos k (by omega)
      have hTk1 : 0 < T (k + 1) := hT_pos (k + 1) (by omega)
      have hTk1_le : T (k + 1) ≤ T k := hT_anti k (k + 1) (by omega)
      have hEk_ge : T k / (2 * M) ≤ E k := (div_le_iff₀' (by positivity)).mpr (hT_gap k)
      have hquad : (γ / (112 * (N : ℝ) * M ^ 2)) * T k ^ 2 ≤ T k - T (k + 1) := by
        have hsq : (T k / (2 * M)) ^ 2 ≤ E k ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_pos (div_pos hTk (by positivity)),
            abs_of_pos (lt_of_lt_of_le (div_pos hTk (by positivity)) hEk_ge)]; exact hEk_ge)
        have h1 : (γ / (112 * (N : ℝ) * M ^ 2)) * T k ^ 2 =
            (γ / (28 * (N : ℝ))) * (T k / (2 * M)) ^ 2 := by
          have hM0 : M ≠ 0 := hCpos.ne'; have hn0 : (N : ℝ) ≠ 0 := hn_pos.ne'; field_simp; ring
        rw [h1]
        exact (mul_le_mul_of_nonneg_left hsq (div_nonneg hγ.le (by positivity))).trans
          (hT_step_S2 k hk_notS1)
      have hinv_eq : (T (k + 1))⁻¹ - (T k)⁻¹ = (T k - T (k + 1)) / (T k * T (k + 1)) := by
        have h1 : T k ≠ 0 := hTk.ne'; have h2 : T (k + 1) ≠ 0 := hTk1.ne'; field_simp
      rw [hinv_eq]
      calc γ / (112 * (N : ℝ) * M ^ 2)
          = ((γ / (112 * (N : ℝ) * M ^ 2)) * T k ^ 2) / T k ^ 2 := by
            have h1 : T k ≠ 0 := hTk.ne'; field_simp
        _ ≤ (T k - T (k + 1)) / T k ^ 2 := div_le_div_of_nonneg_right hquad (sq_nonneg _)
        _ ≤ (T k - T (k + 1)) / (T k * T (k + 1)) := by
            refine div_le_div_of_nonneg_left (by linarith) (mul_pos hTk hTk1) ?_
            rw [sq]; exact mul_le_mul_of_nonneg_left hTk1_le hTk.le
    have hinv_nonneg : ∀ k < k₀, 0 ≤ (T (k + 1))⁻¹ - (T k)⁻¹ := fun k hk ↦ by
      have hinv := inv_anti₀ (hT_pos (k + 1) (by omega)) (hT_anti k (k + 1) (by omega)); linarith
    have hTk₀_inv_ge : (2 * M * δ)⁻¹ ≤ (T k₀)⁻¹ := by
      have hT0_pos : 0 < T 0 := hT_pos 0 (by omega)
      have h1 : (2 * M * δ)⁻¹ = (56 * (N : ℝ) * M / (γ * δ)) * (γ / (112 * (N : ℝ) * M ^ 2)) := by
        have hM0 : M ≠ 0 := hCpos.ne'; have hn0 : (N : ℝ) ≠ 0 := hn_pos.ne'
        have hγ0 : γ ≠ 0 := hγ.ne'; have hδ0 : δ ≠ 0 := hδ.ne'; field_simp; ring
      have h2 : (2 * M * δ)⁻¹ ≤ (S₂.card : ℝ) * (γ / (112 * (N : ℝ) * M ^ 2)) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.mpr hS₂_ge))
          (by positivity)
      have h3 : (S₂.card : ℝ) * (γ / (112 * (N : ℝ) * M ^ 2)) ≤ (T k₀)⁻¹ - (T 0)⁻¹ := by
        calc _ = ∑ _k ∈ S₂, (γ / (112 * (N : ℝ) * M ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ S₂, ((T (k + 1))⁻¹ - (T k)⁻¹) := Finset.sum_le_sum hinv_S₂
          _ ≤ ∑ k ∈ Finset.range k₀, ((T (k + 1))⁻¹ - (T k)⁻¹) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun k hk _ ↦ hinv_nonneg k (Finset.mem_range.mp hk)
          _ = (T k₀)⁻¹ - (T 0)⁻¹ := by
              have h := tele_sub (fun k ↦ -(T k)⁻¹) k₀
              simpa only [sub_neg_eq_add, neg_add_eq_sub] using h
      linarith [inv_pos.mpr hT0_pos]
    have hTk₀_le : T k₀ ≤ 2 * M * δ :=
      (inv_le_inv₀ (by positivity) (hT_pos k₀ hk₀_lt_B)).mp hTk₀_inv_ge
    let R := Finset.Ico k₀ B
    let R₁ := R.filter inS1
    let R₂ := R.filter (fun k ↦ ¬inS1 k)
    have hR_split : R₁.card + R₂.card = R.card := card_filter_add_card_filter_not R inS1
    have hR_card : R.card = N₁ + N₂ := by simp only [R, Nat.card_Ico, B, k₀]; omega
    have hR₁_sub : R₁ ⊆ (Finset.range B).filter inS1 := fun k hk ↦ by
      obtain ⟨hkR, hkS1⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hkR).2, hkS1⟩
    have hR₂_ge : N₁ ≤ R₂.card := by
      have h1 : R₁.card ≤ N₂ := (Finset.card_le_card hR₁_sub).trans (hS1_card_le B); omega
    have hR₂_ne : R₂.Nonempty := Finset.card_pos.mp (by omega)
    have htele_R : ∑ k ∈ Finset.Ico k₀ B, (T k - T (k + 1)) = T k₀ - T B := by
      have hsplit := Finset.sum_Ico_consecutive (fun k ↦ T k - T (k + 1))
        (Nat.zero_le k₀) hk₀_lt_B.le
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, tele_sub T k₀, tele_sub T B] at hsplit
      linarith
    have hstep_R₂ : ∀ k ∈ R₂, (γ / (28 * (N : ℝ))) * δ ^ 2 < T k - T (k + 1) := by
      intro k hk; obtain ⟨hkR, hk_notS1⟩ := Finset.mem_filter.mp hk
      have hkB : k < B := (Finset.mem_Ico.mp hkR).2
      have hsq : δ ^ 2 < E k ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hδ, abs_of_pos (lt_trans hδ (hE_gt k hkB))]; exact hE_gt k hkB)
      exact (mul_lt_mul_of_pos_left hsq (div_pos hγ (by positivity))).trans_le
        (hT_step_S2 k hk_notS1)
    have hTk₀_gt : 2 * M * δ < T k₀ - T B := by
      have h1 : 2 * M * δ = (56 * (N : ℝ) * M / (γ * δ)) * ((γ / (28 * (N : ℝ))) * δ ^ 2) := by
        have hγ0 : γ ≠ 0 := hγ.ne'; have hδ0 : δ ≠ 0 := hδ.ne'; field_simp; ring
      have h2 : 2 * M * δ ≤ (R₂.card : ℝ) * ((γ / (28 * (N : ℝ))) * δ ^ 2) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.mpr hR₂_ge))
          (by positivity)
      have h3 : (R₂.card : ℝ) * ((γ / (28 * (N : ℝ))) * δ ^ 2) < T k₀ - T B := by
        calc _ = ∑ _k ∈ R₂, ((γ / (28 * (N : ℝ))) * δ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ k ∈ R₂, (T k - T (k + 1)) := Finset.sum_lt_sum_of_nonempty hR₂_ne hstep_R₂
          _ ≤ ∑ k ∈ R, (T k - T (k + 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun k _ _ ↦ hT_step_nonneg k
          _ = T k₀ - T B := htele_R
      linarith
    linarith [hT_nonneg B]

/-- Iteration complexity bound for the vanilla Greenkhorn algorithm (Theorem 3.8): with
initialization `(u_0, v_0) = (a, b)`:
- if `‖C‖_∞ = 0`, `marginalError P_0 a b = 0 ≤ δ`;
- if `0 < ‖C‖_∞`, there exists `k < 2 ⌈56 n ‖C‖_∞ / (γ δ)⌉ + 2 ⌈4 n ‖C‖_∞ / γ⌉` such that
  `marginalError P_k a b ≤ δ`. -/
theorem greenkhorn_iteration_bound {n : ℕ} [NeZero n] (_hn : 1 ≤ n)
    {a b : Fin n → ℝ} (ha : IsPosProbVec a) (hb : IsPosProbVec b)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    (linftyNormMat C = 0 →
        marginalError (greenkhornPlanAt (gibbsKernel C γ) a b 0) a b = 0) ∧
    (0 < linftyNormMat C →
        ∃ k < 2 * Nat.ceil (56 * (n : ℝ) * linftyNormMat C / (γ * δ)) +
              2 * Nat.ceil (4 * (n : ℝ) * linftyNormMat C / γ),
          marginalError (greenkhornPlanAt (gibbsKernel C γ) a b k) a b ≤ δ) := by
  let K := gibbsKernel C γ
  have hcard : Fintype.card (Fin n) ≤ n := (Fintype.card_fin n).le
  have hseq := greenkhornSeq_iteration_bound hcard hcard ha hb hC hγ hδ (greenkhornUV K a b)
    (greenkhornUV_zero K a b) fun k ↦ by
      let P := diagScalingMat K (greenkhornUV K a b k).1 (greenkhornUV K a b k).2
      refine ⟨greenkhornRowIdx a P, greenkhornColIdx b P,
        fun i ↦ greenkhornRowIdx_spec a P i, fun j ↦ greenkhornColIdx_spec b P j, ?_⟩
      exact (greenkhornUV_succ K a b k).trans
        (greenkhornStep_eq_greedy K a b (greenkhornUV K a b k))
  have hplan_eq : ∀ k, diagScalingMat K (greenkhornUV K a b k).1 (greenkhornUV K a b k).2 =
      greenkhornPlanAt K a b k := fun k ↦
    Matrix.ext fun i j ↦ by simp [diagScalingMat_apply, greenkhornPlanAt_apply]
  dsimp only [K] at hseq hplan_eq
  refine ⟨fun h0 ↦ ?_, fun hpos ↦ ?_⟩
  · rw [← hplan_eq 0]; exact hseq.1 h0
  · obtain ⟨k, hk, herr⟩ := hseq.2 hpos
    exact ⟨k, hk, by rw [← hplan_eq k]; exact herr⟩

/-- End-to-end `ε`-accuracy complexity of the vanilla Greenkhorn algorithm (Theorem 3.8): with
`γ = ε / (6 log n)` and `δ = min(1, ε / (8 ‖C‖_∞))`, within
`k < 2 max(⌈2688 ‖C‖_∞^2 n log n / ε^2⌉, ⌈336 ‖C‖_∞ n log n / ε⌉) + 2 ⌈24 ‖C‖_∞ n log n / ε⌉`
iterations (and `O(max(‖C‖_∞^2 n^2 log n / ε^2, ‖C‖_∞ n^2 log n / ε))` arithmetic operations),
`roundMatrix P_k a b` is an `ε`-optimal transport plan. -/
theorem greenkhorn_eps_complexity {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {a b : Fin n → ℝ} (ha : IsPosProbVec a) (hb : IsPosProbVec b)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j) (hCpos : 0 < linftyNormMat C)
    {Pstar : Matrix (Fin n) (Fin n) ℝ} (hPstar : IsKantorovichOptimal C a b Pstar)
    {ε γ δ : ℝ} (hε : 0 < ε)
    (hγ_eq : γ = ε / (6 * Real.log n))
    (hδ_eq : δ = min 1 (ε / (8 * linftyNormMat C))) :
    let M := linftyNormMat C
    let iterBound :=
      2 * max (Nat.ceil (2688 * M ^ 2 * (n : ℝ) * Real.log n / ε ^ 2))
            (Nat.ceil (336 * M * (n : ℝ) * Real.log n / ε)) +
        2 * Nat.ceil (24 * M * (n : ℝ) * Real.log n / ε)
    ∃ k < iterBound,
      IsTransportPlan a b (roundMatrix (greenkhornPlanAt (gibbsKernel C γ) a b k) a b) ∧
      matInner C (roundMatrix (greenkhornPlanAt (gibbsKernel C γ) a b k) a b) ≤
        matInner C Pstar + ε ∧
      k * n ≤ iterBound * n := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  have hδ_pos : 0 < δ := by rw [hδ_eq]; exact lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨_, hiter⟩ := greenkhorn_iteration_bound (by omega : 1 ≤ n) ha hb hC hγ_pos hδ_pos
  obtain ⟨k, hk_lt, hk_err⟩ := hiter hCpos
  let M : ℝ := linftyNormMat C
  have hM0 : M ≠ 0 := hCpos.ne'; have hlog0 : Real.log n ≠ 0 := hlog_pos.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  have hterm2_eq : 4 * (n : ℝ) * M / γ = 24 * M * (n : ℝ) * Real.log n / ε := by
    rw [hγ_eq]; field_simp; ring
  have hterm1_eq : 56 * (n : ℝ) * M / (γ * δ) =
      max (2688 * M ^ 2 * (n : ℝ) * Real.log n / ε ^ 2)
        (336 * M * (n : ℝ) * Real.log n / ε) := by
    have hnum_nonneg : 0 ≤ 56 * (n : ℝ) * M / γ := by positivity
    have hdiv_min : 56 * (n : ℝ) * M / (γ * δ) =
        max (56 * (n : ℝ) * M / (γ * (ε / (8 * M)))) (56 * (n : ℝ) * M / (γ * 1)) := by
      have h1 : 56 * (n : ℝ) * M / (γ * δ) = (56 * (n : ℝ) * M / γ) / δ := by ring
      rw [h1, hδ_eq, div_min_eq_max hnum_nonneg zero_lt_one (by positivity), max_comm]
      congr 1 <;> ring
    rw [hdiv_min]; congr 1 <;> · rw [hγ_eq]; field_simp; ring
  have hbound_eq :
      2 * Nat.ceil (56 * (n : ℝ) * M / (γ * δ)) + 2 * Nat.ceil (4 * (n : ℝ) * M / γ) =
      2 * max (Nat.ceil (2688 * M ^ 2 * (n : ℝ) * Real.log n / ε ^ 2))
            (Nat.ceil (336 * M * (n : ℝ) * Real.log n / ε)) +
        2 * Nat.ceil (24 * M * (n : ℝ) * Real.log n / ε) := by
    rw [hterm1_eq, hterm2_eq, ceil_max_eq]
  have hk_lt' : k < 2 * max (Nat.ceil (2688 * M ^ 2 * (n : ℝ) * Real.log n / ε ^ 2))
      (Nat.ceil (336 * M * (n : ℝ) * Real.log n / ε)) +
    2 * Nat.ceil (24 * M * (n : ℝ) * Real.log n / ε) := hbound_eq ▸ hk_lt
  obtain ⟨ha_pos, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, hb_sum⟩ := (isPosProbVec_iff b).1 hb
  obtain ⟨hu_k, hv_k⟩ := greenkhornUV_pos (gibbsKernel_pos C γ) ha_pos hb_pos k
  let K := gibbsKernel C γ
  let Pk := greenkhornPlanAt K a b k
  have hPk_diag :
      diagScalingMat (gibbsKernel C γ) (greenkhornUV K a b k).1 (greenkhornUV K a b k).2 = Pk := by
    ext i j; simp [Pk, K, diagScalingMat_apply, greenkhornPlanAt_apply]
  have hB_err : marginalError
      (diagScalingMat (gibbsKernel C γ) (greenkhornUV K a b k).1 (greenkhornUV K a b k).2) a b ≤
      δ := by rw [hPk_diag]; exact hk_err
  have hplan := roundMatrix_isTransportPlan (fun i ↦ (ha_pos i).le) (fun j ↦ (hb_pos j).le)
    (ha_sum.trans hb_sum.symm) (P := Pk) fun i j ↦ by
      simp only [Pk, greenkhornPlanAt_apply]
      exact (mul_pos (mul_pos (hu_k i) (gibbsKernel_pos C γ i j)) (hv_k j)).le
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hcost := greenkhorn_eps_accuracy_params ha hb C hPstar hu_k hv_k
    (by omega : 2 ≤ Fintype.card (Fin n)) hε hCpos (by simpa [hcard] using hγ_eq) hδ_eq hB_err
  rw [hPk_diag] at hcost
  exact ⟨k, hk_lt', hplan, hcost, Nat.mul_le_mul_right _ hk_lt'.le⟩

end GreenkhornIterationComplexity

end Papers.arxiv_2305_14939
