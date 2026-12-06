module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borzoo Rassouli, Deniz Gündüz,
   "Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy", arXiv:2301.11754
   (v1), https://arxiv.org/abs/2301.11754. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11754.FullObservationCurvature

/-!
# Non-Strict Concavity Witness and Canonical Channel Evaluations

Counterexample to strict concavity of $g_\epsilon(X, Y)$ and $G_\epsilon(X, Y)$ on
$[0, I(X; Y)]$ (`Remark 1`, `Footnote 3`), closed-form evaluations, channel maximizer, and prior
minimizer for binary asymmetric and binary symmetric channels (`Example 3`), exact forward and
reversed evaluations on the binary erasure channel (`Example 3`), and general $M$-ary erasure
channel evaluations (`Example 3`, `Footnote 8`) for `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.idBoolJoint`,
  `Papers.arxiv_2301_11754.tradeoff_idBoolJoint_eq`,
  `Papers.arxiv_2301_11754.not_strictConcaveOn_publicTradeoff_idBoolJoint`,
  `Papers.arxiv_2301_11754.not_strictConcaveOn_fullTradeoff_idBoolJoint`: uniform noiseless
  binary source witnessing affine trade-off curves $g_\epsilon = G_\epsilon = \epsilon$ on $[0, 1]$
  and refuting strict concavity.
- `Papers.arxiv_2301_11754.bacJoint`, `Papers.arxiv_2301_11754.fullTradeoff_zero_bac`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_bac_le_one`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_bac_half`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_bac_of_add_eq_one`,
  `Papers.arxiv_2301_11754.bacMinPrior`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_bac_min_prior`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_bsc_ge`: binary asymmetric channel
  $\mathrm{BAC}(\alpha, \beta)$ closed-form $G_0$, channel maximizer $(\alpha^*, \beta^*) =
  (1/2, 1/2)$, closed-form prior minimizer $p^*$, and $\mathrm{BSC}(\alpha)$ uniform bound
  $G_0 \ge 2 \min\{\alpha, 1 - \alpha\}$.
- `Papers.arxiv_2301_11754.becJoint`, `Papers.arxiv_2301_11754.fullTradeoff_zero_bec`,
  `Papers.arxiv_2301_11754.publicTradeoff_zero_bec`,
  `Papers.arxiv_2301_11754.publicTradeoff_zero_bec_rev`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_bec_rev`: exact forward and reversed evaluations on
  $\mathrm{BEC}(e)$.
- `Papers.arxiv_2301_11754.mecKernel`, `Papers.arxiv_2301_11754.mecJoint`,
  `Papers.arxiv_2301_11754.mecPosterior`, `Papers.arxiv_2301_11754.mecRevChannel`,
  `Papers.arxiv_2301_11754.condEntropy2_mecJoint`,
  `Papers.arxiv_2301_11754.publicTradeoff_zero_mec`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_mec`,
  `Papers.arxiv_2301_11754.publicTradeoff_zero_mec_rev`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_mec_rev`,
  `Papers.arxiv_2301_11754.mecRevChannel_optimal`: general finite-alphabet erasure channel
  identities $g_0(X, Y) = G_0(X, Y) = H(Y \mid X) = H_b(e)$, $g_0(Y, X) = 0$ for $e < 1$, and
  $G_0(Y, X) = H(X) - \sum_x p_X(x) H((1 - e) p_X + e \delta_x)$.

## Source correspondence

- Section II (`Remark 1`, `Footnote 3`): `idBoolJoint`,
  `mutualInfo2_idBoolJoint`, `tradeoff_idBoolJoint_eq`,
  `not_strictConcaveOn_publicTradeoff_idBoolJoint`,
  `not_strictConcaveOn_fullTradeoff_idBoolJoint`.
- Section III (`Example 3`): `bacJoint`, `fullTradeoff_zero_bac`, `fullTradeoff_zero_bac_le_one`,
  `fullTradeoff_zero_bac_half`, `fullTradeoff_zero_bac_of_add_eq_one`, `bacMinPrior`,
  `fullTradeoff_zero_bac_min_prior`, `fullTradeoff_zero_bsc_ge`, `becJoint`,
  `fullTradeoff_zero_bec`, `publicTradeoff_zero_bec`, `publicTradeoff_zero_bec_rev`,
  `fullTradeoff_zero_bec_rev`.
- Section III (`Example 3`, `Footnote 8`): `mecKernel`, `mecJoint`, `mecPosterior`,
  `mecRevChannel`, `condEntropy2_mecJoint`, `publicTradeoff_zero_mec`, `fullTradeoff_zero_mec`,
  `publicTradeoff_zero_mec_rev`, `fullTradeoff_zero_mec_rev`, `mecRevChannel_optimal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

variable {X Y U : Type*}

/-! ### Non-Strict Concavity Witness for $g_\epsilon$ and $G_\epsilon$ (`Remark 1`, `Footnote 3`) -/

section NonStrictConcavityWitness

/-- Joint distribution on `Bool × Bool` with $X = Y$ uniformly distributed on `Bool`. -/
@[nolint defsWithUnderscore]
def idBoolJoint : PMF (Bool × Bool) :=
  pmfOfReal (fun z : Bool × Bool ↦ if z.1 = z.2 then 2⁻¹ else 0)
    (fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> norm_num)
    (by rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; norm_num)

private lemma entropy2_jointSnd_idBoolJoint : entropy2 (jointSnd idBoolJoint) = 1 := by
  rw [entropy2_bool, show pmfReal (jointSnd idBoolJoint) true = 2⁻¹ by
    rw [pmfReal_jointSnd, Fintype.sum_bool]; simp [idBoolJoint], binEntropy2_half]

/-- Mutual information of `idBoolJoint` equals $1$ bit. -/
theorem mutualInfo2_idBoolJoint : mutualInfo2 idBoolJoint = 1 := by
  have hfst : entropy2 (jointFst idBoolJoint) = 1 := by
    rw [entropy2_bool, show pmfReal (jointFst idBoolJoint) true = 2⁻¹ by
      rw [pmfReal_jointFst, Fintype.sum_bool]; simp [idBoolJoint], binEntropy2_half]
  have htot : entropy2 idBoolJoint = 1 := by
    rw [entropy2_def, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [idBoolJoint, pmfReal_pmfOfReal, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      Real.negMulLog_zero, add_zero, zero_add]
    have hbin := binEntropy2_eq_negMulLog 2⁻¹
    rw [binEntropy2_half, show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by norm_num] at hbin
    exact hbin.symm
  rw [mutualInfo2_def, hfst, entropy2_jointSnd_idBoolJoint, htot]; norm_num

/-- On `idBoolJoint`, both trade-off curves satisfy $g_\epsilon = G_\epsilon = \epsilon$ for all
$\epsilon \in [0, 1]$. -/
theorem tradeoff_idBoolJoint_eq {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    publicTradeoff idBoolJoint ε = ε ∧ fullTradeoff idBoolJoint ε = ε := by
  have hce0 : condEntropy2 (idBoolJoint.map Prod.swap) = 0 := by
    have hmi := mutualInfo2_eq_snd_sub_condEntropy_swap idBoolJoint
    rw [mutualInfo2_idBoolJoint, entropy2_jointSnd_idBoolJoint] at hmi; linarith
  have hup_full : fullTradeoff idBoolJoint ε ≤ ε := by
    have hle := fullTradeoff_le_add_condEntropy idBoolJoint hε.1
    rwa [hce0, add_zero] at hle
  have hlow_pub : ε ≤ publicTradeoff idBoolJoint ε := by
    have hline := line_le_publicTradeoff idBoolJoint hε.1 hε.2
    rw [mutualInfo2_idBoolJoint, mul_one, entropy2_jointSnd_idBoolJoint, mul_one] at hline
    linarith [mul_nonneg (sub_nonneg.mpr hε.2) (publicTradeoff_nonneg idBoolJoint 0)]
  have hp_le_f := publicTradeoff_le_fullTradeoff idBoolJoint ε
  exact ⟨le_antisymm (hp_le_f.trans hup_full) hlow_pub,
    le_antisymm hup_full (hlow_pub.trans hp_le_f)⟩

private lemma not_strictConcaveOn_of_eq_id {f : ℝ → ℝ} (hf : ∀ ε ∈ Set.Icc (0 : ℝ) 1, f ε = ε) :
    ¬ StrictConcaveOn ℝ (Set.Icc 0 1) f := fun hsc ↦ by
  have hlt := hsc.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) zero_ne_one
    (show (0 : ℝ) < 2⁻¹ by norm_num) (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hlt
  rw [hf 0 ⟨le_rfl, zero_le_one⟩, hf 1 ⟨zero_le_one, le_rfl⟩,
    hf 2⁻¹ ⟨by norm_num, by norm_num⟩] at hlt
  norm_num at hlt

/-- `publicTradeoff idBoolJoint` is not strictly concave on $[0, I(X; Y)]$. -/
theorem not_strictConcaveOn_publicTradeoff_idBoolJoint :
    ¬ StrictConcaveOn ℝ (Set.Icc 0 (mutualInfo2 idBoolJoint)) (publicTradeoff idBoolJoint) := by
  rw [mutualInfo2_idBoolJoint]
  exact not_strictConcaveOn_of_eq_id fun _ hε ↦ (tradeoff_idBoolJoint_eq hε).1

/-- `fullTradeoff idBoolJoint` is not strictly concave on $[0, I(X; Y)]$. -/
theorem not_strictConcaveOn_fullTradeoff_idBoolJoint :
    ¬ StrictConcaveOn ℝ (Set.Icc 0 (mutualInfo2 idBoolJoint)) (fullTradeoff idBoolJoint) := by
  rw [mutualInfo2_idBoolJoint]
  exact not_strictConcaveOn_of_eq_id fun _ hε ↦ (tradeoff_idBoolJoint_eq hε).2

end NonStrictConcavityWitness

/-! ### Binary Asymmetric and Binary Symmetric Channels (`Example 3`) -/

section BinaryAsymmetricAndSymmetric

private def bacWeight (p α β : ℝ) : Fin 2 × Fin 2 → ℝ
  | (0, 0) => p * (1 - α)
  | (0, 1) => p * α
  | (1, 0) => (1 - p) * β
  | (1, 1) => (1 - p) * (1 - β)

/-- Joint distribution of a binary asymmetric channel $\mathrm{BAC}(\alpha, \beta)$ with input
prior $p_X(0) = p$ and crossover probabilities $\alpha = p(y_2 \mid x_1)$ and
$\beta = p(y_1 \mid x_2)$. -/
@[nolint defsWithUnderscore]
def bacJoint (p α β : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : PMF (Fin 2 × Fin 2) :=
  pmfOfReal (bacWeight p α β)
    (fun ⟨x, y⟩ ↦ by fin_cases x <;> fin_cases y <;> dsimp [bacWeight] <;> positivity)
    (by rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp [bacWeight]; ring)

private lemma fin2_inf'_eq_min (g : Fin 2 → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty g) = min (g 0) (g 1) :=
  le_antisymm (le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1)))
    (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ by
      fin_cases x <;> [exact min_le_left _ _; exact min_le_right _ _])

/-- Exact zero-leakage full-observation trade-off for the binary asymmetric channel
$\mathrm{BAC}(\alpha, \beta)$:
$$G_0(X, Y) = H_b\bigl(p(1 - \alpha) + (1 - p)\beta\bigr) - |\alpha - (1 - \beta)| H_b(p).$$ -/
theorem fullTradeoff_zero_bac {p α β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    fullTradeoff (bacJoint p α β hp0 hp1 hα0 hα1 hβ0 hβ1) 0 =
      binEntropy2 (p * (1 - α) + (1 - p) * β) - |α - (1 - β)| * binEntropy2 p := by
  let pXY := bacJoint p α β hp0 hp1 hα0 hα1 hβ0 hβ1
  have hpXY : ∀ x y, pmfReal pXY (x, y) = bacWeight p α β (x, y) :=
    fun x y ↦ pmfReal_pmfOfReal _ _ _ (x, y)
  have hfst0 : pmfReal (jointFst pXY) 0 = p := by
    rw [pmfReal_jointFst, Fin.sum_univ_two, hpXY 0 0, hpXY 0 1]; dsimp [bacWeight]; ring
  have hfst1 : pmfReal (jointFst pXY) 1 = 1 - p := by
    rw [pmfReal_jointFst, Fin.sum_univ_two, hpXY 1 0, hpXY 1 1]; dsimp [bacWeight]; ring
  have hsnd0 : pmfReal (jointSnd pXY) 0 = p * (1 - α) + (1 - p) * β := by
    rw [pmfReal_jointSnd, Fin.sum_univ_two, hpXY 0 0, hpXY 1 0]; rfl
  rw [fullTradeoff_zero_eq_of_card_two (by decide) pXY, entropy2_fin2, hsnd0, entropy2_fin2, hfst0]
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · rcases eq_or_lt_of_le hp1 with rfl | hp_lt
    · simp
    · rw [Fin.sum_univ_two, fin2_inf'_eq_min, fin2_inf'_eq_min,
        show condProbYX pXY 0 0 = 1 - α by
          rw [condProbYX_apply, hpXY 0 0, hfst0, bacWeight, mul_div_cancel_left₀ _ hp_pos.ne'],
        show condProbYX pXY 0 1 = β by
          rw [condProbYX_apply, hpXY 1 0, hfst1, bacWeight,
            mul_div_cancel_left₀ _ (sub_pos.mpr hp_lt).ne'],
        show condProbYX pXY 1 0 = α by
          rw [condProbYX_apply, hpXY 0 1, hfst0, bacWeight, mul_div_cancel_left₀ _ hp_pos.ne'],
        show condProbYX pXY 1 1 = 1 - β by
          rw [condProbYX_apply, hpXY 1 1, hfst1, bacWeight,
            mul_div_cancel_left₀ _ (sub_pos.mpr hp_lt).ne'],
        show 1 - (min (1 - α) β + min α (1 - β)) = |α - (1 - β)| by
          rcases le_total α (1 - β) with hle | hle
          · rw [min_eq_right (by linarith), min_eq_left hle, abs_of_nonpos (by linarith)]; ring
          · rw [min_eq_left (by linarith), min_eq_right hle, abs_of_nonneg (by linarith)]; ring]

/-- Upper bound $G_0(X, Y) \le 1$ bit for every binary asymmetric channel
$\mathrm{BAC}(\alpha, \beta)$ and input prior $p \in [0, 1]$. -/
theorem fullTradeoff_zero_bac_le_one {p α β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    fullTradeoff (bacJoint p α β hp0 hp1 hα0 hα1 hβ0 hβ1) 0 ≤ 1 := by
  rw [fullTradeoff_zero_bac]
  linarith [binEntropy2_le_one (p * (1 - α) + (1 - p) * β),
    mul_nonneg (abs_nonneg (α - (1 - β))) (binEntropy2_nonneg hp0 hp1)]

/-- At crossover probabilities $(\alpha^*, \beta^*) = (1/2, 1/2)$, $X$ and $Y$ are independent,
$H(Y) = 1$, and $G_0(X, Y) = 1$ attains the global maximum over $(\alpha, \beta) \in [0, 1]^2$
for every prior $p \in [0, 1]$. -/
theorem fullTradeoff_zero_bac_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mutualInfo2 (bacJoint p 2⁻¹ 2⁻¹ hp0 hp1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) = 0 ∧
    entropy2 (jointSnd (bacJoint p 2⁻¹ 2⁻¹ hp0 hp1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))) = 1 ∧
    fullTradeoff (bacJoint p 2⁻¹ 2⁻¹ hp0 hp1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) 0 = 1 := by
  let pXY := bacJoint p 2⁻¹ 2⁻¹ hp0 hp1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsnd0 : pmfReal (jointSnd pXY) 0 = 2⁻¹ := by
    rw [pmfReal_jointSnd, Fin.sum_univ_two]; simp [pXY, bacJoint, bacWeight]; ring
  have hsnd1 : pmfReal (jointSnd pXY) 1 = 2⁻¹ := by
    rw [pmfReal_jointSnd, Fin.sum_univ_two]; simp [pXY, bacJoint, bacWeight]; ring
  have hfst0 : pmfReal (jointFst pXY) 0 = p := by
    rw [pmfReal_jointFst, Fin.sum_univ_two]; simp [pXY, bacJoint, bacWeight]; ring
  have hfst1 : pmfReal (jointFst pXY) 1 = 1 - p := by
    rw [pmfReal_jointFst, Fin.sum_univ_two]; simp [pXY, bacJoint, bacWeight]; ring
  refine ⟨?_, by rw [entropy2_fin2, hsnd0, binEntropy2_half], ?_⟩
  · rw [mutualInfo2_eq_zero_iff]
    intro x y; fin_cases x <;> fin_cases y <;> dsimp
    · rw [hfst0, hsnd0]; dsimp only [pXY, bacJoint]; rw [pmfReal_pmfOfReal]; dsimp [bacWeight]; ring
    · rw [hfst0, hsnd1]; dsimp only [pXY, bacJoint]; rw [pmfReal_pmfOfReal]; dsimp [bacWeight]
    · rw [hfst1, hsnd0]; dsimp only [pXY, bacJoint]; rw [pmfReal_pmfOfReal]; dsimp [bacWeight]
    · rw [hfst1, hsnd1]; dsimp only [pXY, bacJoint]; rw [pmfReal_pmfOfReal]; dsimp [bacWeight]; ring
  · rw [fullTradeoff_zero_bac, show p * (1 - 2⁻¹) + (1 - p) * 2⁻¹ = (2⁻¹ : ℝ) by ring,
      show (2⁻¹ : ℝ) - (1 - 2⁻¹) = 0 by norm_num, abs_zero, zero_mul, sub_zero, binEntropy2_half]

/-- When $\alpha + \beta = 1$ ($\alpha = 1 - \beta$), $G_0(X, Y) = H_b(\beta) = H_b(\alpha)$ is
independent of the input prior $p \in [0, 1]$. -/
theorem fullTradeoff_zero_bac_of_add_eq_one {p α β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hab : α + β = 1) :
    fullTradeoff (bacJoint p α β hp0 hp1 hα0 hα1 hβ0 hβ1) 0 = binEntropy2 β ∧
      binEntropy2 β = binEntropy2 α := by
  have hα_eq : α = 1 - β := by linarith
  exact ⟨by rw [fullTradeoff_zero_bac, show p * (1 - α) + (1 - p) * β = β by rw [hα_eq]; ring,
    show α - (1 - β) = 0 by linarith, abs_zero, zero_mul, sub_zero],
    by rw [hα_eq, binEntropy2_one_sub]⟩

/-- Closed-form input prior $p^* \in [0, 1]$ minimizing $G_0(X, Y)$ for the binary asymmetric
channel $\mathrm{BAC}(\alpha, \beta)$:
$$p^* = \frac{\beta}{\alpha + \beta} \mathbf{1}_{\{0 < \alpha + \beta < 1\}} +
\frac{1 - \beta}{(1 - \alpha) + (1 - \beta)} \mathbf{1}_{\{1 < \alpha + \beta < 2\}} +
\frac{1}{2} \mathbf{1}_{\{\alpha + \beta \in \{0, 1, 2\}\}}.$$ -/
@[nolint defsWithUnderscore]
def bacMinPrior (α β : ℝ) : ℝ :=
  if 0 < α + β ∧ α + β < 1 then β / (α + β)
  else if 1 < α + β ∧ α + β < 2 then (1 - β) / ((1 - α) + (1 - β))
  else 2⁻¹

/-- Closed-form evaluation `bacMinPrior α β = β / (α + β)` when $0 < \alpha + \beta < 1$. -/
lemma bacMinPrior_of_add_lt_one {α β : ℝ} (hpos : 0 < α + β) (hlt : α + β < 1) :
    bacMinPrior α β = β / (α + β) :=
  ite_eq_left ⟨hpos, hlt⟩

/-- Closed-form evaluation `bacMinPrior α β = (1 - β) / ((1 - α) + (1 - β))` when
$1 < \alpha + \beta < 2$. -/
lemma bacMinPrior_of_one_lt_add {α β : ℝ} (hgt : 1 < α + β) (hlt : α + β < 2) :
    bacMinPrior α β = (1 - β) / ((1 - α) + (1 - β)) := by
  rw [bacMinPrior, ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨hgt, hlt⟩]

/-- Nonnegativity $0 \le \mathrm{bacMinPrior}(\alpha, \beta)$ for $\beta \in [0, 1]$. -/
lemma bacMinPrior_nonneg {α β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : 0 ≤ bacMinPrior α β := by
  dsimp only [bacMinPrior]; split_ifs with h1 h2
  · exact div_nonneg hβ0 h1.1.le
  · exact div_nonneg (sub_nonneg.mpr hβ1) (by linarith [h2.2])
  · norm_num

/-- Upper bound $\mathrm{bacMinPrior}(\alpha, \beta) \le 1$ for $\alpha \in [0, 1]$. -/
lemma bacMinPrior_le_one {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : bacMinPrior α β ≤ 1 := by
  dsimp only [bacMinPrior]; split_ifs with h1 h2
  · exact (div_le_one h1.1).mpr (by linarith)
  · exact (div_le_one (by linarith [h2.2])).mpr (by linarith)
  · norm_num

private lemma bac_jensen_lt_one {p α β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hpos : 0 < α + β) (hlt : α + β < 1) :
    let pStar := β / (α + β)
    binEntropy2 (pStar * (1 - α) + (1 - pStar) * β) - |α - (1 - β)| * binEntropy2 pStar ≤
      binEntropy2 (p * (1 - α) + (1 - p) * β) - |α - (1 - β)| * binEntropy2 p := by
  intro pStar
  have hne : α + β ≠ 0 := hpos.ne'
  let c := 1 - (α + β)
  have hconc := concaveOn_binEntropy2.2 ⟨hp0, hp1⟩
    ⟨div_nonneg hβ0 hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    (show 0 ≤ c by dsimp only [c]; linarith) (show 0 ≤ 1 - c by dsimp only [c]; linarith)
    (add_sub_cancel c 1)
  rw [show c • p + (1 - c) • pStar = p * (1 - α) + (1 - p) * β by
    simp only [smul_eq_mul, c, pStar]; field_simp [hne]; ring] at hconc
  simp only [smul_eq_mul] at hconc
  rw [show pStar * (1 - α) + (1 - pStar) * β = pStar by dsimp only [pStar]; field_simp [hne]; ring,
    show |α - (1 - β)| = c by rw [abs_of_nonpos (by linarith)]; dsimp only [c]; ring]
  linarith

/-- Closed-form prior `bacMinPrior α β` minimizes the zero-leakage full-observation trade-off
$G_0(X, Y)$ of $\mathrm{BAC}(\alpha, \beta)$ over all input priors $p \in [0, 1]$. -/
theorem fullTradeoff_zero_bac_min_prior {p α β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    fullTradeoff (bacJoint (bacMinPrior α β) α β
      (bacMinPrior_nonneg hβ0 hβ1) (bacMinPrior_le_one hα0 hα1)
      hα0 hα1 hβ0 hβ1) 0 ≤
      fullTradeoff (bacJoint p α β hp0 hp1 hα0 hα1 hβ0 hβ1) 0 := by
  rw [fullTradeoff_zero_bac, fullTradeoff_zero_bac]
  by_cases h1 : 0 < α + β ∧ α + β < 1
  · rw [bacMinPrior_of_add_lt_one h1.1 h1.2]
    exact bac_jensen_lt_one hp0 hp1 hα0 hβ0 h1.1 h1.2
  · by_cases h2 : 1 < α + β ∧ α + β < 2
    · rw [bacMinPrior_of_one_lt_add h2.1 h2.2]
      have hj := bac_jensen_lt_one hp0 hp1 (sub_nonneg.mpr hα1) (sub_nonneg.mpr hβ1)
        (by linarith [h2.2]) (by linarith [h2.1])
      dsimp only at hj
      have hsym_q : ∀ q : ℝ, binEntropy2 (q * (1 - (1 - α)) + (1 - q) * (1 - β)) =
          binEntropy2 (q * (1 - α) + (1 - q) * β) := fun q ↦ by
        rw [← binEntropy2_one_sub (q * (1 - α) + (1 - q) * β)]; congr 1; ring
      rwa [hsym_q, hsym_q,
        show |(1 - α) - (1 - (1 - β))| = |α - (1 - β)| by
          rw [show (1 - α) - (1 - (1 - β)) = -(α - (1 - β)) by ring, abs_neg]] at hj
    · have htri : α + β = 0 ∨ α + β = 1 ∨ α + β = 2 := by
        rcases eq_or_lt_of_le (add_nonneg hα0 hβ0) with h0 | hpos
        · exact Or.inl h0.symm
        · rcases lt_trichotomy (α + β) 1 with hlt1 | heq1 | hgt1
          · exact False.elim (h1 ⟨hpos, hlt1⟩)
          · exact Or.inr (Or.inl heq1)
          · rcases eq_or_lt_of_le (show α + β ≤ 2 by linarith) with heq2 | hlt2
            · exact Or.inr (Or.inr heq2)
            · exact False.elim (h2 ⟨hgt1, hlt2⟩)
      rcases htri with h0 | heq1 | h2_eq
      · obtain ⟨rfl, rfl⟩ : α = 0 ∧ β = 0 := ⟨by linarith, by linarith⟩; simp
      · have hα_eq : α = 1 - β := by linarith
        have hconst : ∀ q : ℝ, binEntropy2 (q * (1 - α) + (1 - q) * β) -
            |α - (1 - β)| * binEntropy2 q = binEntropy2 β := fun q ↦ by
          rw [show q * (1 - α) + (1 - q) * β = β by rw [hα_eq]; ring,
            show α - (1 - β) = 0 by linarith, abs_zero, zero_mul, sub_zero]
        rw [hconst, hconst]
      · obtain ⟨rfl, rfl⟩ : α = 1 ∧ β = 1 := ⟨by linarith, by linarith⟩
        simp [binEntropy2_one_sub]

/-- Prior-independent lower bound for the binary symmetric channel $\mathrm{BSC}(\alpha)$:
$G_0(X, Y) \ge 2 \min\{\alpha, 1 - \alpha\}$ for all $p, \alpha \in [0, 1]$. -/
theorem fullTradeoff_zero_bsc_ge {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    2 * min α (1 - α) ≤ fullTradeoff (bacJoint p α α hp0 hp1 hα0 hα1 hα0 hα1) 0 := by
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp0
  let pX₁ : PMF (Fin 2) := pmfOfReal (fun x : Fin 2 ↦ if x.1 = 0 then p else 1 - p)
    (fun x ↦ by fin_cases x <;> simp [hp0, h1p0]) (by rw [Fin.sum_univ_two]; simp)
  let pX₂ : PMF (Fin 2) := pmfOfReal (fun x : Fin 2 ↦ if x.1 = 0 then 1 - p else p)
    (fun x ↦ by fin_cases x <;> simp [hp0, h1p0]) (by rw [Fin.sum_univ_two]; simp)
  let pYX : Fin 2 → PMF (Fin 2) := fun x ↦
    pmfOfReal (fun y : Fin 2 ↦ if y.1 = x.1 then 1 - α else α)
      (fun y ↦ by fin_cases x <;> fin_cases y <;> simp [hα0, sub_nonneg.mpr hα1])
      (by fin_cases x <;> rw [Fin.sum_univ_two] <;> simp)
  have hcj1 : channelJoint pX₁ pYX = bacJoint p α α hp0 hp1 hα0 hα1 hα0 hα1 :=
    pmf_ext_real fun ⟨x, y⟩ ↦ by
      rw [pmfReal_channelJoint]; dsimp only [pX₁, pYX, bacJoint]; simp_rw [pmfReal_pmfOfReal]
      fin_cases x <;> fin_cases y <;> simp [bacWeight]
  have hcj2 : channelJoint pX₂ pYX = bacJoint (1 - p) α α h1p0 h1p1 hα0 hα1 hα0 hα1 :=
    pmf_ext_real fun ⟨x, y⟩ ↦ by
      rw [pmfReal_channelJoint]; dsimp only [pX₂, pYX, bacJoint]; simp_rw [pmfReal_pmfOfReal]
      fin_cases x <;> fin_cases y <;> simp [bacWeight]
  have hcjm : channelJoint (pX₁.mix (a := (2⁻¹ : ℝ≥0)) (b := (2⁻¹ : ℝ≥0)) (by norm_num) pX₂) pYX =
      bacJoint (1 / 2) α α (by norm_num) (by norm_num) hα0 hα1 hα0 hα1 :=
    pmf_ext_real fun ⟨x, y⟩ ↦ by
      rw [pmfReal_channelJoint, pmfReal_mix]; dsimp only [pX₁, pX₂, pYX, bacJoint]
      simp_rw [pmfReal_pmfOfReal]; rw [show (↑(2⁻¹ : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
      fin_cases x <;> fin_cases y <;>
        simp only [one_ne_zero, zero_ne_one, ↓reduceIte, bacWeight] <;> ring
  have hconv := fullTradeoff_zero_convex_in_prior pYX
    (a := (2⁻¹ : ℝ≥0)) (b := (2⁻¹ : ℝ≥0)) (by norm_num) pX₁ pX₂
  rw [hcj1, hcj2, hcjm, fullTradeoff_zero_bac, fullTradeoff_zero_bac, fullTradeoff_zero_bac,
    show (1 - p) * (1 - α) + (1 - (1 - p)) * α = 1 - (p * (1 - α) + (1 - p) * α) by ring,
    binEntropy2_one_sub, binEntropy2_one_sub p,
    show binEntropy2 ((1 / 2 : ℝ) * (1 - α) + (1 - 1 / 2) * α) -
      |α - (1 - α)| * binEntropy2 (1 / 2) = 2 * min α (1 - α) by
      rw [show (1 / 2 : ℝ) * (1 - α) + (1 - 1 / 2) * α = 2⁻¹ by ring,
        show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy2_half]
      rcases le_total α (1 - α) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (by linarith)]; ring] at hconv
  rw [fullTradeoff_zero_bac]
  simp only [NNReal.coe_inv, NNReal.coe_ofNat] at hconv
  linarith

end BinaryAsymmetricAndSymmetric

/-! ### Binary Erasure Channel and Reversed BEC (`Example 3`) -/

section BinaryErasureChannel

private def becWeight (p e : ℝ) : Fin 2 × Fin 3 → ℝ
  | (0, 0) => p * e
  | (0, 1) => p * (1 - e)
  | (0, 2) => 0
  | (1, 0) => (1 - p) * e
  | (1, 1) => 0
  | (1, 2) => (1 - p) * (1 - e)

/-- Joint distribution of a binary erasure channel $\mathrm{BEC}(e)$ with input prior
$p_X(0) = p$ and erasure symbol $0 \in \mathrm{Fin}\, 3$. -/
@[nolint defsWithUnderscore]
def becJoint (p e : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    PMF (Fin 2 × Fin 3) :=
  pmfOfReal (becWeight p e)
    (fun ⟨x, y⟩ ↦ by
      fin_cases x <;> fin_cases y <;> dsimp [becWeight] <;> positivity)
    (by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp [becWeight]; ring)

private lemma entropy2_map_inj_local {α β : Type*} [Fintype α] [Fintype β] (p : PMF α)
    {f : α → β} (hf : Function.Injective f) : entropy2 (p.map f) = entropy2 p := by
  classical
  have hval : ∀ a : α, pmfReal (p.map f) (f a) = pmfReal p a := fun a ↦ by
    rw [pmfReal_def, PMF.map_apply, tsum_eq_single a fun a' ha' ↦ ite_eq_right fun h ↦
      ha' (hf h.symm), ite_eq_left rfl, pmfReal_def]
  rw [entropy2_def, entropy2_def]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun b _ hb ↦ by
    have hb0 : pmfReal (p.map f) b = 0 := (pmfReal_eq_zero_iff _ _).2 (by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      exact fun a ↦ ite_eq_right fun h ↦ hb (Finset.mem_image.2 ⟨a, Finset.mem_univ a, h.symm⟩))
    simp [hb0], Finset.sum_image fun a₁ _ a₂ _ h ↦ hf h]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hval a]

private lemma mutualInfo2_publicYU_pure_local [Fintype Y] [Fintype U]
    (pXY : PMF (X × Y)) (f : Y → U) :
    mutualInfo2 (publicYU pXY fun y ↦ PMF.pure (f y)) =
      entropy2 (publicU pXY fun y ↦ PMF.pure (f y)) := by
  classical
  have hmap : publicYU pXY (fun y ↦ PMF.pure (f y)) = (jointSnd pXY).map fun y ↦ (y, f y) :=
    pmf_ext_real fun ⟨y, u⟩ ↦ by
      rw [pmfReal_publicYU]; symm
      rw [pmfReal_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun b _ ↦ by
          split_ifs <;> [exact (jointSnd pXY).apply_ne_top b; simp]),
        Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (fun y' _ hy' ↦ by
          rw [ite_eq_right (fun h ↦ hy' (Prod.mk.inj h).1.symm), ENNReal.toReal_zero])]
      by_cases hu : u = f y
      · subst hu; simp [pmfReal_def]
      · simp [hu, pmfReal_def]
  rw [mutualInfo2_def, jointFst_publicYU, jointSnd_publicYU, hmap,
    entropy2_map_inj_local (jointSnd pXY) (fun _ _ h ↦ (Prod.mk.inj h).1)]
  ring

private lemma condEntropy2_channelJoint_swap {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) :
    condEntropy2 ((channelJoint p q).map Prod.swap) = ∑ a : α, pmfReal p a * entropy2 (q a) := by
  have hswap : (channelJoint p q).map Prod.swap = (channelJoint p q).map (Equiv.prodComm α β) := rfl
  have hsnd_eq : jointSnd ((channelJoint p q).map Prod.swap) = p := by
    rw [jointSnd_map_swap, jointFst_channelJoint]
  rw [condEntropy2_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsnd_a : jointSnd ((channelJoint p q).map Prod.swap) a = p a := by rw [hsnd_eq]
  by_cases ha : jointSnd ((channelJoint p q).map Prod.swap) a = 0
  · rw [dite_eq_right (not_not.mpr ha), (pmfReal_eq_zero_iff _ _).2 (hsnd_a ▸ ha), zero_mul]
  · rw [dite_eq_left ha]
    have hcond : condPMF ((channelJoint p q).map Prod.swap) a ha = q a := pmf_ext_real fun b ↦ by
      rw [pmfReal_condPMF, jointSnd_map_swap, hswap, pmfReal_map_equiv]
      change pmfReal (channelJoint p q) (a, b) / pmfReal (jointFst (channelJoint p q)) a = _
      rw [pmfReal_channelJoint, jointFst_channelJoint,
        mul_div_cancel_left₀ _ ((pmfReal_pos_iff _ _).2 (hsnd_a ▸ ha)).ne']
    rw [hcond, hsnd_eq]

private lemma negMulLog_mul_local {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x * y) = x * Real.negMulLog y + Real.negMulLog x * y := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp
    · rw [Real.negMulLog, Real.negMulLog, Real.negMulLog, Real.log_mul hx_pos.ne' hy_pos.ne']; ring

private lemma bec_achievable_and_upper {p e : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    binEntropy2 e ≤ publicTradeoff (becJoint p e hp0 hp1 he0 he1) 0 ∧
      fullTradeoff (becJoint p e hp0 hp1 he0 he1) 0 ≤ binEntropy2 e := by
  let pXY := becJoint p e hp0 hp1 he0 he1
  have hpXY : ∀ x y, pmfReal pXY (x, y) = becWeight p e (x, y) :=
    fun x y ↦ pmfReal_pmfOfReal _ _ _ (x, y)
  have hfst0 : pmfReal (jointFst pXY) 0 = p := by
    rw [pmfReal_jointFst, Fin.sum_univ_three, hpXY 0 0, hpXY 0 1, hpXY 0 2]; dsimp [becWeight]; ring
  have hfst1 : pmfReal (jointFst pXY) 1 = 1 - p := by
    rw [pmfReal_jointFst, Fin.sum_univ_three, hpXY 1 0, hpXY 1 1, hpXY 1 2]; dsimp [becWeight]; ring
  let f : Fin 3 → Bool := fun y ↦ decide (y = 0)
  let W : Fin 3 → PMF Bool := fun y ↦ PMF.pure (f y)
  have hU_true : pmfReal (publicU pXY W) true = e := by
    rw [pmfReal_publicU, Fin.sum_univ_three, pmfReal_jointSnd, pmfReal_jointSnd, pmfReal_jointSnd,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hpXY 0 0, hpXY 1 0, hpXY 0 1, hpXY 1 1, hpXY 0 2, hpXY 1 2]
    simp [W, f, becWeight, pmfReal_def]; ring
  have hU_false : pmfReal (publicU pXY W) false = 1 - e := by
    have hsum := sum_pmfReal_eq_one (publicU pXY W)
    rw [Fintype.sum_bool, hU_true] at hsum; linarith
  have hXU : mutualInfo2 (publicXU pXY W) = 0 := by
    rw [mutualInfo2_eq_zero_iff, jointFst_publicXU, jointSnd_publicXU]; intro x b
    rw [pmfReal_publicXU, Fin.sum_univ_three]
    fin_cases x <;> cases b <;>
      simp [W, f, hpXY, becWeight, hfst0, hfst1, hU_true, hU_false, pmfReal_def]
  have hlow : binEntropy2 e ≤ publicTradeoff pXY 0 := by
    rw [← show mutualInfo2 (publicYU pXY W) = binEntropy2 e by
      rw [mutualInfo2_publicYU_pure_local pXY f, entropy2_bool, hU_true]]
    exact le_publicTradeoff hXU.le
  have hcond_eq : condEntropy2 (pXY.map Prod.swap) = binEntropy2 e := by
    rw [condEntropy2_def, jointSnd_map_swap,
      show pXY.map Prod.swap = pXY.map (Equiv.prodComm (Fin 2) (Fin 3)) from rfl,
      entropy2_map_equiv, entropy2_fin2, hfst0]
    have hHXY : entropy2 pXY = binEntropy2 e + binEntropy2 p := by
      rw [entropy2_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
        Fin.sum_univ_three, hpXY 0 0, hpXY 0 1, hpXY 0 2, hpXY 1 0, hpXY 1 1, hpXY 1 2]
      dsimp [becWeight]; rw [Real.negMulLog_zero]; simp only [add_zero]
      rw [negMulLog_mul_local hp0 he0, negMulLog_mul_local hp0 (sub_nonneg.mpr he1),
        negMulLog_mul_local (sub_nonneg.mpr hp1) he0,
        negMulLog_mul_local (sub_nonneg.mpr hp1) (sub_nonneg.mpr he1),
        binEntropy2_eq_negMulLog, binEntropy2_eq_negMulLog, ← add_div]
      congr 1; ring
    rw [hHXY]; ring
  have hup := fullTradeoff_le_add_condEntropy pXY le_rfl
  rw [zero_add, hcond_eq] at hup
  exact ⟨hlow, hup⟩

/-- Exact zero-leakage full-observation trade-off for the binary erasure channel
$\mathrm{BEC}(e)$: $G_0(X, Y) = H_b(e)$. -/
theorem fullTradeoff_zero_bec {p e : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    fullTradeoff (becJoint p e hp0 hp1 he0 he1) 0 = binEntropy2 e := by
  obtain ⟨hlow, hup⟩ := bec_achievable_and_upper hp0 hp1 he0 he1
  exact le_antisymm hup ((publicTradeoff_le_fullTradeoff _ _).trans' hlow)

/-- Exact zero-leakage public-observation trade-off for the binary erasure channel
$\mathrm{BEC}(e)$: $g_0(X, Y) = H_b(e)$. -/
theorem publicTradeoff_zero_bec {p e : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    publicTradeoff (becJoint p e hp0 hp1 he0 he1) 0 = binEntropy2 e := by
  obtain ⟨hlow, hup⟩ := bec_achievable_and_upper hp0 hp1 he0 he1
  exact le_antisymm ((publicTradeoff_le_fullTradeoff _ _).trans hup) hlow

/-- Vanishing zero-leakage public-observation trade-off for the reversed binary erasure channel
$(Y, X)$ when $e < 1$: $g_0(Y, X) = 0$. -/
theorem publicTradeoff_zero_bec_rev {p e : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ e) (he1 : e < 1) :
    publicTradeoff ((becJoint p e hp0 hp1 he0 he1.le).map Prod.swap) 0 = 0 := by
  let pXY := becJoint p e hp0 hp1 he0 he1.le
  let rev := pXY.map Prod.swap
  have hrev : ∀ y x, pmfReal rev (y, x) = becWeight p e (x, y) := fun y x ↦ by
    rw [show rev = pXY.map (Equiv.prodComm (Fin 2) (Fin 3)) from rfl, pmfReal_map_equiv]
    exact pmfReal_pmfOfReal _ _ _ (x, y)
  have h1e_ne : 1 - e ≠ 0 := (sub_pos.mpr he1).ne'
  refine le_antisymm (publicTradeoff_le le_rfl fun W hW_le ↦ ?_) (publicTradeoff_nonneg _ _)
  have hind := (mutualInfo2_eq_zero_iff _).1 (le_antisymm hW_le (mutualInfo2_nonneg _))
  rw [jointFst_publicXU, jointSnd_publicXU] at hind
  suffices hYU0 : mutualInfo2 (publicYU rev W) = 0 from hYU0.le
  rw [mutualInfo2_eq_zero_iff, jointFst_publicYU, jointSnd_publicYU]; intro x u
  rw [pmfReal_publicYU, pmfReal_jointSnd, Fin.sum_univ_three, hrev 0 x, hrev 1 x, hrev 2 x]
  fin_cases x
  · have h1 := hind 1 u
    rw [pmfReal_publicXU, pmfReal_jointFst, Fin.sum_univ_two, Fin.sum_univ_two,
      hrev 1 0, hrev 1 1] at h1; dsimp only [becWeight] at h1 ⊢
    change (p * e + p * (1 - e) + 0) * pmfReal (W 0) u =
      (p * e + p * (1 - e) + 0) * pmfReal (publicU rev W) u
    rw [show p * e + p * (1 - e) + 0 = p by ring]
    exact mul_right_cancel₀ h1e_ne (by linarith)
  · have h2 := hind 2 u
    rw [pmfReal_publicXU, pmfReal_jointFst, Fin.sum_univ_two, Fin.sum_univ_two,
      hrev 2 0, hrev 2 1] at h2; dsimp only [becWeight] at h2 ⊢
    change ((1 - p) * e + 0 + (1 - p) * (1 - e)) * pmfReal (W 1) u =
      ((1 - p) * e + 0 + (1 - p) * (1 - e)) * pmfReal (publicU rev W) u
    rw [show (1 - p) * e + 0 + (1 - p) * (1 - e) = 1 - p by ring]
    exact mul_right_cancel₀ h1e_ne (by linarith)

/-- Exact zero-leakage full-observation trade-off for the reversed binary erasure channel
$(Y, X)$:
$$G_0(Y, X) = H_b(p) - p H_b((1 - p)(1 - e)) - (1 - p) H_b(p(1 - e)).$$ -/
theorem fullTradeoff_zero_bec_rev {p e : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    fullTradeoff ((becJoint p e hp0 hp1 he0 he1).map Prod.swap) 0 =
      binEntropy2 p - p * binEntropy2 ((1 - p) * (1 - e)) -
        (1 - p) * binEntropy2 (p * (1 - e)) := by
  let pXY := becJoint p e hp0 hp1 he0 he1
  let rev := pXY.map Prod.swap
  have hrev : ∀ y x, pmfReal rev (y, x) = becWeight p e (x, y) := fun y x ↦ by
    rw [show rev = pXY.map (Equiv.prodComm (Fin 2) (Fin 3)) from rfl, pmfReal_map_equiv]
    exact pmfReal_pmfOfReal _ _ _ (x, y)
  have hfst0 : pmfReal (jointFst rev) 0 = e := by
    rw [pmfReal_jointFst, Fin.sum_univ_two, hrev 0 0, hrev 0 1]; dsimp [becWeight]; ring
  have hfst1 : pmfReal (jointFst rev) 1 = p * (1 - e) := by
    rw [pmfReal_jointFst, Fin.sum_univ_two, hrev 1 0, hrev 1 1]; dsimp [becWeight]; ring
  have hfst2 : pmfReal (jointFst rev) 2 = (1 - p) * (1 - e) := by
    rw [pmfReal_jointFst, Fin.sum_univ_two, hrev 2 0, hrev 2 1]; dsimp [becWeight]; ring
  have hsnd0 : pmfReal (jointSnd rev) 0 = p := by
    rw [pmfReal_jointSnd, Fin.sum_univ_three, hrev 0 0, hrev 1 0, hrev 2 0]; dsimp [becWeight]; ring
  have hHX : entropy2 (jointSnd rev) = binEntropy2 p := by rw [entropy2_fin2, hsnd0]
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have hle := fullTradeoff_le_entropy rev 0; rw [hHX, binEntropy2_zero] at hle
    rw [le_antisymm hle (fullTradeoff_nonneg rev 0)]; simp [binEntropy2_zero]
  · rcases eq_or_lt_of_le hp1 with rfl | hp_lt
    · have hle := fullTradeoff_le_entropy rev 0; rw [hHX, binEntropy2_one] at hle
      rw [le_antisymm hle (fullTradeoff_nonneg rev 0)]; simp [binEntropy2_zero]
    · rcases eq_or_lt_of_le he0 with rfl | he_pos
      · have hle := fullTradeoff_le_add_condEntropy rev le_rfl
        have hce0 : condEntropy2 (rev.map Prod.swap) = 0 := by
          rw [show rev.map Prod.swap = pXY by
            rw [show rev = pXY.map Prod.swap from rfl, PMF.map_comp]; exact PMF.map_id pXY,
            condEntropy2_eq_zero_iff]
          intro y hy; fin_cases y
          · exfalso; apply hy; rw [← pmfReal_eq_zero_iff, pmfReal_jointSnd, Fin.sum_univ_two]
            dsimp only [pXY, becJoint]; simp_rw [pmfReal_pmfOfReal]; dsimp [becWeight]; ring
          · refine ⟨0, (ENNReal.toReal_eq_toReal_iff' (pXY.apply_ne_top _)
              ((jointSnd pXY).apply_ne_top _)).1 ?_⟩
            rw [← pmfReal_def, ← pmfReal_def, pmfReal_jointSnd, Fin.sum_univ_two]
            dsimp only [pXY, becJoint]; simp_rw [pmfReal_pmfOfReal]; dsimp [becWeight]; ring
          · refine ⟨1, (ENNReal.toReal_eq_toReal_iff' (pXY.apply_ne_top _)
              ((jointSnd pXY).apply_ne_top _)).1 ?_⟩
            rw [← pmfReal_def, ← pmfReal_def, pmfReal_jointSnd, Fin.sum_univ_two]
            dsimp only [pXY, becJoint]; simp_rw [pmfReal_pmfOfReal]; dsimp [becWeight]; ring
        rw [zero_add, hce0] at hle
        rw [le_antisymm hle (fullTradeoff_nonneg rev 0), sub_zero, mul_one, mul_one,
          binEntropy2_one_sub p]; ring
      · rcases eq_or_lt_of_le he1 with rfl | he_lt
        · have hmi0 : mutualInfo2 rev = 0 := by
            rw [mutualInfo2_eq_zero_iff]; intro y x; fin_cases y <;> fin_cases x <;>
              simp [hrev, hfst0, hfst1, hfst2, hsnd0, becWeight, Fin.sum_univ_three]
          have h := fullTradeoff_mutualInfo2 rev; rw [hmi0] at h
          rw [le_antisymm (fullTradeoff_le_entropy rev 0) h.ge, hHX]; simp
        · have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt
          have h1e_pos : 0 < 1 - e := sub_pos.mpr he_lt
          have hx_ne : ∀ y : Fin 3, jointFst rev y ≠ 0 := fun y ↦ by
            rw [← pmfReal_pos_iff]; fin_cases y <;> dsimp
            · rw [hfst0]; exact he_pos
            · rw [hfst1]; positivity
            · rw [hfst2]; positivity
          have hc02 : condProbYX rev 0 2 = 0 := by
            rw [condProbYX_apply, hrev 2 0, hfst2]; simp [becWeight]
          have hc00 : condProbYX rev 0 0 = p := by
            rw [condProbYX_apply, hrev 0 0, hfst0]; dsimp [becWeight]
            exact mul_div_cancel_right₀ _ he_pos.ne'
          have hc11 : condProbYX rev 1 1 = 0 := by
            rw [condProbYX_apply, hrev 1 1, hfst1]; simp [becWeight]
          have hc10 : condProbYX rev 1 0 = 1 - p := by
            rw [condProbYX_apply, hrev 0 1, hfst0]; dsimp [becWeight]
            exact mul_div_cancel_right₀ _ he_pos.ne'
          have heq := fullTradeoff_zero_eq_of_card_three_two (by decide) (by decide) rev hx_ne
            (x₁ := 2) (x₂ := 1) (x₃ := 0) (y₁ := 0) (y₂ := 1)
            (by decide) (by decide) (by decide) (by decide)
            (fun y ↦ hc02 ▸ condProbYX_nonneg _ _ _) (fun y ↦ hc11 ▸ condProbYX_nonneg _ _ _)
          rwa [hHX, hc00, hc02, hc10, hc11, hfst2, hfst1, sub_zero, sub_zero] at heq

end BinaryErasureChannel

/-! ### General $M$-ary Erasure Channel (`Example 3`, `Footnote 8`) -/

section MaryErasureChannel

/-- Transition kernel $p_{Y \mid X}$ of an $M$-ary erasure channel on finite alphabet `X` with
erasure output `none : Option X` and erasure probability $e \in [0, 1]$. -/
@[nolint defsWithUnderscore]
def mecKernel [Fintype X] [DecidableEq X] {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (x : X) :
    PMF (Option X) :=
  pmfOfReal (fun y : Option X ↦ match y with
    | none => e | some x' => if x' = x then 1 - e else 0)
    (fun y ↦ by cases y <;> [exact he0; (dsimp; split_ifs <;> linarith)])
    (by rw [Fintype.sum_option, Finset.sum_ite_eq' Finset.univ x]; simp)

/-- Joint distribution $p_X \cdot p_{Y \mid X}$ on `X × Option X` of an $M$-ary erasure channel
with input prior `pX` and erasure probability $e \in [0, 1]$. -/
@[nolint defsWithUnderscore]
def mecJoint [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    PMF (X × Option X) :=
  channelJoint pX (mecKernel he0 he1)

/-- Posterior distribution $(1 - e) p_X + e \delta_x$ on `X` induced by the optimal reversed
erasure-channel mechanism upon releasing symbol $x \in \mathcal{X}$. -/
@[nolint defsWithUnderscore]
def mecPosterior [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (x : X) : PMF X :=
  pmfOfReal (fun x' : X ↦ (1 - e) * pmfReal pX x' + if x' = x then e else 0)
    (fun x' ↦ by
      have h1 : 0 ≤ (1 - e) * pmfReal pX x' := mul_nonneg (sub_nonneg.mpr he1) (pmfReal_nonneg _ _)
      split_ifs <;> linarith)
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one,
          Finset.sum_ite_eq' Finset.univ x]; simp)

/-- Pointwise real mass of `mecPosterior pX he0 he1 x`. -/
@[simp, grind =] lemma pmfReal_mecPosterior [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (x x' : X) :
    pmfReal (mecPosterior pX he0 he1 x) x' =
      (1 - e) * pmfReal pX x' + if x' = x then e else 0 :=
  pmfReal_pmfOfReal _ _ _ x'

/-- Optimal zero-leakage full-observation mechanism $U = X \cdot \mathbf{1}_{\{Y = \mathrm{none}\}}
+ \tilde{X} \cdot \mathbf{1}_{\{Y \ne \mathrm{none}\}}$ ($\tilde{X} \sim p_X$) for the reversed
$M$-ary erasure channel `(Y, X)`. -/
@[nolint defsWithUnderscore]
def mecRevChannel (pX : PMF X) : Option X × X → PMF X
  | (none, x) => PMF.pure x
  | (some _, _) => pX

private lemma pmfReal_mecJoint_none [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (x : X) :
    pmfReal (mecJoint pX he0 he1) (x, none) = pmfReal pX x * e := by simp [mecJoint, mecKernel]

private lemma pmfReal_mecJoint_some [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (x x' : X) :
    pmfReal (mecJoint pX he0 he1) (x, some x') =
      if x' = x then pmfReal pX x * (1 - e) else 0 := by
  rw [mecJoint, pmfReal_channelJoint, mecKernel, pmfReal_pmfOfReal]; dsimp; split_ifs <;> ring

private lemma pmfReal_mecRev_none [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (x : X) :
    pmfReal ((mecJoint pX he0 he1).map Prod.swap) (none, x) = pmfReal pX x * e := by
  rw [show (mecJoint pX he0 he1).map Prod.swap =
    (mecJoint pX he0 he1).map (Equiv.prodComm X (Option X)) from rfl, pmfReal_map_equiv]
  exact pmfReal_mecJoint_none pX he0 he1 x

private lemma pmfReal_mecRev_some [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (x₀ x : X) :
    pmfReal ((mecJoint pX he0 he1).map Prod.swap) (some x₀, x) =
      if x₀ = x then pmfReal pX x * (1 - e) else 0 := by
  rw [show (mecJoint pX he0 he1).map Prod.swap =
    (mecJoint pX he0 he1).map (Equiv.prodComm X (Option X)) from rfl, pmfReal_map_equiv]
  exact pmfReal_mecJoint_some pX he0 he1 x x₀

private lemma jointSnd_mecRev [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    jointSnd ((mecJoint pX he0 he1).map Prod.swap) = pX := by
  rw [jointSnd_map_swap, mecJoint, jointFst_channelJoint]

private lemma pmfReal_jointFst_mecRev_none [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    pmfReal (jointFst ((mecJoint pX he0 he1).map Prod.swap)) none = e := by
  rw [pmfReal_jointFst]; simp_rw [pmfReal_mecRev_none]; rw [← Finset.sum_mul, sum_pmfReal_eq_one]
  ring

private lemma pmfReal_jointFst_mecRev_some [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (x₀ : X) :
    pmfReal (jointFst ((mecJoint pX he0 he1).map Prod.swap)) (some x₀) = pmfReal pX x₀ * (1 - e) :=
  by
    rw [pmfReal_jointFst]; simp_rw [pmfReal_mecRev_some]
    rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ ite_eq_right hx.symm)
      (fun h ↦ False.elim (h (Finset.mem_univ x₀))), ite_eq_left rfl]

/-- Conditional entropy $H(Y \mid X) = H_b(e)$ for the $M$-ary erasure channel. -/
theorem condEntropy2_mecJoint [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    condEntropy2 ((mecJoint pX he0 he1).map Prod.swap) = binEntropy2 e := by
  rw [mecJoint, condEntropy2_channelJoint_swap]
  have hrow : ∀ x : X, entropy2 (mecKernel (X := X) he0 he1 x) = binEntropy2 e := fun x ↦ by
    rw [entropy2_def, Fintype.sum_option, binEntropy2_eq_negMulLog]; congr 1
    simp only [mecKernel, pmfReal_pmfOfReal]; congr 1
    exact (Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx'])
      (fun h ↦ False.elim (h (Finset.mem_univ x)))).trans (by simp)
  simp_rw [hrow]; rw [← Finset.sum_mul, sum_pmfReal_eq_one, one_mul]

private lemma mec_achievable [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    binEntropy2 e ≤ publicTradeoff (mecJoint pX he0 he1) 0 := by
  let f : Option X → Bool := Option.isNone
  let W : Option X → PMF Bool := fun y ↦ PMF.pure (f y)
  have hsnd_none : pmfReal (jointSnd (mecJoint pX he0 he1)) none = e := by
    rw [pmfReal_jointSnd]; simp_rw [pmfReal_mecJoint_none]
    rw [← Finset.sum_mul, sum_pmfReal_eq_one, one_mul]
  have hU_true : pmfReal (publicU (mecJoint pX he0 he1) W) true = e := by
    rw [pmfReal_publicU, Fintype.sum_option, hsnd_none]; simp [W, f, pmfReal_def]
  have hU_false : pmfReal (publicU (mecJoint pX he0 he1) W) false = 1 - e := by
    have hsum := sum_pmfReal_eq_one (publicU (mecJoint pX he0 he1) W)
    rw [Fintype.sum_bool, hU_true] at hsum; linarith
  have hXU : mutualInfo2 (publicXU (mecJoint pX he0 he1) W) = 0 := by
    rw [mutualInfo2_eq_zero_iff, jointFst_publicXU, jointSnd_publicXU]; intro x b
    rw [show jointFst (mecJoint pX he0 he1) = pX by rw [mecJoint, jointFst_channelJoint],
      pmfReal_publicXU, Fintype.sum_option, pmfReal_mecJoint_none]
    simp_rw [pmfReal_mecJoint_some]
    cases b
    · rw [hU_false]
      simp only [W, f, Option.isNone_none, Option.isNone_some, pmfReal_def, PMF.pure_apply,
        Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_zero, mul_zero, zero_add,
        ENNReal.toReal_one, mul_one]
      rw [Finset.sum_ite_eq' Finset.univ x]; simp
    · rw [hU_true]; simp [W, f, pmfReal_def]
  rw [← show mutualInfo2 (publicYU (mecJoint pX he0 he1) W) = binEntropy2 e by
    rw [mutualInfo2_publicYU_pure_local (mecJoint pX he0 he1) f, entropy2_bool, hU_true]]
  exact le_publicTradeoff hXU.le

/-- Exact zero-leakage public-observation trade-off for the $M$-ary erasure channel:
$g_0(X, Y) = H_b(e)$, attained by the erasure indicator $U = \mathbf{1}_{\{Y = \mathrm{none}\}}$. -/
theorem publicTradeoff_zero_mec [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    publicTradeoff (mecJoint pX he0 he1) 0 = binEntropy2 e := by
  have hup := fullTradeoff_le_add_condEntropy (mecJoint pX he0 he1) le_rfl
  rw [zero_add, condEntropy2_mecJoint] at hup
  exact le_antisymm ((publicTradeoff_le_fullTradeoff _ _).trans hup) (mec_achievable pX he0 he1)

/-- Exact zero-leakage full-observation trade-off for the $M$-ary erasure channel:
$G_0(X, Y) = H_b(e)$. -/
theorem fullTradeoff_zero_mec [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    fullTradeoff (mecJoint pX he0 he1) 0 = binEntropy2 e := by
  have hup := fullTradeoff_le_add_condEntropy (mecJoint pX he0 he1) le_rfl
  rw [zero_add, condEntropy2_mecJoint] at hup
  exact le_antisymm hup ((mec_achievable pX he0 he1).trans (publicTradeoff_le_fullTradeoff _ _))

/-- Vanishing zero-leakage public-observation trade-off $g_0(Y, X) = 0$ for the reversed $M$-ary
erasure channel when $e < 1$. -/
theorem publicTradeoff_zero_mec_rev [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e < 1) :
    publicTradeoff ((mecJoint pX he0 he1.le).map Prod.swap) 0 = 0 := by
  have h1e_ne : 1 - e ≠ 0 := (sub_pos.mpr he1).ne'
  refine le_antisymm (publicTradeoff_le le_rfl fun W hW_le ↦ ?_) (publicTradeoff_nonneg _ _)
  have hind := (mutualInfo2_eq_zero_iff _).1 (le_antisymm hW_le (mutualInfo2_nonneg _))
  rw [jointFst_publicXU, jointSnd_publicXU] at hind
  suffices hYU0 : mutualInfo2 (publicYU ((mecJoint pX he0 he1.le).map Prod.swap) W) = 0 from hYU0.le
  rw [mutualInfo2_eq_zero_iff, jointFst_publicYU, jointSnd_publicYU, jointSnd_mecRev]; intro x u
  have hs := hind (some x) u
  rw [pmfReal_publicXU, pmfReal_jointFst_mecRev_some] at hs
  simp_rw [pmfReal_mecRev_some pX he0 he1.le x] at hs
  rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx'.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ x))), ite_eq_left rfl] at hs
  rw [pmfReal_publicYU, jointSnd_mecRev]
  exact mul_right_cancel₀ h1e_ne (by linarith)

private lemma mecRevChannel_utility [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    let rev := (mecJoint pX he0 he1).map Prod.swap
    mutualInfo2 (fullXU rev (mecRevChannel pX)) = 0 ∧
      mutualInfo2 (fullYU rev (mecRevChannel pX)) =
        entropy2 pX - ∑ x : X, pmfReal pX x * entropy2 (mecPosterior pX he0 he1 x) := by
  intro rev
  let W := mecRevChannel pX
  have hXU_none : ∀ u : X, pmfReal (fullXU rev W) (none, u) = e * pmfReal pX u := fun u ↦ by
    rw [pmfReal_fullXU]; simp_rw [show ∀ x, pmfReal rev (none, x) = pmfReal pX x * e from
      pmfReal_mecRev_none pX he0 he1]
    exact (Finset.sum_eq_single u (fun x _ hx ↦ by simp [W, mecRevChannel, pmfReal_def, Ne.symm hx])
      (fun h ↦ False.elim (h (Finset.mem_univ u)))).trans
      (by simp [W, mecRevChannel, pmfReal_def, mul_comm])
  have hXU_some : ∀ x₀ u : X,
      pmfReal (fullXU rev W) (some x₀, u) = pmfReal pX x₀ * (1 - e) * pmfReal pX u := fun x₀ u ↦ by
    rw [pmfReal_fullXU]; simp_rw [show ∀ x, pmfReal rev (some x₀, x) = _ from
      pmfReal_mecRev_some pX he0 he1 x₀]
    exact (Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [hx.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ x₀)))).trans (by simp [W, mecRevChannel])
  have hU_eq : fullU rev W = pX := pmf_ext_real fun u ↦ by
    rw [(jointSnd_fullXU rev W).symm, pmfReal_jointSnd, Fintype.sum_option, hXU_none u]
    simp_rw [fun x₀ ↦ hXU_some x₀ u]
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_pmfReal_eq_one]; ring
  have hXU0 : mutualInfo2 (fullXU rev W) = 0 := by
    rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU, hU_eq]; intro y u
    cases y with
    | none => rw [hXU_none, show rev = _ from rfl, pmfReal_jointFst_mecRev_none]
    | some x₀ => rw [hXU_some, show rev = _ from rfl, pmfReal_jointFst_mecRev_some]
  have hYU_eq : fullYU rev W = (channelJoint pX (mecPosterior pX he0 he1)).map Prod.swap :=
    pmf_ext_real fun ⟨x', u⟩ ↦ by
      rw [show (channelJoint pX (mecPosterior pX he0 he1)).map Prod.swap =
        (channelJoint pX (mecPosterior pX he0 he1)).map (Equiv.prodComm X X) from rfl,
        pmfReal_map_equiv]
      change pmfReal (fullYU rev W) (x', u) =
        pmfReal (channelJoint pX (mecPosterior pX he0 he1)) (u, x')
      rw [pmfReal_channelJoint, pmfReal_fullYU, Fintype.sum_option,
        show pmfReal rev (none, x') = pmfReal pX x' * e from pmfReal_mecRev_none pX he0 he1 x']
      simp_rw [show ∀ x₀, pmfReal rev (some x₀, x') = _ from
        fun x₀ ↦ pmfReal_mecRev_some pX he0 he1 x₀ x']
      rw [Finset.sum_eq_single x' (fun x₀ _ hx₀ ↦ by simp [hx₀])
        (fun h ↦ False.elim (h (Finset.mem_univ x')))]
      simp only [W, mecRevChannel, ↓reduceIte, pmfReal_mecPosterior]
      by_cases hxu : x' = u
      · subst hxu; simp [pmfReal_def]; ring
      · simp [pmfReal_def, hxu, Ne.symm hxu]; ring
  refine ⟨hXU0, ?_⟩
  rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU,
    show jointSnd rev = pX from jointSnd_mecRev pX he0 he1, hYU_eq,
    condEntropy2_channelJoint_swap]

/-- Exact zero-leakage full-observation trade-off for the reversed $M$-ary erasure channel:
$$G_0(Y, X) = H(X) - \sum_{x \in \mathcal{X}} p_X(x) H\bigl((1 - e) p_X + e \delta_x\bigr).$$ -/
theorem fullTradeoff_zero_mec_rev [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    fullTradeoff ((mecJoint pX he0 he1).map Prod.swap) 0 =
      entropy2 pX - ∑ x : X, pmfReal pX x * entropy2 (mecPosterior pX he0 he1 x) := by
  let rev := (mecJoint pX he0 he1).map Prod.swap
  obtain ⟨hXU_ach, hYU_ach⟩ := mecRevChannel_utility pX he0 he1
  refine le_antisymm ?_ (hYU_ach ▸ le_fullTradeoff hXU_ach.le)
  obtain ⟨x_any, _⟩ := pX.support_nonempty
  have : Nonempty X := ⟨x_any⟩
  rcases eq_or_lt_of_le he0 with rfl | he_pos
  · simp_rw [show ∀ x : X, mecPosterior pX he0 he1 x = pX from fun _ ↦
      pmf_ext_real fun _ ↦ by simp [pmfReal_mecPosterior],
      ← Finset.sum_mul, sum_pmfReal_eq_one, one_mul, sub_self]
    have hce0 : condEntropy2 (rev.map Prod.swap) = 0 := by
      rw [show rev.map Prod.swap = mecJoint pX he0 he1 by
        dsimp only [rev]; rw [PMF.map_comp]; exact PMF.map_id _, condEntropy2_eq_zero_iff]
      intro y hy; cases y with
      | none =>
        exact False.elim (hy ((pmfReal_eq_zero_iff _ _).1 (by
          rw [pmfReal_jointSnd]; exact Finset.sum_eq_zero fun x _ ↦ by
            rw [pmfReal_mecJoint_none, mul_zero])))
      | some x₀ =>
        refine ⟨x₀, (ENNReal.toReal_eq_toReal_iff' ((mecJoint pX he0 he1).apply_ne_top _)
          ((jointSnd _).apply_ne_top _)).1 ?_⟩
        rw [← pmfReal_def, ← pmfReal_def, pmfReal_jointSnd,
          Finset.sum_eq_single x₀ (fun x _ hx ↦ by
            rw [pmfReal_mecJoint_some, ite_eq_right (Ne.symm hx)])
            (fun h ↦ False.elim (h (Finset.mem_univ x₀)))]
    have hle := fullTradeoff_le_add_condEntropy rev le_rfl
    rwa [zero_add, hce0] at hle
  · refine fullTradeoff_le le_rfl fun W hW_le ↦ ?_
    have hind := (mutualInfo2_eq_zero_iff _).1 (le_antisymm hW_le (mutualInfo2_nonneg _))
    rw [jointFst_fullXU, jointSnd_fullXU] at hind
    let U := Fin (Fintype.card (Option X × X) + 3)
    have hsome_joint : ∀ (x' : X) (u : U),
        pmfReal (fullJoint rev W) ((some x', x'), u) =
          (1 - e) * pmfReal pX x' * pmfReal (fullU rev W) u := fun x' u ↦ by
      have hs := hind (some x') u
      rw [pmfReal_fullXU, pmfReal_jointFst_mecRev_some] at hs
      simp_rw [pmfReal_mecRev_some pX he0 he1 x'] at hs
      rw [Finset.sum_eq_single x' (fun x _ hx ↦ by rw [ite_eq_right hx.symm, zero_mul])
        (fun h ↦ False.elim (h (Finset.mem_univ x'))), ite_eq_left rfl] at hs
      rw [pmfReal_fullJoint, pmfReal_mecRev_some pX he0 he1 x' x', ite_eq_left rfl]; linarith
    have hYU_decomp : ∀ (x' : X) (u : U), pmfReal (fullYU rev W) (x', u) =
        pmfReal (fullJoint rev W) ((none, x'), u) +
          (1 - e) * pmfReal pX x' * pmfReal (fullU rev W) u := fun x' u ↦ by
      rw [pmfReal_fullYU, Fintype.sum_option, ← pmfReal_fullJoint]; congr 1
      rw [Finset.sum_eq_single x' (fun x₀ _ hx₀ ↦ by
        rw [pmfReal_mecRev_some pX he0 he1 x₀ x', ite_eq_right hx₀, zero_mul])
        (fun h ↦ False.elim (h (Finset.mem_univ x'))), ← pmfReal_fullJoint, hsome_joint]
    have hnone_sum_x : ∀ u : U,
        ∑ x : X, pmfReal (fullJoint rev W) ((none, x), u) =
          e * pmfReal (fullU rev W) u := fun u ↦ by
      have hn := hind none u
      rw [pmfReal_fullXU, pmfReal_jointFst_mecRev_none] at hn
      simp_rw [← pmfReal_fullJoint] at hn; exact hn
    have hfiber_ge : ∀ u : U,
        (if hu : jointSnd (fullYU rev W) u ≠ 0 then
          pmfReal (jointSnd (fullYU rev W)) u * entropy2 (condPMF (fullYU rev W) u hu) else 0) ≥
        ∑ x : X, (pmfReal (fullJoint rev W) ((none, x), u) / e) *
          entropy2 (mecPosterior pX he0 he1 x) := fun u ↦ by
      by_cases hu : jointSnd (fullYU rev W) u = 0
      · rw [dite_eq_right (not_not.mpr hu)]
        have hu_r : pmfReal (fullU rev W) u = 0 := by
          rw [← jointSnd_fullYU]; exact (pmfReal_eq_zero_iff _ _).2 hu
        have h0 : ∀ x : X, pmfReal (fullJoint rev W) ((none, x), u) = 0 := fun x ↦ by
          have hle := Finset.single_le_sum (f := fun x' ↦ pmfReal (fullJoint rev W) ((none, x'), u))
            (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ x)
          rw [hnone_sum_x u, hu_r, mul_zero] at hle; exact le_antisymm hle (pmfReal_nonneg _ _)
        simp [h0]
      · rw [dite_eq_left hu]
        have hu_pos : 0 < pmfReal (fullU rev W) u := by
          rw [← jointSnd_fullYU]; exact (pmfReal_pos_iff _ _).2 hu
        let α_u : X → ℝ := fun x ↦
          pmfReal (fullJoint rev W) ((none, x), u) / (e * pmfReal (fullU rev W) u)
        have hα1 : ∑ x : X, α_u x = 1 := by
          dsimp only [α_u]
          rw [← Finset.sum_div, hnone_sum_x u, div_self (mul_pos he_pos hu_pos).ne']
        let pα : PMF X := pmfOfReal α_u
          (fun _ ↦ div_nonneg (pmfReal_nonneg _ _) (mul_pos he_pos hu_pos).le) hα1
        let J : PMF (X × X) := channelJoint pα (mecPosterior pX he0 he1)
        have hJ_snd : jointSnd J = condPMF (fullYU rev W) u hu := pmf_ext_real fun x' ↦ by
          rw [pmfReal_jointSnd, pmfReal_condPMF, jointSnd_fullYU, hYU_decomp x' u]
          simp_rw [J, pmfReal_channelJoint, pα, pmfReal_pmfOfReal, pmfReal_mecPosterior]
          have hsum_split : (∑ x : X, α_u x * ((1 - e) * pmfReal pX x' +
              if x' = x then e else 0)) = (∑ x : X, α_u x) * ((1 - e) * pmfReal pX x') +
              ∑ x : X, if x' = x then α_u x * e else 0 := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
          rw [hsum_split, hα1, one_mul, Finset.sum_ite_eq Finset.univ x',
            ite_eq_left (Finset.mem_univ x')]; dsimp only [α_u]
          field_simp [he_pos.ne', hu_pos.ne']; ring
        have hjensen := condEntropy2_le_entropy (J.map Prod.swap)
        rw [show condEntropy2 (J.map Prod.swap) =
              ∑ x : X, α_u x * entropy2 (mecPosterior pX he0 he1 x) by
            rw [show J = channelJoint pα _ from rfl, condEntropy2_channelJoint_swap]
            simp_rw [pα, pmfReal_pmfOfReal],
          show jointFst (J.map Prod.swap) = jointSnd J by
            rw [jointFst_def, jointSnd_def, PMF.map_comp]; rfl, hJ_snd] at hjensen
        have hmul := mul_le_mul_of_nonneg_left hjensen hu_pos.le
        rw [Finset.mul_sum] at hmul; rw [jointSnd_fullYU]
        refine (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)).trans hmul
        dsimp only [α_u]; field_simp [he_pos.ne', hu_pos.ne']
    have hce_ge : ∑ x : X, pmfReal pX x * entropy2 (mecPosterior pX he0 he1 x) ≤
        condEntropy2 (fullYU rev W) := by
      rw [condEntropy2_eq_sum]
      calc ∑ x : X, pmfReal pX x * entropy2 (mecPosterior pX he0 he1 x)
          = ∑ x : X, (∑ u : U, pmfReal (fullJoint rev W) ((none, x), u) / e) *
              entropy2 (mecPosterior pX he0 he1 x) :=
            Finset.sum_congr rfl fun x _ ↦ by
              congr 1; rw [← Finset.sum_div]; simp_rw [pmfReal_fullJoint]
              rw [← Finset.mul_sum, sum_pmfReal_eq_one, mul_one, pmfReal_mecRev_none pX he0 he1 x]
              exact (mul_div_cancel_right₀ _ he_pos.ne').symm
        _ = ∑ u : U, ∑ x : X, (pmfReal (fullJoint rev W) ((none, x), u) / e) *
              entropy2 (mecPosterior pX he0 he1 x) := by
            simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        _ ≤ _ := Finset.sum_le_sum fun u _ ↦ hfiber_ge u
    rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU,
      show jointSnd rev = pX from jointSnd_mecRev pX he0 he1]
    linarith

/-- Optimality of the mechanism `mecRevChannel pX`
($U = X \cdot \mathbf{1}_{\{Y = \mathrm{none}\}} + \tilde{X} \cdot \mathbf{1}_{\{Y \ne
\mathrm{none}\}}$) for the reversed $M$-ary erasure channel `(Y, X)`. -/
theorem mecRevChannel_optimal [Fintype X] [DecidableEq X] (pX : PMF X) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    let rev := (mecJoint pX he0 he1).map Prod.swap
    mutualInfo2 (fullXU rev (mecRevChannel pX)) = 0 ∧
      mutualInfo2 (fullYU rev (mecRevChannel pX)) = fullTradeoff rev 0 := by
  intro rev
  obtain ⟨hXU, hYU⟩ := mecRevChannel_utility pX he0 he1
  exact ⟨hXU, hYU.trans (fullTradeoff_zero_mec_rev pX he0 he1).symm⟩

end MaryErasureChannel

end Papers.arxiv_2301_11754
