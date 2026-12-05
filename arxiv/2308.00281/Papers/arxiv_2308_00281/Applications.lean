module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang, Wang Chi Cheung, "Online
   Stochastic Allocation of Reusable Resources", arXiv:2308.00281,
   https://arxiv.org/abs/2308.00281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00281.AdaptiveAnalysis

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Domain Specializations & Joint Non-Vacuity Witness

Formalizes the domain specializations in Section 2 (`\label{sec:model}`, lines 193–197) and
Section 5 (`\label{sec:num}`, lines 346–348 & 839–849) of Zhang and Cheung (`arXiv:2308.00281`),
and provides a joint non-vacuity witness instantiating all hypotheses of Theorem 1
(`adaptive_near_optimal_reward`) simultaneously on a concrete multi-stage reusable resource
instance.

## Main declarations

- `admissionControlModel`: Admission Control specialization (`\label{sec:model}`, line 195) with
  action set `Bool` (`true` = accept, `false` = reject) and per-resource revenue objective
  `W_{i,j,k} = r_i A_{i,j,k}`.
- `admissionControlTotalRevenueModel`: Admission Control total-revenue specialization
  (`W_{1,j,k} = \sum_{i \in \mathcal{I}_c} r_i A_{i,j,k}`).
- `mnlChoiceProb`, `mnlChoiceProb_nonneg`, `mnlChoiceProb_le_one`, `mnl_choice_sum_lt_one`:
  Multinomial Logit (MNL) assortment choice probabilities (`\label{sec:num}`, line 346) and sum
  bound `< 1`.
- `assortmentPlanningMNLModel`: Assortment Planning specialization with MNL choice probabilities
  (`\label{sec:model}`, line 196; `\label{sec:num}`, line 346).
- `mnl_actionScore_eq`: simplification of the adaptive action score (`\label{alg:one}`, line 303)
  to the MNL expected-choice form (Equation (4), line 841).
- `detBoolModel`, `uniformProdProb`, `detBoolInstance`, `detBoolProcessIndep`,
  `lpssOptVal_detBoolModel`: deterministic-arrival binary-action reusable resource model.
- `richWitnessModel`, `richProb`, `richWitnessInstance`, `richWitnessProcessIndep`,
  `richWitnessSchedule`: non-degenerate stochastic multi-reward, multi-resource reusable resource
  model (`|Ir| = 2`, `|Ic| = 2`, `|J| = 3`, `K = Bool`, `dMax = 2`, `\delta = 1 / 4 > 0`).
- `theorem1_joint_nonvacuity_witness`: explicit non-degenerate stochastic instance satisfying all
  hypotheses of Theorem 1 (`adaptive_near_optimal_reward`) jointly with strictly positive
  guaranteed reward.

## Source correspondence

- `ieee_revision.tex`:
  - Section 2 (`\label{sec:model}`, lines 193–197): `admissionControlModel`,
    `admissionControlTotalRevenueModel`, `assortmentPlanningMNLModel`.
  - Section 5 & Appendix C (`\label{sec:num}`, lines 346–348 & 839–843): `mnlChoiceProb`,
    `mnl_choice_sum_lt_one`, `mnl_actionScore_eq`.
  - Section 3 (`\label{othm:main}`, lines 203–208): `theorem1_joint_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section DomainApplications

variable {Ic J : Type*} [Fintype Ic] [Fintype J]

/-- **Admission Control Model** (`\label{sec:model}`, line 195): upon customer arrival `j ∈ J`,
the decision maker chooses `k ∈ Bool` (`true` = accept, `false` = reject = `kNull`), generating
mean demand `a_dem i j` when `k = true` and `0` when `k = false`, with per-resource revenue
`w i j k = price i * a i j k`. -/
noncomputable def admissionControlModel
    (T : ℕ) (hT : 0 < T) (c : Ic → ℝ) (hc_pos : ∀ i, 0 < c i)
    (jNull : J) (p : J → ℝ) (hp : IsProbDist p)
    (price : Ic → ℝ) (hprice_nonneg : ∀ i, 0 ≤ price i)
    (a_dem : Ic → J → ℝ) (ha_nonneg : ∀ i j, 0 ≤ a_dem i j) (ha_jNull : ∀ i, a_dem i jNull = 0)
    (dMax : ℕ) (tailProb : Ic → ℕ → ℝ) (d : Ic → ℝ)
    (aMax : ℝ) (haMax : 0 < aMax) (ha_le : ∀ i j, a_dem i j ≤ aMax)
    (rMax : ℝ) (hrMax : 0 < rMax) (hprice_le : ∀ i, price i ≤ rMax)
    (hd_pos : ∀ i, 0 < d i) (hd_eq : ∀ i, d i = ∑ s ∈ Finset.Icc 1 dMax, tailProb i s)
    (htail_nonneg : ∀ i s, 0 ≤ tailProb i s) (htail_le_one : ∀ i s, tailProb i s ≤ 1)
    (htail_anti : ∀ i, Antitone (tailProb i)) (htail_zero : ∀ i s, dMax < s → tailProb i s = 0) :
    ReusableResourceModel Ic Ic J Bool where
  T := T
  hT := hT
  c := c
  hc_pos := hc_pos
  jNull := jNull
  kNull := false
  p := p
  hp := hp
  w := fun i j k ↦ if k then price i * a_dem i j else 0
  a := fun i j k ↦ if k then a_dem i j else 0
  dMax := dMax
  tailProb := tailProb
  d := d
  wMax := rMax * aMax
  hwMax := mul_pos hrMax haMax
  aMax := aMax
  haMax := haMax
  hw_nonneg := fun i j k ↦ by
    split_ifs
    · exact mul_nonneg (hprice_nonneg i) (ha_nonneg i j)
    · exact le_rfl
  hw_le := fun i j k ↦ by
    split_ifs
    · exact mul_le_mul (hprice_le i) (ha_le i j) (ha_nonneg i j) hrMax.le
    · exact mul_nonneg hrMax.le haMax.le
  ha_nonneg := fun i j k ↦ by split_ifs <;> [exact ha_nonneg i j; exact le_rfl]
  ha_le := fun i j k ↦ by split_ifs <;> [exact ha_le i j; exact haMax.le]
  hd_pos := hd_pos
  hd_eq := hd_eq
  htail_nonneg := htail_nonneg
  htail_le_one := htail_le_one
  htail_anti := htail_anti
  htail_zero := htail_zero
  hw_jNull := fun i k ↦ by split_ifs <;> simp [ha_jNull i]
  ha_jNull := fun i k ↦ by split_ifs <;> simp [ha_jNull i]
  hw_kNull := fun _ _ ↦ rfl
  ha_kNull := fun _ _ ↦ rfl

/-- **Admission Control Total-Revenue Model** (`\label{sec:model}`, line 195): single aggregate
reward objective `W_{1, j, k} = \sum_{i \in \mathcal{I}_c} r_i A_{i, j, k}` across all
resources. -/
noncomputable def admissionControlTotalRevenueModel [Nonempty Ic]
    (T : ℕ) (hT : 0 < T) (c : Ic → ℝ) (hc_pos : ∀ i, 0 < c i)
    (jNull : J) (p : J → ℝ) (hp : IsProbDist p)
    (price : Ic → ℝ) (hprice_nonneg : ∀ i, 0 ≤ price i)
    (a_dem : Ic → J → ℝ) (ha_nonneg : ∀ i j, 0 ≤ a_dem i j) (ha_jNull : ∀ i, a_dem i jNull = 0)
    (dMax : ℕ) (tailProb : Ic → ℕ → ℝ) (d : Ic → ℝ)
    (aMax : ℝ) (haMax : 0 < aMax) (ha_le : ∀ i j, a_dem i j ≤ aMax)
    (rMax : ℝ) (hrMax : 0 < rMax) (hprice_le : ∀ i, price i ≤ rMax)
    (hd_pos : ∀ i, 0 < d i) (hd_eq : ∀ i, d i = ∑ s ∈ Finset.Icc 1 dMax, tailProb i s)
    (htail_nonneg : ∀ i s, 0 ≤ tailProb i s) (htail_le_one : ∀ i s, tailProb i s ≤ 1)
    (htail_anti : ∀ i, Antitone (tailProb i)) (htail_zero : ∀ i s, dMax < s → tailProb i s = 0) :
    ReusableResourceModel Unit Ic J Bool where
  T := T
  hT := hT
  c := c
  hc_pos := hc_pos
  jNull := jNull
  kNull := false
  p := p
  hp := hp
  w := fun _ j k ↦ if k then ∑ i : Ic, price i * a_dem i j else 0
  a := fun i j k ↦ if k then a_dem i j else 0
  dMax := dMax
  tailProb := tailProb
  d := d
  wMax := (Fintype.card Ic : ℝ) * (rMax * aMax)
  hwMax := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (mul_pos hrMax haMax)
  aMax := aMax
  haMax := haMax
  hw_nonneg := fun _ j k ↦ by
    split_ifs
    · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hprice_nonneg i) (ha_nonneg i j)
    · exact le_rfl
  hw_le := fun _ j k ↦ by
    split_ifs
    · calc ∑ i : Ic, price i * a_dem i j ≤ ∑ _i : Ic, rMax * aMax :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul (hprice_le i) (ha_le i j) (ha_nonneg i j) hrMax.le
        _ = (Fintype.card Ic : ℝ) * (rMax * aMax) := by simp [Finset.sum_const, nsmul_eq_mul]
    · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hrMax.le haMax.le)
  ha_nonneg := fun i j k ↦ by split_ifs <;> [exact ha_nonneg i j; exact le_rfl]
  ha_le := fun i j k ↦ by split_ifs <;> [exact ha_le i j; exact haMax.le]
  hd_pos := hd_pos
  hd_eq := hd_eq
  htail_nonneg := htail_nonneg
  htail_le_one := htail_le_one
  htail_anti := htail_anti
  htail_zero := htail_zero
  hw_jNull := fun _ k ↦ by split_ifs <;> simp [ha_jNull]
  ha_jNull := fun i k ↦ by split_ifs <;> simp [ha_jNull i]
  hw_kNull := fun _ _ ↦ rfl
  ha_kNull := fun _ _ ↦ rfl

omit [Fintype Ic] [Fintype J] in
/-- **Multinomial Logit (MNL) Choice Probability** (`\label{sec:num}`, line 346):
given product feature vectors `f_i \in \mathbb{R}^m` and customer preference vectors
`b_{i, j} \in \mathbb{R}^m`, customer type `j` selects product `i` from offered assortment
`k \subseteq \mathcal{I}_c` with probability
`q_{i,j,k} = \exp(b_{i,j}^\top f_i) / (1 + \sum_{\ell \in k} \exp(b_{\ell,j}^\top f_\ell))`
when `i \in k` and `j \neq j_{\mathrm{null}}`, and `0` otherwise. -/
noncomputable def mnlChoiceProb [DecidableEq Ic] [DecidableEq J]
    {m : ℕ} (jNull : J) (b : Ic → J → Fin m → ℝ) (f : Ic → Fin m → ℝ)
    (i : Ic) (j : J) (k : Finset Ic) : ℝ :=
  if j ≠ jNull ∧ i ∈ k then
    Real.exp (∑ idx : Fin m, b i j idx * f i idx) /
      (1 + ∑ l ∈ k, Real.exp (∑ idx : Fin m, b l j idx * f l idx))
  else
    0

omit [Fintype Ic] [Fintype J] in
lemma mnlChoiceProb_nonneg [DecidableEq Ic] [DecidableEq J]
    {m : ℕ} (jNull : J) (b : Ic → J → Fin m → ℝ) (f : Ic → Fin m → ℝ)
    (i : Ic) (j : J) (k : Finset Ic) :
    0 ≤ mnlChoiceProb jNull b f i j k := by
  dsimp only [mnlChoiceProb]
  split_ifs
  · have hnn : 0 ≤ ∑ l ∈ k, Real.exp (∑ idx : Fin m, b l j idx * f l idx) :=
      Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    exact div_nonneg (Real.exp_nonneg _) (by linarith)
  · exact le_rfl

omit [Fintype Ic] [Fintype J] in
lemma mnlChoiceProb_le_one [DecidableEq Ic] [DecidableEq J]
    {m : ℕ} (jNull : J) (b : Ic → J → Fin m → ℝ) (f : Ic → Fin m → ℝ)
    (i : Ic) (j : J) (k : Finset Ic) :
    mnlChoiceProb jNull b f i j k ≤ 1 := by
  dsimp only [mnlChoiceProb]
  split_ifs with h
  · have hsum_nn : 0 ≤ ∑ l ∈ k, Real.exp (∑ idx : Fin m, b l j idx * f l idx) :=
      Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    have hsingle : Real.exp (∑ idx : Fin m, b i j idx * f i idx) ≤
        ∑ l ∈ k, Real.exp (∑ idx : Fin m, b l j idx * f l idx) :=
      Finset.single_le_sum (fun l _ ↦ Real.exp_nonneg (∑ idx : Fin m, b l j idx * f l idx)) h.2
    rw [div_le_one (by linarith)]
    linarith
  · exact zero_le_one

omit [Fintype J] in
/-- Sum of MNL purchase probabilities across all products `i \in \mathcal{I}_c` is strictly less
than `1` (leaving positive no-purchase probability `1 / (1 + \sum_{\ell \in k} \exp(...)) > 0`). -/
lemma mnl_choice_sum_lt_one [DecidableEq Ic] [DecidableEq J]
    {m : ℕ} (jNull : J) (b : Ic → J → Fin m → ℝ) (f : Ic → Fin m → ℝ)
    (j : J) (k : Finset Ic) :
    ∑ i : Ic, mnlChoiceProb jNull b f i j k < 1 := by
  by_cases hj : j = jNull
  · rw [hj]
    have hz : ∑ i : Ic, mnlChoiceProb jNull b f i jNull k = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [mnlChoiceProb]
    linarith
  · have hsum_eq : ∑ i : Ic, mnlChoiceProb jNull b f i j k =
        (∑ i ∈ k, Real.exp (∑ idx : Fin m, b i j idx * f i idx)) /
        (1 + ∑ l ∈ k, Real.exp (∑ idx : Fin m, b l j idx * f l idx)) := by
      have hterm : ∀ i : Ic, mnlChoiceProb jNull b f i j k =
          if i ∈ k then
            Real.exp (∑ idx : Fin m, b i j idx * f i idx) /
              (1 + ∑ l ∈ k, Real.exp (∑ idx : Fin m, b l j idx * f l idx))
          else 0 := by
        intro i; dsimp only [mnlChoiceProb]; split_ifs <;> simp_all
      simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.sum_div]
    have hnn : 0 ≤ ∑ l ∈ k, Real.exp (∑ idx : Fin m, b l j idx * f l idx) :=
      Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    rw [hsum_eq, div_lt_one (by linarith)]
    exact lt_one_add _

/-- **Assortment Planning with MNL Choice Model** (`\label{sec:model}`, line 196;
`\label{sec:num}`, line 346): actions are assortments `k \in \mathrm{Finset}\ \mathcal{I}_c` with
`k_{\mathrm{null}} = \emptyset`, mean consumption `a_{i,j,k} = q_{i,j,k}`, and mean per-product
revenue `w_{i,j,k} = r_i q_{i,j,k}`. -/
@[expose] noncomputable def assortmentPlanningMNLModel [DecidableEq Ic] [DecidableEq J]
    {m : ℕ} (T : ℕ) (hT : 0 < T) (c : Ic → ℝ) (hc_pos : ∀ i, 0 < c i)
    (jNull : J) (p : J → ℝ) (hp : IsProbDist p)
    (price : Ic → ℝ) (hprice_nonneg : ∀ i, 0 ≤ price i)
    (rMax : ℝ) (hrMax : 0 < rMax) (hprice_le : ∀ i, price i ≤ rMax)
    (b : Ic → J → Fin m → ℝ) (f : Ic → Fin m → ℝ)
    (dMax : ℕ) (tailProb : Ic → ℕ → ℝ) (d : Ic → ℝ)
    (hd_pos : ∀ i, 0 < d i) (hd_eq : ∀ i, d i = ∑ s ∈ Finset.Icc 1 dMax, tailProb i s)
    (htail_nonneg : ∀ i s, 0 ≤ tailProb i s) (htail_le_one : ∀ i s, tailProb i s ≤ 1)
    (htail_anti : ∀ i, Antitone (tailProb i)) (htail_zero : ∀ i s, dMax < s → tailProb i s = 0) :
    ReusableResourceModel Ic Ic J (Finset Ic) where
  T := T
  hT := hT
  c := c
  hc_pos := hc_pos
  jNull := jNull
  kNull := ∅
  p := p
  hp := hp
  w := fun i j k ↦ price i * mnlChoiceProb jNull b f i j k
  a := fun i j k ↦ mnlChoiceProb jNull b f i j k
  dMax := dMax
  tailProb := tailProb
  d := d
  wMax := rMax
  hwMax := hrMax
  aMax := 1
  haMax := zero_lt_one
  hw_nonneg := fun i j k ↦ mul_nonneg (hprice_nonneg i) (mnlChoiceProb_nonneg jNull b f i j k)
  hw_le := fun i j k ↦ by
    calc price i * mnlChoiceProb jNull b f i j k ≤ rMax * 1 :=
          mul_le_mul (hprice_le i) (mnlChoiceProb_le_one jNull b f i j k)
            (mnlChoiceProb_nonneg jNull b f i j k) hrMax.le
      _ = rMax := mul_one _
  ha_nonneg := mnlChoiceProb_nonneg jNull b f
  ha_le := mnlChoiceProb_le_one jNull b f
  hd_pos := hd_pos
  hd_eq := hd_eq
  htail_nonneg := htail_nonneg
  htail_le_one := htail_le_one
  htail_anti := htail_anti
  htail_zero := htail_zero
  hw_jNull := fun i k ↦ by simp [mnlChoiceProb]
  ha_jNull := fun i k ↦ by simp [mnlChoiceProb]
  hw_kNull := fun i j ↦ by simp [mnlChoiceProb]
  ha_kNull := fun i j ↦ by simp [mnlChoiceProb]

/-- **MNL Action Score Decomposition** (Equation (4), line 841):
in the MNL assortment planning model, `actionScore` factors as a linear combination of the MNL
choice probabilities `q_{i, j, k}` weighted by the cumulative resource and price-adjusted reward
penalties. -/
theorem mnl_actionScore_eq [DecidableEq Ic] [DecidableEq J]
    {m : ℕ} (T : ℕ) (hT : 0 < T) (c : Ic → ℝ) (hc_pos : ∀ i, 0 < c i)
    (jNull : J) (p : J → ℝ) (hp : IsProbDist p)
    (price : Ic → ℝ) (hprice_nonneg : ∀ i, 0 ≤ price i)
    (rMax : ℝ) (hrMax : 0 < rMax) (hprice_le : ∀ i, price i ≤ rMax)
    (b : Ic → J → Fin m → ℝ) (f : Ic → Fin m → ℝ)
    (dMax : ℕ) (tailProb : Ic → ℕ → ℝ) (d : Ic → ℝ)
    (hd_pos : ∀ i, 0 < d i) (hd_eq : ∀ i, d i = ∑ s ∈ Finset.Icc 1 dMax, tailProb i s)
    (htail_nonneg : ∀ i s, 0 ≤ tailProb i s) (htail_le_one : ∀ i s, tailProb i s ≤ 1)
    (htail_anti : ∀ i, Antitone (tailProb i)) (htail_zero : ∀ i s, dMax < s → tailProb i s = 0)
    (S : StageSchedule T) (δ γ η : ℝ) (dBar r : ℕ) (lam : ℝ) (s : ℕ)
    (histProd : Ic → ℕ → ℝ) (cumZ : Ic → ℝ) (j : J) (k : Finset Ic) :
    let M := assortmentPlanningMNLModel T hT c hc_pos jNull p hp price hprice_nonneg rMax hrMax
      hprice_le b f dMax tailProb d hd_pos hd_eq htail_nonneg htail_le_one htail_anti htail_zero
    actionScore M S δ γ η dBar r lam s histProd cumZ j k =
      ∑ i : Ic,
        ((∑ t₀ ∈ Finset.Ico s (S.stageLen r),
            M.tailProb i (t₀ - s + 1) * phiWeight M S δ γ i s t₀ (histProd i t₀)) +
          price i * psiWeight M S dBar r (epsZEff M S η r lam) lam s (cumZ i)) *
        mnlChoiceProb jNull b f i j k := by
  intro M
  refine (actionScore_def M S δ γ η dBar r lam s histProd cumZ j k).trans ?_
  dsimp only [M, assortmentPlanningMNLModel]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun t₀ _ ↦ by ring
  · ring

/-! ### Joint Non-Vacuity Witness for Theorem 1 -/

private lemma iIndepFun_const_fun {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (b : β) :
    iIndepFun (fun (_ : ι) (_ : Ω) ↦ b) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hall : ∀ i ∈ S, b ∈ sets i
  · have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ b) ⁻¹' sets i) = Set.univ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hall
    have hprod : ∏ i ∈ S, P ((fun _ : Ω ↦ b) ⁻¹' sets i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have huniv : (fun _ : Ω ↦ b) ⁻¹' sets i = Set.univ := by
        ext ω; simp [hall i hi]
      rw [huniv, measure_univ]
    rw [hinter, measure_univ, hprod]
  · push Not at hall
    rcases hall with ⟨i₀, hi₀, hnotin⟩
    have hemp : (fun _ : Ω ↦ b) ⁻¹' sets i₀ = ∅ := by ext ω; simp [hnotin]
    have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ b) ⁻¹' sets i) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω
      have hmem := Set.mem_iInter₂.mp hω i₀ hi₀
      rw [hemp] at hmem
      exact hmem
    have hprod : ∏ i ∈ S, P ((fun _ : Ω ↦ b) ⁻¹' sets i) = 0 :=
      Finset.prod_eq_zero hi₀ (by rw [hemp, measure_empty])
    rw [hinter, measure_empty, hprod]

/-- Concrete deterministic-arrival binary-action reusable resource model used for non-vacuity and
counterexample constructions. -/
@[expose] noncomputable def detBoolModel (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) :
    ReusableResourceModel Unit Unit (Fin 2) Bool where
  T := T
  hT := hT
  c := fun _ ↦ (cVal : ℝ)
  hc_pos := fun _ ↦ by exact_mod_cast hc
  jNull := 0
  kNull := false
  p := fun j ↦ if j = 1 then 1 else 0
  hp := by
    rw [isProbDist_iff]
    refine ⟨fun j ↦ by split_ifs <;> norm_num, ?_⟩
    simp
  w := fun _ j k ↦ if j = 1 ∧ k = true then 1 else 0
  a := fun _ j k ↦ if j = 1 ∧ k = true then 1 else 0
  dMax := 1
  tailProb := fun _ s ↦ if s ≤ 1 then 1 else 0
  d := fun _ ↦ 1
  wMax := 1
  hwMax := zero_lt_one
  aMax := 1
  haMax := zero_lt_one
  hw_nonneg := fun _ j k ↦ by split_ifs <;> norm_num
  hw_le := fun _ j k ↦ by split_ifs <;> norm_num
  ha_nonneg := fun _ j k ↦ by split_ifs <;> norm_num
  ha_le := fun _ j k ↦ by split_ifs <;> norm_num
  hd_pos := fun _ ↦ zero_lt_one
  hd_eq := fun _ ↦ by rw [Finset.Icc_self, Finset.sum_singleton, ite_eq_left le_rfl]
  htail_nonneg := fun _ s ↦ by split_ifs <;> norm_num
  htail_le_one := fun _ s ↦ by split_ifs <;> norm_num
  htail_anti := fun _ a b hab ↦ by
    dsimp only; split_ifs <;> first | omega | norm_num
  htail_zero := fun _ s hs ↦ ite_eq_right (by omega)
  hw_jNull := fun _ k ↦ by simp
  ha_jNull := fun _ k ↦ by simp
  hw_kNull := fun _ j ↦ by simp
  ha_kNull := fun _ j ↦ by simp

@[simp]
lemma detBoolModel_T (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) :
    (detBoolModel T cVal hT hc).T = T := rfl

lemma detBoolModel_c (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) (i : Unit) :
    (detBoolModel T cVal hT hc).c i = (cVal : ℝ) := rfl

lemma detBoolModel_dMax (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) :
    (detBoolModel T cVal hT hc).dMax = 1 := rfl

lemma detBoolModel_tailProb (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) (i : Unit) (s : ℕ) :
    (detBoolModel T cVal hT hc).tailProb i s = if s ≤ 1 then 1 else 0 := rfl

lemma detBoolModel_wMax (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) :
    (detBoolModel T cVal hT hc).wMax = 1 := rfl

lemma detBoolModel_aMax (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) :
    (detBoolModel T cVal hT hc).aMax = 1 := rfl

lemma detBoolModel_kNull (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) :
    (detBoolModel T cVal hT hc).kNull = false := rfl

lemma detBoolModel_p (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) (j : Fin 2) :
    (detBoolModel T cVal hT hc).p j = if j = 1 then 1 else 0 := rfl

lemma detBoolModel_w (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) (i : Unit) (j : Fin 2)
    (k : Bool) :
    (detBoolModel T cVal hT hc).w i j k = if j = 1 ∧ k = true then 1 else 0 := rfl

lemma detBoolModel_a (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) (i : Unit) (j : Fin 2)
    (k : Bool) :
    (detBoolModel T cVal hT hc).a i j k = if j = 1 ∧ k = true then 1 else 0 := rfl

lemma detBoolModel_d (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) (i : Unit) :
    (detBoolModel T cVal hT hc).d i = 1 := rfl

/-- Lebesgue measure restricted to `[0, 1]` representing one uniform randomization coin. -/
noncomputable def uniformCoordMeas : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

scoped instance instUniformCoordProb : IsProbabilityMeasure uniformCoordMeas := by
  refine ⟨?_⟩
  dsimp only [uniformCoordMeas]
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Product probability measure of `T` independent uniform `[0, 1]` coins. -/
noncomputable def uniformProdProb (T : ℕ) : Measure (Fin T → ℝ) :=
  Measure.pi fun _ ↦ uniformCoordMeas

scoped instance instUniformProdProb (T : ℕ) : IsProbabilityMeasure (uniformProdProb T) := by
  dsimp only [uniformProdProb]
  infer_instance

/-- Stochastic instance associated with `detBoolModel` on the uniform coin space. -/
noncomputable def detBoolInstance (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) :
    StochasticInstance (detBoolModel T cVal hT hc) (Fin T → ℝ) (uniformProdProb T) where
  hP := instUniformProdProb T
  arrival := fun _ _ ↦ 1
  reward := fun _ _ j k _ ↦ if j = 1 ∧ k = true then 1 else 0
  usage := fun _ _ j k _ ↦ if j = 1 ∧ k = true then 1 else 0
  duration := fun _ _ _ ↦ 1
  arrival_meas := fun _ ↦ measurable_const
  reward_meas := fun _ _ _ _ ↦ measurable_const
  usage_meas := fun _ _ _ _ ↦ measurable_const
  duration_meas := fun _ _ ↦ measurable_const
  arrival_indep := iIndepFun_const_fun (1 : Fin 2)
  arrival_law := fun _ j ↦ by
    fin_cases j
    · have hemp : {ω : Fin T → ℝ | (1 : Fin 2) = ⟨0, by decide⟩} = ∅ := by ext; simp
      rw [hemp]
      simp [detBoolModel]
    · have huniv : {ω : Fin T → ℝ | (1 : Fin 2) = ⟨1, by decide⟩} = Set.univ := by ext; simp
      rw [huniv, probReal_univ]
      simp [detBoolModel]
  reward_bounds := fun _ _ j k _ ↦ by
    dsimp only [detBoolModel]; split_ifs <;> norm_num
  usage_bounds := fun _ _ j k _ ↦ by
    dsimp only [detBoolModel]; split_ifs <;> norm_num
  duration_bound := fun _ _ _ ↦ le_rfl
  reward_mean := fun _ _ j k ↦ by
    simp [detBoolModel, integral_const]
  usage_mean := fun _ _ j k ↦ by
    simp [detBoolModel, integral_const]
  duration_tail := fun _ _ s ↦ by
    dsimp only [detBoolModel]
    by_cases hs : s ≤ 1
    · have huniv : {ω : Fin T → ℝ | s ≤ 1} = Set.univ := by ext; simp [hs]
      rw [huniv, probReal_univ, ite_eq_left hs]
    · have hemp : {ω : Fin T → ℝ | s ≤ 1} = ∅ := by ext; simp [hs]
      rw [hemp, measureReal_empty, ite_eq_right hs]
  duration_indep_usage := fun _ _ _ _ ↦ indepFun_const_left _ _

lemma detBoolInstance_reward (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal)
    (t : Fin (detBoolModel T cVal hT hc).T) (i : Unit) (j : Fin 2) (k : Bool)
    (ω : Fin T → ℝ) :
    (detBoolInstance T cVal hT hc).reward t i j k ω =
      if j = 1 ∧ k = true then 1 else 0 := by rfl

/-- Step-by-step independence witness for `detBoolInstance` using coordinate projections on
`uniformProdProb T`. -/
noncomputable def detBoolProcessIndep (T cVal : ℕ) (hT : 0 < T) (hc : 0 < cVal) :
    ProcessIndependence (detBoolInstance T cVal hT hc) where
  coin := fun t ω ↦ max 0 (min 1 (ω t))
  coin_meas := fun t ↦ measurable_const.max (measurable_const.min (measurable_pi_apply t))
  coin_bounds := fun t ω ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  coin_law := fun t u hu ↦ by
    let S : Set ℝ := {x : ℝ | max 0 (min 1 x) ≤ u}
    have hS_meas : MeasurableSet S :=
      measurableSet_Iic.preimage (measurable_const.max (measurable_const.min measurable_id))
    have hmp := measurePreserving_eval (fun _ : Fin T ↦ uniformCoordMeas) t
    have hmeas_eq : uniformProdProb T {ω : Fin T → ℝ | max 0 (min 1 (ω t)) ≤ u} =
        uniformCoordMeas S :=
      hmp.measure_preimage hS_meas.nullMeasurableSet
    have hinter_eq : S ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) u := by
      ext x
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hx, hx0, hx1⟩
        refine ⟨hx0, ?_⟩
        rwa [min_eq_right hx1, max_eq_right hx0] at hx
      · rintro ⟨hx0, hxu⟩
        have hx1 : x ≤ 1 := hxu.trans hu.2
        refine ⟨?_, hx0, hx1⟩
        rwa [min_eq_right hx1, max_eq_right hx0]
    rw [measureReal_def, hmeas_eq]
    dsimp only [uniformCoordMeas]
    rw [Measure.restrict_apply hS_meas, hinter_eq, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hu.1]
  atom_indep := by
    let M := detBoolModel T cVal hT hc
    let inst := detBoolInstance T cVal hT hc
    let cArr : AtomVal Unit Unit (Fin 2) Bool := .arrival 1
    let cPayoff : AtomVal Unit Unit (Fin 2) Bool :=
      .payoff (fun _ j k ↦ if j = 1 ∧ k = true then 1 else 0)
        (fun _ j k ↦ if j = 1 ∧ k = true then 1 else 0)
    let cDur : AtomVal Unit Unit (Fin 2) Bool := .duration (fun _ ↦ 1)
    let toT : Fin M.T → Fin T := Fin.cast rfl
    let fromT : Fin T → Fin M.T := Fin.cast rfl
    let f : Fin M.T × AtomKind → ℝ → AtomVal Unit Unit (Fin 2) Bool
      | (_, .arrival), _ => cArr
      | (_, .coin), x => .coin (max 0 (min 1 x))
      | (_, .payoff), _ => cPayoff
      | (_, .duration), _ => cDur
    have hcoin_indep :
        iIndepFun (fun t : Fin T ↦ fun ω : Fin T → ℝ ↦
          (AtomVal.coin (max 0 (min 1 (ω t))) : AtomVal Unit Unit (Fin 2) Bool))
          (uniformProdProb T) := by
      refine iIndepFun_pi (μ := fun _ : Fin T ↦ uniformCoordMeas)
        (X := fun _ (x : ℝ) ↦ (AtomVal.coin (max 0 (min 1 x)) : AtomVal Unit Unit (Fin 2) Bool))
        fun _ ↦ ?_
      exact (measurable_atomVal_coin.comp
        (measurable_const.max (measurable_const.min measurable_id))).aemeasurable
    have hcomp : atomBlock inst (fun t ω ↦ max 0 (min 1 (ω (toT t)))) =
        fun idx ω ↦ f idx (ω (toT idx.1)) := by
      ext ⟨t, kind⟩ ω
      cases kind
      · exact atomBlock_arrival inst _ t ω
      · exact atomBlock_coin inst _ t ω
      · exact atomBlock_payoff inst _ t ω
      · exact atomBlock_duration inst _ t ω
    have hcoin_eq : (fun (t : Fin M.T) (ω : Fin T → ℝ) ↦ max 0 (min 1 (ω t))) =
        (fun t ω ↦ max 0 (min 1 (ω (toT t)))) := rfl
    rw [hcoin_eq, hcomp, iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let P := uniformProdProb T
    let S_const := S.filter (fun idx ↦ idx.2 ≠ AtomKind.coin)
    let S_coin := S.filter (fun idx ↦ idx.2 = AtomKind.coin)
    let g : Fin M.T × AtomKind → (Fin T → ℝ) → AtomVal Unit Unit (Fin 2) Bool :=
      fun idx ω ↦ f idx (ω (toT idx.1))
    change P (⋂ idx ∈ S, g idx ⁻¹' sets idx) = ∏ idx ∈ S, P (g idx ⁻¹' sets idx)
    have hconst_val : ∀ idx : Fin M.T × AtomKind, idx.2 ≠ AtomKind.coin →
        ∃ c : AtomVal Unit Unit (Fin 2) Bool, ∀ ω : Fin T → ℝ, g idx ω = c := by
      rintro ⟨t, kind⟩ hk
      cases kind with
      | arrival => exact ⟨cArr, fun _ ↦ rfl⟩
      | coin => exact absurd rfl hk
      | payoff => exact ⟨cPayoff, fun _ ↦ rfl⟩
      | duration => exact ⟨cDur, fun _ ↦ rfl⟩
    by_cases hall : ∀ idx ∈ S_const, ∀ ω : Fin T → ℝ, g idx ω ∈ sets idx
    · have hinter_eq : (⋂ idx ∈ S, g idx ⁻¹' sets idx) = ⋂ idx ∈ S_coin, g idx ⁻¹' sets idx := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage]
        refine ⟨fun h idx hi ↦ h idx (Finset.filter_subset _ S hi), fun h idx hi ↦ ?_⟩
        by_cases hcoin : idx.2 = AtomKind.coin
        · exact h idx (Finset.mem_filter.mpr ⟨hi, hcoin⟩)
        · exact hall idx (Finset.mem_filter.mpr ⟨hi, hcoin⟩) ω
      have hprod_const : ∏ idx ∈ S_const, P (g idx ⁻¹' sets idx) = 1 := by
        refine Finset.prod_eq_one fun idx hi ↦ ?_
        have huniv : g idx ⁻¹' sets idx = Set.univ := by
          ext ω; simp [hall idx hi ω]
        rw [huniv, measure_univ]
      have hprod_eq : ∏ idx ∈ S, P (g idx ⁻¹' sets idx) =
          ∏ idx ∈ S_coin, P (g idx ⁻¹' sets idx) := by
        have hpart := (Finset.prod_filter_mul_prod_filter_not S (fun idx ↦ idx.2 = AtomKind.coin)
          (fun idx ↦ P (g idx ⁻¹' sets idx))).symm
        change _ = (∏ idx ∈ S_coin, _) * (∏ idx ∈ S_const, _) at hpart
        rw [hpart, hprod_const, mul_one]
      let T_coin : Finset (Fin T) := S_coin.image (fun idx ↦ toT idx.1)
      have himg_eq : T_coin.image (fun t ↦ (fromT t, AtomKind.coin)) = S_coin := by
        ext ⟨t, kind⟩
        simp only [T_coin, S_coin, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨t', ⟨⟨t'', k''⟩, ⟨hm, hk''⟩, rfl⟩, heq⟩
          rcases Prod.ext_iff.mp heq with ⟨ht, rfl⟩
          subst hk''
          have hteq : t'' = t := Fin.ext (congrArg Fin.val ht)
          subst hteq
          exact ⟨hm, rfl⟩
        · rintro ⟨hm, rfl⟩
          exact ⟨toT t, ⟨⟨t, AtomKind.coin⟩, ⟨hm, rfl⟩, rfl⟩, rfl⟩
      have hinj :
          Set.InjOn (fun t : Fin T ↦ (fromT t, AtomKind.coin)) (T_coin : Set (Fin T)) := by
        intro t₁ _ t₂ _ heq
        exact Fin.ext (congrArg (fun p : Fin M.T × AtomKind ↦ p.1.val) heq)
      rw [hinter_eq, hprod_eq, ← himg_eq, Finset.set_biInter_finset_image, Finset.prod_image hinj]
      have hsets' : ∀ t ∈ T_coin, MeasurableSet (sets (fromT t, AtomKind.coin)) := by
        intro t ht
        apply hsets
        have hmem := Finset.mem_image_of_mem (fun t : Fin T ↦ (fromT t, AtomKind.coin)) ht
        rw [himg_eq] at hmem
        exact Finset.filter_subset _ S hmem
      have hcoin_indep_eq := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hcoin_indep) T_coin
        (sets := fun t ↦ sets (fromT t, AtomKind.coin)) hsets'
      exact hcoin_indep_eq
    · push Not at hall
      rcases hall with ⟨idx₀, hi₀, ω₀, hnotin⟩
      have hi₀_S : idx₀ ∈ S := Finset.filter_subset _ S hi₀
      have hne : idx₀.2 ≠ AtomKind.coin := (Finset.mem_filter.mp hi₀).2
      rcases hconst_val idx₀ hne with ⟨c, hc_eq⟩
      have hemp : g idx₀ ⁻¹' sets idx₀ = ∅ := by
        ext ω
        have h1 : g idx₀ ω = g idx₀ ω₀ := by rw [hc_eq ω, hc_eq ω₀]
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rwa [h1]
      have hlhs0 : P (⋂ idx ∈ S, g idx ⁻¹' sets idx) = 0 := by
        have hsub : (⋂ idx ∈ S, g idx ⁻¹' sets idx) ⊆ ∅ := by
          intro ω hω
          have hmem := Set.mem_iInter₂.mp hω idx₀ hi₀_S
          rwa [← hemp]
        rw [Set.subset_empty_iff.mp hsub, measure_empty]
      have hrhs0 : ∏ idx ∈ S, P (g idx ⁻¹' sets idx) = 0 := by
        refine Finset.prod_eq_zero hi₀_S ?_
        rw [hemp, measure_empty]
      rw [hlhs0, hrhs0]

/-- Steady-state feasibility of accepting on arrival `j = 1` for `detBoolModel` when `1 ≤ cVal`. -/
lemma detBoolModel_isLPSSFeasible (T cVal : ℕ) (hT : 0 < T) (hc : 1 ≤ cVal) :
    IsLPSSFeasible (detBoolModel T cVal hT hc) (fun _ k ↦ if k then 1 else 0) 1 := by
  have hc1 : (1 : ℝ) ≤ (cVal : ℝ) := by exact_mod_cast hc
  rw [isLPSSFeasible_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ k ↦ by split_ifs <;> norm_num⟩
  · simp [detBoolModel]
  · simp [detBoolModel, hc1]
  · simp

/-- Exact steady-state LP optimal value `\tilde{\lambda}^* = 1` for `detBoolModel`. -/
lemma lpssOptVal_detBoolModel {T cVal : ℕ} (hT : 0 < T) (hc : 1 ≤ cVal) :
    lpssOptVal (detBoolModel T cVal hT hc) = 1 :=
  le_antisymm (lpssOptVal_le_wMax (detBoolModel T cVal hT hc))
    (le_lpssOptVal_of_isLPSSFeasible (detBoolModel T cVal hT hc)
      (detBoolModel_isLPSSFeasible T cVal hT hc))

private lemma lpeOptVal_detBoolModel {T cVal : ℕ} (hT : 0 < T) (hc : 1 ≤ cVal) :
    lpeOptVal (detBoolModel T cVal hT hc) = 1 := by
  let M := detBoolModel T cVal hT hc
  have hc1 : (1 : ℝ) ≤ (cVal : ℝ) := by exact_mod_cast hc
  have hfeas : IsLPEFeasible M (fun _ k _ ↦ if k then 1 else 0) 1 := by
    rw [isLPEFeasible_iff]
    refine ⟨fun _ ↦ ?_, ?_, fun _ _ ↦ ?_, fun _ k _ ↦ by split_ifs <;> norm_num⟩
    · have hterm : ∀ _t : Fin M.T, (∑ j : Fin 2, ∑ k : Bool,
          M.p j * M.w () j k * (if k then (1 : ℝ) else 0)) = 1 := fun _ ↦ by
        simp [M, detBoolModel]
      have hcard : (∑ _t : Fin M.T, ∑ j : Fin 2, ∑ k : Bool,
          M.p j * M.w () j k * (if k then (1 : ℝ) else 0)) = (M.T : ℝ) := by
        rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [mul_one]
      exact hcard.ge
    · rintro ⟨⟩ t
      have hsum_τ : ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ j : Fin 2, ∑ k : Bool,
          M.p j * M.tailProb () (t.val - τ.val + 1) * M.a () j k * (if k then (1 : ℝ) else 0) =
          1 := by
        have hinner : ∀ τ ∈ Finset.univ.filter (· ≤ t), (∑ j : Fin 2, ∑ k : Bool,
            M.p j * M.tailProb () (t.val - τ.val + 1) * M.a () j k *
              (if k then (1 : ℝ) else 0)) = if τ = t then 1 else 0 := by
          intro τ hτ_mem
          have hle : τ ≤ t := (Finset.mem_filter.mp hτ_mem).2
          by_cases hτ : τ = t
          · subst hτ
            rw [ite_eq_left rfl]
            simp [M, detBoolModel]
          · have hlt : τ.val < t.val := lt_of_le_of_ne hle (fun h ↦ hτ (Fin.ext h))
            have hneq : ¬ (t.val - τ.val + 1 ≤ 1) := by omega
            rw [ite_eq_right hτ]
            simp [M, detBoolModel, hneq]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
        simp
      change _ ≤ M.c ()
      rw [hsum_τ]
      exact hc1
    · simp
  exact le_antisymm (lpeOptVal_le_wMax M) (le_lpeOptVal_of_isLPEFeasible M hfeas)

/-- Concrete `7`-stage witness model for Theorem 1 (`T = 1.28 \times 10^9`, `c = 8 \times 10^8`).
-/
@[expose] noncomputable def witnessModel : ReusableResourceModel Unit Unit (Fin 2) Bool :=
  detBoolModel 1280000000 800000000 (by omega) (by omega)

lemma witnessModel_def :
    witnessModel = detBoolModel 1280000000 800000000 (by omega) (by omega) := rfl

/-- Concrete `7`-stage schedule (`\epsilon = 1 / 128`) for `witnessModel`. -/
@[expose] def witnessSchedule : StageSchedule witnessModel.T where
  l := 7
  hl := by omega
  tBase := 10000000
  htBase := by omega
  hT_eq := rfl

lemma witnessSchedule_l : witnessSchedule.l = 7 := rfl

lemma witnessSchedule_tBase : witnessSchedule.tBase = 10000000 := rfl

/-- Stochastic instance on `uniformProdProb witnessModel.T` for `witnessModel`. -/
noncomputable def witnessInstance :
    StochasticInstance witnessModel (Fin witnessModel.T → ℝ) (uniformProdProb witnessModel.T) :=
  detBoolInstance 1280000000 800000000 (by omega) (by omega)

/-- Process independence witness for `witnessInstance`. -/
noncomputable def witnessProcessIndep : ProcessIndependence witnessInstance :=
  detBoolProcessIndep 1280000000 800000000 (by omega) (by omega)

/-- Per-step expected reward table `w_{ijk}` for `richWitnessModel`. -/
@[expose] noncomputable def richW (i : Fin 2) (j : Fin 3) (k : Bool) : ℝ :=
  if k then
    match i, j with
    | 0, 1 => 1
    | 0, 2 => 1
    | 1, 1 => 3 / 4
    | 1, 2 => 5 / 4
    | _, _ => 0
  else 0

/-- Per-step expected resource usage table `a_{ijk}` for `richWitnessModel`. -/
@[expose] noncomputable def richA (i : Fin 2) (j : Fin 3) (k : Bool) : ℝ :=
  if k then
    match i, j with
    | 0, 1 => 1
    | 0, 2 => 1 / 2
    | 1, 1 => 3 / 4
    | 1, 2 => 1
    | _, _ => 0
  else 0

/-- Duration survival function `\Pr(D_i \ge s)` for `richWitnessModel`. -/
@[expose] noncomputable def richTailProb (i : Fin 2) (s : ℕ) : ℝ :=
  if s ≤ 1 then 1 else if s ≤ 2 then (if i = 0 then 1 / 4 else 1 / 5) else 0

/-- Non-degenerate stochastic reusable resource model with `|Ir| = 2`, `|Ic| = 2`, `|J| = 3`,
`K = Bool`, `d_{\max} = 2`, heterogeneous resource capacities, rewards, usages, and durations. -/
@[expose] noncomputable def richWitnessModel :
    ReusableResourceModel (Fin 2) (Fin 2) (Fin 3) Bool where
  T := 2560000000
  hT := by omega
  c := fun i ↦ if i = 0 then 1200000000 else 1500000000
  hc_pos := fun i ↦ by fin_cases i <;> norm_num
  jNull := 0
  kNull := false
  p := fun j ↦ if j = 0 then 1 / 5 else 2 / 5
  hp := by
    rw [isProbDist_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    simp [Fin.sum_univ_three]
    norm_num
  w := richW
  a := richA
  dMax := 2
  tailProb := richTailProb
  d := fun i ↦ if i = 0 then 5 / 4 else 6 / 5
  wMax := 2
  hwMax := by norm_num
  aMax := 3 / 2
  haMax := by norm_num
  hw_nonneg := fun i j k ↦ by
    dsimp only [richW]; fin_cases i <;> fin_cases j <;> cases k <;> norm_num
  hw_le := fun i j k ↦ by
    dsimp only [richW]; fin_cases i <;> fin_cases j <;> cases k <;> norm_num
  ha_nonneg := fun i j k ↦ by
    dsimp only [richA]; fin_cases i <;> fin_cases j <;> cases k <;> norm_num
  ha_le := fun i j k ↦ by
    dsimp only [richA]; fin_cases i <;> fin_cases j <;> cases k <;> norm_num
  hd_pos := fun i ↦ by fin_cases i <;> norm_num
  hd_eq := fun i ↦ by
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc]
    fin_cases i <;> simp [richTailProb] <;> norm_num
  htail_nonneg := fun i s ↦ by
    dsimp only [richTailProb]; fin_cases i <;> split_ifs <;> norm_num
  htail_le_one := fun i s ↦ by
    dsimp only [richTailProb]; fin_cases i <;> split_ifs <;> norm_num
  htail_anti := fun i a b hab ↦ by
    dsimp only [richTailProb]
    fin_cases i <;> split_ifs <;> first | omega | norm_num
  htail_zero := fun i s hs ↦ by
    dsimp only [richTailProb]
    have h1 : ¬ s ≤ 1 := by omega
    have h2 : ¬ s ≤ 2 := by omega
    simp [h1, h2]
  hw_jNull := fun i k ↦ by dsimp only [richW]; fin_cases i <;> cases k <;> rfl
  ha_jNull := fun i k ↦ by dsimp only [richA]; fin_cases i <;> cases k <;> rfl
  hw_kNull := fun _ _ ↦ rfl
  ha_kNull := fun _ _ ↦ rfl

/-- Concrete `7`-stage schedule (`\epsilon = 1 / 128`, `t^{(-1)} = 2 \times 10^7`) for
`richWitnessModel`. -/
@[expose] def richWitnessSchedule : StageSchedule richWitnessModel.T where
  l := 7
  hl := by omega
  tBase := 20000000
  htBase := by omega
  hT_eq := by dsimp only [richWitnessModel]; norm_num

/-- Sample space of independent uniform `[0, 1]` coordinates (`0`: arrivals, `1`: coins,
`2`: payoffs, `3`: durations) at every step `t : Fin T`. -/
abbrev RichOmega (T : ℕ) := (Fin T × Fin 4) → ℝ

/-- Product probability measure on `RichOmega T`. -/
noncomputable def richProb (T : ℕ) : Measure (RichOmega T) :=
  Measure.pi fun _ ↦ uniformCoordMeas

scoped instance instRichProb (T : ℕ) : IsProbabilityMeasure (richProb T) := by
  dsimp only [richProb]
  infer_instance

private noncomputable def richArrivalFn (x : ℝ) : Fin 3 :=
  if x ≤ 1 / 5 then 0 else if x ≤ 3 / 5 then 1 else 2

private lemma measurable_richArrivalFn : Measurable richArrivalFn :=
  Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)

private noncomputable def richScaleBit (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 1 / 2 else 3 / 2

private lemma measurable_richScaleBit : Measurable richScaleBit :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private noncomputable def richDurationFn (i : Fin 2) (x : ℝ) : ℕ :=
  if x ≤ (if i = 0 then 3 / 4 else 4 / 5) then 1 else 2

private lemma measurable_richDurationFn (i : Fin 2) : Measurable (richDurationFn i) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma uniformCoordMeas_richArrival (j : Fin 3) :
    uniformCoordMeas.real {x : ℝ | richArrivalFn x = j} = richWitnessModel.p j := by
  rw [measureReal_def]
  fin_cases j
  · have hmeas : MeasurableSet {x : ℝ | richArrivalFn x = ⟨0, by decide⟩} :=
      measurable_richArrivalFn (measurableSet_singleton _)
    have hset : {x : ℝ | richArrivalFn x = ⟨0, by decide⟩} ∩ Set.Icc (0 : ℝ) 1 =
        Set.Icc 0 (1 / 5) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, richArrivalFn]
      constructor
      · rintro ⟨hx, hx0, hx1⟩
        refine ⟨hx0, ?_⟩
        by_contra hgt
        push Not at hgt
        have hnot1 : ¬ x ≤ 1 / 5 := by linarith
        by_cases h2 : x ≤ 3 / 5
        · rw [ite_eq_right hnot1, ite_eq_left h2] at hx; cases hx
        · rw [ite_eq_right hnot1, ite_eq_right h2] at hx; cases hx
      · rintro ⟨hx0, hx15⟩
        exact ⟨by rw [ite_eq_left hx15]; rfl, hx0, hx15.trans (by norm_num)⟩
    dsimp only [uniformCoordMeas]
    rw [Measure.restrict_apply hmeas, hset, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (by norm_num)]
    rfl
  · have hmeas : MeasurableSet {x : ℝ | richArrivalFn x = ⟨1, by decide⟩} :=
      measurable_richArrivalFn (measurableSet_singleton _)
    have hset : {x : ℝ | richArrivalFn x = ⟨1, by decide⟩} ∩ Set.Icc (0 : ℝ) 1 =
        Set.Ioc (1 / 5) (3 / 5) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc, richArrivalFn]
      constructor
      · rintro ⟨hx, hx0, hx1⟩
        split_ifs at hx with h1 h2
        · cases hx
        · exact ⟨lt_of_not_ge h1, h2⟩
        · cases hx
      · rintro ⟨h15, h35⟩
        have hnot : ¬ x ≤ 1 / 5 := by linarith
        exact ⟨by rw [ite_eq_right hnot, ite_eq_left h35]; rfl, by linarith, by linarith⟩
    dsimp only [uniformCoordMeas]
    rw [Measure.restrict_apply hmeas, hset, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
    dsimp [richWitnessModel]; norm_num
  · have hmeas : MeasurableSet {x : ℝ | richArrivalFn x = ⟨2, by decide⟩} :=
      measurable_richArrivalFn (measurableSet_singleton _)
    have hset : {x : ℝ | richArrivalFn x = ⟨2, by decide⟩} ∩ Set.Icc (0 : ℝ) 1 =
        Set.Ioc (3 / 5) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc, richArrivalFn]
      constructor
      · rintro ⟨hx, hx0, hx1⟩
        split_ifs at hx with h1 h2
        · cases hx
        · cases hx
        · exact ⟨lt_of_not_ge h2, hx1⟩
      · rintro ⟨h35, hx1⟩
        have h1 : ¬ x ≤ 1 / 5 := by linarith
        have h2 : ¬ x ≤ 3 / 5 := by linarith
        exact ⟨by rw [ite_eq_right h1, ite_eq_right h2]; rfl, by linarith, hx1⟩
    dsimp only [uniformCoordMeas]
    rw [Measure.restrict_apply hmeas, hset, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
    dsimp [richWitnessModel]; norm_num

private lemma integral_richScaleBit : ∫ x, richScaleBit x ∂uniformCoordMeas = 1 := by
  have heq : richScaleBit = fun x ↦
      (Set.Iic (1 / 2 : ℝ)).indicator (fun _ ↦ (1 / 2 : ℝ)) x +
      (Set.Ioi (1 / 2 : ℝ)).indicator (fun _ ↦ (3 / 2 : ℝ)) x := by
    ext x
    by_cases hx : x ≤ 1 / 2
    · have hnot : ¬ (1 / 2 : ℝ) < x := not_lt.mpr hx
      dsimp only [richScaleBit]
      rw [ite_eq_left hx, Set.indicator_of_mem (Set.mem_Iic.mpr hx),
        Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hnot), add_zero]
    · have hgt : (1 / 2 : ℝ) < x := lt_of_not_ge hx
      dsimp only [richScaleBit]
      rw [ite_eq_right hx, Set.indicator_of_notMem (Set.mem_Iic.not.mpr hx),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hgt), zero_add]
  rw [heq, integral_add]
  · have hm1 : uniformCoordMeas (Set.Iic (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
      have hinter : Set.Iic (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 (1 / 2) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h, h0, _⟩ ↦ ⟨h0, h⟩, fun ⟨h0, h⟩ ↦ ⟨h, h0, h.trans (by norm_num)⟩⟩
      dsimp only [uniformCoordMeas]
      rw [Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc, sub_zero]
    have hm2 : uniformCoordMeas (Set.Ioi (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
      have hinter : Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ioc (1 / 2) 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨h, _, h1⟩ ↦ ⟨h, h1⟩, fun ⟨h, h1⟩ ↦ ⟨h, by linarith, h1⟩⟩
      dsimp only [uniformCoordMeas]
      rw [Measure.restrict_apply measurableSet_Ioi, hinter, Real.volume_Ioc]
      norm_num
    rw [integral_indicator_const _ measurableSet_Iic,
      integral_indicator_const _ measurableSet_Ioi,
      Measure.real_def, Measure.real_def, hm1, hm2, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · exact (integrable_const (1 / 2 : ℝ)).indicator measurableSet_Iic
  · exact (integrable_const (3 / 2 : ℝ)).indicator measurableSet_Ioi

private lemma uniformCoordMeas_richDuration (i : Fin 2) (s : ℕ) :
    uniformCoordMeas.real {x : ℝ | s ≤ richDurationFn i x} = richWitnessModel.tailProb i s := by
  by_cases hs1 : s ≤ 1
  · have huniv : {x : ℝ | s ≤ richDurationFn i x} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, richDurationFn]
      split_ifs <;> omega
    rw [huniv, probReal_univ]
    dsimp [richWitnessModel, richTailProb]
    rw [ite_eq_left hs1]
  · by_cases hs2 : s ≤ 2
    · have hs_eq : s = 2 := by omega
      subst hs_eq
      set thr : ℝ := if i = 0 then 3 / 4 else 4 / 5
      have hthr1 : thr ≤ 1 := by dsimp [thr]; split_ifs <;> norm_num
      have hinter : {x : ℝ | 2 ≤ richDurationFn i x} ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc thr 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc, richDurationFn]
        change (2 ≤ if x ≤ thr then 1 else 2) ∧ (0 ≤ x ∧ x ≤ 1) ↔ thr < x ∧ x ≤ 1
        constructor
        · rintro ⟨hx, _, hx1⟩
          split_ifs at hx with h
          · omega
          · exact ⟨lt_of_not_ge h, hx1⟩
        · rintro ⟨hx, hx1⟩
          have hnot : ¬ x ≤ thr := by linarith
          have hthr0 : 0 ≤ thr := by dsimp [thr]; split_ifs <;> norm_num
          exact ⟨by rw [ite_eq_right hnot], by linarith, hx1⟩
      have hmeas : MeasurableSet {x : ℝ | 2 ≤ richDurationFn i x} :=
        measurableSet_Ici.preimage (measurable_richDurationFn i)
      rw [measureReal_def]
      dsimp only [uniformCoordMeas]
      rw [Measure.restrict_apply hmeas, hinter, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]
      fin_cases i <;> dsimp [richWitnessModel, richTailProb, thr] <;> norm_num
    · have hemp : {x : ℝ | s ≤ richDurationFn i x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          richDurationFn]
        split_ifs <;> omega
      rw [hemp, measureReal_empty]
      dsimp [richWitnessModel, richTailProb]
      rw [ite_eq_right hs1, ite_eq_right hs2]

/-- Non-degenerate stochastic instance for `richWitnessModel` with genuinely random arrivals,
random reward/usage scale factors, and heterogeneous random durations in `{1, 2}`. -/
noncomputable def richWitnessInstance :
    StochasticInstance richWitnessModel (RichOmega richWitnessModel.T)
      (richProb richWitnessModel.T) where
  hP := instRichProb richWitnessModel.T
  arrival := fun t ω ↦ richArrivalFn (ω (t, 0))
  reward := fun t i j k ω ↦ richWitnessModel.w i j k * richScaleBit (ω (t, 2))
  usage := fun t i j k ω ↦ richWitnessModel.a i j k * richScaleBit (ω (t, 2))
  duration := fun t i ω ↦ richDurationFn i (ω (t, 3))
  arrival_meas := fun t ↦ measurable_richArrivalFn.comp (measurable_pi_apply (t, 0))
  reward_meas := fun t i j k ↦
    measurable_const.mul (measurable_richScaleBit.comp (measurable_pi_apply (t, 2)))
  usage_meas := fun t i j k ↦
    measurable_const.mul (measurable_richScaleBit.comp (measurable_pi_apply (t, 2)))
  duration_meas := fun t i ↦
    (measurable_richDurationFn i).comp (measurable_pi_apply (t, 3))
  arrival_indep := by
    have hall := iIndepFun_pi (μ := fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas)
      (X := fun _ (x : ℝ) ↦ richArrivalFn x) fun _ ↦ measurable_richArrivalFn.aemeasurable
    exact hall.precomp fun _ _ h ↦ (Prod.ext_iff.mp h).1
  arrival_law := fun t j ↦ by
    have hmp := measurePreserving_eval
      (fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas) (t, 0)
    have hset : {ω : RichOmega richWitnessModel.T | richArrivalFn (ω (t, 0)) = j} =
        Function.eval (t, 0) ⁻¹' {x : ℝ | richArrivalFn x = j} := rfl
    have hmeas : MeasurableSet {x : ℝ | richArrivalFn x = j} :=
      measurable_richArrivalFn (measurableSet_singleton j)
    dsimp only [richProb]
    rw [hset, measureReal_def,
      hmp.measure_preimage (s := {x : ℝ | richArrivalFn x = j}) hmeas.nullMeasurableSet,
      ← measureReal_def]
    exact uniformCoordMeas_richArrival j
  reward_bounds := fun t i j k ω ↦ by
    have hb1 : 0 ≤ richScaleBit (ω (t, 2)) := by
      dsimp only [richScaleBit]; split_ifs <;> norm_num
    have hb2 : richScaleBit (ω (t, 2)) ≤ 3 / 2 := by
      dsimp only [richScaleBit]; split_ifs <;> norm_num
    have hw0 : 0 ≤ richWitnessModel.w i j k := richWitnessModel.hw_nonneg i j k
    have hw1 : richWitnessModel.w i j k ≤ 5 / 4 := by
      dsimp only [richWitnessModel, richW]; fin_cases i <;> fin_cases j <;> cases k <;> norm_num
    refine ⟨mul_nonneg hw0 hb1, ?_⟩
    calc richWitnessModel.w i j k * richScaleBit (ω (t, 2)) ≤ (5 / 4) * (3 / 2) :=
          mul_le_mul hw1 hb2 hb1 (by norm_num)
      _ ≤ richWitnessModel.wMax := by dsimp [richWitnessModel]; norm_num
  usage_bounds := fun t i j k ω ↦ by
    have hb1 : 0 ≤ richScaleBit (ω (t, 2)) := by
      dsimp only [richScaleBit]; split_ifs <;> norm_num
    have hb2 : richScaleBit (ω (t, 2)) ≤ 3 / 2 := by
      dsimp only [richScaleBit]; split_ifs <;> norm_num
    have ha0 : 0 ≤ richWitnessModel.a i j k := richWitnessModel.ha_nonneg i j k
    have ha1 : richWitnessModel.a i j k ≤ 1 := by
      dsimp only [richWitnessModel, richA]; fin_cases i <;> fin_cases j <;> cases k <;> norm_num
    refine ⟨mul_nonneg ha0 hb1, ?_⟩
    calc richWitnessModel.a i j k * richScaleBit (ω (t, 2)) ≤ 1 * (3 / 2) :=
          mul_le_mul ha1 hb2 hb1 (by norm_num)
      _ = richWitnessModel.aMax := by dsimp [richWitnessModel]; norm_num
  duration_bound := fun _ i ω ↦ by
    dsimp only [richWitnessModel, richDurationFn]; split_ifs <;> omega
  reward_mean := fun t i j k ↦ by
    have hmp := measurePreserving_eval
      (fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas) (t, 2)
    have hm_map : AEStronglyMeasurable richScaleBit
        (Measure.map (Function.eval (t, 2))
          (Measure.pi fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas)) := by
      rw [hmp.map_eq]
      exact measurable_richScaleBit.aestronglyMeasurable
    have hint : (∫ ω, richScaleBit (ω (t, 2)) ∂richProb richWitnessModel.T) =
        ∫ x, richScaleBit x ∂uniformCoordMeas := by
      dsimp only [richProb]
      calc (∫ ω, richScaleBit (Function.eval (t, 2) ω)
              ∂Measure.pi fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas)
          = ∫ x, richScaleBit x ∂Measure.map (Function.eval (t, 2))
              (Measure.pi fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas) :=
            (integral_map (measurable_pi_apply (t, 2)).aemeasurable hm_map).symm
        _ = ∫ x, richScaleBit x ∂uniformCoordMeas := by rw [hmp.map_eq]
    rw [integral_const_mul, hint, integral_richScaleBit, mul_one]
  usage_mean := fun t i j k ↦ by
    have hmp := measurePreserving_eval
      (fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas) (t, 2)
    have hm_map : AEStronglyMeasurable richScaleBit
        (Measure.map (Function.eval (t, 2))
          (Measure.pi fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas)) := by
      rw [hmp.map_eq]
      exact measurable_richScaleBit.aestronglyMeasurable
    have hint : (∫ ω, richScaleBit (ω (t, 2)) ∂richProb richWitnessModel.T) =
        ∫ x, richScaleBit x ∂uniformCoordMeas := by
      dsimp only [richProb]
      calc (∫ ω, richScaleBit (Function.eval (t, 2) ω)
              ∂Measure.pi fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas)
          = ∫ x, richScaleBit x ∂Measure.map (Function.eval (t, 2))
              (Measure.pi fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas) :=
            (integral_map (measurable_pi_apply (t, 2)).aemeasurable hm_map).symm
        _ = ∫ x, richScaleBit x ∂uniformCoordMeas := by rw [hmp.map_eq]
    rw [integral_const_mul, hint, integral_richScaleBit, mul_one]
  duration_tail := fun t i s ↦ by
    have hmp := measurePreserving_eval
      (fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas) (t, 3)
    have hset : {ω : RichOmega richWitnessModel.T | s ≤ richDurationFn i (ω (t, 3))} =
        Function.eval (t, 3) ⁻¹' {x : ℝ | s ≤ richDurationFn i x} := rfl
    have hmeas : MeasurableSet {x : ℝ | s ≤ richDurationFn i x} :=
      measurableSet_Ici.preimage (measurable_richDurationFn i)
    dsimp only [richProb]
    rw [hset, measureReal_def,
      hmp.measure_preimage (s := {x : ℝ | s ≤ richDurationFn i x}) hmeas.nullMeasurableSet,
      ← measureReal_def]
    exact uniformCoordMeas_richDuration i s
  duration_indep_usage := fun t i j k ↦ by
    have hcoords : IndepFun (fun ω : RichOmega richWitnessModel.T ↦ ω (t, 3))
        (fun ω : RichOmega richWitnessModel.T ↦ ω (t, 2))
        (richProb richWitnessModel.T) :=
      (iIndepFun_pi (μ := fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas)
        (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable).indepFun (by simp)
    have hm_pay : Measurable (fun x : ℝ ↦ richWitnessModel.a i j k * richScaleBit x) :=
      measurable_const.mul measurable_richScaleBit
    exact hcoords.comp (measurable_richDurationFn i) hm_pay

private def kindToFin4 : AtomKind → Fin 4
  | .arrival => 0
  | .coin => 1
  | .payoff => 2
  | .duration => 3

/-- Step-by-step atomic independence witness for `richWitnessInstance`. -/
noncomputable def richWitnessProcessIndep : ProcessIndependence richWitnessInstance where
  coin := fun t ω ↦ max 0 (min 1 (ω (t, 1)))
  coin_meas := fun t ↦ measurable_const.max (measurable_const.min (measurable_pi_apply (t, 1)))
  coin_bounds := fun t ω ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  coin_law := fun t u hu ↦ by
    let S : Set ℝ := {x : ℝ | max 0 (min 1 x) ≤ u}
    have hS_meas : MeasurableSet S :=
      measurableSet_Iic.preimage (measurable_const.max (measurable_const.min measurable_id))
    have hmp := measurePreserving_eval
      (fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas) (t, 1)
    have hmeas_eq : richProb richWitnessModel.T
        {ω : RichOmega richWitnessModel.T | max 0 (min 1 (ω (t, 1))) ≤ u} =
        uniformCoordMeas S := by
      dsimp only [richProb]
      exact hmp.measure_preimage hS_meas.nullMeasurableSet
    have hinter_eq : S ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) u := by
      ext x
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hx, hx0, hx1⟩
        refine ⟨hx0, ?_⟩
        rwa [min_eq_right hx1, max_eq_right hx0] at hx
      · rintro ⟨hx0, hxu⟩
        have hx1 : x ≤ 1 := hxu.trans hu.2
        refine ⟨?_, hx0, hx1⟩
        rwa [min_eq_right hx1, max_eq_right hx0]
    rw [measureReal_def, hmeas_eq]
    dsimp only [uniformCoordMeas]
    rw [Measure.restrict_apply hS_meas, hinter_eq, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hu.1]
  atom_indep := by
    let g (p : Fin richWitnessModel.T × Fin 4) (x : ℝ) :
        AtomVal (Fin 2) (Fin 2) (Fin 3) Bool :=
      if p.2 = 0 then .arrival (richArrivalFn x)
      else if p.2 = 1 then .coin (max 0 (min 1 x))
      else if p.2 = 2 then .payoff
        (fun i j k ↦ richWitnessModel.w i j k * richScaleBit x)
        (fun i j k ↦ richWitnessModel.a i j k * richScaleBit x)
      else .duration (fun i ↦ richDurationFn i x)
    have hg_meas : ∀ p, Measurable (g p) := by
      rintro ⟨t, f4⟩
      fin_cases f4
      · have hfun : g (t, ⟨0, by decide⟩) = fun x ↦ AtomVal.arrival (richArrivalFn x) := by
          ext x; dsimp only [g]; rw [ite_eq_left (by decide)]
        rw [hfun]
        exact measurable_atomVal_arrival.comp measurable_richArrivalFn
      · have hfun : g (t, ⟨1, by decide⟩) = fun x ↦ AtomVal.coin (max 0 (min 1 x)) := by
          ext x; dsimp only [g]; rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        rw [hfun]
        exact measurable_atomVal_coin.comp
          (measurable_const.max (measurable_const.min measurable_id))
      · have hfun : g (t, ⟨2, by decide⟩) = fun x ↦ AtomVal.payoff
            (fun i j k ↦ richWitnessModel.w i j k * richScaleBit x)
            (fun i j k ↦ richWitnessModel.a i j k * richScaleBit x) := by
          ext x; dsimp only [g]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
        rw [hfun]
        exact measurable_atomVal_payoff
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
            measurable_pi_iff.mpr fun k ↦ measurable_const.mul measurable_richScaleBit)
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
            measurable_pi_iff.mpr fun k ↦ measurable_const.mul measurable_richScaleBit)
      · have hfun : g (t, ⟨3, by decide⟩) =
            fun x ↦ AtomVal.duration (fun i ↦ richDurationFn i x) := by
          ext x; dsimp only [g]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        rw [hfun]
        exact measurable_atomVal_duration
          (measurable_pi_iff.mpr fun i ↦ measurable_richDurationFn i)
    have hall := iIndepFun_pi (μ := fun _ : Fin richWitnessModel.T × Fin 4 ↦ uniformCoordMeas)
      fun p ↦ (hg_meas p).aemeasurable
    have hinj : Function.Injective (fun idx : Fin richWitnessModel.T × AtomKind ↦
        (idx.1, kindToFin4 idx.2)) := by
      rintro ⟨t₁, k₁⟩ ⟨t₂, k₂⟩ heq
      rcases Prod.ext_iff.mp heq with ⟨ht, hk⟩
      dsimp only at ht hk
      have hk_eq : k₁ = k₂ := by cases k₁ <;> cases k₂ <;> simp_all [kindToFin4]
      exact Prod.ext ht hk_eq
    have hcomp : atomBlock richWitnessInstance
        (fun t ω ↦ max 0 (min 1 (ω (t, 1)))) =
        fun idx ω ↦ g (idx.1, kindToFin4 idx.2) (ω (idx.1, kindToFin4 idx.2)) := by
      ext ⟨t, kind⟩ ω
      cases kind with
      | arrival =>
        rw [atomBlock_arrival]
        dsimp only [g, kindToFin4, richWitnessInstance]
        rw [ite_eq_left (by decide)]
      | coin =>
        rw [atomBlock_coin]
        dsimp only [g, kindToFin4]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      | payoff =>
        rw [atomBlock_payoff]
        dsimp only [g, kindToFin4, richWitnessInstance]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
      | duration =>
        rw [atomBlock_duration]
        dsimp only [g, kindToFin4, richWitnessInstance]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [hcomp]
    exact hall.precomp hinj

private lemma lpssOptVal_richWitnessModel : lpssOptVal richWitnessModel = 4 / 5 := by
  let xStar : Fin 3 → Bool → ℝ := fun _ k ↦ if k then 1 else 0
  have hfeas : IsLPSSFeasible richWitnessModel xStar (4 / 5) := by
    rw [isLPSSFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_,
      fun j k ↦ by dsimp [xStar]; split_ifs <;> norm_num⟩
    · fin_cases i <;> simp [richWitnessModel, xStar, Fin.sum_univ_three, richW] <;> norm_num
    · fin_cases i <;> simp [richWitnessModel, xStar, Fin.sum_univ_three, richA] <;> norm_num
    · simp [xStar]
  have hle : lpssOptVal richWitnessModel ≤ 4 / 5 := by
    rw [lpssOptVal_def]
    refine csSup_le ⟨0, _, (isLPSSFeasible_iff_isLPTSSFeasible_dMax richWitnessModel
      (fun _ _ ↦ 0) 0).mpr (zero_isLPTSSFeasible richWitnessModel richWitnessModel.dMax)⟩ ?_
    rintro lam ⟨x, hx⟩
    rw [isLPSSFeasible_iff] at hx
    have hx0 := hx.1 0
    have hsum : ∑ j : Fin 3, ∑ k : Bool,
        richWitnessModel.p j * richWitnessModel.w 0 j k * x j k ≤ 4 / 5 := by
      have hterm : ∀ j : Fin 3, ∑ k : Bool,
          richWitnessModel.p j * richWitnessModel.w 0 j k * x j k ≤
          richWitnessModel.p j * richWitnessModel.w 0 j true := by
        intro j
        rw [Fintype.sum_bool]
        have hfx : richWitnessModel.w 0 j false = 0 := rfl
        have hle1 : x j true ≤ 1 := by
          have := hx.2.2.1 j
          rw [Fintype.sum_bool] at this
          linarith [hx.2.2.2 j false]
        rw [hfx, mul_zero, zero_mul, add_zero]
        exact mul_le_of_le_one_right
          (mul_nonneg (richWitnessModel.hp.nonneg j) (richWitnessModel.hw_nonneg 0 j true)) hle1
      calc ∑ j : Fin 3, ∑ k : Bool, richWitnessModel.p j * richWitnessModel.w 0 j k * x j k
          ≤ ∑ j : Fin 3, richWitnessModel.p j * richWitnessModel.w 0 j true :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 4 / 5 := by
            simp [richWitnessModel, richW, Fin.sum_univ_three]; norm_num
    exact hx0.trans hsum
  exact le_antisymm hle (le_lpssOptVal_of_isLPSSFeasible richWitnessModel hfeas)

private lemma lpeOptVal_richWitnessModel : lpeOptVal richWitnessModel = 4 / 5 := by
  have hle_lpe : lpssOptVal richWitnessModel ≤ lpeOptVal richWitnessModel := by
    obtain ⟨xStar, hxStar⟩ := exists_lpssOptimal richWitnessModel
    rw [isLPSSFeasible_iff] at hxStar
    have hy : IsLPEFeasible richWitnessModel (fun j k _ ↦ xStar j k)
        (lpssOptVal richWitnessModel) := by
      rw [isLPEFeasible_iff]
      refine ⟨fun i ↦ ?_, fun i t ↦ ?_, fun j _ ↦ hxStar.2.2.1 j,
        fun j k _ ↦ hxStar.2.2.2 j k⟩
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hxStar.1 i) (Nat.cast_nonneg _)
      · refine le_trans ?_ (hxStar.2.1 i)
        calc ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ j : Fin 3, ∑ k : Bool,
                richWitnessModel.p j * richWitnessModel.tailProb i (t.val - τ.val + 1) *
                  richWitnessModel.a i j k * xStar j k
            = ∑ j : Fin 3, ∑ k : Bool, richWitnessModel.p j * richWitnessModel.a i j k *
                (∑ τ ∈ Finset.univ.filter (· ≤ t),
                  richWitnessModel.tailProb i (t.val - τ.val + 1)) * xStar j k := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun τ _ ↦ by ring
          _ ≤ ∑ j : Fin 3, ∑ k : Bool,
                richWitnessModel.p j * richWitnessModel.a i j k * richWitnessModel.d i *
                  xStar j k := by
                refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
                have htail_le : (∑ τ ∈ Finset.univ.filter (· ≤ t),
                    richWitnessModel.tailProb i (t.val - τ.val + 1)) ≤ richWitnessModel.d i := by
                  rw [richWitnessModel.hd_eq i]
                  let f : Fin richWitnessModel.T → ℕ := fun τ ↦ t.val - τ.val + 1
                  have hinj : Set.InjOn f
                      (Finset.univ.filter (· ≤ t) : Set (Fin richWitnessModel.T)) := by
                    intro τ₁ h1 τ₂ h2 heq
                    have hle1 : τ₁.val ≤ t.val := (Finset.mem_filter.mp h1).2
                    have hle2 : τ₂.val ≤ t.val := (Finset.mem_filter.mp h2).2
                    dsimp only [f] at heq
                    exact Fin.ext (by omega)
                  have hsub : (Finset.univ.filter (· ≤ t)).image f ⊆
                      Finset.Icc 1 richWitnessModel.dMax ∪
                      {s ∈ (Finset.univ.filter (· ≤ t)).image f | richWitnessModel.dMax < s} := by
                    intro s hs
                    by_cases hle : s ≤ richWitnessModel.dMax
                    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by
                        rcases Finset.mem_image.mp hs with ⟨τ, _, rfl⟩; dsimp [f]; omega, hle⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, by omega⟩)
                  have hsum_img : ∑ τ ∈ Finset.univ.filter (· ≤ t),
                      richWitnessModel.tailProb i (f τ) =
                      ∑ s ∈ (Finset.univ.filter (· ≤ t)).image f,
                        richWitnessModel.tailProb i s :=
                    (Finset.sum_image hinj).symm
                  rw [show (∑ τ ∈ Finset.univ.filter (· ≤ t),
                        richWitnessModel.tailProb i (t.val - τ.val + 1)) =
                      ∑ τ ∈ Finset.univ.filter (· ≤ t), richWitnessModel.tailProb i (f τ) from rfl,
                    hsum_img]
                  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦
                    richWitnessModel.htail_nonneg i s).trans ?_
                  have hzero : ∑ s ∈ (Finset.univ.filter (· ≤ t)).image f with
                      richWitnessModel.dMax < s, richWitnessModel.tailProb i s = 0 :=
                    Finset.sum_eq_zero fun s hs ↦
                      richWitnessModel.htail_zero i s (Finset.mem_filter.mp hs).2
                  have hdisj : Disjoint (Finset.Icc 1 richWitnessModel.dMax)
                      {s ∈ (Finset.univ.filter (· ≤ t)).image f | richWitnessModel.dMax < s} :=
                    Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
                      have h1 := (Finset.mem_Icc.mp hs₁).2
                      have h2 := (Finset.mem_filter.mp hs₂).2
                      omega
                  rw [Finset.sum_union hdisj, hzero, add_zero]
                have hfac : 0 ≤ richWitnessModel.p j * richWitnessModel.a i j k :=
                  mul_nonneg (richWitnessModel.hp.nonneg j) (richWitnessModel.ha_nonneg i j k)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail_le hfac)
                  (hxStar.2.2.2 j k)
    exact le_lpeOptVal_of_isLPEFeasible richWitnessModel hy
  have hle_ub : lpeOptVal richWitnessModel ≤ 4 / 5 := by
    rw [lpeOptVal_def]
    refine csSup_le ⟨0, _, zero_isLPEFeasible richWitnessModel⟩ ?_
    rintro lam ⟨y, hy⟩
    rw [isLPEFeasible_iff] at hy
    have hy0 := hy.1 0
    have hT_pos : (0 : ℝ) < (richWitnessModel.T : ℝ) := by exact_mod_cast richWitnessModel.hT
    have hsum : ∑ t : Fin richWitnessModel.T, ∑ j : Fin 3, ∑ k : Bool,
        richWitnessModel.p j * richWitnessModel.w 0 j k * y j k t ≤
        (richWitnessModel.T : ℝ) * (4 / 5) := by
      have ht_le : ∀ t : Fin richWitnessModel.T, ∑ j : Fin 3, ∑ k : Bool,
          richWitnessModel.p j * richWitnessModel.w 0 j k * y j k t ≤ 4 / 5 := by
        intro t
        have hterm : ∀ j : Fin 3, ∑ k : Bool,
            richWitnessModel.p j * richWitnessModel.w 0 j k * y j k t ≤
            richWitnessModel.p j * richWitnessModel.w 0 j true := by
          intro j
          rw [Fintype.sum_bool]
          have hfx : richWitnessModel.w 0 j false = 0 := rfl
          have hle1 : y j true t ≤ 1 := by
            have := hy.2.2.1 j t
            rw [Fintype.sum_bool] at this
            linarith [hy.2.2.2 j false t]
          rw [hfx, mul_zero, zero_mul, add_zero]
          exact mul_le_of_le_one_right (mul_nonneg (richWitnessModel.hp.nonneg j)
            (richWitnessModel.hw_nonneg 0 j true)) hle1
        calc ∑ j : Fin 3, ∑ k : Bool,
              richWitnessModel.p j * richWitnessModel.w 0 j k * y j k t
            ≤ ∑ j : Fin 3, richWitnessModel.p j * richWitnessModel.w 0 j true :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = 4 / 5 := by simp [richWitnessModel, richW, Fin.sum_univ_three]; norm_num
      calc ∑ t : Fin richWitnessModel.T, ∑ j : Fin 3, ∑ k : Bool,
            richWitnessModel.p j * richWitnessModel.w 0 j k * y j k t
          ≤ ∑ _t : Fin richWitnessModel.T, (4 / 5 : ℝ) := Finset.sum_le_sum fun t _ ↦ ht_le t
        _ = (richWitnessModel.T : ℝ) * (4 / 5) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    nlinarith [hy0, hsum, hT_pos]
  rw [lpssOptVal_richWitnessModel] at hle_lpe
  exact le_antisymm hle_ub hle_lpe

/-- **Joint Non-Vacuity Witness for Theorem 1**: instantiates all
hypotheses of `adaptive_near_optimal_reward` simultaneously on the concrete `7`-stage
stochastic multi-resource, multi-reward model `richWitnessModel` (`|Ir| = 2`, `|Ic| = 2`,
`|J| = 3`, `K = Bool`, `T = 2.56 \times 10^9`, `c_0 = 1.2 \times 10^9`, `c_1 = 1.5 \times 10^9`,
`\epsilon = 1 / 128`, `\delta = 1 / 4 > 0`, `d_{\max} = 2`, `\bar{d} = 1`), yielding certainty
`(IP-C)` feasibility and total reward at least `1471999983 > 0` for every reward type with
probability at least `16255 / 16384`. -/
theorem theorem1_joint_nonvacuity_witness :
    let NI := ((Fintype.card (Fin 2) + Fintype.card (Fin 2) : ℕ) : ℝ)
    let η := (richWitnessSchedule.eps / (8 * NI * (richWitnessSchedule.l : ℝ))) ^ 4
    let θ := richWitnessSchedule.eps / (10 * (1 + richWitnessSchedule.eps))
    let πA := adaptiveSafePolicy richWitnessInstance richWitnessProcessIndep
      richWitnessSchedule ((1 / 4 : ℝ) + 1 + θ * gammaParam richWitnessModel)
      (gammaParam richWitnessModel) η 1
    HasTailBound richWitnessModel (1 / 4) 1 ∧
    2 * 1 ≤ richWitnessSchedule.tBase ∧
    1280 * Real.log (8 * NI * (richWitnessModel.T : ℝ) / richWitnessSchedule.eps) /
      richWitnessSchedule.eps ^ 2 ≤ gammaParam richWitnessModel ∧
    IsIPCFeasible richWitnessInstance πA ∧
    (16255 / 16384 : ℝ) ≤ (richProb richWitnessModel.T).real {ω | ∀ i : Fin 2,
      (1471999983 : ℝ) ≤ ∑ t : Fin richWitnessModel.T, ∑ k : Bool,
        richWitnessInstance.reward t i (richWitnessInstance.arrival t ω) k ω * πA.X t ω k} := by
  intro NI η θ πA
  have hlpss : lpssOptVal richWitnessModel = 4 / 5 := lpssOptVal_richWitnessModel
  have hlpe : lpeOptVal richWitnessModel = 4 / 5 := lpeOptVal_richWitnessModel
  have hγ_eq : gammaParam richWitnessModel = 800000000 := by
    rw [gammaParam_def, hlpss]
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 2 ↦ richWitnessModel.c i / richWitnessModel.aMax) = 800000000 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
      · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans (by dsimp [richWitnessModel]; norm_num)
      · fin_cases i <;> dsimp [richWitnessModel] <;> norm_num
    rw [hinf]
    dsimp [richWitnessModel]
    norm_num
  have htail : HasTailBound richWitnessModel (1 / 4) 1 := by
    rw [hasTailBound_iff]
    refine ⟨by norm_num, by norm_num, by dsimp [richWitnessModel]; omega, fun i ↦ ?_⟩
    have hIcc : Finset.Icc (1 + 1) richWitnessModel.dMax = ({2} : Finset ℕ) := by
      dsimp [richWitnessModel]; decide
    rw [hIcc, Finset.sum_singleton]
    fin_cases i
    · simp [richWitnessModel, richTailProb]
    · simp [richWitnessModel, richTailProb]; norm_num
  have hdBar_le : 2 * 1 ≤ richWitnessSchedule.tBase := by dsimp [richWitnessSchedule]; omega
  have heps_eq : richWitnessSchedule.eps = 1 / 128 := by
    rw [StageSchedule.eps_def]; dsimp [richWitnessSchedule]; norm_num
  have hNI_eq : NI = 4 := by norm_num [NI]
  have hlog_lt : Real.log (8 * NI * (richWitnessModel.T : ℝ) / richWitnessSchedule.eps) < 31 := by
    have harg_eq :
        8 * NI * (richWitnessModel.T : ℝ) / richWitnessSchedule.eps = 10485760000000 := by
      rw [hNI_eq, heps_eq]
      dsimp [richWitnessModel]
      norm_num
    rw [harg_eq, Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (27 / 10 : ℝ) ^ 31 < Real.exp 1 ^ 31 := by gcongr
    have hexp31 : Real.exp 1 ^ 31 = Real.exp 31 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [show (10485760000000 : ℝ) < (27 / 10 : ℝ) ^ 31 by norm_num]
  have hγ_scale : 1280 * Real.log (8 * NI * (richWitnessModel.T : ℝ) / richWitnessSchedule.eps) /
      richWitnessSchedule.eps ^ 2 ≤ gammaParam richWitnessModel := by
    rw [hγ_eq, hNI_eq, heps_eq]
    have h1 : 1280 * Real.log (8 * 4 * (richWitnessModel.T : ℝ) / (1 / 128)) / (1 / 128) ^ 2 ≤
        1280 * 31 / (1 / 128) ^ 2 := by
      have hlt : Real.log (8 * 4 * (richWitnessModel.T : ℝ) / (1 / 128)) < 31 := by
        simpa [hNI_eq, heps_eq] using hlog_lt
      gcongr
    have h2 : (1280 : ℝ) * 31 / (1 / 128) ^ 2 ≤ 800000000 := by norm_num
    exact h1.trans h2
  obtain ⟨hfeas, hprob⟩ := adaptive_near_optimal_reward richWitnessInstance richWitnessProcessIndep
    richWitnessSchedule htail hdBar_le hγ_scale
  refine ⟨htail, hdBar_le, hγ_scale, hfeas, ?_⟩
  have hprob_le : (16255 / 16384 : ℝ) ≤
      1 - richWitnessSchedule.eps * (1 + richWitnessSchedule.eps) ^ (1 / 4 : ℝ) := by
    rw [heps_eq]
    have hrp : (1 + (1 / 128 : ℝ)) ^ (1 / 4 : ℝ) ≤ 1 + 1 / 128 := by
      calc (1 + (1 / 128 : ℝ)) ^ (1 / 4 : ℝ) ≤ (1 + (1 / 128 : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 + 1 / 128 := Real.rpow_one _
    linarith
  have hrew_le : (1471999983 : ℝ) ≤
      (1 - (1 / 4 : ℝ) / gammaParam richWitnessModel) * (richWitnessModel.T : ℝ) *
        lpeOptVal richWitnessModel * (1 - 36 * richWitnessSchedule.eps) -
      ((1 : ℕ) : ℝ) * richWitnessModel.wMax * (1 + (richWitnessSchedule.l : ℝ)) := by
    rw [hγ_eq, hlpe, heps_eq]
    dsimp [richWitnessModel, richWitnessSchedule]
    norm_num
  have hmono : (richProb richWitnessModel.T).real {ω | ∀ i : Fin 2,
      (1 - (1 / 4 : ℝ) / gammaParam richWitnessModel) * (richWitnessModel.T : ℝ) *
        lpeOptVal richWitnessModel * (1 - 36 * richWitnessSchedule.eps) -
      ((1 : ℕ) : ℝ) * richWitnessModel.wMax * (1 + (richWitnessSchedule.l : ℝ)) ≤
        ∑ t : Fin richWitnessModel.T, ∑ k : Bool,
          richWitnessInstance.reward t i (richWitnessInstance.arrival t ω) k ω * πA.X t ω k} ≤
      (richProb richWitnessModel.T).real {ω | ∀ i : Fin 2,
        (1471999983 : ℝ) ≤ ∑ t : Fin richWitnessModel.T, ∑ k : Bool,
          richWitnessInstance.reward t i (richWitnessInstance.arrival t ω) k ω * πA.X t ω k} :=
    measureReal_mono fun ω hω i ↦ hrew_le.trans (hω i)
  dsimp only [NI, η, θ, πA] at hprob ⊢
  exact hprob_le.trans (hprob.trans hmono)

end DomainApplications

end Papers.arxiv_2308_00281
