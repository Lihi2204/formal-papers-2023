module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Fady Alajaji, and Bahman
   Gharesifard, "Generating Preferential Attachment Graphs via a Pólya Urn with Expanding Colors",
   arXiv:2308.10197v2, https://arxiv.org/abs/2308.10197, DOI: https://doi.org/10.1017/nws.2024.3.
   Original paper copyright (c) 2023 Somya Singh, Fady Alajaji, and Bahman Gharesifard, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10197.Combinatorics
public import Papers.arxiv_2308_10197.UrnProcess

/-!
# Degree Distribution and Normalization for the Expanding-Color Pólya Urn (`arxiv-2308.10197`)

Formalizes the marginal draw-count probability mass functions, specializations, counterexamples
for the printed Corollary 2 expressions, and normalization theorems in Section 3 of Somya Singh,
Fady Alajaji, and Bahman Gharesifard, *Generating Preferential Attachment Graphs via a Pólya Urn
with Expanding Colors* (`main.tex`, Section 3, lines 256–445).

## Main declarations

- **Measure & PMF congruence**: `Papers.arxiv_2308_10197.polyaUrnMeasure_congr_pos`,
  `Papers.arxiv_2308_10197.pmfFormula_congr`.
- **Color draw-times events**: `Papers.arxiv_2308_10197.colorDrawTimes`,
  `Papers.arxiv_2308_10197.colorDrawEvent`,
  `Papers.arxiv_2308_10197.colorDrawTimes_card_eq_drawCount`,
  `Papers.arxiv_2308_10197.exists_preimage_frestrictLe_colorDrawEvent`,
  `Papers.arxiv_2308_10197.urnRatio_eq_on_colorDrawEvent`,
  `Papers.arxiv_2308_10197.measureReal_colorDrawEvent_eq_subsetWeight`.
- **General PMF**: `Papers.arxiv_2308_10197.measureReal_drawCount_eq_pmfFormula`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_eq_of_pos`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_eq_zero_case`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_eq_zero_of_gt`.
- **Constant-reinforcement PMF**: `Papers.arxiv_2308_10197.measureReal_drawCount_const_eq`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_constFun_eq`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_const_eq_of_pos`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_const_eq_zero_case`.
- **Unit-reinforcement PMF & counterexamples**: `measureReal_drawCount_one_eq`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_one_eq_of_pos`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_one_eq_zero_case`,
  `Papers.arxiv_2308_10197.not_measureReal_drawCount_one_eq_printed_pos`,
  `Papers.arxiv_2308_10197.not_forall_measureReal_drawCount_one_eq_printed_pos`,
  `Papers.arxiv_2308_10197.not_measureReal_drawCount_one_eq_printed_zero`,
  `Papers.arxiv_2308_10197.not_forall_measureReal_drawCount_one_eq_printed_zero`.
- **Normalization & intended-domain witnesses**:
  `Papers.arxiv_2308_10197.sum_measureReal_drawCount_const_eq_one`,
  `Papers.arxiv_2308_10197.sum_measureReal_drawCount_eq_one`,
  `Papers.arxiv_2308_10197.drawCount_two_two_varying_witness`,
  `Papers.arxiv_2308_10197.drawCount_one_two_const_two_witness`.

## Source correspondence

- Theorem 1 (Eq. (10), lines 260–333):
  `Papers.arxiv_2308_10197.measureReal_colorDrawEvent_eq_subsetWeight`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_eq_pmfFormula`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_eq_of_pos`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_eq_zero_case`.
- Corollary 1 (Eq. (16), lines 335–344):
  `Papers.arxiv_2308_10197.measureReal_drawCount_const_eq`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_constFun_eq`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_const_eq_of_pos`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_const_eq_zero_case`.
- Corollary 2 (Eq. (17), lines 346–354):
  `Papers.arxiv_2308_10197.measureReal_drawCount_one_eq`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_one_eq_of_pos`,
  `Papers.arxiv_2308_10197.measureReal_drawCount_one_eq_zero_case`,
  `Papers.arxiv_2308_10197.not_measureReal_drawCount_one_eq_printed_pos`,
  `Papers.arxiv_2308_10197.not_forall_measureReal_drawCount_one_eq_printed_pos`,
  `Papers.arxiv_2308_10197.not_measureReal_drawCount_one_eq_printed_zero`,
  `Papers.arxiv_2308_10197.not_forall_measureReal_drawCount_one_eq_printed_zero`.
- Theorem 2 (Eqs. (20), (22), lines 378–444):
  `Papers.arxiv_2308_10197.sum_measureReal_drawCount_const_eq_one`,
  `Papers.arxiv_2308_10197.sum_measureReal_drawCount_eq_one`.

## Implementation notes

In Corollary 2, Eq. (17) (`main.tex`, lines 349–350), two algebraic slips appear in the
specialization $\Delta_n = 1$:
1. For $1 \le k \le t - j + 1$ (line 349), the product $\prod_{p=j}^t$ omits the exclusion
   $p \notin \{i_1, \dots, i_k\}$ present in Eq. (16). At $t = 2, j = 2, k = 1$ with
   $\Delta_n = 1$, the actual probability is $1 / 3$ whereas the printed expression evaluates
   to $2 / 3$.
2. For $k = 0$ (line 350), $\frac{2\Gamma(t+1)}{\Gamma(j-1)\prod_{n=j-1}^{t-1}(2n+1)}$ has a
   pole at $j = 1$ (where the true probability is $0$) and writes $2\Gamma(t+1)$ in place of
   $2^{t-j+1}\Gamma(t)$ when $j \ge 2$. At $t = 2, j = 2$ with $\Delta_n = 1$ (all gamma
   arguments regular positive integers), the actual probability is $2 / 3$ whereas the printed
   expression evaluates to $4 / 3$.
-/

public section
noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory

namespace Papers.arxiv_2308_10197

/-! ### Measure and Formula Congruence -/

private lemma trajMeasure_congr {μ₀ : Measure (UrnStep 0)}
    {κ κ' : (n : ℕ) → Kernel ((i : Finset.Iic n) → UrnStep i) (UrnStep (n + 1))}
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (κ' n)] (h : κ = κ') :
    Kernel.trajMeasure μ₀ κ = Kernel.trajMeasure μ₀ κ' := by
  subst h; congr!

/-- Two positive reinforcement schedules agreeing on all `n ≥ 1` induce the same trajectory
measure `polyaUrnMeasure`. -/
theorem polyaUrnMeasure_congr_pos {Δ Δ' : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n)
    (h : ∀ n ≥ 1, Δ n = Δ' n) : polyaUrnMeasure Δ = polyaUrnMeasure Δ' := by
  have hΔ' : ∀ n ≥ 1, 0 < Δ' n := fun n hn ↦ h n hn ▸ hΔ n hn
  have hkern : urnKernel Δ = urnKernel Δ' := by
    funext n
    refine Kernel.ext fun x₀ ↦ ?_
    rw [urnKernel_apply_of_pos (fun k hk ↦ hΔ k (Finset.mem_Icc.mp hk).1),
      urnKernel_apply_of_pos (fun k hk ↦ hΔ' k (Finset.mem_Icc.mp hk).1)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmax : max 1 (n + 1) = n + 1 := Nat.max_eq_right (Nat.succ_pos n)
    have hx1 : 1 ≤ x.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hxn : x.val + 1 ≤ n + 1 := Nat.succ_le_of_lt (lt_of_lt_of_eq x.isLt hmax)
    have hratio : urnRatio Δ (x.val + 1) n (extendPrefix x₀) =
        urnRatio Δ' (x.val + 1) n (extendPrefix x₀) := by
      rw [urnRatio_eq Δ hx1 hxn, urnRatio_eq Δ' hx1 hxn]
      congr 2
      · exact Finset.sum_congr rfl fun m hm ↦ by
          rw [h m (hx1.trans (Finset.mem_Icc.mp hm).1)]
      · exact Finset.sum_congr rfl fun k hk ↦ h k (Finset.mem_Icc.mp hk).1
    rw [hratio]
  rw [polyaUrnMeasure_def, polyaUrnMeasure_def]
  exact trajMeasure_congr hkern

/-- For `1 ≤ j`, `pmfFormula Δ j t k` depends only on `Δ n` for `n ≥ 1`. -/
theorem pmfFormula_congr {Δ Δ' : ℕ → ℝ} (h : ∀ n ≥ 1, Δ n = Δ' n) {j t : ℕ} (hj : 1 ≤ j)
    (k : ℕ) : pmfFormula Δ j t k = pmfFormula Δ' j t k := by
  have hden : ∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m) =
      ∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ' m) :=
    Finset.prod_congr rfl fun n _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun m hm ↦ h m (Finset.mem_Icc.mp hm).1
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pmfFormula_zero, pmfFormula_zero, hden]; congr 1
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun l hl ↦ h l (Finset.mem_Icc.mp hl).1
  · rw [pmfFormula_of_ne_zero Δ j t hk, pmfFormula_of_ne_zero Δ' j t hk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmem := (mem_drawTimeTuples_iff.mp hi).2.1
    rw [hden]; congr 1
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ ↦ ?_)
      (Finset.prod_congr rfl fun p _ ↦ ?_)
    · congr 1
      exact Finset.sum_congr rfl fun b _ ↦ h (i b) (hj.trans (Finset.mem_Icc.mp (hmem b)).1)
    · congr 1; exact Finset.sum_congr rfl fun l hl ↦
        h l (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1

/-! ### Color Draw-Times Trajectory Events and Exact Subset Probability -/

/-- Set of time steps in `[j, t]` at which color `c_j` is drawn along trajectory `ω`. -/
def colorDrawTimes (j t : ℕ) (ω : UrnTraj) : Finset ℕ :=
  (Finset.Icc j t).filter (fun n ↦ drawnColor n ω = j)

lemma colorDrawTimes_def (j t : ℕ) (ω : UrnTraj) :
    colorDrawTimes j t ω = (Finset.Icc j t).filter (fun n ↦ drawnColor n ω = j) := by rfl

@[simp] lemma mem_colorDrawTimes_iff {j t n : ℕ} {ω : UrnTraj} :
    n ∈ colorDrawTimes j t ω ↔ j ≤ n ∧ n ≤ t ∧ drawnColor n ω = j := by
  rw [colorDrawTimes_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

lemma colorDrawTimes_subset_Icc (j t : ℕ) (ω : UrnTraj) :
    colorDrawTimes j t ω ⊆ Finset.Icc j t := by
  rw [colorDrawTimes_def]; exact Finset.filter_subset _ _

private lemma colorDrawTimes_succ {j t : ℕ} (hjt : j ≤ t + 1) (ω : UrnTraj) :
    colorDrawTimes j (t + 1) ω = if drawnColor (t + 1) ω = j then
      insert (t + 1) (colorDrawTimes j t ω) else colorDrawTimes j t ω := by
  have hIcc : Finset.Icc j (t + 1) = insert (t + 1) (Finset.Icc j t) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [colorDrawTimes_def, colorDrawTimes_def, hIcc, Finset.filter_insert]

private lemma colorDrawTimes_one_one (ω : UrnTraj) : colorDrawTimes 1 1 ω = {1} := by
  rw [colorDrawTimes_def, Finset.Icc_self, Finset.filter_singleton,
    ite_eq_left_iff.mpr fun h ↦ (h (drawnColor_one ω)).elim]

private lemma colorDrawTimes_self_of_two_le {j : ℕ} (ω : UrnTraj) :
    colorDrawTimes j j ω = if drawnColor j ω = j then {j} else ∅ := by
  rw [colorDrawTimes_def, Finset.Icc_self, Finset.filter_singleton]

/-- For `1 ≤ j`, the cardinality of `colorDrawTimes j t ω` equals `drawCount j t ω`. -/
theorem colorDrawTimes_card_eq_drawCount {j t : ℕ} (hj : 1 ≤ j) (ω : UrnTraj) :
    (colorDrawTimes j t ω).card = drawCount j t ω := by
  rw [colorDrawTimes_def, drawCount_def]; congr 1
  exact Finset.filter_congr fun n hn ↦ by simp [hj.trans (Finset.mem_Icc.mp hn).1]

/-- Event of trajectories whose draw times of color `c_j` in `[j, t]` equal `S`. -/
def colorDrawEvent (j t : ℕ) (S : Finset ℕ) : Set UrnTraj :=
  {ω | colorDrawTimes j t ω = S}

lemma colorDrawEvent_def (j t : ℕ) (S : Finset ℕ) :
    colorDrawEvent j t S = {ω | colorDrawTimes j t ω = S} := by rfl

@[simp] lemma mem_colorDrawEvent {j t : ℕ} {S : Finset ℕ} {ω : UrnTraj} :
    ω ∈ colorDrawEvent j t S ↔ colorDrawTimes j t ω = S := Iff.rfl

private lemma colorDrawTimes_extendPrefix_frestrictLe (j t : ℕ) (ω : UrnTraj) :
    colorDrawTimes j t (extendPrefix (frestrictLe t ω)) = colorDrawTimes j t ω := by
  rw [colorDrawTimes_def, colorDrawTimes_def]
  refine Finset.filter_congr fun n hn ↦ ?_
  rw [drawnColor_eq_of_frestrictLe_eq (Finset.mem_Icc.mp hn).2
    (frestrictLe_extendPrefix (frestrictLe t ω))]

lemma colorDrawEvent_eq_preimage_frestrictLe (j t : ℕ) (S : Finset ℕ) :
    colorDrawEvent j t S = frestrictLe t ⁻¹' {x₀ : (i : Finset.Iic t) → UrnStep i |
      colorDrawTimes j t (extendPrefix x₀) = S} := by
  ext ω; simp only [mem_colorDrawEvent, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [colorDrawTimes_extendPrefix_frestrictLe]

/-- `colorDrawEvent j t S` depends only on coordinates up to time `t` (`frestrictLe t`). -/
theorem exists_preimage_frestrictLe_colorDrawEvent (j t : ℕ) (S : Finset ℕ) :
    ∃ A : Set ((i : Finset.Iic t) → UrnStep i), colorDrawEvent j t S = frestrictLe t ⁻¹' A :=
  ⟨_, colorDrawEvent_eq_preimage_frestrictLe j t S⟩

lemma measurableSet_colorDrawEvent (j t : ℕ) (S : Finset ℕ) :
    MeasurableSet (colorDrawEvent j t S) := by
  rw [colorDrawEvent_eq_preimage_frestrictLe]
  exact (measurable_frestrictLe t) MeasurableSet.of_discrete

/-- On `colorDrawEvent j t S`, the urn ratio `urnRatio Δ j t ω` evaluates deterministically
in terms of `S`. -/
theorem urnRatio_eq_on_colorDrawEvent (Δ : ℕ → ℝ) {j t : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t + 1)
    {S : Finset ℕ} {ω : UrnTraj} (hω : ω ∈ colorDrawEvent j t S) :
    urnRatio Δ j t ω = (1 + ∑ b ∈ S, Δ b) / ((t + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 t, Δ m) := by
  rw [urnRatio_eq Δ hj hjt ω]
  have hsum_draw : ∑ n ∈ Finset.Icc j t, Δ n * drawIndicator n j ω = ∑ b ∈ S, Δ b := by
    have hcongr : ∀ n ∈ Finset.Icc j t,
        Δ n * drawIndicator n j ω = if drawnColor n ω = j then Δ n else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := hj.trans (Finset.mem_Icc.mp hn).1
      rw [drawIndicator_def]; simp only [hn1, true_and]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, ← colorDrawTimes_def,
      mem_colorDrawEvent.mp hω]
  rw [hsum_draw]

private lemma denom_succ_pos {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n) (t : ℕ) :
    0 < (t + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 t, Δ m := by
  have hsum : 0 ≤ ∑ m ∈ Finset.Icc 1 t, Δ m :=
    Finset.sum_nonneg fun m hm ↦ (hΔ m (Finset.mem_Icc.mp hm).1).le
  positivity

private lemma colorDrawEvent_succ_insert {j t : ℕ} (hjt : j ≤ t) {S₀ : Finset ℕ}
    (htnot : t + 1 ∉ S₀) :
    colorDrawEvent j (t + 1) (insert (t + 1) S₀) =
      colorDrawEvent j t S₀ ∩ {ω | drawnColor (t + 1) ω = j} := by
  ext ω; simp only [mem_colorDrawEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [colorDrawTimes_succ (hjt.trans (Nat.le_succ t)) ω]
  have hnot_ω : t + 1 ∉ colorDrawTimes j t ω := fun h ↦ by
    have := (mem_colorDrawTimes_iff.mp h).2.1; omega
  constructor
  · intro h; split_ifs at h with hcol
    · refine ⟨?_, hcol⟩
      have heq := congr_arg (fun T : Finset ℕ ↦ T.erase (t + 1)) h
      rwa [Finset.erase_insert hnot_ω, Finset.erase_insert htnot] at heq
    · have hmem : t + 1 ∈ colorDrawTimes j t ω := h ▸ Finset.mem_insert_self _ _
      exact (hnot_ω hmem).elim
  · rintro ⟨hS₀, hcol⟩; rw [ite_eq_left_iff.mpr fun hn ↦ (hn hcol).elim, hS₀]

private lemma colorDrawEvent_succ_of_notMem {j t : ℕ} (hjt : j ≤ t) {S : Finset ℕ}
    (htnot : t + 1 ∉ S) :
    colorDrawEvent j (t + 1) S = colorDrawEvent j t S ∩ {ω | drawnColor (t + 1) ω ≠ j} := by
  ext ω; simp only [mem_colorDrawEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [colorDrawTimes_succ (hjt.trans (Nat.le_succ t)) ω]
  constructor
  · intro h; split_ifs at h with hcol
    · exact (htnot (h ▸ Finset.mem_insert_self _ _)).elim
    · exact ⟨h, hcol⟩
  · rintro ⟨hS, hcol⟩; rw [ite_eq_right_iff.mpr fun hc ↦ (hcol hc).elim, hS]

private lemma measureReal_colorDrawEvent_base {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n)
    {j : ℕ} (hj : 1 ≤ j) {S : Finset ℕ} (hS : S ⊆ Finset.Icc j j) :
    (polyaUrnMeasure Δ).real (colorDrawEvent j j S) = subsetWeight Δ j j S := by
  rw [Finset.Icc_self, Finset.subset_singleton_iff] at hS
  rcases eq_or_ne j 1 with rfl | hj1
  · rcases hS with rfl | rfl
    · have hemp : colorDrawEvent 1 1 ∅ = ∅ := by
        ext ω; simp [mem_colorDrawEvent, colorDrawTimes_one_one]
      rw [hemp, measureReal_empty, subsetWeight_eq_zero_of_one_notMem Δ le_rfl (by simp)]
    · have huniv : colorDrawEvent 1 1 {1} = Set.univ := by
        ext ω; simp [mem_colorDrawEvent, colorDrawTimes_one_one]
      have hflt : ({1} : Finset ℕ).filter (· < 1) = ∅ := by decide
      rw [huniv, probReal_univ, subsetWeight_def, Finset.Icc_self, Finset.sdiff_self,
        Finset.prod_empty, mul_one, Finset.prod_singleton, hflt, Finset.sum_empty, add_zero,
        Nat.sub_self, Finset.Icc_self, Finset.prod_singleton]
      simp
  · have hj2 : 2 ≤ j := by omega
    have hmj : (j - 1) + 1 = j := Nat.sub_add_cancel hj
    have hden : 0 < (j : ℝ) + ∑ k ∈ Finset.Icc 1 (j - 1), Δ k := by
      have hpos := denom_succ_pos hΔ (j - 1)
      rwa [show (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) by exact_mod_cast hmj] at hpos
    have hr : ∀ ω : UrnTraj,
        urnRatio Δ j (j - 1) ω = 1 / ((j : ℝ) + ∑ k ∈ Finset.Icc 1 (j - 1), Δ k) := by
      intro ω; have htop := urnRatio_top Δ (j - 1) ω
      rwa [hmj, show (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) by exact_mod_cast hmj] at htop
    rcases hS with rfl | rfl
    · have hev : colorDrawEvent j j ∅ =
          frestrictLe (j - 1) ⁻¹' Set.univ ∩ {ω | drawnColor ((j - 1) + 1) ω ≠ j} := by
        ext ω; simp [mem_colorDrawEvent, colorDrawTimes_self_of_two_le, hmj]
      rw [hev, measureReal_inter_drawnColor_ne_eq_mul hΔ hj (by omega) (fun ω _ ↦ hr ω),
        Set.preimage_univ, probReal_univ, mul_one, subsetWeight_def, Finset.prod_empty, one_mul,
        Finset.Icc_self, Finset.sdiff_empty, Finset.prod_singleton, Finset.sdiff_empty,
        Finset.Icc_self, Finset.prod_singleton,
        show (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) by exact_mod_cast hmj]
      field_simp [hden.ne']; ring
    · have hev : colorDrawEvent j j {j} =
          frestrictLe (j - 1) ⁻¹' Set.univ ∩ {ω | drawnColor ((j - 1) + 1) ω = j} := by
        ext ω; simp [mem_colorDrawEvent, colorDrawTimes_self_of_two_le, hmj]
      have hflt : ({j} : Finset ℕ).filter (· < j) = ∅ := by simp
      rw [hev, measureReal_inter_drawnColor_eq_mul hΔ hj (by omega) (fun ω _ ↦ hr ω),
        Set.preimage_univ, probReal_univ, mul_one, subsetWeight_def, Finset.Icc_self,
        Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.prod_singleton, hflt,
        Finset.sum_empty, add_zero, Finset.Icc_self, Finset.prod_singleton,
        show (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) by exact_mod_cast hmj]

/-- Exact probability of `colorDrawEvent j t S` equals `subsetWeight Δ j t S` for `1 ≤ j ≤ t`
and `S ⊆ Finset.Icc j t`. -/
theorem measureReal_colorDrawEvent_eq_subsetWeight {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n)
    {j t : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc j t) :
    (polyaUrnMeasure Δ).real (colorDrawEvent j t S) = subsetWeight Δ j t S := by
  induction t, hjt using Nat.le_induction generalizing S with
  | base => exact measureReal_colorDrawEvent_base hΔ hj hS
  | succ t hjt ih =>
    have ht1 : 1 ≤ t := hj.trans hjt
    have hden := denom_succ_pos hΔ t
    by_cases htmem : t + 1 ∈ S
    · set S₀ := S.erase (t + 1)
      have htnot : t + 1 ∉ S₀ := Finset.notMem_erase (t + 1) S
      have hS₀ : S₀ ⊆ Finset.Icc j t := fun x hx ↦ by
        have hxS := Finset.mem_Icc.mp (hS (Finset.erase_subset _ _ hx))
        have hxne : x ≠ t + 1 := Finset.ne_of_mem_erase hx
        exact Finset.mem_Icc.mpr ⟨hxS.1, by omega⟩
      have hS_ins : insert (t + 1) S₀ = S := Finset.insert_erase htmem
      have hr : ∀ ω ∈ frestrictLe t ⁻¹' {x₀ : (i : Finset.Iic t) → UrnStep i |
            colorDrawTimes j t (extendPrefix x₀) = S₀},
          urnRatio Δ j t ω =
            (1 + ∑ b ∈ S₀, Δ b) / ((t + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 t, Δ m) := by
        intro ω hω; rw [← colorDrawEvent_eq_preimage_frestrictLe] at hω
        exact urnRatio_eq_on_colorDrawEvent Δ hj (hjt.trans (Nat.le_succ t)) hω
      rw [← hS_ins, colorDrawEvent_succ_insert hjt htnot,
        colorDrawEvent_eq_preimage_frestrictLe,
        measureReal_inter_drawnColor_eq_mul hΔ hj (hjt.trans (Nat.le_succ t)) hr,
        ← colorDrawEvent_eq_preimage_frestrictLe, ih ht1 hS₀,
        subsetWeight_succ_insert Δ (hjt.trans (Nat.le_succ t)) ht1 hS₀]
      ring
    · have hS₀ : S ⊆ Finset.Icc j t := fun x hx ↦ by
        have hxS := Finset.mem_Icc.mp (hS hx)
        have hxne : x ≠ t + 1 := fun heq ↦ htmem (heq ▸ hx)
        exact Finset.mem_Icc.mpr ⟨hxS.1, by omega⟩
      have hr : ∀ ω ∈ frestrictLe t ⁻¹' {x₀ : (i : Finset.Iic t) → UrnStep i |
            colorDrawTimes j t (extendPrefix x₀) = S},
          urnRatio Δ j t ω =
            (1 + ∑ b ∈ S, Δ b) / ((t + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 t, Δ m) := by
        intro ω hω; rw [← colorDrawEvent_eq_preimage_frestrictLe] at hω
        exact urnRatio_eq_on_colorDrawEvent Δ hj (hjt.trans (Nat.le_succ t)) hω
      rw [colorDrawEvent_succ_of_notMem hjt htmem, colorDrawEvent_eq_preimage_frestrictLe,
        measureReal_inter_drawnColor_ne_eq_mul hΔ hj (hjt.trans (Nat.le_succ t)) hr,
        ← colorDrawEvent_eq_preimage_frestrictLe, ih ht1 hS₀,
        subsetWeight_succ_of_subset Δ (hjt.trans (Nat.le_succ t)) ht1 hS₀]
      have hS_1t : S ⊆ Finset.Icc 1 t := fun x hx ↦
        Finset.mem_Icc.mpr ⟨hj.trans (Finset.mem_Icc.mp (hS₀ hx)).1, (Finset.mem_Icc.mp (hS₀ hx)).2⟩
      have hsdiff := Finset.sum_sdiff (f := Δ) hS_1t
      have hfrac : 1 - (1 + ∑ b ∈ S, Δ b) / ((t + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 t, Δ m) =
          ((t : ℝ) + ∑ l ∈ Finset.Icc 1 t \ S, Δ l) /
            ((t + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 t, Δ m) := by
        field_simp [hden.ne']; linarith
      rw [hfrac]; ring

/-! ### General Draw-Count Probability Mass Function -/

private lemma setOf_drawCount_eq_biUnion_colorDrawEvent {j t k : ℕ} (hj : 1 ≤ j) :
    {ω : UrnTraj | drawCount j t ω = k} =
      ⋃ S ∈ (Finset.Icc j t).powersetCard k, colorDrawEvent j t S := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_colorDrawEvent, Finset.mem_powersetCard]
  refine ⟨fun h ↦ ⟨colorDrawTimes j t ω, ⟨colorDrawTimes_subset_Icc j t ω, ?_⟩, rfl⟩, ?_⟩
  · rw [colorDrawTimes_card_eq_drawCount hj ω, h]
  · rintro ⟨S, ⟨_, hcard⟩, hS⟩
    rw [← colorDrawTimes_card_eq_drawCount hj ω, hS, hcard]

private lemma pairwiseDisjoint_colorDrawEvent (j t : ℕ) (U : Finset (Finset ℕ)) :
    (U : Set (Finset ℕ)).PairwiseDisjoint (colorDrawEvent j t) := by
  intro S₁ _ S₂ _ hne
  refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
  rw [mem_colorDrawEvent] at h₁ h₂; exact h₁.symm.trans h₂

/-- Closed-form probability mass function for the draw count `drawCount j t` under positive
time-varying reinforcements `Δ n > 0` (`n ≥ 1`), valid for all `k : ℕ`. -/
theorem measureReal_drawCount_eq_pmfFormula {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n)
    {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (k : ℕ) :
    (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} = pmfFormula Δ j t k := by
  rw [setOf_drawCount_eq_biUnion_colorDrawEvent hj,
    measureReal_biUnion_finset (pairwiseDisjoint_colorDrawEvent j t _)
      (fun S _ ↦ measurableSet_colorDrawEvent j t S)]
  have hsum : ∑ S ∈ (Finset.Icc j t).powersetCard k,
        (polyaUrnMeasure Δ).real (colorDrawEvent j t S) =
      ∑ S ∈ (Finset.Icc j t).powersetCard k, subsetWeight Δ j t S :=
    Finset.sum_congr rfl fun S hS ↦
      measureReal_colorDrawEvent_eq_subsetWeight hΔ ht hj hjt (Finset.mem_powersetCard.mp hS).1
  rw [hsum, sum_subsetWeight_eq_pmfFormula]

/-- Explicit positive-count formula (`1 ≤ k`, vanishing for `k > t - j + 1`) for the probability
mass function of `drawCount j t` under positive time-varying reinforcements `Δ n > 0` (`n ≥ 1`). -/
theorem measureReal_drawCount_eq_of_pos {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n)
    {t j k : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (hk : 1 ≤ k) :
    (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} =
      ∑ i ∈ drawTimeTuples j k t,
        ((∏ a : Fin k, (1 + ∑ b ∈ Finset.univ.filter (· < a), Δ (i b))) *
          (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
            ((p - 1 : ℝ) + ∑ l ∈ (Finset.Icc 1 (p - 1)).filter (· ∉ tupleRange i), Δ l))) /
          (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m)) := by
  rw [measureReal_drawCount_eq_pmfFormula hΔ ht hj hjt k,
    pmfFormula_of_ne_zero Δ j t (Nat.one_le_iff_ne_zero.mp hk)]

/-- Explicit zero-count formula (`k = 0`) for the probability mass function of `drawCount j t`
under positive time-varying reinforcements `Δ n > 0` (`n ≥ 1`). -/
theorem measureReal_drawCount_eq_zero_case {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n)
    {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    (polyaUrnMeasure Δ).real {ω | drawCount j t ω = 0} =
      (∏ p ∈ Finset.Icc j t, ((p - 1 : ℝ) + ∑ l ∈ Finset.Icc 1 (p - 1), Δ l)) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m)) := by
  rw [measureReal_drawCount_eq_pmfFormula hΔ ht hj hjt 0, pmfFormula_zero]

/-- For `1 ≤ j ≤ t` and `k > t - j + 1`, `{ω | drawCount j t ω = k}` has probability `0`. -/
theorem measureReal_drawCount_eq_zero_of_gt (Δ : ℕ → ℝ) {t j k : ℕ}
    (hj : 1 ≤ j) (hjt : j ≤ t) (hkt : t - j + 1 < k) :
    (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} = 0 := by
  have hemp : {ω : UrnTraj | drawCount j t ω = k} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro heq; have hle := drawCount_le hj hjt ω; omega
  rw [hemp, measureReal_empty]

/-! ### Constant-Reinforcement Specialization -/

/-- Closed-form probability mass function for `drawCount j t` when `Δ n = δ > 0` for all
`n ≥ 1`. -/
theorem measureReal_drawCount_const_eq {Δ : ℕ → ℝ} {δ : ℝ} (hΔ : ∀ n ≥ 1, Δ n = δ)
    (hδ : 0 < δ) {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (k : ℕ) :
    (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} = pmfFormulaConst δ j t k := by
  have hpos : ∀ n ≥ 1, 0 < Δ n := fun n hn ↦ hΔ n hn ▸ hδ
  rw [polyaUrnMeasure_congr_pos hpos hΔ,
    measureReal_drawCount_eq_pmfFormula (fun _ _ ↦ hδ) ht hj hjt k,
    pmfFormula_const_eq_pmfFormulaConst δ hj]

/-- Closed-form probability mass function for `drawCount j t` under constant schedule
`fun _ ↦ δ` with `0 < δ`. -/
theorem measureReal_drawCount_constFun_eq {δ : ℝ} (hδ : 0 < δ) {t j : ℕ}
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (k : ℕ) :
    (polyaUrnMeasure (fun _ ↦ δ)).real {ω | drawCount j t ω = k} = pmfFormulaConst δ j t k :=
  measureReal_drawCount_const_eq (fun _ _ ↦ rfl) hδ ht hj hjt k

/-- Explicit positive-count formula (`1 ≤ k`, vanishing for `k > t - j + 1`) for the probability
mass function of `drawCount j t` when `Δ n = δ > 0` for all `n ≥ 1`. -/
theorem measureReal_drawCount_const_eq_of_pos {Δ : ℕ → ℝ} {δ : ℝ} (hΔ : ∀ n ≥ 1, Δ n = δ)
    (hδ : 0 < δ) {t j k : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (hk : 1 ≤ k) :
    (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} =
      ∑ i ∈ drawTimeTuples j k t,
        ((∏ a : Fin k, (1 + (a.val : ℝ) * δ)) *
          (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
            ((p - 1 : ℝ) * (δ + 1) - δ * ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0))) /
          (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((δ + 1) * (n : ℝ) + 1)) := by
  rw [measureReal_drawCount_const_eq hΔ hδ ht hj hjt k,
    pmfFormulaConst_of_ne_zero δ j t (Nat.one_le_iff_ne_zero.mp hk)]

/-- Explicit zero-count formula (`k = 0`) for the probability mass function of `drawCount j t`
when `Δ n = δ > 0` for all `n ≥ 1`. -/
theorem measureReal_drawCount_const_eq_zero_case {Δ : ℕ → ℝ} {δ : ℝ} (hΔ : ∀ n ≥ 1, Δ n = δ)
    (hδ : 0 < δ) {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    (polyaUrnMeasure Δ).real {ω | drawCount j t ω = 0} =
      (∏ p ∈ Finset.Icc j t, (p - 1 : ℝ) * (δ + 1)) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((δ + 1) * (n : ℝ) + 1)) := by
  rw [measureReal_drawCount_const_eq hΔ hδ ht hj hjt 0, pmfFormulaConst_zero]

/-! ### Unit-Reinforcement Specialization and Counterexamples -/

/-- Repaired Gamma-function probability mass function for `drawCount j t` when `Δ n = 1` for
all `n ≥ 1`. -/
theorem measureReal_drawCount_one_eq {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, Δ n = 1) {t j : ℕ}
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (k : ℕ) :
    (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} = pmfFormulaOne j t k := by
  rw [measureReal_drawCount_const_eq hΔ one_pos ht hj hjt k,
    pmfFormulaConst_one_eq_pmfFormulaOne ht hj hjt]

/-- Repaired explicit positive-count Gamma-function formula (`1 ≤ k`, vanishing for
`k > t - j + 1`) for the probability mass function of `drawCount j t` when `Δ n = 1` for all
`n ≥ 1`. -/
theorem measureReal_drawCount_one_eq_of_pos {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, Δ n = 1)
    {t j k : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (hk : 1 ≤ k) :
    (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} =
      ∑ i ∈ drawTimeTuples j k t,
        (Real.Gamma ((k : ℝ) + 1) * ∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
          (2 * (p - 1 : ℝ) - ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0)) /
          (∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1)) := by
  rw [measureReal_drawCount_one_eq hΔ ht hj hjt k,
    pmfFormulaOne_of_ne_zero j t (Nat.one_le_iff_ne_zero.mp hk)]

/-- Repaired explicit zero-count Gamma-function formula (`k = 0`) for the probability mass
function of `drawCount j t` when `Δ n = 1` for all `n ≥ 1`, separating `j = 1` (probability `0`)
from `j ≥ 2`. -/
theorem measureReal_drawCount_one_eq_zero_case {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, Δ n = 1)
    {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    (polyaUrnMeasure Δ).real {ω | drawCount j t ω = 0} =
      if j = 1 then 0 else (2 ^ (t - j + 1) * Real.Gamma (t : ℝ)) /
        (Real.Gamma ((j - 1 : ℕ) : ℝ) * ∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1)) := by
  rw [measureReal_drawCount_one_eq hΔ ht hj hjt 0, pmfFormulaOne_zero]

/-- Explicit counterexample at `t = 2, j = 2, k = 1, Δ = fun _ ↦ 1` refuting the printed
positive-`k` unit-reinforcement formula (whose missing `p ∉ tupleRange i` filter doubles `1 / 3`
to `2 / 3`). -/
theorem not_measureReal_drawCount_one_eq_printed_pos :
    (1 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 2 ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 - 2 + 1 ∧
        ∀ n ≥ 1, (fun _ ↦ (1 : ℝ)) n = 1) ∧
      (polyaUrnMeasure (fun _ ↦ 1)).real {ω | drawCount 2 2 ω = 1} = 1 / 3 ∧
      pmfFormulaOnePrintedPos 2 2 1 = 2 / 3 ∧
      (polyaUrnMeasure (fun _ ↦ 1)).real {ω | drawCount 2 2 ω = 1} ≠
        pmfFormulaOnePrintedPos 2 2 1 := by
  have hprob : (polyaUrnMeasure (fun _ ↦ 1)).real {ω | drawCount 2 2 ω = 1} = 1 / 3 := by
    rw [measureReal_drawCount_one_eq (fun _ _ ↦ rfl) (by omega) (by omega) (le_rfl) 1,
      pmfFormulaOne_two_two_one]
  refine ⟨⟨by omega, by omega, le_rfl, le_rfl, by omega, fun _ _ ↦ rfl⟩,
    hprob, pmfFormulaOnePrintedPos_two_two_one, ?_⟩
  rw [hprob, pmfFormulaOnePrintedPos_two_two_one]; norm_num

/-- Universal negation of the literal printed positive-`k` unit-reinforcement formula. -/
theorem not_forall_measureReal_drawCount_one_eq_printed_pos :
    ¬ ∀ (t j k : ℕ), 1 ≤ t → 1 ≤ j → j ≤ t → 1 ≤ k → k ≤ t - j + 1 →
      (polyaUrnMeasure (fun _ ↦ 1)).real {ω | drawCount j t ω = k} =
        ∑ i ∈ drawTimeTuples j k t,
          (Real.Gamma ((k : ℝ) + 1) * ∏ p ∈ Finset.Icc j t,
            (2 * (p - 1 : ℝ) - ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0)) /
            (∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1)) := by
  intro h
  have h221 := h 2 2 1 (by omega) (by omega) le_rfl le_rfl (by omega)
  rw [← pmfFormulaOnePrintedPos_def] at h221
  exact not_measureReal_drawCount_one_eq_printed_pos.2.2.2 h221

/-- Explicit counterexample at `t = 2, j = 2, Δ = fun _ ↦ 1` refuting the printed `k = 0`
unit-reinforcement formula (regular gamma arguments `t + 1 = 3` and `j - 1 = 1`, yielding
actual probability `2 / 3` versus printed value `4 / 3`). -/
theorem not_measureReal_drawCount_one_eq_printed_zero :
    (polyaUrnMeasure (fun _ ↦ 1)).real {ω | drawCount 2 2 ω = 0} = 2 / 3 ∧
      pmfFormulaOnePrintedZero 2 2 = 4 / 3 ∧
      (polyaUrnMeasure (fun _ ↦ 1)).real {ω | drawCount 2 2 ω = 0} ≠
        pmfFormulaOnePrintedZero 2 2 := by
  have hprob : (polyaUrnMeasure (fun _ ↦ 1)).real {ω | drawCount 2 2 ω = 0} = 2 / 3 := by
    rw [measureReal_drawCount_one_eq (fun _ _ ↦ rfl) (by omega) (by omega) le_rfl 0,
      pmfFormulaOne_two_two_zero]
  refine ⟨hprob, pmfFormulaOnePrintedZero_two_two, ?_⟩
  rw [hprob, pmfFormulaOnePrintedZero_two_two]; norm_num

/-- Universal negation of the literal printed `k = 0` unit-reinforcement formula. -/
theorem not_forall_measureReal_drawCount_one_eq_printed_zero :
    ¬ ∀ (t j : ℕ), 1 ≤ t → 1 ≤ j → j ≤ t →
      (polyaUrnMeasure (fun _ ↦ 1)).real {ω | drawCount j t ω = 0} =
        (2 * Real.Gamma ((t : ℝ) + 1)) /
          (Real.Gamma ((j - 1 : ℕ) : ℝ) * ∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1)) := by
  intro h
  have h22 := h 2 2 (by omega) (by omega) le_rfl
  rw [← pmfFormulaOnePrintedZero_def] at h22
  exact not_measureReal_drawCount_one_eq_printed_zero.2.2 h22

/-! ### Probability Mass Function Normalization and Intended-Domain Witnesses -/

/-- For constant reinforcement `Δ n = δ > 0` (`n ≥ 1`), the marginal probabilities of
`drawCount j t` sum to `1` over `0 ≤ k ≤ t - j + 1`. -/
theorem sum_measureReal_drawCount_const_eq_one {Δ : ℕ → ℝ} {δ : ℝ}
    (hΔ : ∀ n ≥ 1, Δ n = δ) (hδ : 0 < δ) {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    ∑ k ∈ Finset.Icc 0 (t - j + 1), (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} = 1 := by
  have hcongr : ∑ k ∈ Finset.Icc 0 (t - j + 1),
        (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} =
      ∑ k ∈ Finset.Icc 0 (t - j + 1), pmfFormulaConst δ j t k :=
    Finset.sum_congr rfl fun k _ ↦ measureReal_drawCount_const_eq hΔ hδ ht hj hjt k
  rw [hcongr, sum_pmfFormulaConst_eq_one hδ.le ht hj hjt]

/-- For any positive time-varying reinforcement schedule `Δ n > 0` (`n ≥ 1`), the marginal
probabilities of `drawCount j t` sum to `1` over `0 ≤ k ≤ t - j + 1`. -/
theorem sum_measureReal_drawCount_eq_one {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n)
    {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    ∑ k ∈ Finset.Icc 0 (t - j + 1), (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} = 1 := by
  let Δ' : ℕ → ℝ := fun n ↦ if n = 0 then 1 else Δ n
  have hagree : ∀ n ≥ 1, Δ n = Δ' n := fun n hn ↦ by
    dsimp [Δ']; rw [ite_eq_right_iff.mpr fun h0 ↦ by omega]
  have hnonneg : ∀ m, 0 ≤ Δ' m := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp [Δ']
    · dsimp [Δ']; rw [ite_eq_right_iff.mpr fun h0 ↦ (hm h0).elim]
      exact (hΔ m (Nat.one_le_iff_ne_zero.mpr hm)).le
  have hcongr : ∑ k ∈ Finset.Icc 0 (t - j + 1),
        (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} =
      ∑ k ∈ Finset.Icc 0 (t - j + 1), pmfFormula Δ' j t k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [measureReal_drawCount_eq_pmfFormula hΔ ht hj hjt k, pmfFormula_congr hagree hj k]
  rw [hcongr, sum_pmfFormula_eq_one hnonneg ht hj hjt]

private lemma drawTimeTuples_two_one_two_local : drawTimeTuples 2 1 2 = {fun _ ↦ 2} := by
  ext i; simp only [mem_drawTimeTuples_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hmem, _⟩ ↦ funext fun a ↦ by have := Finset.mem_Icc.mp (hmem a); omega, ?_⟩
  rintro rfl; refine ⟨fun a b hab ↦ ?_, fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by omega⟩
  fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)

private lemma drawTimeTuples_one_one_two_local : drawTimeTuples 1 1 2 = {fun _ ↦ 1} := by
  ext i; simp only [mem_drawTimeTuples_one_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, _, h1⟩ ↦ funext fun a ↦ ?_, ?_⟩
  · have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    exact ha ▸ h1 Nat.zero_lt_one
  · rintro rfl; refine ⟨fun a b hab ↦ ?_, fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, ?_⟩
    · fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
    · intro _; rfl

private lemma drawTimeTuples_one_two_two_local :
    drawTimeTuples 1 2 2 = {fun a : Fin 2 ↦ a.val + 1} := by
  ext i; simp only [mem_drawTimeTuples_one_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hmono, hmem, h1⟩ ↦ funext fun a ↦ ?_, ?_⟩
  · have h0 : i ⟨0, Nat.succ_pos 1⟩ = 1 := h1 (Nat.succ_pos 1)
    have hlt : i ⟨0, Nat.succ_pos 1⟩ < i ⟨1, by decide⟩ := hmono (by decide)
    have htop := (Finset.mem_Icc.mp (hmem ⟨1, by decide⟩)).2
    fin_cases a
    · exact h0
    · dsimp only; omega
  · rintro rfl; refine ⟨fun a b hab ↦ Nat.succ_lt_succ hab, fun a ↦ ?_, fun _ ↦ rfl⟩
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), a.isLt⟩

/-- Intended-domain witness for time-varying reinforcements (`Δ 0 = -5`, `Δ n = n` for `n ≥ 1`):
verifies positivity on `n ≥ 1`, exact draw-count probabilities at `t = 2, j = 2`, and
normalization. -/
theorem drawCount_two_two_varying_witness :
    let Δ : ℕ → ℝ := fun n ↦ if n = 0 then -5 else (n : ℝ)
    (∀ n ≥ 1, 0 < Δ n) ∧
      (polyaUrnMeasure Δ).real {ω | drawCount 2 2 ω = 0} = 2 / 3 ∧
      (polyaUrnMeasure Δ).real {ω | drawCount 2 2 ω = 1} = 1 / 3 ∧
      ∑ k ∈ Finset.Icc 0 (2 - 2 + 1), (polyaUrnMeasure Δ).real {ω | drawCount 2 2 ω = k} = 1 := by
  intro Δ
  have hΔ : ∀ n ≥ 1, 0 < Δ n := fun n hn ↦ by
    dsimp [Δ]; rw [ite_eq_right_iff.mpr fun h0 ↦ by omega]; exact_mod_cast hn
  have h0 : (polyaUrnMeasure Δ).real {ω | drawCount 2 2 ω = 0} = 2 / 3 := by
    rw [measureReal_drawCount_eq_zero_case hΔ (by omega) (by omega) le_rfl]
    simp only [Δ, Finset.Icc_self, Finset.prod_singleton, Finset.sum_singleton, Nat.reduceSub]
    norm_num
  have h1 : (polyaUrnMeasure Δ).real {ω | drawCount 2 2 ω = 1} = 1 / 3 := by
    rw [measureReal_drawCount_eq_of_pos hΔ (by omega) (by omega) le_rfl le_rfl,
      drawTimeTuples_two_one_two_local, Finset.sum_singleton]
    have hflt : (Finset.Icc 2 2).filter (· ∉ tupleRange (fun _ : Fin 1 ↦ 2)) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, mem_tupleRange_iff, Finset.notMem_empty,
        iff_false, not_and, not_not]
      intro hx; have hx2 : x = 2 := by omega
      exact ⟨0, hx2.symm⟩
    rw [hflt, Finset.prod_empty, mul_one, Fin.prod_univ_one]
    simp only [Δ, Nat.reduceSub, Finset.Icc_self, Finset.prod_singleton, Finset.sum_singleton]
    norm_num
  exact ⟨hΔ, h0, h1, sum_measureReal_drawCount_eq_one hΔ (by omega) (by omega) le_rfl⟩

/-- Intended-domain witness for non-unit constant reinforcement (`δ = 2`) at `t = 2, j = 1`:
verifies exact probabilities `0, 1 / 4, 3 / 4` and normalization. -/
theorem drawCount_one_two_const_two_witness :
    (0 < (2 : ℝ)) ∧
      (polyaUrnMeasure (fun _ ↦ 2)).real {ω | drawCount 1 2 ω = 0} = 0 ∧
      (polyaUrnMeasure (fun _ ↦ 2)).real {ω | drawCount 1 2 ω = 1} = 1 / 4 ∧
      (polyaUrnMeasure (fun _ ↦ 2)).real {ω | drawCount 1 2 ω = 2} = 3 / 4 ∧
      ∑ k ∈ Finset.Icc 0 (2 - 1 + 1),
        (polyaUrnMeasure (fun _ ↦ 2)).real {ω | drawCount 1 2 ω = k} = 1 := by
  have h0 : (polyaUrnMeasure (fun _ ↦ 2)).real {ω | drawCount 1 2 ω = 0} = 0 := by
    rw [measureReal_drawCount_const_eq_zero_case (fun _ _ ↦ rfl) (by norm_num)
      (by omega) le_rfl (by omega)]
    rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (by norm_num), zero_div]
  have h1 : (polyaUrnMeasure (fun _ ↦ 2)).real {ω | drawCount 1 2 ω = 1} = 1 / 4 := by
    rw [measureReal_drawCount_const_eq_of_pos (fun _ _ ↦ rfl) (by norm_num)
      (by omega) le_rfl (by omega) le_rfl,
      drawTimeTuples_one_one_two_local, Finset.sum_singleton]
    have hflt : (Finset.Icc 1 2).filter (· ∉ tupleRange (fun _ : Fin 1 ↦ 1)) = {2} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, mem_tupleRange_iff, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hx1, hx2⟩, hne⟩ ↦ by
        have hxne : x ≠ 1 := fun h ↦ hne ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩
        omega, fun hx ↦ hx ▸ ⟨⟨by omega, le_rfl⟩, fun ⟨_, h⟩ ↦ by omega⟩⟩
    rw [hflt, Finset.prod_singleton]
    have hIcc01 : Finset.Icc 0 1 = {0, 1} := by decide
    simp only [Nat.reduceSub, hIcc01, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, Fin.prod_univ_one, Fin.val_zero,
      CharP.cast_eq_zero, zero_mul, add_zero, one_mul, Nat.cast_ofNat, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero]
    norm_num
  have h2 : (polyaUrnMeasure (fun _ ↦ 2)).real {ω | drawCount 1 2 ω = 2} = 3 / 4 := by
    rw [measureReal_drawCount_const_eq_of_pos (fun _ _ ↦ rfl) (by norm_num)
      (by omega) le_rfl (by omega) (by omega),
      drawTimeTuples_one_two_two_local, Finset.sum_singleton]
    have hflt : (Finset.Icc 1 2).filter (· ∉ tupleRange (fun a : Fin 2 ↦ a.val + 1)) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, mem_tupleRange_iff, Finset.notMem_empty,
        iff_false, not_and, not_not]
      rintro ⟨hx1, hx2⟩; exact ⟨⟨x - 1, by omega⟩, by dsimp; omega⟩
    rw [hflt, Finset.prod_empty, mul_one]
    have hIcc01 : Finset.Icc 0 1 = {0, 1} := by decide
    simp only [Nat.reduceSub, hIcc01, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, Fin.prod_univ_two, Fin.val_zero,
      CharP.cast_eq_zero, zero_mul, add_zero, one_mul, Fin.val_one, Nat.cast_one, mul_zero]
    norm_num
  exact ⟨by norm_num, h0, h1, h2,
    sum_measureReal_drawCount_const_eq_one (fun _ _ ↦ rfl) (by norm_num)
      (by omega) le_rfl (by omega)⟩

end Papers.arxiv_2308_10197
