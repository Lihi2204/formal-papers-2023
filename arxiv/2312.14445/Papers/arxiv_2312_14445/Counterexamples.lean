module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Bender, S. E. Ferrando, K. Gajewski, A.
   L. Gonzalez, "Superhedging Supermartingales", arXiv:2312.14445,
   https://arxiv.org/abs/2312.14445. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14445.ContinuityCriteria
public import Papers.arxiv_2312_14445.Duality

/-!
# Counterexample to `(L)`-a.e. and Intended-Domain Non-Vacuity Witness

This module formalizes the compiled counterexample at the end of Section 7 of
Bender–Ferrando–Gajewski–Gonzalez (*Superhedging Supermartingales*, `arXiv:2312.14445`), together
with a concrete trajectorially complete intended-domain witness containing a genuine type II
arbitrage node and satisfying `(H.3)`, `(L)`-a.e., and `(H.1)`. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_14445.ex3Space`: trajectory space `{S^{+,-}, S^0, S^-} ∪ {S^{+,n} | n}`
  in which unconditional `(L)` holds via the constant trajectory `S^0` while `(L)`-a.e. fails.
* `Papers.arxiv_2312_14445.ex3Space_propertyL0`: unconditional continuity from below `(L)` on
  `ex3Space`.
* `Papers.arxiv_2312_14445.ex3Space_overlineSigma_one_eq_bot`,
  `Papers.arxiv_2312_14445.ex3Space_not_propertyL_one`: `σ̄_1 f(S^{+,-}) = -∞` for every real
  payoff `f`, and consequent failure of `(L_{(S^{+,-}, 1)})`.
* `Papers.arxiv_2312_14445.ex3Space_overlineI0_plusMinus_ge`,
  `Papers.arxiv_2312_14445.ex3Space_overlineI0_minus_ge`,
  `Papers.arxiv_2312_14445.ex3Space_overlineI0_zero_eq_one`,
  `Papers.arxiv_2312_14445.ex3Space_not_assumptionLAE`: lower bounds `Ī(1_{S^{+,-}}) ≥ 1/6`,
  `Ī(1_{S^-}) ≥ 1/2`, exact evaluation `Ī(1_{S^0}) = 1`, and failure of `(L)`-a.e.
* `Papers.arxiv_2312_14445.ex3Process`,
  `Papers.arxiv_2312_14445.ex3Process_overlineSigma0_eq_one`,
  `Papers.arxiv_2312_14445.ex3Process_isSupermartingale`,
  `Papers.arxiv_2312_14445.ex3Process_decomp_delta_ge_one`: a trajectorial supermartingale on
  `ex3Space` admitting no `δ`-error Doob–Meyer decomposition whenever `0 < δ_0 < 1`.
* `Papers.arxiv_2312_14445.h3WitnessSpace`,
  `Papers.arxiv_2312_14445.h3WitnessSpace_isTrajComplete`,
  `Papers.arxiv_2312_14445.h3WitnessSpace_has_typeII`,
  `Papers.arxiv_2312_14445.h3WitnessSpace_conditionH3`,
  `Papers.arxiv_2312_14445.h3WitnessSpace_assumptionLAE_and_H1`: trajectorially complete space
  containing a genuine type II arbitrage node and satisfying `(H.3)`, `(L)`-a.e., and `(H.1)`.

## Source correspondence

Reference: `main.tex` (`arXiv:2312.14445`).

* Section 7 second example, introduction and part (a):
  `ex3S0`, `ex3SMinus`, `ex3SPlusMinus`, `ex3SPlus`, `ex3Space`, `ex3Space_propertyL0`,
  `ex3Space_overlineSigma_one_eq_bot`, `ex3Space_not_propertyL_one`,
  `ex3Space_overlineI0_plusMinus_ge`, `ex3Space_overlineI0_minus_ge`,
  `ex3Space_overlineI0_zero_eq_one`, `ex3Space_not_assumptionLAE`.
* Section 7 second example, part (b): `ex3Payoff`, `ex3Process`,
  `ex3Process_overlineSigma0_eq_one`, `ex3Process_isSupermartingale`,
  `ex3Process_decomp_delta_ge_one`, `ex3Process_not_decomposition`.

## Formalization Notes

In the proof of part (a) around `\eqref{eq:hilf0009}` (`arXiv:2312.14445`), the trajectory
`S^{+,-}` becomes constant from time `2` rather than time `1`, so inequality `(I)` (`v + a - b/2
≥ 1`) arises at `(S = S^{+,-}, k = 2)` rather than `k = 1`, and the combination `2(I) + (II) +
3(III)` gives `6 v ≥ 2`, i.e. `v ≥ 1/3` (which implies the stated `v ≥ 1/6`). In part (b) of the
same example, the displayed formula `g_0(S) = 1 - (S_2 - S_1) - 4(S_2 - S_1)` has a typographical
slip in the first increment and should read `g_0(S) = 1 - (S_1 - S_0) - 4(S_2 - S_1)`, which
evaluates to `1` on `S^0` and `2` on both `S^-` and `S^{+,-}`. All stated conclusions of the
example hold as written.
-/

public section

namespace Papers.arxiv_2312_14445

open Filter Set Topology PaperLib.ProbabilityTheory.Superhedging
open scoped BigOperators

/-! ### Counterexample trajectory space where `(L)` holds and `(L)`-a.e. fails -/

/-- Constant trajectory `S^0 ≡ 1`. -/
def ex3S0 : ℕ → ℝ := fun _ ↦ 1
lemma ex3S0_def : ex3S0 = fun _ ↦ 1 := by rfl
@[simp] lemma ex3S0_apply (i : ℕ) : ex3S0 i = 1 := by rfl

/-- Downward-then-flat trajectory `S^- = (1, 0, 0, …)`. -/
def ex3SMinus : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
lemma ex3SMinus_def : ex3SMinus = fun i ↦ if i = 0 then 1 else 0 := by rfl
@[simp] lemma ex3SMinus_zero : ex3SMinus 0 = 1 := by rfl
@[simp] lemma ex3SMinus_succ (i : ℕ) : ex3SMinus (i + 1) = 0 := by rfl

/-- Up-then-down-then-flat trajectory `S^{+,-} = (1, 2, 3/2, 3/2, …)`. -/
noncomputable def ex3SPlusMinus : ℕ → ℝ :=
  fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 3 / 2
lemma ex3SPlusMinus_def :
    ex3SPlusMinus = fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 3 / 2 := by rfl
@[simp] lemma ex3SPlusMinus_zero : ex3SPlusMinus 0 = 1 := by rfl
@[simp] lemma ex3SPlusMinus_one : ex3SPlusMinus 1 = 2 := by rfl
@[simp] lemma ex3SPlusMinus_add_two (i : ℕ) : ex3SPlusMinus (i + 2) = 3 / 2 := by rfl

/-- Upward arbitrage-fan trajectory `S^{+,n} = (1, 2, 3, 3 + 1/(n + 1), 3 + 1/(n + 1), …)`. -/
noncomputable def ex3SPlus (n : ℕ) : ℕ → ℝ :=
  fun i ↦ if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 3 + 1 / (n + 1 : ℝ)
lemma ex3SPlus_def (n : ℕ) :
    ex3SPlus n = fun i ↦
      if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 3 + 1 / (n + 1 : ℝ) := by
  rfl
@[simp] lemma ex3SPlus_zero (n : ℕ) : ex3SPlus n 0 = 1 := by rfl
@[simp] lemma ex3SPlus_one (n : ℕ) : ex3SPlus n 1 = 2 := by rfl
@[simp] lemma ex3SPlus_two (n : ℕ) : ex3SPlus n 2 = 3 := by rfl
@[simp] lemma ex3SPlus_add_three (n i : ℕ) : ex3SPlus n (i + 3) = 3 + 1 / (n + 1 : ℝ) := by rfl

/-- Trajectory space `{S^0, S^-, S^{+,-}} ∪ {S^{+,n} | n : ℕ}` starting at `s0 = 1`. -/
noncomputable def ex3Space : TrajectorySpace where
  s0 := 1
  carrier := {ex3S0, ex3SMinus, ex3SPlusMinus} ∪ Set.range ex3SPlus
  init_eq := by rintro S ((rfl | rfl | rfl) | ⟨n, rfl⟩) <;> rfl

lemma mem_ex3Space_iff {S : ℕ → ℝ} :
    S ∈ ex3Space ↔ S = ex3S0 ∨ S = ex3SMinus ∨ S = ex3SPlusMinus ∨ ∃ n, S = ex3SPlus n := by
  change S ∈ ({ex3S0, ex3SMinus, ex3SPlusMinus} : Set (ℕ → ℝ)) ∪ Set.range ex3SPlus ↔ _
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_range]; tauto

lemma ex3S0_mem : ex3S0 ∈ ex3Space := mem_ex3Space_iff.mpr (Or.inl rfl)
lemma ex3SMinus_mem : ex3SMinus ∈ ex3Space := mem_ex3Space_iff.mpr (Or.inr (Or.inl rfl))
lemma ex3SPlusMinus_mem : ex3SPlusMinus ∈ ex3Space :=
  mem_ex3Space_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
lemma ex3SPlus_mem (n : ℕ) : ex3SPlus n ∈ ex3Space :=
  mem_ex3Space_iff.mpr (Or.inr (Or.inr (Or.inr ⟨n, rfl⟩)))

/-! #### Structural and conditional-space lemmas on `ex3Space` -/

private lemma ex3SMinus_ne_ex3S0 : ex3SMinus ≠ ex3S0 :=
  fun h ↦ by have h1 := congr_fun h 1; norm_num at h1

private lemma ex3SPlusMinus_ne_ex3S0 : ex3SPlusMinus ≠ ex3S0 :=
  fun h ↦ by have h1 := congr_fun h 1; norm_num at h1

private lemma ex3SPlus_ne_ex3S0 (n : ℕ) : ex3SPlus n ≠ ex3S0 :=
  fun h ↦ by have h1 := congr_fun h 1; norm_num at h1

private lemma portfolioVal_ex3S0 (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (j n : ℕ) :
    portfolioVal V H j n ex3S0 = V := by simp [portfolioVal_def, delta_def]

private lemma liminfPortfolio_ex3S0 (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (j : ℕ) :
    liminfPortfolio V H j ex3S0 = (V : EReal) := by simp [liminfPortfolio_def, portfolioVal_ex3S0]

private lemma delta_ex3SPlus_two (m : ℕ) : delta (ex3SPlus m) 2 = 1 / (m + 1 : ℝ) := by
  rw [delta_def]
  change ex3SPlus m (0 + 3) - ex3SPlus m 2 = _; rw [ex3SPlus_add_three, ex3SPlus_two]; ring

private lemma mem_condSpace_ex3SPlusMinus_one_iff {T : ℕ → ℝ} :
    T ∈ condSpace ex3Space ex3SPlusMinus 1 ↔ T = ex3SPlusMinus ∨ ∃ n, T = ex3SPlus n := by
  rw [mem_condSpace_iff]; constructor
  · rintro ⟨hmem, h1⟩
    have ht1 : T 1 = 2 := by simpa using h1 1 le_rfl
    rcases mem_ex3Space_iff.mp hmem with rfl | rfl | rfl | ⟨n, rfl⟩
    · norm_num at ht1
    · norm_num at ht1
    · exact Or.inl rfl
    · exact Or.inr ⟨n, rfl⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact ⟨ex3SPlusMinus_mem, fun _ _ ↦ rfl⟩
    · exact ⟨ex3SPlus_mem n, fun i hi ↦ by rcases i with _ | _ | i <;> first | rfl | omega⟩

private lemma eq_ex3S0_of_mem_condSpace_pos {j : ℕ} (hj : 1 ≤ j) {T : ℕ → ℝ}
    (hT : T ∈ condSpace ex3Space ex3S0 j) : T = ex3S0 := by
  have ht1 : T 1 = 1 := by simpa using hT.2 1 hj
  rcases mem_ex3Space_iff.mp hT.1 with rfl | rfl | rfl | ⟨n, rfl⟩ <;>
    first | rfl | norm_num at ht1

private lemma eq_ex3SMinus_of_mem_condSpace_pos {j : ℕ} (hj : 1 ≤ j) {T : ℕ → ℝ}
    (hT : T ∈ condSpace ex3Space ex3SMinus j) : T = ex3SMinus := by
  have ht1 : T 1 = 0 := by simpa using hT.2 1 hj
  rcases mem_ex3Space_iff.mp hT.1 with rfl | rfl | rfl | ⟨n, rfl⟩ <;>
    first | rfl | norm_num at ht1

private lemma eq_ex3SPlusMinus_of_mem_condSpace_two_le {j : ℕ} (hj : 2 ≤ j) {T : ℕ → ℝ}
    (hT : T ∈ condSpace ex3Space ex3SPlusMinus j) : T = ex3SPlusMinus := by
  have ht1 : T 1 = 2 := by simpa using hT.2 1 (by omega)
  have ht2 : T 2 = 3 / 2 := by simpa using hT.2 2 hj
  rcases mem_ex3Space_iff.mp hT.1 with rfl | rfl | rfl | ⟨n, rfl⟩ <;>
    [norm_num at ht1; norm_num at ht1; rfl; norm_num at ht2]

private lemma isUpDownNode_ex3Space_zero {S : ℕ → ℝ} (hS : S ∈ ex3Space) :
    IsUpDownNode ex3Space S 0 := by
  rw [isUpDownNode_def]
  refine ⟨hS, ⟨ex3SPlusMinus, (condSpace_zero hS).symm ▸ ex3SPlusMinus_mem,
      by norm_num [delta_def]⟩,
    ⟨ex3SMinus, (condSpace_zero hS).symm ▸ ex3SMinus_mem, by norm_num [delta_def]⟩⟩

private lemma isUpDownNode_ex3Space_one_plusMinus :
    IsUpDownNode ex3Space ex3SPlusMinus 1 := by
  rw [isUpDownNode_def]
  refine ⟨ex3SPlusMinus_mem,
    ⟨ex3SPlus 0, mem_condSpace_ex3SPlusMinus_one_iff.mpr (Or.inr ⟨0, rfl⟩),
      by norm_num [delta_def]⟩,
    ⟨ex3SPlusMinus, self_mem_condSpace ex3SPlusMinus_mem 1, by norm_num [delta_def]⟩⟩

private lemma isUpDownNode_ex3Space_one_plus (n : ℕ) :
    IsUpDownNode ex3Space (ex3SPlus n) 1 :=
  (isUpDownNode_congr (mem_condSpace_ex3SPlusMinus_one_iff.mpr (Or.inr ⟨n, rfl⟩))
    ex3SPlusMinus_mem).mpr isUpDownNode_ex3Space_one_plusMinus

private lemma isTypeIIArbitrageNode_ex3SPlus_two (n : ℕ) :
    IsTypeIIArbitrageNode ex3Space (ex3SPlus n) 2 := by
  rw [isTypeIIArbitrageNode_iff]; refine ⟨ex3SPlus_mem n, Or.inl fun T hT ↦ ?_⟩
  have ht1 : T 1 = 2 := by simpa using hT.2 1 (by omega)
  have ht2 : T 2 = 3 := by simpa using hT.2 2 le_rfl
  rcases mem_ex3Space_iff.mp hT.1 with rfl | rfl | rfl | ⟨m, rfl⟩ <;>
    [norm_num at ht1; norm_num at ht1; norm_num at ht2; skip]
  rw [delta_ex3SPlus_two]; positivity

private lemma liminfPortfolio_eq_of_flat_after (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ)
    {j k : ℕ} (hjk : j ≤ k) {T : ℕ → ℝ} (hflat : ∀ i ≥ k, delta T i = 0) :
    liminfPortfolio V H j T = (portfolioVal V H j k T : EReal) := by
  rw [liminfPortfolio_def]
  have hev : (fun n ↦ (portfolioVal V H j n T : EReal)) =ᶠ[atTop]
      fun _ ↦ (portfolioVal V H j k T : EReal) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    congr 1; rw [portfolioVal_split V H hjk hn T, portfolioVal_def]
    rw [Finset.sum_eq_zero fun i hi ↦ by simp [hflat i (Finset.mem_Ico.mp hi).1], add_zero]
  rw [liminf_congr hev, liminf_const]

/-- Unconditional continuity from below `(L)` holds on `ex3Space` because the constant trajectory
`ex3S0` belongs to `ex3Space`. -/
theorem ex3Space_propertyL0 : PropertyL0 ex3Space := by
  rw [propertyL0_def, propertyL_def]; intro V0 H0 nf V H _ _ hcov
  simpa only [portfolioVal_ex3S0, liminfPortfolio_ex3S0] using
    hcov ex3S0 ((condSpace_zero_const ex3Space).symm ▸ ex3S0_mem)

/-! ### Part (a): failure of nodewise `(L)` and positive outer measure of singletons -/

private lemma stepTwo_portfolioVal_eq {j n : ℕ} (hn : 3 ≤ n) (hj : j ≤ 2) (T : ℕ → ℝ) :
    portfolioVal 0 (fun i _ ↦ if i = 2 then 1 else 0) j n T = delta T 2 := by
  rw [portfolioVal_def, zero_add,
    Finset.sum_eq_single 2 (fun i _ hi ↦ by simp [hi])
      (fun h2 ↦ absurd (Finset.mem_Ico.mpr ⟨hj, hn⟩) h2)]; simp

private lemma delta_two_nonneg_on_ex3Space {T : ℕ → ℝ} (hT : T ∈ ex3Space) :
    0 ≤ delta T 2 := by
  rcases mem_ex3Space_iff.mp hT with rfl | rfl | rfl | ⟨m, rfl⟩
  · norm_num [delta_def]
  · norm_num [delta_def]
  · rw [delta_def]
    change (0 : ℝ) ≤ ex3SPlusMinus (1 + 2) - ex3SPlusMinus (0 + 2); norm_num
  · rw [delta_ex3SPlus_two]; positivity

private lemma isNonnegCondPortfolio_stepTwo (S : ℕ → ℝ) (j : ℕ) :
    IsNonnegCondPortfolio ex3Space S j 0 (fun i _ ↦ if i = 2 then 1 else 0) := by
  refine ⟨isCondPortfolio_const ex3Space S j _, le_rfl, fun n _ T hT ↦ ?_⟩
  rw [portfolioVal_def, zero_add]; refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : i = 2
  · subst hi; simpa using delta_two_nonneg_on_ex3Space hT.1
  · simp [hi]

private lemma liminfPortfolio_stepTwo_ex3SPlus {j : ℕ} (hj : j ≤ 2) (m : ℕ) :
    liminfPortfolio 0 (fun i _ ↦ if i = 2 then 1 else 0) j (ex3SPlus m) =
      ((1 / (m + 1 : ℝ) : ℝ) : EReal) := by
  rw [liminfPortfolio_def]
  have hev : (fun n ↦ (portfolioVal 0 (fun i _ ↦ if i = 2 then 1 else 0) j n (ex3SPlus m) : EReal))
      =ᶠ[atTop] fun _ ↦ ((1 / (m + 1 : ℝ) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [stepTwo_portfolioVal_eq hn hj, delta_ex3SPlus_two]
  rw [liminf_congr hev, liminf_const]

/-- At the node `(ex3SPlusMinus, 1)`, the conditional outer superhedging operator `σ̄_1 f` equals
`-∞` for every real-valued function `f`. -/
theorem ex3Space_overlineSigma_one_eq_bot (f : (ℕ → ℝ) → ℝ) :
    overlineSigma ex3Space 1 (fun S ↦ (f S : EReal)) ex3SPlusMinus = ⊥ := by
  have hle_neg_nat : ∀ k : ℕ,
      overlineSigma ex3Space 1 (fun S ↦ (f S : EReal)) ex3SPlusMinus ≤ (-(k : ℝ) : EReal) := by
    intro k
    let H0 : ℕ → (ℕ → ℝ) → ℝ :=
      fun i _ ↦ if i = 1 then -2 * (f ex3SPlusMinus + (k : ℝ)) else 0
    let Hstep : ℕ → (ℕ → ℝ) → ℝ := fun i _ ↦ if i = 2 then 1 else 0
    rw [overlineSigma_def]
    refine sInf_le ⟨-(k : ℝ), H0, 2, fun _ ↦ 0, fun _ ↦ Hstep,
      isCondPortfolio_const ex3Space ex3SPlusMinus 1 _,
      fun _ ↦ isNonnegCondPortfolio_stepTwo ex3SPlusMinus 1, ?_, by simp⟩
    intro T hT
    rcases mem_condSpace_ex3SPlusMinus_one_iff.mp hT with rfl | ⟨m, rfl⟩
    · have hval0 : portfolioVal (-(k : ℝ)) H0 1 2 ex3SPlusMinus = f ex3SPlusMinus := by
        rw [portfolioVal_succ _ _ le_rfl, portfolioVal_self, delta_def]
        change -(k : ℝ) + (-2 * (f ex3SPlusMinus + (k : ℝ))) *
          (ex3SPlusMinus (0 + 2) - ex3SPlusMinus 1) = _
        rw [ex3SPlusMinus_add_two, ex3SPlusMinus_one]; ring
      have hlim : liminfPortfolio 0 Hstep 1 ex3SPlusMinus = 0 := by
        rw [liminfPortfolio_eq_of_flat_after 0 Hstep (by omega : 1 ≤ 3)]
        · rw [stepTwo_portfolioVal_eq le_rfl (by omega), delta_def]
          change ((ex3SPlusMinus (1 + 2) - ex3SPlusMinus (0 + 2) : ℝ) : EReal) = 0; norm_num
        · intro i hi; obtain ⟨r, rfl⟩ : ∃ r, i = r + 2 := ⟨i - 2, by omega⟩
          rw [delta_def]
          change ex3SPlusMinus (r + 1 + 2) - ex3SPlusMinus (r + 2) = 0; norm_num
      simp [hval0, hlim]
    · have hpos : (0 : EReal) < liminfPortfolio 0 Hstep 1 (ex3SPlus m) := by
        rw [liminfPortfolio_stepTwo_ex3SPlus (by omega)]; exact EReal.coe_pos.mpr (by positivity)
      rw [nonnegSeries_const_pos hpos, upperAdd_top]; exact le_top
  induction h : overlineSigma ex3Space 1 (fun S ↦ (f S : EReal)) ex3SPlusMinus with
  | bot => rfl
  | top => exact absurd (h ▸ hle_neg_nat 0) (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    obtain ⟨k, hk⟩ := exists_nat_gt (-r)
    have hk_le := hle_neg_nat k
    rw [h, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hk_le; linarith

/-- Continuity from below `(L_{(ex3SPlusMinus, 1)})` fails at `(ex3SPlusMinus, 1)`. -/
theorem ex3Space_not_propertyL_one : ¬ PropertyL ex3Space ex3SPlusMinus 1 := by
  intro hL
  have hzero := overlineSigma_zero_eq_zero_of_propertyL hL
  have hbot := ex3Space_overlineSigma_one_eq_bot (fun _ ↦ 0)
  rw [EReal.coe_zero, hzero] at hbot; exact EReal.zero_ne_bot hbot

private lemma agg_portfolioVal_nonneg {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio ex3Space (fun _ ↦ ex3Space.s0) 0 (V m) (H m))
    (hV : Summable V) {T : ℕ → ℝ} (hT : T ∈ ex3Space) {k : ℕ}
    (hpath : ∀ p, 0 ≤ p → p < k → IsUpDownNode ex3Space T p ∨ delta T p = 0) :
    0 ≤ portfolioVal (∑' m, V m) (fun i U ↦ ∑' m, H m i U) 0 k T := by
  have hT_cond : T ∈ condSpace ex3Space (fun _ ↦ ex3Space.s0) 0 :=
    (condSpace_zero_const ex3Space).symm ▸ hT
  rw [← tsum_portfolioVal_eq hnp hV (Nat.zero_le k) hT_cond hpath]
  exact tsum_nonneg fun m ↦ (hnp m).2.2 k (Nat.zero_le k) _ hT_cond

private lemma overlineI0_singleton_ge_of_agg {S₀ : ℕ → ℝ} {k₀ : ℕ} {r : ℝ} (hS₀ : S₀ ∈ ex3Space)
    (hpath₀ : ∀ p, 0 ≤ p → p < k₀ → IsUpDownNode ex3Space S₀ p ∨ delta S₀ p = 0)
    (hflat₀ : ∀ i ≥ k₀, delta S₀ i = 0)
    (hbound : ∀ (V : ℕ → ℝ) (H : ℕ → ℕ → (ℕ → ℝ) → ℝ),
      (∀ m, IsNonnegCondPortfolio ex3Space (fun _ ↦ ex3Space.s0) 0 (V m) (H m)) →
      Summable V →
      1 ≤ portfolioVal (∑' m, V m) (fun i U ↦ ∑' m, H m i U) 0 k₀ S₀ →
      r ≤ ∑' m, V m) :
    (r : EReal) ≤ overlineI0 ex3Space (indicatorEReal {S₀}) := by
  rw [overlineI0_def, overlineI_def]; refine le_sInf ?_
  rintro c ⟨V, H, hnp, hcov, rfl⟩
  have hV_nonneg : ∀ m, 0 ≤ V m := fun m ↦ (hnp m).2.1
  by_cases hV : Summable V
  · rw [nonnegSeries_coe_eq_tsum hV_nonneg hV, EReal.coe_le_coe_iff]
    have hS₀_cond : S₀ ∈ condSpace ex3Space (fun _ ↦ ex3Space.s0) 0 :=
      (condSpace_zero_const ex3Space).symm ▸ hS₀
    have hsum := summable_portfolioVal_of_upDown_or_flat hnp hV (Nat.zero_le k₀) hS₀_cond hpath₀
    have hcov₀ := hcov S₀ hS₀_cond
    have hlim : (fun m ↦ liminfPortfolio (V m) (H m) 0 S₀) =
        fun m ↦ (portfolioVal (V m) (H m) 0 k₀ S₀ : EReal) :=
      funext fun m ↦ liminfPortfolio_eq_of_flat_after (V m) (H m) (Nat.zero_le k₀) hflat₀
    rw [indicatorEReal_of_mem (mem_singleton S₀), hlim,
      nonnegSeries_coe_eq_tsum (fun m ↦ (hnp m).2.2 k₀ (Nat.zero_le k₀) _ hS₀_cond) hsum] at hcov₀
    refine hbound V H hnp hV ?_
    rw [← tsum_portfolioVal_eq hnp hV (Nat.zero_le k₀) hS₀_cond hpath₀]
    exact EReal.coe_le_coe_iff.mp hcov₀
  · rw [nonnegSeries_coe_eq_top_of_not_summable hV_nonneg hV]; exact le_top

private lemma ex3Space_overlineI0_plusMinus_ge_third :
    ((1 / 3 : ℝ) : EReal) ≤ overlineI0 ex3Space (indicatorEReal {ex3SPlusMinus}) := by
  have hpath_PM : ∀ p, 0 ≤ p → p < 2 →
      IsUpDownNode ex3Space ex3SPlusMinus p ∨ delta ex3SPlusMinus p = 0 := fun p _ hp ↦ by
    rcases p with _ | _ | p
    · exact Or.inl (isUpDownNode_ex3Space_zero ex3SPlusMinus_mem)
    · exact Or.inl isUpDownNode_ex3Space_one_plusMinus
    · omega
  have hflat_PM : ∀ i ≥ 2, delta ex3SPlusMinus i = 0 := fun i hi ↦ by
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 2 := ⟨i - 2, by omega⟩
    rw [delta_def]; change ex3SPlusMinus (r + 1 + 2) - ex3SPlusMinus (r + 2) = 0; norm_num
  refine overlineI0_singleton_ge_of_agg ex3SPlusMinus_mem hpath_PM hflat_PM
    fun V H hnp hV hI ↦ ?_
  have hII := agg_portfolioVal_nonneg hnp hV (ex3SPlus_mem 0) (k := 2) fun p _ hp ↦ by
    rcases p with _ | _ | p
    · exact Or.inl (isUpDownNode_ex3Space_zero (ex3SPlus_mem 0))
    · exact Or.inl (isUpDownNode_ex3Space_one_plus 0)
    · omega
  have hIII := agg_portfolioVal_nonneg hnp hV ex3SMinus_mem (k := 1) fun p _ hp ↦ by
    obtain rfl : p = 0 := (by omega); exact Or.inl (isUpDownNode_ex3Space_zero ex3SMinus_mem)
  have hH_agg := isCondPortfolio_tsum fun m ↦ (hnp m).1
  have hPM_c : ex3SPlusMinus ∈ condSpace ex3Space (fun _ ↦ ex3Space.s0) 0 :=
    (condSpace_zero_const ex3Space).symm ▸ ex3SPlusMinus_mem
  have hP0_c : ex3SPlus 0 ∈ condSpace ex3Space (fun _ ↦ ex3Space.s0) 0 :=
    (condSpace_zero_const ex3Space).symm ▸ ex3SPlus_mem 0
  have hM_c : ex3SMinus ∈ condSpace ex3Space (fun _ ↦ ex3Space.s0) 0 :=
    (condSpace_zero_const ex3Space).symm ▸ ex3SMinus_mem
  have ha_P0 : (∑' m, H m 0 (ex3SPlus 0)) = ∑' m, H m 0 ex3SPlusMinus :=
    hH_agg 0 le_rfl _ hP0_c _ hPM_c fun k hk ↦ by rcases k with _ | k <;> first | rfl | omega
  have hb_P0 : (∑' m, H m 1 (ex3SPlus 0)) = ∑' m, H m 1 ex3SPlusMinus :=
    hH_agg 1 (by omega) _ hP0_c _ hPM_c fun k hk ↦ by
      rcases k with _ | _ | k <;> first | rfl | omega
  have ha_M : (∑' m, H m 0 ex3SMinus) = ∑' m, H m 0 ex3SPlusMinus :=
    hH_agg 0 le_rfl _ hM_c _ hPM_c fun k hk ↦ by rcases k with _ | k <;> first | rfl | omega
  rw [portfolioVal_succ _ _ (by omega), portfolioVal_succ _ _ le_rfl, portfolioVal_self] at hI hII
  rw [portfolioVal_succ _ _ le_rfl, portfolioVal_self, ha_M] at hIII; rw [ha_P0, hb_P0] at hII
  have hd2 : delta ex3SPlusMinus 1 = -1 / 2 := by
    rw [delta_def]; change ex3SPlusMinus (0 + 2) - ex3SPlusMinus 1 = -1 / 2; norm_num
  rw [show delta ex3SPlusMinus 0 = 1 by norm_num [delta_def], hd2] at hI
  rw [show delta (ex3SPlus 0) 0 = 1 by norm_num [delta_def],
    show delta (ex3SPlus 0) 1 = 1 by norm_num [delta_def]] at hII
  rw [show delta ex3SMinus 0 = -1 by norm_num [delta_def]] at hIII; linarith

/-- The outer superhedging functional on `{ex3SPlusMinus}` satisfies `1/6 ≤ Ī(1_{ex3SPlusMinus})`.
-/
theorem ex3Space_overlineI0_plusMinus_ge :
    ((1 / 6 : ℝ) : EReal) ≤ overlineI0 ex3Space (indicatorEReal {ex3SPlusMinus}) :=
  (EReal.coe_le_coe_iff.mpr (by norm_num : (1 / 6 : ℝ) ≤ 1 / 3)).trans
    ex3Space_overlineI0_plusMinus_ge_third

/-- The outer superhedging functional on `{ex3SMinus}` satisfies `1/2 ≤ Ī(1_{ex3SMinus})`. -/
theorem ex3Space_overlineI0_minus_ge :
    ((1 / 2 : ℝ) : EReal) ≤ overlineI0 ex3Space (indicatorEReal {ex3SMinus}) := by
  have hpath_M : ∀ p, 0 ≤ p → p < 1 →
      IsUpDownNode ex3Space ex3SMinus p ∨ delta ex3SMinus p = 0 := fun p _ hp ↦ by
    obtain rfl : p = 0 := (by omega); exact Or.inl (isUpDownNode_ex3Space_zero ex3SMinus_mem)
  have hflat_M : ∀ i ≥ 1, delta ex3SMinus i = 0 := fun i hi ↦ by
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩; simp [delta_def]
  refine overlineI0_singleton_ge_of_agg ex3SMinus_mem hpath_M hflat_M fun V H hnp hV hI ↦ ?_
  have hII := agg_portfolioVal_nonneg hnp hV ex3SPlusMinus_mem (k := 1) fun p _ hp ↦ by
    obtain rfl : p = 0 := (by omega); exact Or.inl (isUpDownNode_ex3Space_zero ex3SPlusMinus_mem)
  have hH_agg := isCondPortfolio_tsum fun m ↦ (hnp m).1
  have ha_PM : (∑' m, H m 0 ex3SPlusMinus) = ∑' m, H m 0 ex3SMinus :=
    hH_agg 0 le_rfl _ ((condSpace_zero_const ex3Space).symm ▸ ex3SPlusMinus_mem) _
      ((condSpace_zero_const ex3Space).symm ▸ ex3SMinus_mem) fun k hk ↦ by
        rcases k with _ | k <;> first | rfl | omega
  rw [portfolioVal_succ _ _ le_rfl, portfolioVal_self] at hI hII; rw [ha_PM] at hII
  rw [show delta ex3SMinus 0 = -1 by norm_num [delta_def]] at hI
  rw [show delta ex3SPlusMinus 0 = 1 by norm_num [delta_def]] at hII; linarith

/-- The outer superhedging functional on `{ex3S0}` equals `1`. -/
theorem ex3Space_overlineI0_zero_eq_one :
    overlineI0 ex3Space (indicatorEReal {ex3S0}) = 1 := by
  refine le_antisymm ?_ ?_
  · have hle : overlineI0 ex3Space (indicatorEReal {ex3S0}) ≤
        overlineI0 ex3Space (indicatorEReal ex3Space.carrier) := by
      rw [overlineI0_def, overlineI0_def]
      exact overlineI_mono_on_condSpace fun T _ ↦
        indicatorEReal_mono (singleton_subset_iff.mpr ex3S0_mem) T
    exact hle.trans (overlineI0_indicator_carrier_le_one ex3Space)
  · rw [overlineI0_def, overlineI_def]; refine le_sInf ?_
    rintro c ⟨V, H, _, hcov, rfl⟩
    have h := hcov ex3S0 ((condSpace_zero_const ex3Space).symm ▸ ex3S0_mem)
    rw [indicatorEReal_of_mem (mem_singleton ex3S0)] at h
    simpa only [liminfPortfolio_ex3S0] using h

private lemma not_isNullSet_singleton_of_pos_overlineI0 {S : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hge : (r : EReal) ≤ overlineI0 ex3Space (indicatorEReal {S})) :
    ¬ IsNullSet ex3Space {S} := by
  intro hnull
  rw [isNullSet_def, norm0_def, condNorm_indicatorEReal, ← overlineI0_def] at hnull
  exact not_le_of_gt (EReal.coe_pos.mpr hr) (hnull ▸ hge)

private lemma not_isNullSet_ex3SPlusMinus : ¬ IsNullSet ex3Space {ex3SPlusMinus} :=
  not_isNullSet_singleton_of_pos_overlineI0 (by norm_num) ex3Space_overlineI0_plusMinus_ge

private lemma not_isNullSet_ex3SMinus : ¬ IsNullSet ex3Space {ex3SMinus} :=
  not_isNullSet_singleton_of_pos_overlineI0 (by norm_num) ex3Space_overlineI0_minus_ge

/-- Almost-everywhere continuity from below `(L)`-a.e. fails on `ex3Space`. -/
theorem ex3Space_not_assumptionLAE : ¬ AssumptionLAE ex3Space := by
  intro hLAE
  rw [assumptionLAE_def] at hLAE
  refine not_isNullSet_ex3SPlusMinus (isNullSet_subset ?_ hLAE.2)
  rintro T ⟨rfl, _⟩; rw [badLSet_def]; exact ⟨ex3SPlusMinus_mem, 1, ex3Space_not_propertyL_one⟩

/-! ### Part (b): supermartingale without small-error Doob–Meyer decomposition -/

/-- Terminal payoff `1_{S^0} + 2 · 1_{𝒮 \ {S^0}}` on `ex3Space`. -/
noncomputable def ex3Payoff (S : ℕ → ℝ) : ℝ :=
  by classical exact if S = ex3S0 then 1 else 2
lemma ex3Payoff_def (S : ℕ → ℝ) :
    ex3Payoff S = by classical exact if S = ex3S0 then 1 else 2 := by rfl
@[simp] lemma ex3Payoff_ex3S0 : ex3Payoff ex3S0 = 1 := by rw [ex3Payoff_def]; simp
lemma ex3Payoff_of_ne {S : ℕ → ℝ} (h : S ≠ ex3S0) : ex3Payoff S = 2 := by
  rw [ex3Payoff_def]; simp [h]
@[simp] lemma ex3Payoff_ex3SMinus : ex3Payoff ex3SMinus = 2 := ex3Payoff_of_ne ex3SMinus_ne_ex3S0
@[simp] lemma ex3Payoff_ex3SPlusMinus : ex3Payoff ex3SPlusMinus = 2 :=
  ex3Payoff_of_ne ex3SPlusMinus_ne_ex3S0
@[simp] lemma ex3Payoff_ex3SPlus (n : ℕ) : ex3Payoff (ex3SPlus n) = 2 :=
  ex3Payoff_of_ne (ex3SPlus_ne_ex3S0 n)

/-- Process `(f_j)_{j ≥ 0}` on `ex3Space` with `f_0 ≡ 1` and `f_j = ex3Payoff` for `j ≥ 1`. -/
noncomputable def ex3Process (j : ℕ) (S : ℕ → ℝ) : ℝ := if j = 0 then 1 else ex3Payoff S
lemma ex3Process_def (j : ℕ) (S : ℕ → ℝ) :
    ex3Process j S = if j = 0 then 1 else ex3Payoff S := by rfl
@[simp] lemma ex3Process_zero (S : ℕ → ℝ) : ex3Process 0 S = 1 := by rfl
@[simp] lemma ex3Process_succ (j : ℕ) (S : ℕ → ℝ) : ex3Process (j + 1) S = ex3Payoff S := by rfl

private lemma hasMaturity_one_ex3Payoff : HasMaturity ex3Space 1 ex3Payoff := by
  rw [hasMaturity_def]
  intro S hS T hT
  have h1 : T 1 = S 1 := hT.2 1 le_rfl
  have hiff : ∀ U ∈ ex3Space, (U = ex3S0 ↔ U 1 = 1) := fun U hU ↦ by
    rcases mem_ex3Space_iff.mp hU with rfl | rfl | rfl | ⟨n, rfl⟩
    · simp
    · simp [ex3SMinus_ne_ex3S0]
    · simp [ex3SPlusMinus_ne_ex3S0]
    · simp [ex3SPlus_ne_ex3S0 n]
  by_cases hS0 : S = ex3S0
  · rw [hS0, (hiff T hT.1).mpr (h1.trans ((hiff S hS).mp hS0))]
  · have hT0 : T ≠ ex3S0 := fun h ↦ hS0 ((hiff S hS).mpr (h1.symm.trans ((hiff T hT.1).mp h)))
    rw [ex3Payoff_of_ne hT0, ex3Payoff_of_ne hS0]

lemma isNonAnticipativeSeq_ex3Process : IsNonAnticipativeSeq ex3Space ex3Process := by
  rw [isNonAnticipativeSeq_def]; rintro (_ | k)
  · exact hasMaturity_const ex3Space 0 1
  · exact hasMaturity_one_ex3Payoff.mono (by omega)

/-- At time `0`, the superhedging price `σ̄(f_1)` of `ex3Process 1` on `ex3Space` equals `1`. -/
theorem ex3Process_overlineSigma0_eq_one :
    overlineSigma0 ex3Space (fun S ↦ (ex3Process 1 S : EReal)) = 1 := by
  refine le_antisymm ?_ ?_
  · let H0 : ℕ → (ℕ → ℝ) → ℝ := fun i _ ↦ if i = 0 then -1 else if i = 1 then -4 else 0
    let Hstep : ℕ → (ℕ → ℝ) → ℝ := fun i _ ↦ if i = 2 then 1 else 0
    rw [overlineSigma0_def, overlineSigma_def]
    refine sInf_le ⟨1, H0, 2, fun _ ↦ 0, fun _ ↦ Hstep, isCondPortfolio_const ex3Space _ 0 _,
      fun _ ↦ isNonnegCondPortfolio_stepTwo _ 0, ?_, by simp⟩
    intro T hT
    rcases mem_ex3Space_iff.mp hT.1 with rfl | rfl | rfl | ⟨m, rfl⟩
    · exact (le_of_eq (by simp [portfolioVal_ex3S0 1 H0 0 2])).trans
        (upperAdd_le_upperAdd le_rfl (nonnegSeries_nonneg _))
    · have hval : portfolioVal 1 H0 0 2 ex3SMinus = 2 := by
        rw [portfolioVal_succ _ _ (by omega), portfolioVal_succ _ _ le_rfl, portfolioVal_self]
        norm_num [H0, delta_def]
      exact (le_of_eq (by simp [hval])).trans (upperAdd_le_upperAdd le_rfl (nonnegSeries_nonneg _))
    · have hval : portfolioVal 1 H0 0 2 ex3SPlusMinus = 2 := by
        rw [portfolioVal_succ _ _ (by omega), portfolioVal_succ _ _ le_rfl, portfolioVal_self,
          delta_def, delta_def]
        change 1 + H0 0 ex3SPlusMinus * (ex3SPlusMinus 1 - ex3SPlusMinus 0) +
          H0 1 ex3SPlusMinus * (ex3SPlusMinus (0 + 2) - ex3SPlusMinus 1) = 2
        norm_num [H0]
      exact (le_of_eq (by simp [hval])).trans (upperAdd_le_upperAdd le_rfl (nonnegSeries_nonneg _))
    · have hpos : (0 : EReal) < liminfPortfolio 0 Hstep 0 (ex3SPlus m) := by
        rw [liminfPortfolio_stepTwo_ex3SPlus (by omega)]; exact EReal.coe_pos.mpr (by positivity)
      rw [nonnegSeries_const_pos hpos, upperAdd_top]; exact le_top
  · rw [overlineSigma0_def, overlineSigma_def]; refine le_sInf ?_
    rintro c ⟨V0, H0, n0, V, H, _, _, hcov, rfl⟩
    have h := hcov ex3S0 ((condSpace_zero_const ex3Space).symm ▸ ex3S0_mem)
    simpa only [ex3Process_succ, ex3Payoff_ex3S0, EReal.coe_one, portfolioVal_ex3S0,
      liminfPortfolio_ex3S0] using h

/-- The sequence `ex3Process` is a trajectorial supermartingale on `ex3Space`. -/
theorem ex3Process_isSupermartingale :
    IsSupermartingale ex3Space (fun j S ↦ (ex3Process j S : EReal)) := by
  rw [isSupermartingale_def]
  refine ⟨fun i S hS T hT ↦ congr_arg Real.toEReal (isNonAnticipativeSeq_ex3Process i S hS T hT),
    fun j ↦ ?_⟩
  rcases j with _ | k
  · refine holdsAE_of_forall fun S hS ↦ ?_
    rw [overlineSigma_zero_eq hS, ex3Process_overlineSigma0_eq_one, ex3Process_zero, EReal.coe_one]
  · rw [holdsAE_def]
    refine isNullSet_subset ?_ (isNullSet_typeIIArbSet ex3Space)
    rintro S ⟨⟨hS, hnle⟩, _⟩
    rcases mem_ex3Space_iff.mp hS with rfl | rfl | rfl | ⟨n, rfl⟩
    · exfalso; exact hnle (overlineSigma_le_of_const_on_condSpace fun T hT ↦ by
        rw [eq_ex3S0_of_mem_condSpace_pos (by omega) hT])
    · exfalso; exact hnle (overlineSigma_le_of_const_on_condSpace fun T hT ↦ by
        rw [eq_ex3SMinus_of_mem_condSpace_pos (by omega) hT])
    · exfalso; rcases k with _ | r
      · exact hnle (by simp [ex3Space_overlineSigma_one_eq_bot])
      · exact hnle (overlineSigma_le_of_const_on_condSpace fun T hT ↦ by
          rw [eq_ex3SPlusMinus_of_mem_condSpace_two_le (by omega) hT])
    · rw [typeIIArbSet_def]; exact ⟨ex3SPlus_mem n, 2, isTypeIIArbitrageNode_ex3SPlus_two n⟩

/-- Any `δ`-error supermartingale decomposition of `ex3Process` outside an `Ī`-null set on
`ex3Space` forces `1 ≤ δ 0`. -/
theorem ex3Process_decomp_delta_ge_one {δ : ℕ → ℝ}
    (hdecomp : ∃ (Nf : Set (ℕ → ℝ)) (H A : ℕ → (ℕ → ℝ) → ℝ),
      IsNullSet ex3Space Nf ∧ IsNonAnticipativeSeq ex3Space H ∧ IsNonAnticipativeSeq ex3Space A ∧
      (∀ S ∈ ex3Space, Monotone (fun i ↦ A i S)) ∧ (∀ S ∈ ex3Space, A 0 S = 0) ∧
      ∀ S ∈ ex3Space.carrier \ Nf, ∀ i : ℕ,
        ex3Process i S = ex3Process 0 S + (∑ j ∈ Finset.range i, H j S * delta S j) -
          A i S + (∑ j ∈ Finset.range i, δ j)) :
    1 ≤ δ 0 := by
  rcases hdecomp with ⟨Nf, H, A, hNf, hH, -, hA_mono, hA_zero, hrep⟩
  have hM_notMem : ex3SMinus ∉ Nf := fun hm ↦
    not_isNullSet_ex3SMinus (isNullSet_subset (fun T ⟨h1, _⟩ ↦ h1.symm ▸ hm) hNf)
  have hPM_notMem : ex3SPlusMinus ∉ Nf := fun hm ↦
    not_isNullSet_ex3SPlusMinus (isNullSet_subset (fun T ⟨h1, _⟩ ↦ h1.symm ▸ hm) hNf)
  have hrep_M := hrep ex3SMinus ⟨ex3SMinus_mem, hM_notMem⟩ 1
  have hrep_PM := hrep ex3SPlusMinus ⟨ex3SPlusMinus_mem, hPM_notMem⟩ 1
  have hA_M : 0 ≤ A 1 ex3SMinus :=
    (hA_zero ex3SMinus ex3SMinus_mem) ▸ hA_mono ex3SMinus ex3SMinus_mem (Nat.zero_le 1)
  have hA_PM : 0 ≤ A 1 ex3SPlusMinus :=
    (hA_zero ex3SPlusMinus ex3SPlusMinus_mem) ▸
      hA_mono ex3SPlusMinus ex3SPlusMinus_mem (Nat.zero_le 1)
  have hH0_eq : H 0 ex3SMinus = H 0 ex3SPlusMinus :=
    hH 0 ex3SPlusMinus ex3SPlusMinus_mem ex3SMinus
      ⟨ex3SMinus_mem, fun i hi ↦ by rcases i with _ | i <;> first | rfl | omega⟩
  simp only [Finset.range_one, Finset.sum_singleton, ex3Process_succ, ex3Process_zero,
    ex3Payoff_ex3SMinus, ex3Payoff_ex3SPlusMinus] at hrep_M hrep_PM
  have hd_M : delta ex3SMinus 0 = -1 := by norm_num [delta_def]
  have hd_PM : delta ex3SPlusMinus 0 = 1 := by norm_num [delta_def]
  rw [hH0_eq, hd_M] at hrep_M; rw [hd_PM] at hrep_PM; linarith

/-- Consequently, `ex3Process` does not admit uniform `δ`-error decompositions for arbitrary
positive sequences `δ` on `ex3Space`, showing that `(L)`-a.e. cannot be omitted from the
supermartingale decomposition theorem. -/
theorem ex3Process_not_decomposition :
    ¬ ∃ Nf : Set (ℕ → ℝ), IsNullSet ex3Space Nf ∧
      ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) →
        ∃ H A : ℕ → (ℕ → ℝ) → ℝ,
          IsNonAnticipativeSeq ex3Space H ∧ IsNonAnticipativeSeq ex3Space A ∧
          (∀ S ∈ ex3Space, Monotone (fun i ↦ A i S)) ∧ (∀ S ∈ ex3Space, A 0 S = 0) ∧
          ∀ S ∈ ex3Space.carrier \ Nf, ∀ i : ℕ,
            ex3Process i S = ex3Process 0 S + (∑ j ∈ Finset.range i, H j S * delta S j) -
              A i S + (∑ j ∈ Finset.range i, δ j) := by
  rintro ⟨Nf, hNf, hall⟩
  obtain ⟨H, A, hH, hA, hA_mono, hA_zero, hrep⟩ :=
    hall (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
  have hge : (1 : ℝ) ≤ 1 / 2 :=
    ex3Process_decomp_delta_ge_one ⟨Nf, H, A, hNf, hH, hA, hA_mono, hA_zero, hrep⟩
  norm_num at hge

/-! ### Joint intended-domain non-vacuity witness for `(H.3)`, `(L)`-a.e., and `(H.1)` -/

/-- Upper flanking flat-after-one trajectory `(1, 3, 3, …)`. -/
def h3TrajHigh : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 3
lemma h3TrajHigh_def : h3TrajHigh = fun i ↦ if i = 0 then 1 else 3 := by rfl
@[simp] lemma h3TrajHigh_zero : h3TrajHigh 0 = 1 := by rfl
@[simp] lemma h3TrajHigh_succ (i : ℕ) : h3TrajHigh (i + 1) = 3 := by rfl

/-- Lower flanking flat-after-one trajectory `(1, 0, 0, …)`. -/
def h3TrajLow : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
lemma h3TrajLow_def : h3TrajLow = fun i ↦ if i = 0 then 1 else 0 := by rfl
@[simp] lemma h3TrajLow_zero : h3TrajLow 0 = 1 := by rfl
@[simp] lemma h3TrajLow_succ (i : ℕ) : h3TrajLow (i + 1) = 0 := by rfl

/-- Middle type-II arbitrage fan trajectory `(1, 2, 2 + 1/(n + 1), 2 + 1/(n + 1), …)`. -/
noncomputable def h3TrajArb (n : ℕ) : ℕ → ℝ :=
  fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 2 + 1 / (n + 1 : ℝ)
lemma h3TrajArb_def (n : ℕ) :
    h3TrajArb n = fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 2 + 1 / (n + 1 : ℝ) := by
  rfl
@[simp] lemma h3TrajArb_zero (n : ℕ) : h3TrajArb n 0 = 1 := by rfl
@[simp] lemma h3TrajArb_one (n : ℕ) : h3TrajArb n 1 = 2 := by rfl
@[simp] lemma h3TrajArb_add_two (n i : ℕ) : h3TrajArb n (i + 2) = 2 + 1 / (n + 1 : ℝ) := by rfl

/-- Trajectorially complete space `{h3TrajHigh, h3TrajLow} ∪ {h3TrajArb n | n}` containing a
genuine type II arbitrage node flanked by non-type-II nodes. -/
noncomputable def h3WitnessSpace : TrajectorySpace where
  s0 := 1
  carrier := {h3TrajHigh, h3TrajLow} ∪ Set.range h3TrajArb
  init_eq := by rintro S ((rfl | rfl) | ⟨n, rfl⟩) <;> rfl

lemma mem_h3WitnessSpace_iff {S : ℕ → ℝ} :
    S ∈ h3WitnessSpace ↔ S = h3TrajHigh ∨ S = h3TrajLow ∨ ∃ n, S = h3TrajArb n := by
  change S ∈ ({h3TrajHigh, h3TrajLow} : Set (ℕ → ℝ)) ∪ Set.range h3TrajArb ↔ _
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_range]; tauto

lemma h3TrajHigh_mem : h3TrajHigh ∈ h3WitnessSpace := mem_h3WitnessSpace_iff.mpr (Or.inl rfl)
lemma h3TrajLow_mem : h3TrajLow ∈ h3WitnessSpace :=
  mem_h3WitnessSpace_iff.mpr (Or.inr (Or.inl rfl))
lemma h3TrajArb_mem (n : ℕ) : h3TrajArb n ∈ h3WitnessSpace :=
  mem_h3WitnessSpace_iff.mpr (Or.inr (Or.inr ⟨n, rfl⟩))

/-- The carrier of `h3WitnessSpace` is nonempty. -/
theorem h3WitnessSpace_nonempty : h3WitnessSpace.carrier.Nonempty :=
  ⟨h3TrajHigh, h3TrajHigh_mem⟩

private lemma h3TrajArb_inj {m n : ℕ} (h : h3TrajArb m 2 = h3TrajArb n 2) : m = n := by
  change h3TrajArb m (0 + 2) = h3TrajArb n (0 + 2) at h
  rw [h3TrajArb_add_two, h3TrajArb_add_two, add_right_inj, one_div, one_div, inv_inj] at h
  exact Nat.cast_inj.mp (by linarith : (m : ℝ) = (n : ℝ))

/-- Every trajectory in `h3WitnessSpace` is uniquely determined by its coordinates up to time `2`,
so `h3WitnessSpace` is trajectorially complete. -/
theorem h3WitnessSpace_isTrajComplete : IsTrajComplete h3WitnessSpace := by
  rw [isTrajComplete_def]; intro seq hseq
  have hd0 : diagLimit seq 0 = 1 := by
    rw [diagLimit_apply]; exact h3WitnessSpace.eval_zero (hseq.1 0)
  have hd1 : diagLimit seq 1 = seq 2 1 := diagLimit_eq_of_le hseq (by omega)
  have hd2 : diagLimit seq 2 = seq 2 2 := diagLimit_eq_of_le hseq le_rfl
  rcases mem_h3WitnessSpace_iff.mp (hseq.1 2) with hHigh | hLow | ⟨n, hArb⟩
  · have hall : ∀ m ≥ 1, seq m = h3TrajHigh := fun m hm ↦ by
      have hm1 : seq m 1 = 3 := by rw [← diagLimit_eq_of_le hseq hm, hd1, hHigh]; simp
      rcases mem_h3WitnessSpace_iff.mp (hseq.1 m) with h | h | ⟨p, h⟩
      · exact h
      · rw [h] at hm1; norm_num at hm1
      · rw [h] at hm1; norm_num at hm1
    have heq : diagLimit seq = h3TrajHigh := by
      ext (_ | k); · rw [hd0]; simp
      · rw [diagLimit_apply, hall (k + 1) (by omega)]
    exact heq ▸ h3TrajHigh_mem
  · have hall : ∀ m ≥ 1, seq m = h3TrajLow := fun m hm ↦ by
      have hm1 : seq m 1 = 0 := by rw [← diagLimit_eq_of_le hseq hm, hd1, hLow]; simp
      rcases mem_h3WitnessSpace_iff.mp (hseq.1 m) with h | h | ⟨p, h⟩
      · rw [h] at hm1; norm_num at hm1
      · exact h
      · rw [h] at hm1; norm_num at hm1
    have heq : diagLimit seq = h3TrajLow := by
      ext (_ | k); · rw [hd0]; simp
      · rw [diagLimit_apply, hall (k + 1) (by omega)]
    exact heq ▸ h3TrajLow_mem
  · have hall : ∀ m ≥ 2, seq m = h3TrajArb n := fun m hm ↦ by
      have hm1 : seq m 1 = 2 := by rw [← diagLimit_eq_of_le hseq (by omega), hd1, hArb]; simp
      have hm2 : seq m 2 = h3TrajArb n 2 := by rw [← diagLimit_eq_of_le hseq hm, hd2, hArb]
      rcases mem_h3WitnessSpace_iff.mp (hseq.1 m) with h | h | ⟨p, h⟩
      · rw [h] at hm1; norm_num at hm1
      · rw [h] at hm1; norm_num at hm1
      · rw [h] at hm2 ⊢; rw [h3TrajArb_inj hm2]
    have heq : diagLimit seq = h3TrajArb n := by
      ext i; rcases le_or_gt i 2 with hi | hi
      · rw [diagLimit_eq_of_le hseq hi, hArb]
      · rw [diagLimit_apply, hall i (by omega)]
    exact heq ▸ h3TrajArb_mem n

private lemma isUpDownNode_h3WitnessSpace_zero {S : ℕ → ℝ} (hS : S ∈ h3WitnessSpace) :
    IsUpDownNode h3WitnessSpace S 0 := by
  rw [isUpDownNode_def]
  refine ⟨hS, ⟨h3TrajHigh, (condSpace_zero hS).symm ▸ h3TrajHigh_mem, by norm_num [delta_def]⟩,
    ⟨h3TrajLow, (condSpace_zero hS).symm ▸ h3TrajLow_mem, by norm_num [delta_def]⟩⟩

private lemma not_isTypeII_of_delta_eq_zero {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hd : delta S j = 0) : ¬ IsTypeIIArbitrageNode 𝒮 S j :=
  fun hII ↦ ((isTypeIIArbitrageNode_def 𝒮 S j).mp hII).2 S (self_mem_condSpace hII.1.1 j) hd

private lemma isTypeII_h3TrajArb_one (n : ℕ) :
    IsTypeIIArbitrageNode h3WitnessSpace (h3TrajArb n) 1 := by
  rw [isTypeIIArbitrageNode_iff]
  refine ⟨h3TrajArb_mem n, Or.inl fun T hT ↦ ?_⟩
  have ht1 : T 1 = 2 := by simpa using hT.2 1 le_rfl
  rcases mem_h3WitnessSpace_iff.mp hT.1 with rfl | rfl | ⟨m, rfl⟩
  · norm_num at ht1
  · norm_num at ht1
  · have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have hd : delta (h3TrajArb m) 1 = 1 / (m + 1 : ℝ) := by
      rw [delta_def]
      change h3TrajArb m (0 + 2) - h3TrajArb m 1 = _; rw [h3TrajArb_add_two, h3TrajArb_one]; ring
    linarith

/-- `h3WitnessSpace` possesses a genuine type II arbitrage node at `(h3TrajArb 0, 1)`. -/
theorem h3WitnessSpace_has_typeII :
    IsTypeIIArbitrageNode h3WitnessSpace (h3TrajArb 0) 1 :=
  isTypeII_h3TrajArb_one 0

/-- `h3WitnessSpace` satisfies structural hypothesis `(H.3)`. -/
theorem h3WitnessSpace_conditionH3 : ConditionH3 h3WitnessSpace := by
  rw [conditionH3_def]; intro S hS j hII
  have hj_ne_zero : j ≠ 0 := fun h0 ↦ hII.1.2 (Or.inl (h0 ▸ isUpDownNode_h3WitnessSpace_zero hS))
  rcases mem_h3WitnessSpace_iff.mp hS with rfl | rfl | ⟨n, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact absurd hII (not_isTypeII_of_delta_eq_zero (by simp [delta_def]))
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact absurd hII (not_isTypeII_of_delta_eq_zero (by simp [delta_def]))
  · have hj_eq_one : j = 1 := by
      by_contra hne1; obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      exact not_isTypeII_of_delta_eq_zero
        (by rw [delta_def]; change h3TrajArb n (k + 1 + 2) - h3TrajArb n (k + 2) = 0; norm_num) hII
    subst hj_eq_one
    exact ⟨le_rfl, isUpDownNode_h3WitnessSpace_zero (h3TrajArb_mem n),
      h3TrajHigh, (condSpace_zero (h3TrajArb_mem n)).symm ▸ h3TrajHigh_mem,
      h3TrajLow, (condSpace_zero (h3TrajArb_mem n)).symm ▸ h3TrajLow_mem,
      by norm_num, by norm_num,
      not_isTypeII_of_delta_eq_zero (by simp [delta_def]),
      not_isTypeII_of_delta_eq_zero (by simp [delta_def])⟩

/-- Joint intended-domain satisfaction: `h3WitnessSpace` satisfies both Assumption `(L)`-a.e. and
hypothesis `(H.1)` via `cor_L`. -/
theorem h3WitnessSpace_assumptionLAE_and_H1 :
    AssumptionLAE h3WitnessSpace ∧ ConditionH1 h3WitnessSpace :=
  cor_L h3WitnessSpace_nonempty h3WitnessSpace_isTrajComplete h3WitnessSpace_conditionH3

/-- Intended-domain instantiation of Doob's supermartingale convergence theorem on `h3WitnessSpace`:
the coordinate process converges pointwise in `ℝ` outside an `Ī`-null set. -/
theorem h3WitnessSpace_doob_convergence_coord :
    ∃ N0 : Set (ℕ → ℝ), IsNullSet h3WitnessSpace N0 ∧
      ∀ S ∈ h3WitnessSpace.carrier \ N0,
        ∃ L : ℝ, Tendsto (fun j ↦ S j) atTop (nhds L) := by
  obtain ⟨hLAE, hH1⟩ := h3WitnessSpace_assumptionLAE_and_H1
  refine theorem_doob_convergence hLAE hH1
    (isMartingale_coord_of_assumptionLAE hLAE).isSupermartingale fun j S hS ↦ ?_
  rcases mem_h3WitnessSpace_iff.mp hS with rfl | rfl | ⟨n, rfl⟩
  · rcases j with _ | k <;> norm_num
  · rcases j with _ | k <;> norm_num
  · rcases j with _ | _ | k <;> [norm_num; norm_num; skip]
    have hpos : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
    change (0 : ℝ) ≤ 2 + 1 / (n + 1 : ℝ); linarith

end Papers.arxiv_2312_14445
