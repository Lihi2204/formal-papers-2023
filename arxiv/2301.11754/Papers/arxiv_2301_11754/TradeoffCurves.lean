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

public import Papers.arxiv_2301_11754.Basic

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Utility-Privacy Trade-Off Curves, Existence, and $k$-Independence

Definitions and existence of optimal mechanisms for the public-data utility-privacy trade-off
$g_\epsilon(X, Y)$ and full-data utility-privacy trade-off $G_\epsilon(X, Y)$, together with
$k$-independence $X \stackrel{k}{\independent} U$ (`Definition 2`) for
`arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.publicTradeoff`, `Papers.arxiv_2301_11754.fullTradeoff`: public-data
  and full-data utility-privacy trade-off curves $g_\epsilon(X, Y)$ (`Eq. (1)`) and
  $G_\epsilon(X, Y)$ (`Eq. (2)`).
- `Papers.arxiv_2301_11754.exists_publicTradeoff_maximizer`,
  `Papers.arxiv_2301_11754.exists_fullTradeoff_maximizer`: existence of optimal finite-alphabet
  privacy mechanisms attaining $g_\epsilon(X, Y)$ and $G_\epsilon(X, Y)$ (`Footnote 2`).
- `Papers.arxiv_2301_11754.IsKIndependent`,
  `Papers.arxiv_2301_11754.isKIndependent_iff_cond_X`,
  `Papers.arxiv_2301_11754.isKIndependent_iff_cond_U`,
  `Papers.arxiv_2301_11754.isKIndependent_card_sub_one_iff`,
  `Papers.arxiv_2301_11754.not_isKIndependent_swap_example`,
  `Papers.arxiv_2301_11754.isKIndependent_markov_right`: $k$-independence (`Definition 2`) and
  properties i--iv.

## Source correspondence

- Section I (`Eqs. (1)-(2)`, `Footnote 2`): `publicTradeoff`, `fullTradeoff`,
  `exists_publicTradeoff_maximizer`, `exists_fullTradeoff_maximizer`.
- Section II (`Definition 2`, `Eqs. (3)-(4)`): `IsKIndependent` and properties.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

/-! ### Utility-Privacy Trade-Off Curves $G_\epsilon$ and $g_\epsilon$ and Compactness Existence -/

section TradeoffAndExistence

variable {X Y U : Type*}

/-- Full-data utility-privacy trade-off $G_\epsilon(X, Y)$ (`Eq. (2)`):
$$G_\epsilon(X, Y) \triangleq \max_{p_{U|XY} : I(X; U) \le \epsilon} I(Y; U).$$ -/
@[nolint defsWithUnderscore]
def fullTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) (ε : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ W : X × Y → PMF (Fin (Fintype.card (X × Y) + 3)),
    mutualInfo2 (fullXU pXY W) ≤ ε ∧ v = mutualInfo2 (fullYU pXY W) }

/-- Public-data utility-privacy trade-off $g_\epsilon(X, Y)$ (`Eq. (1)`):
$$g_\epsilon(X, Y) \triangleq \max_{p_{U|Y} : X - Y - U,\; I(X; U) \le \epsilon} I(Y; U).$$ -/
@[nolint defsWithUnderscore]
def publicTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) (ε : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ W : Y → PMF (Fin (Fintype.card Y + 3)),
    mutualInfo2 (publicXU pXY W) ≤ ε ∧ v = mutualInfo2 (publicYU pXY W) }

private lemma bddAbove_fullTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) (ε : ℝ) :
    BddAbove { v : ℝ | ∃ W : X × Y → PMF (Fin (Fintype.card (X × Y) + 3)),
      mutualInfo2 (fullXU pXY W) ≤ ε ∧ v = mutualInfo2 (fullYU pXY W) } := by
  refine ⟨entropy2 (jointSnd pXY), ?_⟩
  rintro v ⟨W, _, rfl⟩
  calc mutualInfo2 (fullYU pXY W)
      ≤ entropy2 (jointFst (fullYU pXY W)) := mutualInfo2_le_entropy_left _
    _ = entropy2 (jointSnd pXY) := by rw [jointFst_fullYU]

private lemma bddAbove_publicTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) (ε : ℝ) :
    BddAbove { v : ℝ | ∃ W : Y → PMF (Fin (Fintype.card Y + 3)),
      mutualInfo2 (publicXU pXY W) ≤ ε ∧ v = mutualInfo2 (publicYU pXY W) } := by
  refine ⟨entropy2 (jointSnd pXY), ?_⟩
  rintro v ⟨W, _, rfl⟩
  calc mutualInfo2 (publicYU pXY W)
      ≤ entropy2 (jointFst (publicYU pXY W)) := mutualInfo2_le_entropy_left _
    _ = entropy2 (jointSnd pXY) := by rw [jointFst_publicYU]

/-- Any full-data mechanism `W : X × Y → PMF U` (on any finite alphabet `U`) with
$I(X; U) \le \epsilon$ achieves $I(Y; U) \le G_\epsilon(X, Y)$. -/
lemma le_fullTradeoff [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {W : X × Y → PMF U} {ε : ℝ} (hW : mutualInfo2 (fullXU pXY W) ≤ ε) :
    mutualInfo2 (fullYU pXY W) ≤ fullTradeoff pXY ε := by
  obtain ⟨W', hW'X, hW'Y⟩ := exists_fullChannel_fin_card pXY W
  rw [← hW'Y]
  exact le_csSup (bddAbove_fullTradeoff pXY ε) ⟨W', hW'X ▸ hW, rfl⟩

/-- Any public-data mechanism `W : Y → PMF U` (on any finite alphabet `U`) with
$I(X; U) \le \epsilon$ achieves $I(Y; U) \le g_\epsilon(X, Y)$. -/
lemma le_publicTradeoff [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {W : Y → PMF U} {ε : ℝ} (hW : mutualInfo2 (publicXU pXY W) ≤ ε) :
    mutualInfo2 (publicYU pXY W) ≤ publicTradeoff pXY ε := by
  obtain ⟨W', hW'X, hW'Y⟩ := exists_publicChannel_fin_card pXY W
  rw [← hW'Y]
  exact le_csSup (bddAbove_publicTradeoff pXY ε) ⟨W', hW'X ▸ hW, rfl⟩

/-- Any Markov chain $X - Y - U$ (`pXYU : PMF (X × Y × U)`) with $I(X; U) \le \epsilon$
achieves $I(Y; U) \le g_\epsilon(X, Y)$. -/
lemma le_publicTradeoff_of_isMarkovChain [Fintype X] [Fintype Y] [Fintype U]
    {pXYU : PMF (X × Y × U)} (hmc : IsMarkovChain pXYU) {ε : ℝ}
    (hε : mutualInfo2 (tripleXZ pXYU) ≤ ε) :
    mutualInfo2 (tripleYZ pXYU) ≤ publicTradeoff (tripleXY pXYU) ε := by
  obtain ⟨⟨_, _, u₀⟩, _⟩ := pXYU.support_nonempty
  have : Nonempty U := ⟨u₀⟩
  obtain ⟨W, hWX, hWY⟩ := exists_publicChannel_of_isMarkovChain hmc
  rw [← hWY]
  exact le_publicTradeoff (hWX ▸ hε)

/-- When $\epsilon < 0$, $G_\epsilon(X, Y) = 0$. -/
lemma fullTradeoff_of_neg [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) {ε : ℝ} (hε : ε < 0) :
    fullTradeoff pXY ε = 0 := by
  have hempty : { v : ℝ | ∃ W : X × Y → PMF (Fin (Fintype.card (X × Y) + 3)),
      mutualInfo2 (fullXU pXY W) ≤ ε ∧ v = mutualInfo2 (fullYU pXY W) } = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro W hle _
    linarith [mutualInfo2_nonneg (fullXU pXY W)]
  rw [fullTradeoff, hempty, Real.sSup_empty]

/-- When $\epsilon < 0$, $g_\epsilon(X, Y) = 0$. -/
lemma publicTradeoff_of_neg [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) {ε : ℝ} (hε : ε < 0) :
    publicTradeoff pXY ε = 0 := by
  have hempty : { v : ℝ | ∃ W : Y → PMF (Fin (Fintype.card Y + 3)),
      mutualInfo2 (publicXU pXY W) ≤ ε ∧ v = mutualInfo2 (publicYU pXY W) } = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro W hle _
    linarith [mutualInfo2_nonneg (publicXU pXY W)]
  rw [publicTradeoff, hempty, Real.sSup_empty]

private lemma mutualInfo2_fullXU_pure [Fintype X] [Finite Y] [Fintype U]
    (pXY : PMF (X × Y)) (u₀ : U) :
    mutualInfo2 (fullXU pXY fun _ ↦ PMF.pure u₀) = 0 := by
  have := Fintype.ofFinite Y
  rw [mutualInfo2_eq_zero_iff]
  intro x u
  have hsum : ∑ x' : X, ∑ y : Y, pmfReal pXY (x', y) = 1 := by
    rw [← Fintype.sum_prod_type]; exact sum_pmfReal_eq_one pXY
  simp [← Finset.sum_mul, hsum]

private lemma mutualInfo2_publicXU_pure [Fintype X] [Finite Y] [Fintype U]
    (pXY : PMF (X × Y)) (u₀ : U) :
    mutualInfo2 (publicXU pXY fun _ ↦ PMF.pure u₀) = 0 := by
  have := Fintype.ofFinite Y
  rw [mutualInfo2_eq_zero_iff]
  intro x u
  have hsum : ∑ y : Y, ∑ x' : X, pmfReal pXY (x', y) = 1 := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact sum_pmfReal_eq_one pXY
  simp [← Finset.sum_mul, hsum]

/-- Nonnegativity $0 \le G_\epsilon(X, Y)$ for all $\epsilon \in \mathbb{R}$. -/
@[simp] lemma fullTradeoff_nonneg [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) (ε : ℝ) :
    0 ≤ fullTradeoff pXY ε := by
  rcases lt_or_ge ε 0 with hε | hε
  · rw [fullTradeoff_of_neg pXY hε]
  · let W₀ : X × Y → PMF Unit := fun _ ↦ PMF.pure ()
    have h0 : mutualInfo2 (fullXU pXY W₀) = 0 := mutualInfo2_fullXU_pure pXY ()
    exact (mutualInfo2_nonneg (fullYU pXY W₀)).trans (le_fullTradeoff (h0.le.trans hε))

/-- Nonnegativity $0 \le g_\epsilon(X, Y)$ for all $\epsilon \in \mathbb{R}$. -/
@[simp] lemma publicTradeoff_nonneg [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) (ε : ℝ) :
    0 ≤ publicTradeoff pXY ε := by
  rcases lt_or_ge ε 0 with hε | hε
  · rw [publicTradeoff_of_neg pXY hε]
  · let W₀ : Y → PMF Unit := fun _ ↦ PMF.pure ()
    have h0 : mutualInfo2 (publicXU pXY W₀) = 0 := mutualInfo2_publicXU_pure pXY ()
    exact (mutualInfo2_nonneg (publicYU pXY W₀)).trans (le_publicTradeoff (h0.le.trans hε))

/-- Upper bound on `fullTradeoff pXY ε` when $\epsilon \ge 0$. -/
lemma fullTradeoff_le [Fintype X] [Fintype Y] {pXY : PMF (X × Y)} {ε M : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ W : X × Y → PMF (Fin (Fintype.card (X × Y) + 3)),
      mutualInfo2 (fullXU pXY W) ≤ ε → mutualInfo2 (fullYU pXY W) ≤ M) :
    fullTradeoff pXY ε ≤ M := by
  let u₀ : Fin (Fintype.card (X × Y) + 3) := ⟨0, by omega⟩
  let W₀ : X × Y → PMF (Fin (Fintype.card (X × Y) + 3)) := fun _ ↦ PMF.pure u₀
  have h0 : mutualInfo2 (fullXU pXY W₀) = 0 := mutualInfo2_fullXU_pure pXY u₀
  refine csSup_le ⟨mutualInfo2 (fullYU pXY W₀), W₀, h0.le.trans hε, rfl⟩ ?_
  rintro v ⟨W, hW, rfl⟩
  exact hM W hW

/-- Upper bound on `publicTradeoff pXY ε` when $\epsilon \ge 0$. -/
lemma publicTradeoff_le [Fintype X] [Fintype Y] {pXY : PMF (X × Y)} {ε M : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ W : Y → PMF (Fin (Fintype.card Y + 3)),
      mutualInfo2 (publicXU pXY W) ≤ ε → mutualInfo2 (publicYU pXY W) ≤ M) :
    publicTradeoff pXY ε ≤ M := by
  let u₀ : Fin (Fintype.card Y + 3) := ⟨0, by omega⟩
  let W₀ : Y → PMF (Fin (Fintype.card Y + 3)) := fun _ ↦ PMF.pure u₀
  have h0 : mutualInfo2 (publicXU pXY W₀) = 0 := mutualInfo2_publicXU_pure pXY u₀
  refine csSup_le ⟨mutualInfo2 (publicYU pXY W₀), W₀, h0.le.trans hε, rfl⟩ ?_
  rintro v ⟨W, hW, rfl⟩
  exact hM W hW

/-- Public observation never exceeds full observation: $g_\epsilon(X, Y) \le G_\epsilon(X, Y)$
(`Eq. (3)`). -/
lemma publicTradeoff_le_fullTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) (ε : ℝ) :
    publicTradeoff pXY ε ≤ fullTradeoff pXY ε := by
  rcases lt_or_ge ε 0 with hε | hε
  · rw [publicTradeoff_of_neg pXY hε, fullTradeoff_of_neg pXY hε]
  · refine publicTradeoff_le hε fun W hW ↦ ?_
    rw [publicYU_def]
    rw [publicXU_def] at hW
    exact le_fullTradeoff hW

/-- Universal entropy upper bound: $G_\epsilon(X, Y) \le H(Y)$. -/
lemma fullTradeoff_le_entropy [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) (ε : ℝ) :
    fullTradeoff pXY ε ≤ entropy2 (jointSnd pXY) := by
  rcases lt_or_ge ε 0 with hε | hε
  · rw [fullTradeoff_of_neg pXY hε]
    exact entropy2_nonneg _
  · refine fullTradeoff_le hε fun W _ ↦ ?_
    calc mutualInfo2 (fullYU pXY W)
        ≤ entropy2 (jointFst (fullYU pXY W)) := mutualInfo2_le_entropy_left _
      _ = entropy2 (jointSnd pXY) := by rw [jointFst_fullYU]

/-- Universal entropy upper bound: $g_\epsilon(X, Y) \le H(Y)$. -/
lemma publicTradeoff_le_entropy [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) (ε : ℝ) :
    publicTradeoff pXY ε ≤ entropy2 (jointSnd pXY) :=
  (publicTradeoff_le_fullTradeoff pXY ε).trans (fullTradeoff_le_entropy pXY ε)

private lemma continuous_sum {T ι : Type*} [TopologicalSpace T] (s : Finset ι) (f : ι → T → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private def stochasticSet (A : Type*) (N : ℕ) : Set (A × Fin N → ℝ) :=
  { P | (∀ a k, 0 ≤ P (a, k)) ∧ (∀ a, ∑ k : Fin N, P (a, k) = 1) }

private lemma isCompact_stochasticSet (A : Type*) (N : ℕ) [Finite A] :
    IsCompact (stochasticSet A N) := by
  have := Fintype.ofFinite A
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have heq : stochasticSet A N =
        (⋂ p : A × Fin N, (fun P : A × Fin N → ℝ ↦ P p) ⁻¹' Set.Ici 0) ∩
        (⋂ a : A, (fun P : A × Fin N → ℝ ↦ ∑ k : Fin N, P (a, k)) ⁻¹' {1}) := by
      ext P
      simp [stochasticSet, Set.mem_iInter]
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun p ↦ isClosed_Ici.preimage (continuous_apply p))
      (isClosed_iInter fun a ↦ isClosed_singleton.preimage
        (continuous_sum _ _ fun k _ ↦ continuous_apply (a, k)))
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun P hP ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro ⟨a, k⟩
    rw [Real.norm_of_nonneg (hP.1 a k)]
    calc P (a, k) ≤ ∑ k' : Fin N, P (a, k') :=
          Finset.single_le_sum (fun k' _ ↦ hP.1 a k') (Finset.mem_univ k)
      _ = 1 := hP.2 a

private def entropy2Real {A : Type*} [Fintype A] (q : A → ℝ) : ℝ :=
  (∑ a : A, Real.negMulLog (q a)) / Real.log 2

private lemma continuous_entropy2Real {A : Type*} [Fintype A] {T : Type*} [TopologicalSpace T]
    {q : T → A → ℝ} (hq : ∀ a, Continuous fun t ↦ q t a) :
    Continuous fun t ↦ entropy2Real (q t) := by
  unfold entropy2Real
  refine Continuous.div_const (continuous_sum Finset.univ (fun a t ↦ Real.negMulLog (q t a))
    fun a _ ↦ Real.continuous_negMulLog.comp (hq a)) _

/-- Existence of an optimal full-data mechanism (`Footnote 2`): for every $\epsilon \ge 0$, there
exists a mechanism `W` on `Fin (Fintype.card (X × Y) + 3)` with $I(X; U) \le \epsilon$ and
$I(Y; U) = G_\epsilon(X, Y)$. -/
theorem exists_fullTradeoff_maximizer [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ W : X × Y → PMF (Fin (Fintype.card (X × Y) + 3)),
      mutualInfo2 (fullXU pXY W) ≤ ε ∧ mutualInfo2 (fullYU pXY W) = fullTradeoff pXY ε := by
  classical
  let N := Fintype.card (X × Y) + 3
  let qXU : ((X × Y) × Fin N → ℝ) → X × Fin N → ℝ := fun P ⟨x, k⟩ ↦
    ∑ y : Y, pmfReal pXY (x, y) * P ((x, y), k)
  let qYU : ((X × Y) × Fin N → ℝ) → Y × Fin N → ℝ := fun P ⟨y, k⟩ ↦
    ∑ x : X, pmfReal pXY (x, y) * P ((x, y), k)
  let qU : ((X × Y) × Fin N → ℝ) → Fin N → ℝ := fun P k ↦
    ∑ z : X × Y, pmfReal pXY z * P (z, k)
  let IXU : ((X × Y) × Fin N → ℝ) → ℝ := fun P ↦
    entropy2 (jointFst pXY) + entropy2Real (qU P) - entropy2Real (qXU P)
  let IYU : ((X × Y) × Fin N → ℝ) → ℝ := fun P ↦
    entropy2 (jointSnd pXY) + entropy2Real (qU P) - entropy2Real (qYU P)
  have hIXU_cont : Continuous IXU := by
    refine Continuous.sub (continuous_const.add (continuous_entropy2Real fun k ↦ ?_))
      (continuous_entropy2Real fun ⟨x, k⟩ ↦ ?_)
    · exact continuous_sum _ _ fun z _ ↦ continuous_const.mul (continuous_apply (z, k))
    · exact continuous_sum _ _ fun y _ ↦ continuous_const.mul (continuous_apply ((x, y), k))
  have hIYU_cont : Continuous IYU := by
    refine Continuous.sub (continuous_const.add (continuous_entropy2Real fun k ↦ ?_))
      (continuous_entropy2Real fun ⟨y, k⟩ ↦ ?_)
    · exact continuous_sum _ _ fun z _ ↦ continuous_const.mul (continuous_apply (z, k))
    · exact continuous_sum _ _ fun x _ ↦ continuous_const.mul (continuous_apply ((x, y), k))
  let S : Set ((X × Y) × Fin N → ℝ) := stochasticSet (X × Y) N ∩ IXU ⁻¹' Set.Iic ε
  have hS_comp : IsCompact S :=
    (isCompact_stochasticSet (X × Y) N).inter_right (isClosed_Iic.preimage hIXU_cont)
  let k₀ : Fin N := ⟨0, by omega⟩
  let P₀ : (X × Y) × Fin N → ℝ := fun p ↦ if p.2 = k₀ then 1 else 0
  have hP₀_stoch : P₀ ∈ stochasticSet (X × Y) N := by
    refine ⟨fun _ k ↦ ?_, fun _ ↦ by simp [P₀]⟩
    dsimp only [P₀]
    split_ifs <;> norm_num
  have hP₀_I : IXU P₀ = 0 := by
    have h1 : entropy2Real (qU P₀) = 0 := by
      dsimp only [entropy2Real]
      have hsingle : ∑ k : Fin N, Real.negMulLog (qU P₀ k) = Real.negMulLog (qU P₀ k₀) :=
        Finset.sum_eq_single k₀
          (fun k _ hk ↦ by simp [qU, P₀, hk])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
      have hq0 : qU P₀ k₀ = 1 := by
        simp only [qU, P₀, ↓reduceIte, mul_one]
        exact sum_pmfReal_eq_one pXY
      rw [hsingle, hq0, Real.negMulLog_one, zero_div]
    have h2 : entropy2Real (qXU P₀) = entropy2 (jointFst pXY) := by
      dsimp only [entropy2Real]
      rw [entropy2_def, Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsingle : ∑ k : Fin N, Real.negMulLog (qXU P₀ (x, k)) =
          Real.negMulLog (qXU P₀ (x, k₀)) :=
        Finset.sum_eq_single k₀
          (fun k _ hk ↦ by simp [qXU, P₀, hk])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
      have hqx0 : qXU P₀ (x, k₀) = pmfReal (jointFst pXY) x := by
        simp [qXU, P₀, pmfReal_jointFst]
      rw [hsingle, hqx0]
    dsimp only [IXU]
    rw [h1, h2]
    ring
  have hS_ne : S.Nonempty := ⟨P₀, hP₀_stoch, by simpa [Set.mem_preimage, Set.mem_Iic, hP₀_I]⟩
  obtain ⟨P, hP_mem, hP_max⟩ := hS_comp.exists_isMaxOn hS_ne hIYU_cont.continuousOn
  have hW_sum : ∀ z : X × Y, ∑ k : Fin N, ENNReal.ofReal (P (z, k)) = 1 := fun z ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hP_mem.1.1 z k, hP_mem.1.2 z, ENNReal.ofReal_one]
  let W : X × Y → PMF (Fin N) :=
    fun z ↦ PMF.ofFintype (fun k ↦ ENNReal.ofReal (P (z, k))) (hW_sum z)
  have hW_real : ∀ z k, pmfReal (W z) k = P (z, k) := fun z k ↦ by
    rw [pmfReal_def, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hP_mem.1.1 z k)]
  have hIXU_eq : ∀ Q ∈ stochasticSet (X × Y) N, ∀ W' : X × Y → PMF (Fin N),
      (∀ z k, pmfReal (W' z) k = Q (z, k)) →
      IXU Q = mutualInfo2 (fullXU pXY W') ∧ IYU Q = mutualInfo2 (fullYU pXY W') := by
    intro Q _ W' hQ
    have hU : entropy2Real (qU Q) = entropy2 (fullU pXY W') := by
      dsimp only [entropy2Real]
      rw [entropy2_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      dsimp only [qU]
      rw [pmfReal_fullU, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hQ]
    have hXU : entropy2Real (qXU Q) = entropy2 (fullXU pXY W') := by
      dsimp only [entropy2Real]
      rw [entropy2_def]
      congr 1
      refine Finset.sum_congr rfl fun ⟨x, k⟩ _ ↦ ?_
      congr 1
      rw [pmfReal_fullXU]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [hQ]
    have hYU : entropy2Real (qYU Q) = entropy2 (fullYU pXY W') := by
      dsimp only [entropy2Real]
      rw [entropy2_def]
      congr 1
      refine Finset.sum_congr rfl fun ⟨y, k⟩ _ ↦ ?_
      congr 1
      rw [pmfReal_fullYU]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hQ]
    dsimp only [IXU, IYU]
    rw [mutualInfo2_def, jointFst_fullXU, jointSnd_fullXU, ← hU, ← hXU]
    rw [mutualInfo2_def, jointFst_fullYU, jointSnd_fullYU, ← hU, ← hYU]
    exact ⟨rfl, rfl⟩
  obtain ⟨hIXU_P, hIYU_P⟩ := hIXU_eq P hP_mem.1 W hW_real
  refine ⟨W, hIXU_P ▸ hP_mem.2, ?_⟩
  refine le_antisymm (le_fullTradeoff (hIXU_P ▸ hP_mem.2)) ?_
  refine fullTradeoff_le hε fun W' hW' ↦ ?_
  let Q : (X × Y) × Fin N → ℝ := fun ⟨z, k⟩ ↦ pmfReal (W' z) k
  have hQ_stoch : Q ∈ stochasticSet (X × Y) N :=
    ⟨fun z k ↦ pmfReal_nonneg (W' z) k, fun z ↦ sum_pmfReal_eq_one (W' z)⟩
  obtain ⟨hIXU_Q, hIYU_Q⟩ := hIXU_eq Q hQ_stoch W' fun _ _ ↦ rfl
  have hQ_mem : Q ∈ S := ⟨hQ_stoch, by simpa [Set.mem_preimage, Set.mem_Iic, hIXU_Q] using hW'⟩
  rw [← hIYU_Q, ← hIYU_P]
  exact hP_max hQ_mem

/-- Existence of an optimal public-data mechanism (`Footnote 2`): for every $\epsilon \ge 0$, there
exists a public-data mechanism `W` on `Fin (Fintype.card Y + 3)` with $I(X; U) \le \epsilon$ and
$I(Y; U) = g_\epsilon(X, Y)$. -/
theorem exists_publicTradeoff_maximizer [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ W : Y → PMF (Fin (Fintype.card Y + 3)),
      mutualInfo2 (publicXU pXY W) ≤ ε ∧ mutualInfo2 (publicYU pXY W) = publicTradeoff pXY ε := by
  classical
  let M := Fintype.card Y + 3
  let qXU : (Y × Fin M → ℝ) → X × Fin M → ℝ := fun P ⟨x, k⟩ ↦
    ∑ y : Y, pmfReal pXY (x, y) * P (y, k)
  let qYU : (Y × Fin M → ℝ) → Y × Fin M → ℝ := fun P ⟨y, k⟩ ↦
    pmfReal (jointSnd pXY) y * P (y, k)
  let qU : (Y × Fin M → ℝ) → Fin M → ℝ := fun P k ↦
    ∑ y : Y, pmfReal (jointSnd pXY) y * P (y, k)
  let IXU : (Y × Fin M → ℝ) → ℝ := fun P ↦
    entropy2 (jointFst pXY) + entropy2Real (qU P) - entropy2Real (qXU P)
  let IYU : (Y × Fin M → ℝ) → ℝ := fun P ↦
    entropy2 (jointSnd pXY) + entropy2Real (qU P) - entropy2Real (qYU P)
  have hIXU_cont : Continuous IXU := by
    refine Continuous.sub (continuous_const.add (continuous_entropy2Real fun k ↦ ?_))
      (continuous_entropy2Real fun ⟨x, k⟩ ↦ ?_)
    · exact continuous_sum _ _ fun y _ ↦ continuous_const.mul (continuous_apply (y, k))
    · exact continuous_sum _ _ fun y _ ↦ continuous_const.mul (continuous_apply (y, k))
  have hIYU_cont : Continuous IYU := by
    refine Continuous.sub (continuous_const.add (continuous_entropy2Real fun k ↦ ?_))
      (continuous_entropy2Real fun ⟨y, k⟩ ↦ ?_)
    · exact continuous_sum _ _ fun y _ ↦ continuous_const.mul (continuous_apply (y, k))
    · exact continuous_const.mul (continuous_apply (y, k))
  let S : Set (Y × Fin M → ℝ) := stochasticSet Y M ∩ IXU ⁻¹' Set.Iic ε
  have hS_comp : IsCompact S :=
    (isCompact_stochasticSet Y M).inter_right (isClosed_Iic.preimage hIXU_cont)
  let k₀ : Fin M := ⟨0, by omega⟩
  let P₀ : Y × Fin M → ℝ := fun p ↦ if p.2 = k₀ then 1 else 0
  have hP₀_stoch : P₀ ∈ stochasticSet Y M := by
    refine ⟨fun _ k ↦ ?_, fun _ ↦ by simp [P₀]⟩
    dsimp only [P₀]
    split_ifs <;> norm_num
  have hP₀_I : IXU P₀ = 0 := by
    have h1 : entropy2Real (qU P₀) = 0 := by
      dsimp only [entropy2Real]
      have hsingle : ∑ k : Fin M, Real.negMulLog (qU P₀ k) = Real.negMulLog (qU P₀ k₀) :=
        Finset.sum_eq_single k₀
          (fun k _ hk ↦ by simp [qU, P₀, hk])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
      have hq0 : qU P₀ k₀ = 1 := by
        simp only [qU, P₀, ↓reduceIte, mul_one]
        exact sum_pmfReal_eq_one (jointSnd pXY)
      rw [hsingle, hq0, Real.negMulLog_one, zero_div]
    have h2 : entropy2Real (qXU P₀) = entropy2 (jointFst pXY) := by
      dsimp only [entropy2Real]
      rw [entropy2_def, Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsingle : ∑ k : Fin M, Real.negMulLog (qXU P₀ (x, k)) =
          Real.negMulLog (qXU P₀ (x, k₀)) :=
        Finset.sum_eq_single k₀
          (fun k _ hk ↦ by simp [qXU, P₀, hk])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
      have hqx0 : qXU P₀ (x, k₀) = pmfReal (jointFst pXY) x := by
        simp [qXU, P₀, pmfReal_jointFst]
      rw [hsingle, hqx0]
    dsimp only [IXU]
    rw [h1, h2]
    ring
  have hS_ne : S.Nonempty := ⟨P₀, hP₀_stoch, by simpa [Set.mem_preimage, Set.mem_Iic, hP₀_I]⟩
  obtain ⟨P, hP_mem, hP_max⟩ := hS_comp.exists_isMaxOn hS_ne hIYU_cont.continuousOn
  have hW_sum : ∀ y : Y, ∑ k : Fin M, ENNReal.ofReal (P (y, k)) = 1 := fun y ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hP_mem.1.1 y k, hP_mem.1.2 y, ENNReal.ofReal_one]
  let W : Y → PMF (Fin M) := fun y ↦ PMF.ofFintype (fun k ↦ ENNReal.ofReal (P (y, k))) (hW_sum y)
  have hW_real : ∀ y k, pmfReal (W y) k = P (y, k) := fun y k ↦ by
    rw [pmfReal_def, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hP_mem.1.1 y k)]
  have hIXU_eq : ∀ Q ∈ stochasticSet Y M, ∀ W' : Y → PMF (Fin M),
      (∀ y k, pmfReal (W' y) k = Q (y, k)) →
      IXU Q = mutualInfo2 (publicXU pXY W') ∧ IYU Q = mutualInfo2 (publicYU pXY W') := by
    intro Q _ W' hQ
    have hU : entropy2Real (qU Q) = entropy2 (publicU pXY W') := by
      dsimp only [entropy2Real]
      rw [entropy2_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [pmfReal_publicU]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [hQ]
    have hXU : entropy2Real (qXU Q) = entropy2 (publicXU pXY W') := by
      dsimp only [entropy2Real]
      rw [entropy2_def]
      congr 1
      refine Finset.sum_congr rfl fun ⟨x, k⟩ _ ↦ ?_
      congr 1
      rw [pmfReal_publicXU]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [hQ]
    have hYU : entropy2Real (qYU Q) = entropy2 (publicYU pXY W') := by
      dsimp only [entropy2Real]
      rw [entropy2_def]
      congr 1
      refine Finset.sum_congr rfl fun ⟨y, k⟩ _ ↦ ?_
      congr 1
      rw [pmfReal_publicYU, hQ]
    dsimp only [IXU, IYU]
    rw [mutualInfo2_def, jointFst_publicXU, jointSnd_publicXU, ← hU, ← hXU]
    rw [mutualInfo2_def, jointFst_publicYU, jointSnd_publicYU, ← hU, ← hYU]
    exact ⟨rfl, rfl⟩
  obtain ⟨hIXU_P, hIYU_P⟩ := hIXU_eq P hP_mem.1 W hW_real
  refine ⟨W, hIXU_P ▸ hP_mem.2, ?_⟩
  refine le_antisymm (le_publicTradeoff (hIXU_P ▸ hP_mem.2)) ?_
  refine publicTradeoff_le hε fun W' hW' ↦ ?_
  let Q : Y × Fin M → ℝ := fun ⟨y, k⟩ ↦ pmfReal (W' y) k
  have hQ_stoch : Q ∈ stochasticSet Y M :=
    ⟨fun y k ↦ pmfReal_nonneg (W' y) k, fun y ↦ sum_pmfReal_eq_one (W' y)⟩
  obtain ⟨hIXU_Q, hIYU_Q⟩ := hIXU_eq Q hQ_stoch W' fun _ _ ↦ rfl
  have hQ_mem : Q ∈ S := ⟨hQ_stoch, by simpa [Set.mem_preimage, Set.mem_Iic, hIXU_Q] using hW'⟩
  rw [← hIYU_Q, ← hIYU_P]
  exact hP_max hQ_mem

end TradeoffAndExistence

/-! ### $k$-Independence (`Definition 2`) -/

section KIndependence

variable {X Y Z U : Type*}

private lemma card_filter_congr {α : Type*} (s : Finset α) {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x ∈ s, p x ↔ q x) :
    (s.filter p).card = (s.filter q).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right fun hx ↦ hpq x hx

/-- $k$-independence $X \stackrel{k}{\independent} U$: at least $k$ realizations $x \in \mathcal{X}$
satisfy $p_{XU}(x, u) = p_X(x) p_U(u)$ for all $u \in \mathcal{U}$. -/
@[nolint defsWithUnderscore]
def IsKIndependent [Fintype X] [Fintype U] (pXU : PMF (X × U)) (k : ℕ) : Prop :=
  k ≤ (Finset.univ.filter fun x : X ↦
    ∀ u : U, pmfReal pXU (x, u) = pmfReal (jointFst pXU) x * pmfReal (jointSnd pXU) u).card

/-- Definitional unfolding of `IsKIndependent`. -/
lemma isKIndependent_def [Fintype X] [Fintype U] (pXU : PMF (X × U)) (k : ℕ) :
    IsKIndependent pXU k ↔ k ≤ (Finset.univ.filter fun x : X ↦
      ∀ u : U, pmfReal pXU (x, u) = pmfReal (jointFst pXU) x * pmfReal (jointSnd pXU) u).card :=
  Iff.rfl

/-- Conditional-posterior characterization: $X \stackrel{k}{\independent} U$ iff at least $k$
realizations $x \in \mathcal{X}$ satisfy $p_{X \mid U}(x \mid u) = p_X(x)$ for all $u$ with
$p_U(u) > 0$. -/
lemma isKIndependent_iff_cond_X [Fintype X] [Fintype U] (pXU : PMF (X × U)) (k : ℕ) :
    IsKIndependent pXU k ↔ k ≤ (Finset.univ.filter fun x : X ↦
      ∀ (u : U) (hu : jointSnd pXU u ≠ 0),
        pmfReal (condPMF pXU u hu) x = pmfReal (jointFst pXU) x).card := by
  rw [isKIndependent_def]
  refine iff_of_eq (congrArg (k ≤ ·) ?_)
  apply card_filter_congr
  intro x _
  refine ⟨fun h u hu ↦ ?_, fun h u ↦ ?_⟩
  · have hu_pos : 0 < pmfReal (jointSnd pXU) u := (pmfReal_pos_iff _ _).2 hu
    rw [pmfReal_condPMF, h u, mul_div_cancel_right₀ _ hu_pos.ne']
  · by_cases hu : jointSnd pXU u = 0
    · rw [pmfReal_eq_zero_of_jointSnd_eq_zero pXU hu x, (pmfReal_eq_zero_iff _ _).2 hu, mul_zero]
    · have hu_pos : 0 < pmfReal (jointSnd pXU) u := (pmfReal_pos_iff _ _).2 hu
      have hspec := h u hu
      rw [pmfReal_condPMF, div_eq_iff hu_pos.ne'] at hspec
      rw [hspec]

/-- Forward-channel characterization: $X \stackrel{k}{\independent} U$ iff at least $k$
realizations $x \in \mathcal{X}$ satisfy $p_{U \mid X}(\cdot \mid x) = p_U(\cdot)$ whenever
$p_X(x) > 0$. -/
lemma isKIndependent_iff_cond_U [Fintype X] [Fintype U] (pXU : PMF (X × U)) (k : ℕ) :
    IsKIndependent pXU k ↔ k ≤ (Finset.univ.filter fun x : X ↦
      ∀ (u : U) (hx : jointFst pXU x ≠ 0),
        pmfReal (condPMF (pXU.map Prod.swap) x
          (by simpa [jointSnd_def, PMF.map_comp, jointFst_def] using hx)) u =
          pmfReal (jointSnd pXU) u).card := by
  rw [isKIndependent_def]
  refine iff_of_eq (congrArg (k ≤ ·) ?_)
  apply card_filter_congr
  intro x _
  refine ⟨fun h u hx ↦ ?_, fun h u ↦ ?_⟩
  · have hx_pos : 0 < pmfReal (jointFst pXU) x := (pmfReal_pos_iff _ _).2 hx
    have hswap : pXU.map Prod.swap = pXU.map (Equiv.prodComm X U) := rfl
    have hsnd : jointSnd (pXU.map Prod.swap) = jointFst pXU := by
      rw [jointSnd_def, jointFst_def, PMF.map_comp]; rfl
    rw [pmfReal_condPMF, hswap, pmfReal_map_equiv, ← hswap, hsnd,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, h u, mul_comm,
      mul_div_cancel_right₀ _ hx_pos.ne']
  · by_cases hx : jointFst pXU x = 0
    · rw [pmfReal_eq_zero_of_jointFst_eq_zero pXU hx u, (pmfReal_eq_zero_iff _ _).2 hx, zero_mul]
    · have hx_pos : 0 < pmfReal (jointFst pXU) x := (pmfReal_pos_iff _ _).2 hx
      have hswap : pXU.map Prod.swap = pXU.map (Equiv.prodComm X U) := rfl
      have hsnd : jointSnd (pXU.map Prod.swap) = jointFst pXU := by
        rw [jointSnd_def, jointFst_def, PMF.map_comp]; rfl
      have hspec := h u hx
      rw [pmfReal_condPMF, hswap, pmfReal_map_equiv, ← hswap, hsnd,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
        div_eq_iff hx_pos.ne', mul_comm] at hspec
      exact hspec

/-- Monotonicity of $k$-independence (`Section II`, property i):
$X \stackrel{k}{\independent} U \implies X \stackrel{k - 1}{\independent} U$. -/
lemma IsKIndependent.mono [Fintype X] [Fintype U] {pXU : PMF (X × U)} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsKIndependent pXU k₂) : IsKIndependent pXU k₁ :=
  hk.trans h

/-- Existential characterization of $1$-independence: $X \stackrel{1}{\independent} U$ iff there
exists $x \in \mathcal{X}$ with $p_{XU}(x, u) = p_X(x) p_U(u)$ for all $u \in \mathcal{U}$. -/
lemma one_le_isKIndependent_iff [Fintype X] [Fintype U] (pXU : PMF (X × U)) :
    IsKIndependent pXU 1 ↔ ∃ x : X, ∀ u : U,
      pmfReal pXU (x, u) = pmfReal (jointFst pXU) x * pmfReal (jointSnd pXU) u := by
  rw [isKIndependent_def, Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  push Not
  exact exists_congr fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ x, h⟩⟩

/-- Equivalence of $(|\mathcal{X}| - 1)$-independence and full statistical independence
$X \independent U$ (`Section II`, property ii). -/
lemma isKIndependent_card_sub_one_iff [Fintype X] [Fintype U] (pXU : PMF (X × U)) :
    IsKIndependent pXU (Fintype.card X - 1) ↔ mutualInfo2 pXU = 0 := by
  classical
  rw [isKIndependent_def, mutualInfo2_eq_zero_iff]
  let S : Finset X := Finset.univ.filter fun x : X ↦
    ∀ u : U, pmfReal pXU (x, u) = pmfReal (jointFst pXU) x * pmfReal (jointSnd pXU) u
  have hS_def : (Finset.univ.filter fun x : X ↦
      ∀ u : U, pmfReal pXU (x, u) = pmfReal (jointFst pXU) x * pmfReal (jointSnd pXU) u) = S := rfl
  rw [hS_def]
  constructor
  · intro hS x u
    by_cases hx : x ∈ S
    · exact (Finset.mem_filter.1 hx).2 u
    · have hdiff_card : (Finset.univ \ S).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
        omega
      have hmem : x ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩
      have hdiff_eq : Finset.univ \ S = {x} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun x' hx' ↦ by
          by_contra hne
          have h2 : 2 ≤ (Finset.univ \ S).card :=
            Finset.one_lt_card.2 ⟨x', hx', x, hmem, hne⟩
          omega⟩
      have huniv : Finset.univ = insert x S := by
        have h := Finset.union_sdiff_of_subset (Finset.subset_univ S)
        rw [Finset.union_comm, hdiff_eq, Finset.singleton_union] at h
        exact h.symm
      have hsum_p : ∑ x' : X, pmfReal pXU (x', u) =
          pmfReal pXU (x, u) + ∑ x' ∈ S, pmfReal pXU (x', u) := by
        rw [huniv, Finset.sum_insert hx]
      have hsum_x : ∑ x' : X, pmfReal (jointFst pXU) x' =
          pmfReal (jointFst pXU) x + ∑ x' ∈ S, pmfReal (jointFst pXU) x' := by
        rw [huniv, Finset.sum_insert hx]
      have hS_sum : ∑ x' ∈ S, pmfReal pXU (x', u) =
          (∑ x' ∈ S, pmfReal (jointFst pXU) x') * pmfReal (jointSnd pXU) u := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x' hx' ↦ (Finset.mem_filter.1 hx').2 u
      rw [← pmfReal_jointSnd] at hsum_p
      rw [sum_pmfReal_eq_one] at hsum_x
      have hx_rem : pmfReal (jointFst pXU) x = 1 - ∑ x' ∈ S, pmfReal (jointFst pXU) x' := by
        linarith
      rw [hx_rem]
      calc pmfReal pXU (x, u)
          = pmfReal (jointSnd pXU) u -
              (∑ x' ∈ S, pmfReal (jointFst pXU) x') * pmfReal (jointSnd pXU) u := by linarith
        _ = (1 - ∑ x' ∈ S, pmfReal (jointFst pXU) x') * pmfReal (jointSnd pXU) u := by ring
  · intro hind
    have hS : S = Finset.univ := Finset.eq_univ_iff_forall.2 fun x ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ x, hind x⟩
    rw [hS, Finset.card_univ]
    exact Nat.sub_le _ _

/-- Asymmetry of $k$-independence (`Section II`, property iii): there exists a joint PMF on
`Fin 3 × Fin 2` such that $X \stackrel{1}{\independent} U$ holds while
$U \stackrel{1}{\independent} X$ fails. -/
theorem not_isKIndependent_swap_example :
    ∃ pXU : PMF (Fin 3 × Fin 2),
      IsKIndependent pXU 1 ∧ ¬ IsKIndependent (pXU.map Prod.swap) 1 := by
  let f : Fin 3 × Fin 2 → ℝ≥0
    | (0, 0) => 1 / 6 | (0, 1) => 1 / 6
    | (1, 0) => 1 / 12 | (1, 1) => 3 / 12
    | (2, 0) => 3 / 12 | (2, 1) => 1 / 12
  have hf : ∑ p : Fin 3 × Fin 2, (f p : ℝ≥0∞) = 1 := by
    have hnn : ∑ p : Fin 3 × Fin 2, f p = 1 := by
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, Fin.sum_univ_two, f]
      norm_num
    rw [← ENNReal.coe_one, ← hnn]
    rfl
  let pXU : PMF (Fin 3 × Fin 2) := PMF.ofFintype (fun p ↦ (f p : ℝ≥0∞)) hf
  have hpXU : ∀ x u, pmfReal pXU (x, u) = (f (x, u) : ℝ) := fun x u ↦ by
    rw [pmfReal_def, PMF.ofFintype_apply, ENNReal.coe_toReal]
  have hswap : pXU.map Prod.swap = pXU.map (Equiv.prodComm (Fin 3) (Fin 2)) := rfl
  refine ⟨pXU, ?_, ?_⟩
  · refine (one_le_isKIndependent_iff pXU).2 ⟨0, fun u ↦ ?_⟩
    fin_cases u <;>
      · simp [pmfReal_jointFst, pmfReal_jointSnd, hpXU, f, Fin.sum_univ_three, Fin.sum_univ_two]
        norm_num
  · rw [one_le_isKIndependent_iff, not_exists]
    intro u h
    fin_cases u <;>
      · have h1 := h 1
        rw [hswap, pmfReal_map_equiv] at h1
        simp [pmfReal_jointFst, pmfReal_jointSnd, hswap, pmfReal_map_equiv, hpXU, f,
          Fin.sum_univ_three, Fin.sum_univ_two] at h1
        norm_num at h1

/-- Markov-chain preservation of $k$-independence (`Section II`, property iv): if $X - U - Z$
forms a Markov chain, then $X \stackrel{k}{\independent} U \implies X \stackrel{k}{\independent} Z$.
-/
theorem isKIndependent_markov_right [Fintype X] [Fintype U] [Fintype Z]
    {pXUZ : PMF (X × U × Z)} (hmc : IsMarkovChain pXUZ) {k : ℕ}
    (hk : IsKIndependent (tripleXY pXUZ) k) :
    IsKIndependent (tripleXZ pXUZ) k := by
  rw [isKIndependent_def] at hk ⊢
  refine hk.trans (Finset.card_le_card fun x hx ↦ ?_)
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, fun z ↦ ?_⟩
  have hfst_x : pmfReal (jointFst (tripleXZ pXUZ)) x = pmfReal (jointFst (tripleXY pXUZ)) x := by
    rw [pmfReal_jointFst, pmfReal_jointFst]
    simp_rw [pmfReal_tripleXZ, pmfReal_tripleXY]
    exact Finset.sum_comm
  have hsnd_z : pmfReal (jointSnd (tripleXZ pXUZ)) z = pmfReal (jointSnd (tripleYZ pXUZ)) z := by
    rw [pmfReal_jointSnd, pmfReal_jointSnd]
    simp_rw [pmfReal_tripleXZ, pmfReal_tripleYZ]
    exact Finset.sum_comm
  rw [hfst_x, hsnd_z, pmfReal_tripleXZ, pmfReal_jointSnd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : tripleY pXUZ u = 0
  · have hur : pmfReal (tripleY pXUZ) u = 0 := (pmfReal_eq_zero_iff _ _).2 hu
    have h1 : pmfReal pXUZ (x, u, z) = 0 := by
      have hle : pmfReal pXUZ (x, u, z) ≤ ∑ z' : Z, pmfReal pXUZ (x, u, z') :=
        Finset.single_le_sum (f := fun z' ↦ pmfReal pXUZ (x, u, z'))
          (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ z)
      have hle2 : (∑ z' : Z, pmfReal pXUZ (x, u, z')) ≤
          ∑ x' : X, ∑ z' : Z, pmfReal pXUZ (x', u, z') :=
        Finset.single_le_sum (f := fun x' ↦ ∑ z' : Z, pmfReal pXUZ (x', u, z'))
          (fun x' _ ↦ Finset.sum_nonneg fun z' _ ↦ pmfReal_nonneg _ _)
          (Finset.mem_univ x)
      rw [← pmfReal_tripleY, hur] at hle2
      exact le_antisymm (hle.trans hle2) (pmfReal_nonneg _ _)
    have h2 : pmfReal (tripleYZ pXUZ) (u, z) = 0 := by
      have hle : pmfReal (tripleYZ pXUZ) (u, z) ≤ ∑ z' : Z, pmfReal (tripleYZ pXUZ) (u, z') :=
        Finset.single_le_sum (f := fun z' ↦ pmfReal (tripleYZ pXUZ) (u, z'))
          (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ z)
      have hsum : ∑ z' : Z, pmfReal (tripleYZ pXUZ) (u, z') = pmfReal (tripleY pXUZ) u := by
        simp_rw [pmfReal_tripleYZ, pmfReal_tripleY]; exact Finset.sum_comm
      rw [hsum, hur] at hle
      exact le_antisymm hle (pmfReal_nonneg _ _)
    rw [h1, h2, mul_zero]
  · have hu_pos : 0 < pmfReal (tripleY pXUZ) u := (pmfReal_pos_iff _ _).2 hu
    have hmc' := (isMarkovChain_def pXUZ).1 hmc x u z
    have hy_snd : tripleY pXUZ = jointSnd (tripleXY pXUZ) :=
      pmf_ext_real fun y ↦ by simp
    have hxu : pmfReal (tripleXY pXUZ) (x, u) =
        pmfReal (jointFst (tripleXY pXUZ)) x * pmfReal (tripleY pXUZ) u := by
      rw [hx.2 u, hy_snd]
    rw [hxu] at hmc'
    have hmc'' : pmfReal pXUZ (x, u, z) * pmfReal (tripleY pXUZ) u =
        (pmfReal (jointFst (tripleXY pXUZ)) x * pmfReal (tripleYZ pXUZ) (u, z)) *
          pmfReal (tripleY pXUZ) u := by
      linarith
    exact mul_right_cancel₀ hu_pos.ne' hmc''

end KIndependence

end Papers.arxiv_2301_11754
