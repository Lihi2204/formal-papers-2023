module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Xu, Guangyan Zhou, "SAT Requires
   Exhaustive Search", arXiv:2302.09512 (v9), https://arxiv.org/abs/2302.09512, DOI:
   https://doi.org/10.1007/s11704-025-50231-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09512.Defs

import CslibFrontier.Probability.PMF.Event
import Papers.arxiv_2302_09512.Moments
import Papers.arxiv_2302_09512.SecondMoment
import Papers.arxiv_2302_09512.PhaseTransition

import CslibFrontier.Probability.Chernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Unsatisfiability of Critical-Density Model RB Formulas (`arXiv:2302.09512v9`)

This module proves **Lemma 2.4** (`lemma_selfunsat`, `Hard-examples-exist.tex:182-219`):
almost every unsatisfiable Model RB instance at critical density is a self-unsatisfiable formula
(every variable belongs to at least one self-unsatisfiable constraint).

## Proof structure (fixing the independence gap at `Hard-examples-exist.tex:212`)

1. `prob_selfUnsatConstraint_ge`: single-constraint self-unsatisfiability probability is
   asymptotically at least $p / 3$ (`Hard-examples-exist.tex:186-200`).
2. `prob_varDegree_bad_le`: Chernoff upper and lower tail bounds on `I.varDegree x` via
   `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` and `pi_sum_ge_one_add_mul_of_le_one`
   (`Hard-examples-exist.tex:204-209`).
3. Rather than assuming independence of `{IsSelfUnsatConstraint i}` across constraints containing
   `x` (which fails because constraints share `I \ {C₁, C₂}`), we condition on the exact index set
   $J = \{i : x \in \mathrm{range}(s_i)\}$, remove $q_n = \lfloor \frac{3}{4} \frac{m_n k}{n}
   \rfloor$
   constraints $G \subseteq J$, extract a collision-free subset of $\mathrm{Sol}(I \setminus G)$
   via Chebyshev + Markov (using `P.omega_lt_neg_36` and exact cancellation of
   $\binom{n-1}{k-1}$), and apply the hypergeometric chain rule over sequential revelation of
   $(R_j)_{j \in G}$.

## Main results

* `prob_selfUnsatConstraint_ge`: $\mathbf{Pr}(I.\text{IsSelfUnsatConstraint } i) \ge p/3 - o(1)$.
* `prob_varDegree_bad_le`: Chernoff degree concentration `eq:degree`.
* `lemma_selfunsat`:
  $\mathbf{Pr}(I_n.\text{IsSelfUnsatFormula} \mid \neg I_n.\text{IsSatisfiable}) \to 1$.
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators Topology
open Filter

/-! ### Step 1: Single-Constraint Self-Unsatisfiability (`Hard-examples-exist.tex:186-200`) -/

/-- Single-constraint self-unsatisfiability lower bound (`Hard-examples-exist.tex:199-200`):
under `ModelRBParams` and critical density, for every `ε > 0`, eventually
$\mathbf{Pr}(I_n.\text{IsSelfUnsatConstraint } i) \ge p / 3 - \varepsilon$. -/
theorem prob_selfUnsatConstraint_ge (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (hm_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ m n)
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (h1 : P.k ≤ n) (h2 : t n ≤ (d n) ^ P.k),
        ∀ i : Fin (m n),
          P.p / 3 - ε ≤
            ((modelRBPMF n (d n) P.k (m n) (t n) h1 h2).toOuterMeasure
              {I | I.IsSelfUnsatConstraint i}).toReal := by
  have hG3 := sum_G_critical_tendsto_three P hd_ge ht_pos ht_lt hp_lim hE_lim
  have hratio_lim : Tendsto (fun n =>
      (1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) /
        (∑ S ∈ Finset.range (n + 1),
          modelRBG n (d n) P.k (m n) (1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) S))
      atTop (𝓝 (P.p / 3)) := hG3 |> fun h => hp_lim.div h (by norm_num)
  filter_upwards [hd_ge, hm_pos, ht_pos, ht_lt, hp_lim.eventually (lt_mem_nhds P.hp0),
    hratio_lim.eventually (lt_mem_nhds (by linarith : P.p / 3 - ε < P.p / 3)),
    hG3.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 3)),
    eventually_ge_atTop P.k, eventually_ge_atTop 2] with n hdn hm1 ht0 htl hp0' hrat hGpos hkn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : 0 < d n := by
    have : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
    exact_mod_cast this
  refine ⟨hkn, htl.le, fun i => ?_⟩
  let μ := modelRBPMF n (d n) P.k (m n) (t n) hkn htl.le
  let u := (t n : ℝ) / ((d n : ℝ) ^ P.k)
  let pn := 1 - u
  have hEN := expectedExceptSolCount_eq (m := m n) hkn htl.le hd_pos i
  have hEN2 := expectedExceptSolCountSq_ratio_le hkn ht0 htl hd_pos hm1 i
  have hEN_pos : 0 < (d n : ℝ) ^ n * u ^ (m n - 1) * pn := by
    have : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast hd_pos
    have : (0 : ℝ) < (t n : ℝ) := by exact_mod_cast ht0
    have : 0 < pn := hp0'
    positivity
  have hcs := expected_sq_le_prob_pos_mul_secondMoment μ (fun I => I.exceptSolCount i)
  have hEN2_pos : 0 < ∑ I : RBInstance n (d n) P.k (m n),
    (μ I).toReal * (I.exceptSolCount i : ℝ) ^ 2 := by
    have hle1 : (μ.toOuterMeasure {I | 0 < I.exceptSolCount i}).toReal ≤ 1 := by
      have h1 := Cslib.Probability.PMF.toOuterMeasure_le_one μ {I | 0 < I.exceptSolCount i}
      exact (ENNReal.toReal_le_toReal (ne_of_lt (lt_of_le_of_lt h1 ENNReal.one_lt_top))
        ENNReal.one_ne_top).mpr h1
    have hpos_sq : 0 < (∑ I, (μ I).toReal * (I.exceptSolCount i : ℝ)) ^ 2 := by rw [hEN]; positivity
    nlinarith [ENNReal.toReal_nonneg (a := μ.toOuterMeasure {I | 0 < I.exceptSolCount i})]
  have hprob_ge :
      (∑ I, (μ I).toReal * (I.exceptSolCount i : ℝ)) ^ 2 /
        (∑ I, (μ I).toReal * (I.exceptSolCount i : ℝ) ^ 2) ≤
        (μ.toOuterMeasure {I | 0 < I.exceptSolCount i}).toReal := by
    rw [div_le_iff₀ hEN2_pos]; linarith
  have hset : ({I : RBInstance n (d n) P.k (m n) | I.IsSelfUnsatConstraint i}) =
      {I | 0 < I.exceptSolCount i} := by
    ext I; exact I.isSelfUnsatConstraint_iff_exceptSolCount_pos i
  rw [hset]
  refine le_trans hrat.le (le_trans ?_ hprob_ge)
  have hinv_le : ((1 / pn) * ∑ S ∈ Finset.range (n + 1), modelRBG n (d n) P.k (m n) pn S)⁻¹ ≤
      ((∑ I, (μ I).toReal * (I.exceptSolCount i : ℝ) ^ 2) /
        ((d n : ℝ) ^ n * u ^ (m n - 1) * pn) ^ 2)⁻¹ :=
    inv_anti₀ (div_pos hEN2_pos (sq_pos_of_pos hEN_pos)) hEN2
  refine le_trans ?_ (hinv_le.trans_eq (by rw [inv_div, hEN]))
  rw [mul_inv, one_div, inv_inv, div_eq_mul_inv]

/-! ### Step 2: Chernoff Degree Concentration (`Hard-examples-exist.tex:204-209`) -/

/-- Exact probability that a single random scope `s : Fin k ↪ Fin n` contains a fixed variable
`x : Fin n` is `k / n`. -/
theorem singleConstraint_prob_mem_scope {n d k t : ℕ} (hk : k ≤ n) (hn : 0 < n) (ht : t ≤ d ^ k)
    (x : Fin n) :
    ((singleConstraintPMF n d k t hk ht).toOuterMeasure
        {c | x ∈ Set.range c.scope}).toReal = (k : ℝ) / (n : ℝ) := by
  classical
  have hscope_pos : 0 < Fintype.card (Fin k ↪ Fin n) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos hk)
  have hchoose_pos : 0 < Nat.choose (d ^ k) t := Nat.choose_pos ht
  have hcard_x : ((Finset.univ : Finset (Fin k ↪ Fin n)).filter
      fun s : Fin k ↪ Fin n => x ∈ Set.range s).card * n = Fintype.card (Fin k ↪ Fin n) * k := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hcount : ((Finset.univ : Finset (Fin k ↪ Fin n)).filter
          fun s : Fin k ↪ Fin n => x ∈ Set.range s).card =
          k * Nat.descFactorial (n - 1) (k - 1) := by
        have hbij : ((Finset.univ : Finset (Fin k ↪ Fin n)).filter
            fun s : Fin k ↪ Fin n => x ∈ Set.range s).card =
            (Finset.univ.biUnion fun j : Fin k =>
              (Finset.univ.filter fun s : Fin k ↪ Fin n => s j = x)).card := by
          congr 1; ext s; simp [Set.mem_range]
        rw [hbij, Finset.card_biUnion]
        · have hslot : ∀ j : Fin k,
              (Finset.univ.filter fun s : Fin k ↪ Fin n => s j = x).card =
                Nat.descFactorial (n - 1) (k - 1) := by
            intro j
            have hbi : (Finset.univ.filter fun s : Fin k ↪ Fin n => s j = x).card =
                Fintype.card ({i : Fin k // i ≠ j} ↪ {y : Fin n // y ≠ x}) := by
              rw [← Fintype.card_coe]
              refine Fintype.card_of_bijective (f := fun s =>
                ⟨fun i => ⟨s.val i.val,
                  fun h => i.property
                    (s.val.injective (h.trans (Finset.mem_filter.mp s.property).2.symm))⟩,
                  fun i₁ i₂ h => Subtype.ext (s.val.injective (congrArg Subtype.val h))⟩) ⟨?_, ?_⟩
              · intro s₁ s₂ h; apply Subtype.ext; apply Function.Embedding.ext; intro i
                by_cases hi : i = j
                · subst hi; exact (Finset.mem_filter.mp s₁.property).2.trans
                    (Finset.mem_filter.mp s₂.property).2.symm
                · exact congrArg Subtype.val (DFunLike.congr_fun h ⟨i, hi⟩)
              · intro e
                let f : Fin k → Fin n := fun i => if hi : i = j then x else (e ⟨i, hi⟩).val
                have hf_inj : Function.Injective f := by
                  intro i₁ i₂ h
                  by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
                  · exact h1.trans h2.symm
                  · simp only [f, dite_eq_left h1, dite_eq_right h2] at h
                    exact absurd h.symm (e ⟨i₂, h2⟩).property
                  · simp only [f, dite_eq_right h1, dite_eq_left h2] at h
                    exact absurd h (e ⟨i₁, h1⟩).property
                  · simp only [f, dite_eq_right h1, dite_eq_right h2] at h
                    exact congrArg Subtype.val (e.injective (Subtype.ext h))
                exact ⟨⟨⟨f, hf_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f]⟩⟩,
                  by apply Function.Embedding.ext; rintro ⟨i, hi⟩; apply Subtype.ext; simp [f, hi]⟩
            rw [hbi, Fintype.card_embedding_eq, Fintype.card_subtype_compl,
              Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_subtype_eq,
              Fintype.card_fin, Fintype.card_fin]
          rw [Finset.sum_congr rfl fun j _ => hslot j, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        · intro j₁ _ j₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro s h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (s.injective (h1.2.trans h2.2.symm))
      rw [hcount, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp only [Nat.succ_sub_one]
      have hdesc : ∀ a b : ℕ, (a + 1).descFactorial (b + 1) = (a + 1) * a.descFactorial b := by
        intro a b
        induction b with
        | zero => simp
        | succ b ih =>
          rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ]
          have hsub : a + 1 - (b + 1) = a - b := Nat.succ_sub_succ a b
          rw [hsub]; ring
      change K.succ * N.descFactorial K * (N + 1) = (N + 1).descFactorial (K + 1) * K.succ
      rw [hdesc]; ring
  -- Evaluate the probability via `singleConstraintPMF_apply`
  rw [PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun c _ => by simp only [Set.indicator_apply]; split_ifs <;>
      simp [PMF.apply_ne_top])]
  have hsum :
      (∑ c : RBConstraint n d k,
          (Set.indicator {c | x ∈ Set.range c.scope}
            (singleConstraintPMF n d k t hk ht) c).toReal) =
        (((Finset.univ : Finset (Fin k ↪ Fin n)).filter
            fun s : Fin k ↪ Fin n => x ∈ Set.range s).card : ℝ) *
          (Nat.choose (d ^ k) t : ℝ) *
          ((Fintype.card (Fin k ↪ Fin n) : ℝ) * (Nat.choose (d ^ k) t : ℝ))⁻¹ := by
    have h1 :
        (∑ c : RBConstraint n d k,
            (Set.indicator {c | x ∈ Set.range c.scope}
              (singleConstraintPMF n d k t hk ht) c).toReal) =
          ((Finset.univ.filter fun c : RBConstraint n d k =>
              c.permitted.card = t ∧ x ∈ Set.range c.scope).card : ℝ) *
            ((Fintype.card (Fin k ↪ Fin n) : ℝ) * (Nat.choose (d ^ k) t : ℝ))⁻¹ := by
      have h2 :
          (∑ c : RBConstraint n d k,
              (Set.indicator {c | x ∈ Set.range c.scope}
                (singleConstraintPMF n d k t hk ht) c).toReal) =
            ∑ c ∈ Finset.univ.filter (fun c : RBConstraint n d k =>
                c.permitted.card = t ∧ x ∈ Set.range c.scope),
              ((Fintype.card (Fin k ↪ Fin n) : ℝ) * (Nat.choose (d ^ k) t : ℝ))⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hx : x ∈ Set.range c.scope
        · simp only [Set.indicator_of_mem (show c ∈ {c | x ∈ Set.range c.scope} from hx),
            singleConstraintPMF_apply]
          by_cases hct : c.permitted.card = t
          · simp [hct, hx, ENNReal.toReal_inv, ENNReal.toReal_mul]
          · simp [hct]
        · rw [Set.indicator_of_notMem (show c ∉ {c | x ∈ Set.range c.scope} from hx)]
          simp [hx]
      rw [h2, Finset.sum_const, nsmul_eq_mul]
    rw [h1]; congr 1
    have hcard_prod :
        (Finset.univ.filter fun c : RBConstraint n d k =>
            c.permitted.card = t ∧ x ∈ Set.range c.scope).card =
          ((Finset.univ : Finset (Fin k ↪ Fin n)).filter
              fun s : Fin k ↪ Fin n => x ∈ Set.range s).card *
            Nat.choose (d ^ k) t := by
      have hbij :
          (Finset.univ.filter fun c : RBConstraint n d k =>
              c.permitted.card = t ∧ x ∈ Set.range c.scope).card =
            (((Finset.univ : Finset (Fin k ↪ Fin n)).filter
                fun s : Fin k ↪ Fin n => x ∈ Set.range s) ×ˢ
              (Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d)))).card := by
        refine Finset.card_bij (fun c _ => (c.scope, c.permitted)) ?_ ?_ ?_
        · intro c hc; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
            Finset.subset_univ, Finset.mem_univ, true_and] at hc ⊢; exact ⟨hc.2, hc.1⟩
        · intro c₁ _ c₂ _ h
          exact RBConstraint.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
        · intro p hp; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard, Finset.subset_univ] at hp
          exact ⟨⟨p.1, p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2, hp.1⟩, rfl⟩
      rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hcard_prod, Nat.cast_mul]
  rw [hsum]
  have hsc_ne : (Fintype.card (Fin k ↪ Fin n) : ℝ) ≠ 0 := by exact_mod_cast hscope_pos.ne'
  have hch_ne : (Nat.choose (d ^ k) t : ℝ) ≠ 0 := by exact_mod_cast hchoose_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcard_r :
      (((Finset.univ : Finset (Fin k ↪ Fin n)).filter
          fun s : Fin k ↪ Fin n => x ∈ Set.range s).card : ℝ) *
      (n : ℝ) = (Fintype.card (Fin k ↪ Fin n) : ℝ) * (k : ℝ) := by exact_mod_cast hcard_x
  field_simp; linarith

/-- Chernoff lower and upper tail bounds on `I.varDegree x` (`Hard-examples-exist.tex:204-209`):
$$\mathbf{Pr}(|J| \le \tfrac{3}{4} \mu) \le \exp(-\mu/32) \quad\text{and}\quad
  \mathbf{Pr}(|J| \ge \tfrac{3}{2} \mu) \le \exp(-\mu/12),$$
where $\mu = m k / n$. -/
theorem prob_varDegree_bad_le {n d k m t : ℕ} (hk : k ≤ n) (hn : 0 < n) (ht : t ≤ d ^ k)
    (x : Fin n) :
    let μ := (m : ℝ) * (k : ℝ) / (n : ℝ)
    ((modelRBPMF n d k m t hk ht).toOuterMeasure
        {I | (I.varDegree x : ℝ) ≤ (3 / 4 : ℝ) * μ}).toReal ≤ Real.exp (-μ / 32) ∧
    ((modelRBPMF n d k m t hk ht).toOuterMeasure
        {I | (3 / 2 : ℝ) * μ ≤ (I.varDegree x : ℝ)}).toReal ≤ Real.exp (-μ / 12) := by
  classical
  intro μ
  let ν := singleConstraintPMF n d k t hk ht
  let score : Fin m → RBConstraint n d k → ℝ :=
    fun _ c => if x ∈ Set.range c.scope then 1 else 0
  have hscore_mem : ∀ (i : Fin m) (c : RBConstraint n d k), c ∈ ν.support →
    score i c ∈ Set.Icc 0 1 := by
    intro _ c _; simp only [score, Set.mem_Icc]; split_ifs <;> norm_num
  have hmean_single : ∀ i : Fin m, ∑ c : RBConstraint n d k, (ν c).toReal * score i c =
    (k : ℝ) / (n : ℝ) := by
    intro i
    have h := singleConstraint_prob_mem_scope (d := d) (t := t) hk hn ht x
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun c _ => by simp only [Set.indicator_apply]; split_ifs <;>
        simp [PMF.apply_ne_top])] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [score]
    by_cases hx : x ∈ Set.range c.scope
    · rw [Set.indicator_of_mem (show c ∈ {c | x ∈ Set.range c.scope} from hx)]
      simp [hx, ν]
    · rw [Set.indicator_of_notMem (show c ∉ {c | x ∈ Set.range c.scope} from hx)]
      simp [hx]
  have hmean : ∑ i : Fin m, ∑ c : RBConstraint n d k, (ν c).toReal * score i c = μ := by
    simp only [hmean_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
    ring
  have hsum_deg : ∀ f : Fin m → RBConstraint n d k,
      ∑ i : Fin m, score i (f i) = ((RBInstance.mk f).varDegree x : ℝ) := by
    intro f; simp [score, RBInstance.varDegree_eq_card, Finset.sum_boole]
  have hmap_ev : ∀ P : ℝ → Prop,
      ((modelRBPMF n d k m t hk ht).toOuterMeasure {I | P (I.varDegree x : ℝ)}) =
        ((Cslib.Probability.PMF.pi fun _ : Fin m => ν).toOuterMeasure
          {f | P (∑ i : Fin m, score i (f i))}) := by
    intro P
    simp only [modelRBPMF_eq_map_pi, PMF.toOuterMeasure_map_apply]
    congr 1; ext f; simp [hsum_deg f]
  constructor
  · rw [hmap_ev (fun y => y ≤ (3 / 4 : ℝ) * μ)]
    have hlow := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin m => ν) score hscore_mem
      (μ := μ) (δ := 1 / 4) hmean.ge (by norm_num)
    have hrew1 : (1 - (1 / 4 : ℝ)) * μ = (3 / 4 : ℝ) * μ := by ring
    have hrew2 : -((1 / 4 : ℝ) ^ 2 * μ / 2) = -μ / 32 := by ring
    rw [hrew1, hrew2] at hlow
    exact hlow
  · rw [hmap_ev (fun y => (3 / 2 : ℝ) * μ ≤ y)]
    have hhi := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one (fun _ : Fin m => ν) score
      hscore_mem (μ := μ) (δ := 1 / 2) hmean.le (by norm_num) (by norm_num)
    have hrew1 : (1 + (1 / 2 : ℝ)) * μ = (3 / 2 : ℝ) * μ := by ring
    have hrew2 : -((1 / 2 : ℝ) ^ 2 * μ / 3) = -μ / 12 := by ring
    rw [hrew1, hrew2] at hhi
    exact hhi

/-! ### Step 3: Greedy Collision-Free Subset and Hypergeometric Chain Rule -/

/-- Greedy edge deletion: given a finite set `A` and a symmetric collision relation `R` on `A`
with at most `E` unordered colliding pairs (or `2 * E` ordered distinct colliding pairs), deleting
endpoints of colliding pairs yields a pairwise non-colliding subset `B ⊆ A` of size
`B.card ≥ A.card - 2 * E`. -/
theorem exists_noncolliding_subset {α : Type*} [DecidableEq α] (A : Finset α)
    (R : α → α → Prop) [DecidableRel R] :
    ∃ B ⊆ A, (∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬R a b) ∧
      A.card ≤ B.card + ((A.product A).filter fun p => p.1 ≠ p.2 ∧ R p.1 p.2).card := by
  classical
  -- Strong induction on `A.card`
  suffices h : ∀ (k : ℕ) (S : Finset α), S.card = k →
      ∃ B ⊆ S, (∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬R a b) ∧
        S.card ≤ B.card + ((S.product S).filter fun p => p.1 ≠ p.2 ∧ R p.1 p.2).card by
    exact h A.card A rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hSk
    by_cases hcoll : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ R a b
    · rcases hcoll with ⟨a, ha, b, hb, hab, hRab⟩
      let S1 := S.erase a
      have hcard1 : S1.card + 1 = S.card := by
        rw [Finset.card_erase_of_mem ha]
        have : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      rcases ih S1.card (by omega) S1 rfl with ⟨B, hBS1, hBind, hBcard⟩
      refine ⟨B, hBS1.trans (Finset.erase_subset a S), hBind, ?_⟩
      have hsub : ((S1.product S1).filter fun p => p.1 ≠ p.2 ∧ R p.1 p.2) ⊂
          ((S.product S).filter fun p => p.1 ≠ p.2 ∧ R p.1 p.2) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab, hRab⟩, ?_⟩
          simp [S1]
        · intro p hp
          simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, S1] at hp ⊢
          exact ⟨⟨Finset.mem_of_mem_erase hp.1.1, Finset.mem_of_mem_erase hp.1.2⟩, hp.2⟩
      have hlt := Finset.card_lt_card hsub
      omega
    · push Not at hcoll
      exact ⟨S, Finset.Subset.rfl, hcoll, by omega⟩

/-- Hypergeometric avoidance bound for a single uniform `t`-subset `R` of `U`:
given `K` distinct elements `a_0, ..., a_{K-1} ∈ U` and any subset `F ⊆ U` of already-queried
elements disjoint from `{a_ℓ}` (for sequential revelation), the conditional probability that
`a_ℓ ∈ R` given exact membership outcomes on `F` (`|F| ≤
  K`) is in `[(t - K) / |U|, t / (|U| - K)]`. -/
theorem card_powersetCard_cond_mem {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (F : Finset U) (g : U → Bool) (a : U) (ha : a ∉ F) :
    let Ω := (Finset.powersetCard t (Finset.univ : Finset U)).filter
      fun R => ∀ u ∈ F, decide (u ∈ R) = g u
    let k_yes := (F.filter fun u => g u = true).card
    (Ω.filter fun R => a ∈ R).card * (Fintype.card U - F.card) =
      Ω.card * (t - k_yes) ∧
    (Ω.filter fun R => a ∉ R).card * (Fintype.card U - F.card) =
      Ω.card * (Fintype.card U - F.card - (t - k_yes)) := by
  classical
  intro Ω k_yes
  let F_yes := F.filter fun u => g u = true
  let F_no := F.filter fun u => g u = false
  have hky : F_yes.card = k_yes := rfl
  have hF_card : F_yes.card + F_no.card = F.card := by
    have := F.card_filter_add_card_filter_not (fun u => g u = true)
    have heq : F.filter (fun u => ¬g u = true) = F_no := by ext u; simp [F_no]
    rw [heq] at this; exact this
  have hdisj_yn : Disjoint F_yes F_no := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [F_yes, F_no, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; simp at h2
  have hΩ_eq : Ω.card = Nat.choose (Fintype.card U - F.card) (t - k_yes) ∨ Ω = ∅ := by
    by_cases hvalid : k_yes ≤ t ∧ t - k_yes ≤ Fintype.card U - F.card
    · left
      have hbij : Ω.card =
          (Finset.powersetCard (t - k_yes) ((Finset.univ : Finset U) \ F)).card := by
        refine Finset.card_bij (fun R _ => R \ F) ?_ ?_ ?_
        · intro R hR
          simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and] at hR
          rw [Finset.mem_powersetCard]
          have hsub : R ∩ F = F_yes := by
            ext u; simp only [Finset.mem_inter, F_yes, Finset.mem_filter]
            constructor
            · rintro ⟨huR, huF⟩; exact ⟨huF, by simpa [huR] using hR.2 u huF⟩
            · rintro ⟨huF, hgu⟩; refine ⟨?_, huF⟩
              have := hR.2 u huF; rw [hgu] at this; exact of_decide_eq_true this
          have hcard_sdiff := Finset.card_sdiff_add_card_inter R F
          rw [hR.1, hsub, hky] at hcard_sdiff
          exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ R) (Finset.Subset.refl F),
            by omega⟩
        · intro R₁ hR₁ R₂ hR₂ heq
          simp only [Ω, Finset.mem_filter] at hR₁ hR₂
          ext u
          by_cases huF : u ∈ F
          · have h1 := hR₁.2 u huF; have h2 := hR₂.2 u huF
            rw [← h2] at h1; exact decide_eq_decide.mp h1
          · have h1 : u ∈ R₁ ↔ u ∈ R₁ \ F := by simp [Finset.mem_sdiff, huF]
            have h2 : u ∈ R₂ ↔ u ∈ R₂ \ F := by simp [Finset.mem_sdiff, huF]
            rw [h1, h2, heq]
        · intro S hS
          rw [Finset.mem_powersetCard] at hS
          refine ⟨S ∪ F_yes, ?_, ?_⟩
          · simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            have hdisj : Disjoint S F_yes :=
              Finset.disjoint_left.mpr fun u huS huF =>
                (Finset.mem_sdiff.mp (hS.1 huS)).2 (Finset.mem_filter.mp huF).1
            refine ⟨by rw [Finset.card_union_of_disjoint hdisj, hS.2, hky]; omega, fun u huF => ?_⟩
            by_cases hgu : g u = true
            · have : u ∈ F_yes := Finset.mem_filter.mpr ⟨huF, hgu⟩
              simp [this, hgu]
            · have huS : u ∉ S := fun h => (Finset.mem_sdiff.mp (hS.1 h)).2 huF
              have huY : u ∉ F_yes := fun h => hgu (Finset.mem_filter.mp h).2
              have hgf : g u = false := Bool.eq_false_iff.mpr hgu
              simp [huS, huY, hgf]
          · ext u; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨huS | huY, huF⟩
              · exact huS
              · exact absurd (Finset.mem_filter.mp huY).1 huF
            · intro huS; exact ⟨Or.inl huS, (Finset.mem_sdiff.mp (hS.1 huS)).2⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ F),
        Finset.card_univ]
    · right
      ext R
      simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro hRt hRg
      have hsub : R ∩ F = F_yes := by
        ext u; simp only [Finset.mem_inter, F_yes, Finset.mem_filter]
        exact ⟨fun ⟨huR, huF⟩ => ⟨huF, by simpa [huR] using hRg u huF⟩,
          fun ⟨huF, hgu⟩ => ⟨of_decide_eq_true (by rw [← hgu]; exact hRg u huF), huF⟩⟩
      have h1 : k_yes ≤ t := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := R) (s₂ := F))
        rw [hsub, hky, hRt] at this; exact this
      have h2 : t - k_yes ≤ Fintype.card U - F.card := by
        have hsd := Finset.card_sdiff_add_card_inter R F
        rw [hRt, hsub, hky] at hsd
        have hsub2 : R \ F ⊆ (Finset.univ : Finset U) \ F :=
          Finset.sdiff_subset_sdiff (Finset.subset_univ R) (Finset.Subset.refl F)
        have hle := Finset.card_le_card hsub2
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ] at hle
        omega
      exact hvalid ⟨h1, h2⟩
  -- Same bijection for `Ω.filter (a ∈ ·)` with `F' = insert a F` and `g' = update g a true`!
  have hmem_eq :
      (Ω.filter fun R => a ∈ R).card * (Fintype.card U - F.card) = Ω.card * (t - k_yes) := by
    rcases hΩ_eq with hΩ | hΩ_emp
    · have hΩ' : (Ω.filter fun R => a ∈ R).card =
          Nat.choose (Fintype.card U - F.card - 1) (t - k_yes - 1) ∨
          (Ω.filter fun R => a ∈ R) = ∅ := by
        by_cases hv : k_yes + 1 ≤ t ∧ t - (k_yes + 1) ≤ Fintype.card U - (F.card + 1)
        · left
          have hbij : (Ω.filter fun R => a ∈ R).card =
              (Finset.powersetCard (t - k_yes -
                1) (((Finset.univ : Finset U) \ F).erase a)).card := by
            refine Finset.card_bij (fun R _ => (R \ F).erase a) ?_ ?_ ?_
            · intro R hR
              simp only [Finset.mem_filter, Ω, Finset.mem_powersetCard, Finset.subset_univ,
                true_and] at hR
              rw [Finset.mem_powersetCard]
              have hsub : R ∩ F = F_yes := by
                ext u; simp only [Finset.mem_inter, F_yes, Finset.mem_filter]
                exact ⟨fun ⟨huR, huF⟩ => ⟨huF, by simpa [huR] using hR.1.2 u huF⟩,
                  fun ⟨huF, hgu⟩ => ⟨of_decide_eq_true (by rw [← hgu]; exact hR.1.2 u huF), huF⟩⟩
              have hsd := Finset.card_sdiff_add_card_inter R F
              rw [hR.1.1, hsub, hky] at hsd
              have ha' : a ∈ R \ F := Finset.mem_sdiff.mpr ⟨hR.2, ha⟩
              refine ⟨Finset.erase_subset_erase a
                (Finset.sdiff_subset_sdiff (Finset.subset_univ R) (Finset.Subset.refl F)), ?_⟩
              rw [Finset.card_erase_of_mem ha']; omega
            · intro R₁ hR₁ R₂ hR₂ heq
              simp only [Finset.mem_filter, Ω] at hR₁ hR₂
              have ha1 : a ∈ R₁ \ F := Finset.mem_sdiff.mpr ⟨hR₁.2, ha⟩
              have ha2 : a ∈ R₂ \ F := Finset.mem_sdiff.mpr ⟨hR₂.2, ha⟩
              have hsd_eq : R₁ \ F = R₂ \ F := by
                rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, heq]
              ext u
              by_cases huF : u ∈ F
              · have h1 := hR₁.1.2 u huF; have h2 := hR₂.1.2 u huF
                rw [← h2] at h1; exact decide_eq_decide.mp h1
              · have h1 : u ∈ R₁ ↔ u ∈ R₁ \ F := by simp [Finset.mem_sdiff, huF]
                have h2 : u ∈ R₂ ↔ u ∈ R₂ \ F := by simp [Finset.mem_sdiff, huF]
                rw [h1, h2, hsd_eq]
            · intro S hS
              rw [Finset.mem_powersetCard] at hS
              have haS : a ∉ S := fun h => (Finset.mem_erase.mp (hS.1 h)).1 rfl
              have hdisj : Disjoint (insert a S) F_yes :=
                Finset.disjoint_left.mpr fun u hu huY => by
                  have huF := (Finset.mem_filter.mp huY).1
                  rcases Finset.mem_insert.mp hu with rfl | huS
                  · exact ha huF
                  · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hS.1 huS))).2 huF
              refine ⟨insert a S ∪ F_yes, ?_, ?_⟩
              · simp only [Finset.mem_filter, Ω, Finset.mem_powersetCard, Finset.subset_univ,
                  true_and]
                refine ⟨⟨?_, fun u huF => ?_⟩, Finset.mem_union_left _ (Finset.mem_insert_self a S)⟩
                · rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem haS,
                    hS.2, hky]
                  omega
                · by_cases hgu : g u = true
                  · have : u ∈ F_yes := Finset.mem_filter.mpr ⟨huF, hgu⟩; simp [this, hgu]
                  · have huS : u ∉ S := fun h =>
                      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hS.1 h))).2 huF
                    have huY : u ∉ F_yes := fun h => hgu (Finset.mem_filter.mp h).2
                    have hua : u ≠ a := fun h => ha (h ▸ huF)
                    simp [Finset.mem_insert, hua, huS, huY, Bool.eq_false_iff.mpr hgu]
              · ext u
                simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
                constructor
                · rintro ⟨hua, (rfl | huS) | huY, huF⟩
                  · exact absurd rfl hua
                  · exact huS
                  · exact absurd (Finset.mem_filter.mp huY).1 huF
                · intro huS
                  have hmem := hS.1 huS
                  exact ⟨(Finset.mem_erase.mp hmem).1, Or.inl (Or.inr huS),
                    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hmem)).2⟩
          rw [hbij, Finset.card_powersetCard,
            Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩),
            Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ]
        · right
          ext R
          simp only [Finset.mem_filter, Ω, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hRt, hRg⟩ haR
          have hsub : R ∩ F = F_yes := by
            ext u; simp only [Finset.mem_inter, F_yes, Finset.mem_filter]
            exact ⟨fun ⟨huR, huF⟩ => ⟨huF, by simpa [huR] using hRg u huF⟩,
              fun ⟨huF, hgu⟩ => ⟨of_decide_eq_true (by rw [← hgu]; exact hRg u huF), huF⟩⟩
          have h1 : k_yes + 1 ≤ t := by
            have hss : insert a F_yes ⊆ R := by
              intro u hu; rcases Finset.mem_insert.mp hu with rfl | huY
              · exact haR
              · exact (Finset.mem_inter.mp (hsub.symm ▸ huY)).1
            have hle := Finset.card_le_card hss
            rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1),
              hky, hRt] at hle
            exact hle
          have h2 : t - (k_yes + 1) ≤ Fintype.card U - (F.card + 1) := by
            have hsd := Finset.card_sdiff_add_card_inter R F
            rw [hRt, hsub, hky] at hsd
            have ha' : a ∈ R \ F := Finset.mem_sdiff.mpr ⟨haR, ha⟩
            have hsub2 : (R \ F).erase a ⊆ ((Finset.univ : Finset U) \ F).erase a :=
              Finset.erase_subset_erase a
                (Finset.sdiff_subset_sdiff (Finset.subset_univ R) (Finset.Subset.refl F))
            have hle := Finset.card_le_card hsub2
            rw [Finset.card_erase_of_mem ha',
              Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩),
              Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ] at hle
            omega
          exact hv ⟨h1, h2⟩
      rw [hΩ]
      rcases hΩ' with hΩ' | hΩ'_emp
      · rw [hΩ']
        by_cases htk : t - k_yes = 0
        · rw [htk]
          have hFlt : F.card < Fintype.card U := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ F, fun h => ha (h ▸ Finset.mem_univ a)⟩)
            simpa [Finset.card_univ] using this
          have hemp : Ω.filter (fun R => a ∈ R) = ∅ := by
            ext R; simp only [Finset.mem_filter, Ω, Finset.mem_powersetCard, Finset.subset_univ,
              true_and, Finset.notMem_empty, iff_false, not_and]
            rintro ⟨hRt, hRg⟩ haR
            have hsub : R ∩ F = F_yes := by
              ext u; simp only [Finset.mem_inter, F_yes, Finset.mem_filter]
              exact ⟨fun ⟨huR, huF⟩ => ⟨huF, by simpa [huR] using hRg u huF⟩,
                fun ⟨huF, hgu⟩ => ⟨of_decide_eq_true (by rw [← hgu]; exact hRg u huF), huF⟩⟩
            have hsd := Finset.card_sdiff_add_card_inter R F
            rw [hRt, hsub, hky] at hsd
            have : 1 ≤ (R \ F).card := Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ⟨haR, ha⟩⟩
            omega
          rw [hemp, Finset.card_empty, htk] at hΩ'; rw [← hΩ']; simp
        · obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card U - F.card ≠ 0 by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ F, fun h => ha (h ▸ Finset.mem_univ a)⟩)
            rw [Finset.card_univ] at this; omega)
          obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero htk
          rw [hN, hK, Nat.succ_sub_one, Nat.succ_sub_one, Nat.mul_comm]
          exact Nat.add_one_mul_choose_eq N K
      · rw [hΩ'_emp, Finset.card_empty, zero_mul]
        have htk0 : t - k_yes = 0 ∨ Nat.choose (Fintype.card U - F.card) (t - k_yes) = 0 := by
          by_cases h1 : t - k_yes = 0
          · exact Or.inl h1
          · right
            have hlt : Fintype.card U - F.card < t - k_yes := by
              by_contra hle; push Not at hle
              have hFlt : F.card < Fintype.card U := by
                have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.subset_univ F, fun h => ha (h ▸ Finset.mem_univ a)⟩)
                simpa [Finset.card_univ] using this
              have hex : (Finset.powersetCard (t - k_yes -
                1) (((Finset.univ : Finset U) \ F).erase a)).Nonempty := by
                refine Finset.powersetCard_nonempty.mpr ?_
                rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩),
                  Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ]
                omega
              rcases hex with ⟨S, hS⟩
              rw [Finset.mem_powersetCard] at hS
              have haS : a ∉ S := fun h => (Finset.mem_erase.mp (hS.1 h)).1 rfl
              have hdisj : Disjoint (insert a S) F_yes :=
                Finset.disjoint_left.mpr fun u hu huY => by
                  have huF := (Finset.mem_filter.mp huY).1
                  rcases Finset.mem_insert.mp hu with rfl | huS
                  · exact ha huF
                  · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hS.1 huS))).2 huF
              have hmem : insert a S ∪ F_yes ∈ Ω.filter fun R => a ∈ R := by
                simp only [Finset.mem_filter, Ω, Finset.mem_powersetCard, Finset.subset_univ,
                  true_and]
                refine ⟨⟨?_, fun u huF => ?_⟩, Finset.mem_union_left _ (Finset.mem_insert_self a S)⟩
                · rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem haS,
                    hS.2, hky]
                  omega
                · by_cases hgu : g u = true
                  · have : u ∈ F_yes := Finset.mem_filter.mpr ⟨huF, hgu⟩; simp [this, hgu]
                  · have huS : u ∉ S := fun h =>
                      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hS.1 h))).2 huF
                    have huY : u ∉ F_yes := fun h => hgu (Finset.mem_filter.mp h).2
                    have hua : u ≠ a := fun h => ha (h ▸ huF)
                    simp [Finset.mem_insert, hua, huS, huY, Bool.eq_false_iff.mpr hgu]
              rw [hΩ'_emp] at hmem; simp at hmem
            exact Nat.choose_eq_zero_of_lt hlt
        rcases htk0 with h0 | h0 <;> simp [h0]
    · rw [hΩ_emp]; simp
  refine ⟨hmem_eq, ?_⟩
  have htot := Ω.card_filter_add_card_filter_not (fun R => a ∈ R)
  have hmul : (Ω.filter fun R => a ∈ R).card * (Fintype.card U - F.card) +
      (Ω.filter fun R => a ∉ R).card * (Fintype.card U - F.card) =
      Ω.card * (Fintype.card U - F.card) := by
    rw [← Nat.add_mul, htot]
  have hle : t - k_yes ≤ Fintype.card U - F.card ∨ Ω = ∅ := by
    rcases hΩ_eq with hΩ | hΩ_emp
    · by_cases hle : t - k_yes ≤ Fintype.card U - F.card
      · exact Or.inl hle
      · right
        have hc0 : Nat.choose (Fintype.card U - F.card) (t - k_yes) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        rw [hc0] at hΩ; exact Finset.card_eq_zero.mp hΩ
    · exact Or.inr hΩ_emp
  rcases hle with hle | hΩ_emp
  · rw [hmem_eq] at hmul
    have : Ω.card * (t - k_yes) + Ω.card * (Fintype.card U - F.card - (t - k_yes)) =
        Ω.card * (Fintype.card U - F.card) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hle]
    omega
  · rw [hΩ_emp]; simp

private theorem prob_hypergeom_chain_rule_fiber {U : Type*} [Fintype U] [DecidableEq U]
    {q t K m : ℕ} (ht : t ≤ Fintype.card U) (hmK : m + 1 ≤ K) (hK_lt : K ≤ Fintype.card U)
    (a : Fin K → Fin q → U) (hdist : ∀ j : Fin q, Function.Injective fun ℓ : Fin K => a ℓ j)
    (hpt : (K : ℝ) ≤ (t : ℝ)) (hpf : (K : ℝ) ≤ (Fintype.card U : ℝ) - (t : ℝ))
    (g : Fin m → Fin q → Bool) :
    let N := Fintype.card U
    let u := (t : ℝ) / (N : ℝ)
    let p := 1 - u
    let Ω_single := Finset.powersetCard t (Finset.univ : Finset U)
    let ρ := (q : ℝ) * (p - (K : ℝ) / (N : ℝ)) * (u - (K : ℝ) / (N : ℝ)) ^ (q - 1)
    let ℓ₀ : Fin K := ⟨m, hmK⟩
    let S_m := (Finset.univ : Finset (Fin q → Finset U)).filter fun R =>
      (∀ j : Fin q, R j ∈ Ω_single) ∧
      ∀ ℓ : Fin K, ℓ.val < m →
        ¬∃ j : Fin q, a ℓ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ j' ∈ R j'
    let hist (R : Fin q → Finset U) : Fin m → Fin q → Bool :=
      fun r j => decide (a ⟨r.val, by omega⟩ j ∈ R j)
    (((S_m.filter fun R => hist R = g).filter fun R =>
        ¬∃ j : Fin q, a ℓ₀ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ₀ j' ∈ R j').card : ℝ) ≤
      (1 - ρ) * ((S_m.filter fun R => hist R = g).card : ℝ) := by
  classical
  intro N u p Ω_single ρ ℓ₀ S_m hist
  have hN_pos' : 0 < N := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos'
  let F_j (j : Fin q) : Finset U := Finset.univ.image fun r : Fin m => a ⟨r.val, by omega⟩ j
  have ha_not_F : ∀ j : Fin q, a ℓ₀ j ∉ F_j j := by
    intro j hmem
    simp only [F_j, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨r, hr⟩
    have : r.val = m := congrArg Fin.val (hdist j hr)
    omega
  have hF_card : ∀ j : Fin q, (F_j j).card = m := by
    intro j
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by
      have := congrArg Fin.val (hdist j h); exact Fin.ext this),
      Finset.card_univ, Fintype.card_fin]
  by_cases hne : (S_m.filter fun R => hist R = g).Nonempty
  · rcases hne with ⟨R₀, hR₀⟩
    have hR₀_mem := (Finset.mem_filter.mp hR₀).1
    have hR₀_g := (Finset.mem_filter.mp hR₀).2
    let Ω_j (j : Fin q) : Finset (Finset U) :=
      Ω_single.filter fun Rj => ∀ r : Fin m, decide (a ⟨r.val, by omega⟩ j ∈ Rj) = g r j
    have hFib_eq : (S_m.filter fun R => hist R = g) = Fintype.piFinset Ω_j := by
      ext R
      simp only [Finset.mem_filter, S_m, Fintype.mem_piFinset, Ω_j]
      constructor
      · rintro ⟨⟨_, hΩ, _⟩, hg⟩ j; exact ⟨hΩ j, fun r => congrFun (congrFun hg r) j⟩
      · intro hpi
        have hg : hist R = g := by funext r j; exact (hpi j).2 r
        refine ⟨⟨Finset.mem_univ _, fun j => (hpi j).1, fun ℓ hℓ => ?_⟩, hg⟩
        have hsame : ∀ j : Fin q, (a ℓ j ∈ R j) ↔ (a ℓ j ∈ R₀ j) := fun j => by
          have h1 := congrFun (congrFun hg ⟨ℓ.val, hℓ⟩) j
          have h2 := congrFun (congrFun hR₀_g ⟨ℓ.val, hℓ⟩) j
          rw [← h2] at h1; exact decide_eq_decide.mp h1
        rintro ⟨j, hj, hoth⟩
        exact (Finset.mem_filter.mp hR₀_mem).2.2 ℓ hℓ
          ⟨j, fun h => hj ((hsame j).mpr h), fun j' hjj' => (hsame j').mp (hoth j' hjj')⟩
    rw [hFib_eq]
    have hΩ_j_eq : ∀ j : Fin q,
        Ω_j j = Ω_single.filter fun Rj =>
          ∀ u ∈ F_j j, decide (u ∈ Rj) =
            if h : ∃ r : Fin m, a ⟨r.val, by omega⟩ j = u then g (Classical.choose h) j
            else false := by
      intro j; ext Rj; simp only [Ω_j, Finset.mem_filter, F_j, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
        rintro u ⟨r, rfl⟩
        have hex : ∃ r' : Fin m, a ⟨r'.val, by omega⟩ j = a ⟨r.val, by omega⟩ j := ⟨r, rfl⟩
        rw [dite_eq_left hex]
        have hreq : Classical.choose hex = r :=
          Fin.ext (congrArg (Fin.val : Fin K → ℕ) (hdist j (Classical.choose_spec hex)))
        rw [hreq]; exact h2 r
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun r => ?_⟩
        have := h2 (a ⟨r.val, by omega⟩ j) ⟨r, rfl⟩
        have hex : ∃ r' : Fin m, a ⟨r'.val, by omega⟩ j = a ⟨r.val, by omega⟩ j := ⟨r, rfl⟩
        rw [dite_eq_left hex] at this
        have hreq : Classical.choose hex = r :=
          Fin.ext (congrArg (Fin.val : Fin K → ℕ) (hdist j (Classical.choose_spec hex)))
        rwa [hreq] at this
    have hprob_j : ∀ j : Fin q,
        ((Ω_j j).filter fun Rj => a ℓ₀ j ∈ Rj).card * (N - m) ≥
          ((Ω_j j).card) * (t - m) ∧
        ((Ω_j j).filter fun Rj => a ℓ₀ j ∉ Rj).card * (N - m) ≥
          ((Ω_j j).card) * (N - t - m) := by
      intro j
      let gj : U → Bool := fun u =>
        if h : ∃ r : Fin m, a ⟨r.val, by omega⟩ j = u then g (Classical.choose h) j else false
      have hcond := card_powersetCard_cond_mem t (F_j j) gj (a ℓ₀ j) (ha_not_F j)
      have hΩ_eq' : (Finset.powersetCard t (Finset.univ : Finset U)).filter
          (fun R => ∀ u ∈ F_j j, decide (u ∈ R) = gj u) = Ω_j j := (hΩ_j_eq j).symm
      rw [hΩ_eq', hF_card j] at hcond
      set kj := ((F_j j).filter fun u => gj u = true).card
      have hkj_le : kj ≤ m := (Finset.card_filter_le _ _).trans_eq (hF_card j)
      constructor
      · dsimp only [N]; rw [hcond.1]; exact Nat.mul_le_mul_left _ (by omega)
      · dsimp only [N]; rw [hcond.2]; exact Nat.mul_le_mul_left _ (by omega)
    let E_j (j : Fin q) := (Fintype.piFinset Ω_j).filter fun R =>
      a ℓ₀ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ₀ j' ∈ R j'
    have hdisj_E : ∀ j₁ ∈ (Finset.univ : Finset (Fin q)),
        ∀ j₂ ∈ (Finset.univ : Finset (Fin q)), j₁ ≠ j₂ → Disjoint (E_j j₁) (E_j j₂) := by
      intro j₁ _ j₂ _ hne; rw [Finset.disjoint_left]; intro R h1 h2
      exact (Finset.mem_filter.mp h1).2.1 ((Finset.mem_filter.mp h2).2.2 j₁ hne)
    have hcard_Ej : ∀ j : Fin q,
        (E_j j).card = ((Ω_j j).filter fun Rj => a ℓ₀ j ∉ Rj).card *
          ∏ j' ∈ Finset.univ.erase j, ((Ω_j j').filter fun Rj => a ℓ₀ j' ∈ Rj).card := by
      intro j
      have hpi_eq : E_j j = Fintype.piFinset fun j' : Fin q =>
          if j' = j then (Ω_j j').filter (fun Rj => a ℓ₀ j' ∉ Rj)
          else (Ω_j j').filter (fun Rj => a ℓ₀ j' ∈ Rj) := by
        ext R; simp only [E_j, Finset.mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨hpi, hno, hyes⟩ j'
          by_cases hjj : j' = j
          · subst hjj; simp [hpi j', hno]
          · simp [hjj, hpi j', hyes j' hjj]
        · intro hpi
          refine ⟨fun j' => ?_, ?_, fun j' hjj => ?_⟩
          · have h := hpi j'; split_ifs at h <;> exact (Finset.mem_filter.mp h).1
          · have hj := hpi j; simp only [↓reduceIte] at hj; exact (Finset.mem_filter.mp hj).2
          · have hj' := hpi j'; simp only [hjj, ↓reduceIte] at hj'
            exact (Finset.mem_filter.mp hj').2
      rw [hpi_eq, Fintype.card_piFinset,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j' hj' => ?_
      simp [(Finset.mem_erase.mp hj').1]
    have hcard_Ej_ge : ∀ j : Fin q,
        ((E_j j).card : ℝ) ≥ (p - (K : ℝ) / (N : ℝ)) * (u - (K : ℝ) / (N : ℝ)) ^ (q - 1) *
          ((Fintype.piFinset Ω_j).card : ℝ) := by
      intro j
      rw [hcard_Ej j, Fintype.card_piFinset,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hm_le_N : m ≤ N := by omega
      have htm_le_N : t + m ≤ N := by
        have hKt : K + t ≤ N := by
          exact_mod_cast (by linarith : (K : ℝ) + (t : ℝ) ≤ (N : ℝ))
        omega
      have hm_le_t : m ≤ t := by
        have hKt : K ≤ t := by exact_mod_cast hpt
        omega
      have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
        have : (m : ℝ) < (N : ℝ) := by exact_mod_cast (show m < N by omega)
        linarith
      have h1 : (((Ω_j j).filter fun Rj => a ℓ₀ j ∉ Rj).card : ℝ) ≥
          (p - (K : ℝ) / (N : ℝ)) * ((Ω_j j).card : ℝ) := by
        have hnat : ((Ω_j j).card : ℝ) * ((N : ℝ) - (t : ℝ) - (m : ℝ)) ≤
            (((Ω_j j).filter fun Rj => a ℓ₀ j ∉ Rj).card : ℝ) * ((N : ℝ) - (m : ℝ)) := by
          have hraw : (((Ω_j j).card * (N - t - m) : ℕ) : ℝ) ≤
              ((((Ω_j j).filter fun Rj => a ℓ₀ j ∉ Rj).card * (N - m) : ℕ) : ℝ) := by
            exact_mod_cast (hprob_j j).2
          push_cast [Nat.cast_sub (show m ≤ N - t by omega), Nat.cast_sub hm_le_N] at hraw
          rw [Nat.cast_sub ht] at hraw
          exact hraw
        have hfrac : p - (K : ℝ) / (N : ℝ) ≤
          ((N : ℝ) - (t : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ)) := by
          have hnum : ((N : ℝ) - (t : ℝ) - (K : ℝ)) / (N : ℝ) = p - (K : ℝ) / (N : ℝ) := by
            simp only [p, u]; field_simp
          rw [← hnum, div_le_div_iff₀ hN_posR hNm_pos]
          have hmK' : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show m ≤ K by omega)
          nlinarith
        have hstep1 := (div_le_iff₀ hNm_pos).mpr hnat
        calc (p - (K : ℝ) / (N : ℝ)) * ((Ω_j j).card : ℝ)
            ≤ (((N : ℝ) - (t : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ))) * ((Ω_j j).card : ℝ) :=
              mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
          _ = ((Ω_j j).card : ℝ) * ((N : ℝ) - (t : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ)) := by
            ring
          _ ≤ _ := hstep1
      have h2 : ∀ j' ∈ Finset.univ.erase j,
          (u - (K : ℝ) / (N : ℝ)) * ((Ω_j j').card : ℝ) ≤
            (((Ω_j j').filter fun Rj => a ℓ₀ j' ∈ Rj).card : ℝ) := by
        intro j' _
        have hnat : ((Ω_j j').card : ℝ) * ((t : ℝ) - (m : ℝ)) ≤
            (((Ω_j j').filter fun Rj => a ℓ₀ j' ∈ Rj).card : ℝ) * ((N : ℝ) - (m : ℝ)) := by
          have hraw : (((Ω_j j').card * (t - m) : ℕ) : ℝ) ≤
              ((((Ω_j j').filter fun Rj => a ℓ₀ j' ∈ Rj).card * (N - m) : ℕ) : ℝ) := by
            exact_mod_cast (hprob_j j').1
          push_cast [Nat.cast_sub hm_le_t, Nat.cast_sub hm_le_N] at hraw
          exact hraw
        have hfrac : u - (K : ℝ) / (N : ℝ) ≤ ((t : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ)) := by
          have hnum : ((t : ℝ) - (K : ℝ)) / (N : ℝ) = u - (K : ℝ) / (N : ℝ) := by
            simp only [u]; field_simp
          rw [← hnum, div_le_div_iff₀ hN_posR hNm_pos]
          have hmK' : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show m ≤ K by omega)
          have htm : 0 ≤ (t : ℝ) - (m : ℝ) := by linarith
          nlinarith
        have hstep1 := (div_le_iff₀ hNm_pos).mpr hnat
        calc (u - (K : ℝ) / (N : ℝ)) * ((Ω_j j').card : ℝ)
            ≤ (((t : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ))) * ((Ω_j j').card : ℝ) :=
              mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
          _ = ((Ω_j j').card : ℝ) * ((t : ℝ) - (m : ℝ)) / ((N : ℝ) - (m : ℝ)) := by ring
          _ ≤ _ := hstep1
      have huK_nn : 0 ≤ u - (K : ℝ) / (N : ℝ) :=
        sub_nonneg.mpr (div_le_div_of_nonneg_right hpt hN_posR.le)
      have hprod_ge :
          (∏ j' ∈ Finset.univ.erase j, ((u - (K : ℝ) / (N : ℝ)) * ((Ω_j j').card : ℝ))) ≤
            ∏ j' ∈ Finset.univ.erase j,
              (((Ω_j j').filter fun Rj => a ℓ₀ j' ∈ Rj).card : ℝ) := by
        have haux : ∀ s : Finset (Fin q),
            (∀ j' ∈ s, (u - (K : ℝ) / (N : ℝ)) * ((Ω_j j').card : ℝ) ≤
              (((Ω_j j').filter fun Rj => a ℓ₀ j' ∈ Rj).card : ℝ)) →
            ∏ j' ∈ s, ((u - (K : ℝ) / (N : ℝ)) * ((Ω_j j').card : ℝ)) ≤
              ∏ j' ∈ s, (((Ω_j j').filter fun Rj => a ℓ₀ j' ∈ Rj).card : ℝ) := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hxs ih =>
            rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
            exact mul_le_mul (hs x (Finset.mem_insert_self x s))
              (ih fun y hy => hs y (Finset.mem_insert_of_mem hy))
              (Finset.prod_nonneg fun _ _ => mul_nonneg huK_nn (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
        exact haux _ h2
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin] at hprod_ge
      push_cast
      have hmul := mul_le_mul h1 hprod_ge
        (mul_nonneg (pow_nonneg huK_nn _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
      calc (p - (K : ℝ) / (N : ℝ)) * (u - (K : ℝ) / (N : ℝ)) ^ (q - 1) *
            (((Ω_j j).card : ℝ) * ∏ j' ∈ Finset.univ.erase j, ((Ω_j j').card : ℝ))
          = (p - (K : ℝ) / (N : ℝ)) * ((Ω_j j).card : ℝ) *
              ((u - (K : ℝ) / (N : ℝ)) ^ (q - 1) *
                ∏ j' ∈ Finset.univ.erase j, ((Ω_j j').card : ℝ)) := by ring
        _ ≤ _ := hmul
    have hcompl :
        ((Fintype.piFinset Ω_j).filter fun R =>
            ¬∃ j : Fin q, a ℓ₀ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ₀ j' ∈ R j').card +
          (Finset.univ.biUnion E_j).card = (Fintype.piFinset Ω_j).card := by
      have hdisj : Disjoint
          ((Fintype.piFinset Ω_j).filter fun R =>
            ¬∃ j : Fin q, a ℓ₀ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ₀ j' ∈ R j')
          (Finset.univ.biUnion E_j) := by
        rw [Finset.disjoint_left]; intro R h1 h2
        rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩
        exact (Finset.mem_filter.mp h1).2 ⟨j, (Finset.mem_filter.mp hj).2⟩
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext R
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and, E_j]
      constructor
      · rintro (⟨hR, _⟩ | ⟨_, hR, _⟩) <;> exact hR
      · intro hR
        by_cases h : ∃ j : Fin q, a ℓ₀ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ₀ j' ∈ R j'
        · rcases h with ⟨j, hj⟩; exact Or.inr ⟨j, hR, hj⟩
        · exact Or.inl ⟨hR, h⟩
    have hbi_card : ((Finset.univ.biUnion E_j).card : ℝ) ≥
        ρ * ((Fintype.piFinset Ω_j).card : ℝ) := by
      rw [Finset.card_biUnion hdisj_E, Nat.cast_sum]
      calc ρ * ((Fintype.piFinset Ω_j).card : ℝ)
          = ∑ _j : Fin q, (p - (K : ℝ) / (N : ℝ)) * (u - (K : ℝ) / (N : ℝ)) ^ (q - 1) *
              ((Fintype.piFinset Ω_j).card : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [ρ]; ring
        _ ≤ ∑ j : Fin q, ((E_j j).card : ℝ) := Finset.sum_le_sum fun j _ => hcard_Ej_ge j
    have hcompl_r :
        (((Fintype.piFinset Ω_j).filter fun R =>
            ¬∃ j : Fin q, a ℓ₀ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ₀ j' ∈ R j').card : ℝ) +
          ((Finset.univ.biUnion E_j).card : ℝ) = ((Fintype.piFinset Ω_j).card : ℝ) := by
      exact_mod_cast hcompl
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Sequential revelation chain rule across `q` independent uniform `t`-subsets `R_j` (`j ∈ G`)
over a finite set `U` (`|U| = N`): given `K` assignments whose tuples on EVERY `j ∈ G` are
pairwise distinct, the probability that NO assignment fails on exactly one `j ∈ G` (while
satisfying all other `j' ∈ G`) is at most `exp(-K * q * (p - K/N) * (u - K/N)^(q-1))`. -/
theorem prob_hypergeom_chain_rule {U : Type*} [Fintype U] [DecidableEq U] {q t K : ℕ}
    (ht : t ≤ Fintype.card U) (hq : 1 ≤ q) (hK_lt : K ≤ Fintype.card U)
    (a : Fin K → Fin q → U) (hdist : ∀ j : Fin q, Function.Injective fun ℓ : Fin K => a ℓ j)
    (hpt : (K : ℝ) ≤ (t : ℝ)) (hpf : (K : ℝ) ≤ (Fintype.card U : ℝ) - (t : ℝ)) :
    let N := Fintype.card U
    let u := (t : ℝ) / (N : ℝ)
    let p := 1 - u
    let Ω_single := Finset.powersetCard t (Finset.univ : Finset U)
    let ρ := (q : ℝ) * (p - (K : ℝ) / (N : ℝ)) * (u - (K : ℝ) / (N : ℝ)) ^ (q - 1)
    let bad := (Finset.univ : Finset (Fin q → Finset U)).filter fun R =>
      (∀ j : Fin q, R j ∈ Ω_single) ∧
      ∀ ℓ : Fin K, ¬∃ j : Fin q, a ℓ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ j' ∈ R j'
    (bad.card : ℝ) / ((Nat.choose N t : ℝ) ^ q) ≤ Real.exp (-(K : ℝ) * ρ) := by
  classical
  intro N u p Ω_single ρ bad
  by_cases hK0 : K = 0
  · subst hK0
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero]
    have hcard_le : bad.card ≤ (Nat.choose N t) ^ q := by
      have hsub : bad ⊆ Fintype.piFinset (fun _ : Fin q => Ω_single) := by
        intro R hR; rw [Fintype.mem_piFinset]; exact (Finset.mem_filter.mp hR).2.1
      calc bad.card ≤ (Fintype.piFinset (fun _ : Fin q => Ω_single)).card :=
            Finset.card_le_card hsub
        _ = (Nat.choose N t) ^ q := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Finset.card_powersetCard, Finset.card_univ]
    have hden_pos : (0 : ℝ) < (Nat.choose N t : ℝ) ^ q :=
      pow_pos (by exact_mod_cast Nat.choose_pos ht) q
    rw [div_le_one hden_pos]
    exact_mod_cast hcard_le
  have hN_pos' : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero hK0) hK_lt
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos'
  have h1mρ_nn : 0 ≤ 1 - ρ := by
    have hpu : (q : ℝ) * p * u ^ (q - 1) ≤ (p + u) ^ q := by
      have hbin := add_pow p u q
      have hmem : 1 ∈ Finset.range (q + 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum (f :=
        fun j => p ^ j * u ^ (q - j) * (Nat.choose q j : ℝ))
        (fun j _ => by
          have hp0 : 0 ≤ p := by
            simp only [p, u]; rw [sub_nonneg, div_le_one hN_posR]; exact_mod_cast ht
          positivity) hmem
      rw [← hbin] at hsingle
      simp only [pow_one, Nat.choose_one_right] at hsingle
      linarith
    have hpu1 : (p + u) ^ q = 1 := by simp only [p, sub_add_cancel, one_pow]
    have hρ_le1 : ρ ≤ (q : ℝ) * p * u ^ (q - 1) := by
      have hu_nn : 0 ≤ u - (K : ℝ) / (N : ℝ) :=
        sub_nonneg.mpr (div_le_div_of_nonneg_right hpt hN_posR.le)
      have h1 : p - (K : ℝ) / (N : ℝ) ≤ p := by linarith [div_nonneg (Nat.cast_nonneg K) hN_posR.le]
      have h2 : (u - (K : ℝ) / (N : ℝ)) ^ (q - 1) ≤ u ^ (q - 1) :=
        pow_le_pow_left₀ hu_nn (by linarith [div_nonneg (Nat.cast_nonneg K) hN_posR.le]) (q - 1)
      have hprod := mul_le_mul h1 h2 (pow_nonneg hu_nn _) (by
        simp only [p, u]; rw [sub_nonneg, div_le_one hN_posR]; exact_mod_cast ht)
      simpa [ρ, mul_assoc] using mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg q)
    linarith
  have hstep : ∀ m : ℕ, m ≤ K →
      (((Finset.univ : Finset (Fin q → Finset U)).filter fun R =>
          (∀ j : Fin q, R j ∈ Ω_single) ∧
          ∀ ℓ : Fin K, ℓ.val < m →
            ¬∃ j : Fin q, a ℓ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ j' ∈ R j').card : ℝ) ≤
        ((Nat.choose N t : ℝ) ^ q) * (1 - ρ) ^ m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, false_implies, forall_true_iff, and_true, pow_zero, mul_one]
      have hsub : ((Finset.univ : Finset (Fin q → Finset U)).filter fun R =>
          ∀ j : Fin q, R j ∈ Ω_single) = Fintype.piFinset (fun _ : Fin q => Ω_single) := by
        ext R; simp [Fintype.mem_piFinset]
      rw [hsub, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.card_powersetCard, Finset.card_univ, Nat.cast_pow]
    | succ m ih =>
      intro hmK
      let ℓ₀ : Fin K := ⟨m, hmK⟩
      let S_m := (Finset.univ : Finset (Fin q → Finset U)).filter fun R =>
        (∀ j : Fin q, R j ∈ Ω_single) ∧
        ∀ ℓ : Fin K, ℓ.val < m →
          ¬∃ j : Fin q, a ℓ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ j' ∈ R j'
      let S_next := (Finset.univ : Finset (Fin q → Finset U)).filter fun R =>
        (∀ j : Fin q, R j ∈ Ω_single) ∧
        ∀ ℓ : Fin K, ℓ.val < m + 1 →
          ¬∃ j : Fin q, a ℓ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ j' ∈ R j'
      let hist (R : Fin q → Finset U) : Fin m → Fin q → Bool :=
        fun r j => decide (a ⟨r.val, by omega⟩ j ∈ R j)
      have hpart_next : (S_next.card : ℝ) =
          ∑ g : Fin m → Fin q → Bool,
            (((S_m.filter fun R => hist R = g).filter fun R =>
              ¬∃ j : Fin q, a ℓ₀ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ₀ j' ∈ R j').card : ℝ) := by
        rw [← Nat.cast_sum]; congr 1
        rw [← Finset.card_biUnion]
        · congr 1; ext R
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S_next, S_m]
          constructor
          · rintro ⟨hΩ, hall⟩
            exact ⟨hist R, ⟨⟨hΩ, fun ℓ hℓ => hall ℓ (by omega)⟩, rfl⟩, hall ℓ₀ (by simp [ℓ₀])⟩
          · rintro ⟨_, ⟨⟨hΩ, hall⟩, _⟩, h0⟩
            refine ⟨hΩ, fun ℓ hℓ => ?_⟩
            by_cases hlt : ℓ.val < m
            · exact hall ℓ hlt
            · have heq : ℓ = ℓ₀ := Fin.ext (by dsimp only [ℓ₀]; omega)
              rw [heq]; exact h0
        · intro g₁ _ g₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]; intro R h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.1.2.symm.trans h2.1.2)
      have hpart_m : (S_m.card : ℝ) =
          ∑ g : Fin m → Fin q → Bool, ((S_m.filter fun R => hist R = g).card : ℝ) := by
        rw [← Nat.cast_sum]; congr 1
        rw [← Finset.card_biUnion]
        · congr 1; ext R
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun h => ⟨hist R, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
        · intro g₁ _ g₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]; intro R h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      calc (S_next.card : ℝ)
          ≤ ∑ g : Fin m → Fin q → Bool, (1 - ρ) * ((S_m.filter fun R => hist R = g).card : ℝ) := by
            rw [hpart_next]
            exact Finset.sum_le_sum fun g _ =>
              prob_hypergeom_chain_rule_fiber ht hmK hK_lt a hdist hpt hpf g
        _ = (1 - ρ) * (S_m.card : ℝ) := by rw [← Finset.mul_sum, hpart_m]
        _ ≤ (1 - ρ) * (((Nat.choose N t : ℝ) ^ q) * (1 - ρ) ^ m) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) h1mρ_nn
        _ = ((Nat.choose N t : ℝ) ^ q) * (1 - ρ) ^ (m + 1) := by rw [pow_succ]; ring
  have hfinal := hstep K le_rfl
  have hden_pos : (0 : ℝ) < (Nat.choose N t : ℝ) ^ q :=
    pow_pos (by exact_mod_cast Nat.choose_pos ht) q
  have hbad_eq : bad = (Finset.univ : Finset (Fin q → Finset U)).filter fun R =>
      (∀ j : Fin q, R j ∈ Ω_single) ∧
      ∀ ℓ : Fin K, ℓ.val < K →
        ¬∃ j : Fin q, a ℓ j ∉ R j ∧ ∀ j' : Fin q, j' ≠ j → a ℓ j' ∈ R j' := by
    ext R; simp [bad]
  rw [hbad_eq, div_le_iff₀ hden_pos]
  refine hfinal.trans ?_
  rw [mul_comm (Real.exp (-(K : ℝ) * ρ))]
  refine mul_le_mul_of_nonneg_left ?_ hden_pos.le
  have h1mρ : 1 - ρ ≤ Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
  calc (1 - ρ) ^ K ≤ (Real.exp (-ρ)) ^ K := pow_le_pow_left₀ h1mρ_nn h1mρ K
    _ = Real.exp (-(K : ℝ) * ρ) := by rw [← Real.exp_nat_mul]; congr 1; ring


end Papers.arxiv_2302_09512
