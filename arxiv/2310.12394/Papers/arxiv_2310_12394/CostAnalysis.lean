module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs, "An
   $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line",
   arXiv:2310.12394, https://arxiv.org/abs/2310.12394. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2310_12394.Algorithm
public import Papers.arxiv_2310_12394.CostHelpers
public import Papers.arxiv_2310_12394.Defs
public import Papers.arxiv_2310_12394.Harmonic
public import Papers.arxiv_2310_12394.HarmonicPotential
public import Papers.arxiv_2310_12394.LineMatching
public import Papers.arxiv_2310_12394.Phases

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Cost Analysis and $O(\log n)$-Competitiveness of Modified Doubled Harmonic

Formalizes the Section 4 phase-cost inequalities, trigger-request bounds, strong induction, and
main competitiveness theorem (`thm:mdh-competitive`) of Stephen Arndt, Josh Ascher, and Kirk Pruhs,
*"An $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line"*
(`arXiv:2310.12394`) unconditionally under standard Lean axioms.

## Main results

* `ev_ideal_phase`: Lemma `lemma:EV_ideal` (`main.tex:587-589`).
* `bound_Wi`: Lemma `lemma:bound_Wi` (`main.tex:607-626`).
* `greedy_edge_pointwise`, `greedy_edge_bound`: Lemma `lemma:greedy_edge` (`main.tex:706-721`).
* `cor_Wi`: Corollary `cor:Wi` (`main.tex:725-727`).
* `bound_ei`: Lemma `lemma:bound_ei` (`main.tex:731-737`).
* `induct_Wi_ei`: Lemma `lemma:induct_Wiei` (`main.tex:743-776`).
* `mdh_competitive`: Theorem `thm:mdh-competitive` (`main.tex:475-477,781-800`):
  $\mathbb{E}[|W|] \le 150 \cdot C(n) \cdot \mathrm{OPT}(n)$.
-/

public section

namespace Papers.arxiv_2310_12394

open scoped ENNReal

/-! ### Phase Bounds, Greedy Edge, Corollary `cor:Wi`, and Trigger Bound `lemma:bound_ei` -/

section PhaseCostBounds

variable {n : ℕ}

/-- Lemma `lemma:EV_ideal` (`main.tex:587-589`) specialized to phase `i`: the expected total cost
of the simulated imaginary matching `(Y_i, f_i, X_i)` in phase `i` is at most
`harmonicBaseConst n * Z_i ≤ mdhConst n * Z_i`. -/
public theorem ev_ideal_phase (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) :
    ∑ μ : Fin (phaseEnd S req i) → Fin n,
        (harmonicRun S (phaseZ S req i)
          (reqPrefix req (phaseEnd S req i) (phaseEnd_le S req i)) μ).toReal *
          (∑ q : Fin (phaseEnd S req i),
            S.dist (req (Fin.castLE (phaseEnd_le S req i) q)) (μ q)) ≤
      harmonicBaseConst n * phaseZ S req i :=
  harmonic_expected_cost_le (phaseZ_pos S req i)
    (reqPrefix req (phaseEnd S req i) (phaseEnd_le S req i)) (phaseEnd_le S req i)
    (optAt_phaseEnd_lt S req i)

/-- Lemma `lemma:bound_Wi` (`main.tex:607-626`): for every phase `i`,
`E[|W_i|] ≤ C * Z_i + E[|E_i| + ∑_{j < i} |W_j|]`. -/
public theorem bound_Wi (S : ServerConfig n) (req : Fin n → Fin n)
    (i : Fin (numPhases S req + 1)) :
    mdhPhaseNonTriggerCost S req i ≤
      mdhConst n * phaseZ S req i +
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (numPhases S req + 1) ↦ j.1 < i.1),
            mdhPhaseNonTriggerCost S req j) +
         ∑ j ∈ Finset.univ.filter (fun j : Fin (numPhases S req) ↦ j.1 < i.1),
            mdhTriggerCost S req j) := by
  let t₀ := phaseStart S req i
  let t₁ := phaseEnd S req i
  have hle : t₀ ≤ t₁ := phaseStart_le_phaseEnd S req i
  let k := t₁ - t₀
  have hk_eq : t₀ + k = t₁ := Nat.add_sub_of_le hle
  have hk : t₀ + k ≤ t₁ := le_of_eq hk_eq
  have ht₁ : t₁ ≤ n := phaseEnd_le S req i
  have htk_le : t₀ + k ≤ n := le_trans hk ht₁
  have hpt : ∀ p ∈ (mdhPhaseCoupled S req i k hk).support,
      (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ t₀ ≤ q.1),
          S.dist (req (Fin.castLE htk_le q)) (p.1 q)) ≤
      (∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.2 q)) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
          S.dist (req (Fin.castLE htk_le q)) (p.1 q)) := by
    rintro ⟨σ, μ⟩ hmem
    rcases mdhPhaseCoupled_support_inv S req i k hk hmem with ⟨_, _, hcard, hec⟩
    have hnn := optSubsetCost_nonneg S _ _ hcard
    have hμ_split : ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (μ q) =
        (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
          S.dist (req (Fin.castLE htk_le q)) (μ q)) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ t₀ ≤ q.1),
          S.dist (req (Fin.castLE htk_le q)) (μ q)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin (t₀ + k) ↦ q.1 < t₀)]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext q; simp [not_lt]
    linarith
  have hexp := pmf_exp_le_of_support (mdhPhaseCoupled S req i k hk) hpt
  have hLHS : ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req i k hk p).toReal *
          (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ t₀ ≤ q.1),
            S.dist (req (Fin.castLE htk_le q)) (p.1 q)) =
      mdhPhaseNonTriggerCost S req i := by
    have hmap := Cslib.Probability.PMF.sum_map_mul (mdhPhaseCoupled S req i k hk)
      (fun p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n) ↦
        (p.1, Finset.univ \ Finset.univ.image p.2))
      (fun st : (Fin (t₀ + k) → Fin n) × Finset (Fin n) ↦
        ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ t₀ ≤ q.1),
          S.dist (req (Fin.castLE htk_le q)) (st.1 q))
    rw [← hmap, mdhPhaseCoupled_mdh_marginal S req i k hk]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, mdhPhaseNonTriggerCost_eq_sum]
    refine Finset.sum_bij (fun q _ ↦ Fin.castLE htk_le q) ?_ ?_ ?_ ?_
    · intro q hq
      have hge : t₀ ≤ q.1 := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, lt_of_lt_of_le q.2 hk⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨hge, hlt⟩
      exact ⟨⟨q.1, hk_eq.symm ▸ hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩, Fin.ext rfl⟩
    · intro q _
      exact (mdhStepCostAt_castLE S req htk_le le_rfl q).symm
  have hRHS1 : ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req i k hk p).toReal *
          (∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.2 q)) ≤
      harmonicBaseConst n * phaseZ S req i := by
    have hmap := Cslib.Probability.PMF.sum_map_mul (mdhPhaseCoupled S req i k hk)
      Prod.snd
      (fun μ : Fin (t₀ + k) → Fin n ↦
        ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (μ q))
    rw [← hmap, mdhPhaseCoupled_harmonic_marginal S req i k hk]
    exact harmonic_expected_cost_le (phaseZ_pos S req i)
      (reqPrefix req (t₀ + k) htk_le) htk_le
      (lt_of_le_of_lt (optAt_mono S req hk ht₁) (optAt_phaseEnd_lt S req i))
  have hRHS2 : ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req i k hk p).toReal *
          (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
            S.dist (req (Fin.castLE htk_le q)) (p.1 q)) =
      mdhPrefixExpCost S req t₀ (le_trans hle ht₁) := by
    have hmap := Cslib.Probability.PMF.sum_map_mul (mdhPhaseCoupled S req i k hk)
      (fun p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n) ↦
        (p.1, Finset.univ \ Finset.univ.image p.2))
      (fun st : (Fin (t₀ + k) → Fin n) × Finset (Fin n) ↦
        ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
          S.dist (req (Fin.castLE htk_le q)) (st.1 q))
    rw [← hmap, mdhPhaseCoupled_mdh_marginal S req i k hk, mdhPrefixExpCost_eq_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_bij (fun q _ ↦ Fin.castLE (Nat.le_add_right t₀ k) q) ?_ ?_ ?_ ?_
    · intro q _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro q hq
      exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro q _
      exact mdhStepCostAt_castLE S req htk_le le_rfl (Fin.castLE (Nat.le_add_right t₀ k) q)
  have hRHS_split :
      ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req i k hk p).toReal *
          ((∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.2 q)) +
           (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
            S.dist (req (Fin.castLE htk_le q)) (p.1 q))) =
      (∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req i k hk p).toReal *
          (∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.2 q))) +
      (∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req i k hk p).toReal *
          (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
            S.dist (req (Fin.castLE htk_le q)) (p.1 q))) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hLHS, hRHS_split, hRHS2, mdhPrefixExpCost_phaseStart S req i] at hexp
  have hC_le := mul_le_mul_of_nonneg_right (harmonicBaseConst_le_mdhConst n)
    (le_of_lt (phaseZ_pos S req i))
  linarith

/-- Pointwise Lemma `lemma:greedy_edge` (`main.tex:706-721`): for any injective prefix matching `σ`
of length `t < n` and any `Z > OPT(t + 1)`, the distance from `req t` to the nearest available
server in `Sρ = univ \ image σ` is at most `harmonicBaseConst n * Z + ∑_{q < t} d(req q, σ q)`. -/
public theorem greedy_edge_pointwise (S : ServerConfig n) (req : Fin n → Fin n)
    {t : ℕ} (ht : t < n) {Z : ℝ} (hZ : 0 < Z) (hopt : optAt S req (t + 1) ht < Z)
    {σ : Fin t → Fin n} (hσ : Function.Injective σ) :
    let Sρ : Finset (Fin n) := Finset.univ \ Finset.univ.image σ
    have hSρ : Sρ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hσ,
        Finset.card_univ, Fintype.card_fin]; omega
    nearestAvailDist S Sρ hSρ (req ⟨t, ht⟩) ≤
      harmonicBaseConst n * Z +
        ∑ q : Fin t, S.dist (req (Fin.castLE (Nat.le_of_succ_le ht) q)) (σ q) := by
  classical
  intro Sρ hSρ
  rcases exists_optPrefixCost_eq S.loc (S.loc ∘ reqPrefix req (t + 1) ht) ht with ⟨φ, hφ_eq⟩
  have hφ_comp : ∀ q : Fin (t + 1), SameComp S Z (reqPrefix req (t + 1) ht q) (φ q) := by
    intro q
    have hle : S.dist (reqPrefix req (t + 1) ht q) (φ q) ≤
        injMatchCost S.loc (S.loc ∘ reqPrefix req (t + 1) ht) φ := by
      rw [ServerConfig.dist_eq_abs_sub, injMatchCost_eq_sum]
      exact Finset.single_le_sum (f := fun j ↦ |S.loc (reqPrefix req (t + 1) ht j) - S.loc (φ j)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
    rw [hφ_eq] at hle
    exact (sameComp_iff S Z _ _).mpr (pseudoDist_ne_top_of_dist_lt S (lt_of_le_of_lt hle hopt))
  have hpt : ∀ μ' ∈ (harmonicRun S Z (reqPrefix req (t + 1) ht)).support,
      nearestAvailDist S Sρ hSρ (req ⟨t, ht⟩) ≤
        (∑ q : Fin (t + 1), S.dist (req (Fin.castLE ht q)) (μ' q)) +
        ∑ q : Fin t, S.dist (req (Fin.castLE (Nat.le_of_succ_le ht) q)) (σ q) := by
    intro μ' hμ'
    have hμ'_inj : Function.Injective μ' :=
      (mem_support_harmonicRun_inv S Z (reqPrefix req (t + 1) ht) φ hφ_comp hμ').1
    let μ₀ : Fin t → Fin n := fun q ↦ μ' q.castSucc
    have hμ₀_inj : Function.Injective μ₀ := fun a b hab ↦
      Fin.castSucc_injective t (hμ'_inj hab)
    rcases exists_bijection_cost_le S.loc (S.loc ∘ reqPrefix req t (Nat.le_of_succ_le ht))
      ⟨σ, hσ⟩ ⟨μ₀, hμ₀_inj⟩ with ⟨M, hM⟩
    have hM_dist : ∑ b : (Finset.univ \ Finset.univ.image μ₀ : Finset (Fin n)),
          |S.loc b.1 - S.loc (M b).1| ≤
        (∑ q : Fin t, S.dist (req (Fin.castLE (Nat.le_of_succ_le ht) q)) (σ q)) +
        ∑ q : Fin t, S.dist (req (Fin.castLE (Nat.le_of_succ_le ht) q)) (μ₀ q) := hM
    let sLast : Fin n := μ' (Fin.last t)
    have hsLast_mem : sLast ∈ Finset.univ \ Finset.univ.image μ₀ := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists, μ₀]
      intro q hq
      exact Fin.castSucc_ne_last q (hμ'_inj hq)
    let sStar : Fin n := (M ⟨sLast, hsLast_mem⟩).1
    have hsStar_mem : sStar ∈ Sρ := (M ⟨sLast, hsLast_mem⟩).2
    have hnear : nearestAvailDist S Sρ hSρ (req ⟨t, ht⟩) ≤ S.dist (req ⟨t, ht⟩) sStar :=
      nearestAvailDist_le S hSρ hsStar_mem
    have htri : S.dist (req ⟨t, ht⟩) sStar ≤ S.dist (req ⟨t, ht⟩) sLast + S.dist sLast sStar :=
      S.dist_triangle _ _ _
    have hsingle : S.dist sLast sStar ≤
        ∑ b : (Finset.univ \ Finset.univ.image μ₀ : Finset (Fin n)),
          |S.loc b.1 - S.loc (M b).1| := by
      rw [ServerConfig.dist_eq_abs_sub]
      exact Finset.single_le_sum
        (f := fun b : (Finset.univ \ Finset.univ.image μ₀ : Finset (Fin n)) ↦
          |S.loc b.1 - S.loc (M b).1|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ⟨sLast, hsLast_mem⟩)
    have hμ'_split : ∑ q : Fin (t + 1), S.dist (req (Fin.castLE ht q)) (μ' q) =
        (∑ q : Fin t, S.dist (req (Fin.castLE (Nat.le_of_succ_le ht) q)) (μ₀ q)) +
        S.dist (req ⟨t, ht⟩) sLast := by
      rw [Fin.sum_univ_castSucc]
      rfl
    linarith
  have hexp := pmf_exp_le_of_support (harmonicRun S Z (reqPrefix req (t + 1) ht)) hpt
  have hsum1 := pmf_sum_toReal_eq_one (harmonicRun S Z (reqPrefix req (t + 1) ht))
  have hLHS : ∑ μ' : Fin (t + 1) → Fin n,
        (harmonicRun S Z (reqPrefix req (t + 1) ht) μ').toReal *
          nearestAvailDist S Sρ hSρ (req ⟨t, ht⟩) =
      nearestAvailDist S Sρ hSρ (req ⟨t, ht⟩) := by
    rw [← Finset.sum_mul, hsum1, one_mul]
  have hRHS : ∑ μ' : Fin (t + 1) → Fin n,
        (harmonicRun S Z (reqPrefix req (t + 1) ht) μ').toReal *
          ((∑ q : Fin (t + 1), S.dist (req (Fin.castLE ht q)) (μ' q)) +
           ∑ q : Fin t, S.dist (req (Fin.castLE (Nat.le_of_succ_le ht) q)) (σ q)) =
      (∑ μ' : Fin (t + 1) → Fin n,
        (harmonicRun S Z (reqPrefix req (t + 1) ht) μ').toReal *
          ∑ q : Fin (t + 1), S.dist (req (Fin.castLE ht q)) (μ' q)) +
      ∑ q : Fin t, S.dist (req (Fin.castLE (Nat.le_of_succ_le ht) q)) (σ q) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
  have hEV : ∑ μ' : Fin (t + 1) → Fin n,
        (harmonicRun S Z (reqPrefix req (t + 1) ht) μ').toReal *
          ∑ q : Fin (t + 1), S.dist (req (Fin.castLE ht q)) (μ' q) ≤
      harmonicBaseConst n * Z :=
    harmonic_expected_cost_le hZ (reqPrefix req (t + 1) ht) ht hopt
  linarith

/-- Expected Lemma `lemma:greedy_edge` (`main.tex:706-721`): the expected greedy distance of trigger
request `ρ_{j+1}` is at most `C * Z_{j+1} + E[|E_j| + ∑_{ℓ=0}^j |W_ℓ|]`. -/
public theorem greedy_edge_bound (S : ServerConfig n) (req : Fin n → Fin n)
    (j : Fin (numPhases S req)) :
    let t := phaseEnd S req j.castSucc
    let ht : t < n := phaseEnd_lt_n_of_lt_last S req j
    ∑ st : (Fin t → Fin n) × Finset (Fin n),
      (mdhRun S (reqPrefix req t (Nat.le_of_succ_le ht)) (Nat.le_of_succ_le ht) st).toReal *
        (if hne : (Finset.univ \ Finset.univ.image st.1).Nonempty then
          nearestAvailDist S (Finset.univ \ Finset.univ.image st.1) hne (req ⟨t, ht⟩)
        else 0) ≤
    mdhConst n * phaseZ S req j.succ +
      mdhPrefixExpCost S req t (Nat.le_of_succ_le ht) := by
  intro t ht
  have htr := trigger_at_phaseEnd S req j
  have hopt_lt : optAt S req (t + 1) ht < phaseZ S req j.succ := by
    have h := lt_estimateZ (optAt S req (t + 1) ht)
    rw [estimateZ_eq_pow] at h
    change optAt S req (t + 1) ht < (10 : ℝ) ^ expAt S req (t + 1) ht at h
    rw [htr.2] at h; exact h
  have hpt : ∀ st ∈ (mdhRun S (reqPrefix req t (Nat.le_of_succ_le ht))
      (Nat.le_of_succ_le ht)).support,
      (if hne : (Finset.univ \ Finset.univ.image st.1).Nonempty then
        nearestAvailDist S (Finset.univ \ Finset.univ.image st.1) hne (req ⟨t, ht⟩)
      else 0) ≤
      harmonicBaseConst n * phaseZ S req j.succ +
        ∑ q : Fin t, S.dist (req (Fin.castLE (Nat.le_of_succ_le ht) q)) (st.1 q) := by
    rintro ⟨σ, Sι⟩ hmem
    have hσ := (mem_support_mdhRun_inv S _ (Nat.le_of_succ_le ht) hmem).1
    have hne : (Finset.univ \ Finset.univ.image σ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hσ,
        Finset.card_univ, Fintype.card_fin]; omega
    simp only [hne, ↓reduceDIte]
    exact greedy_edge_pointwise S req ht (phaseZ_pos S req j.succ) hopt_lt hσ
  have hexp := pmf_exp_le_of_support _ hpt
  have hsum1 := pmf_sum_toReal_eq_one
    (mdhRun S (reqPrefix req t (Nat.le_of_succ_le ht)) (Nat.le_of_succ_le ht))
  have hRHS : ∑ st : (Fin t → Fin n) × Finset (Fin n),
        (mdhRun S (reqPrefix req t (Nat.le_of_succ_le ht)) (Nat.le_of_succ_le ht) st).toReal *
          (harmonicBaseConst n * phaseZ S req j.succ +
            ∑ q : Fin t, S.dist (req (Fin.castLE (Nat.le_of_succ_le ht) q)) (st.1 q)) =
      harmonicBaseConst n * phaseZ S req j.succ +
        mdhPrefixExpCost S req t (Nat.le_of_succ_le ht) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rfl
  have hC_le := mul_le_mul_of_nonneg_right (harmonicBaseConst_le_mdhConst n)
    (le_of_lt (phaseZ_pos S req j.succ))
  linarith

/-- Pointwise single-step non-trigger anchor bound at the end of phase `j.castSucc`: for any
non-trigger point `y` (for `Z_j` after `reqPrefix req t₁`) and any `(σ, μ)` in the support of
`mdhPhaseCoupled S req j.castSucc (t₁ - t₀)`,
`stepExpectedCost (mdhAssignPMF ... y) y ≤ A_y(μ) + ∑_{q < t₀} d(req q, σ q)`, where
`A_y(μ) = stepExpectedCost (harmonicStep S Z_j (univ \ image μ) y) y + ∑_{q < t₁} d(req q, μ q)`
satisfies `E[A_y(μ)] ≤ harmonicBaseConst n * Z_j`. -/
private theorem anchor_pointwise_bound (S : ServerConfig n) (req : Fin n → Fin n)
    (j : Fin (numPhases S req)) {y : Fin n}
    (hy_nt : IsNonTriggerPoint S (phaseZ S req j.castSucc)
      (reqPrefix req (phaseEnd S req j.castSucc)
        (Nat.le_of_succ_le (phaseEnd_lt_n_of_lt_last S req j)))
      (phaseEnd_lt_n_of_lt_last S req j) y) :
    let t₀ := phaseStart S req j.castSucc
    let t₁ := phaseEnd S req j.castSucc
    let ht₁ : t₁ < n := phaseEnd_lt_n_of_lt_last S req j
    let k := t₁ - t₀
    have hk : t₀ + k ≤ t₁ := le_of_eq (Nat.add_sub_of_le (phaseStart_le_phaseEnd S req j.castSucc))
    have htk_eq : t₀ + k = t₁ := Nat.add_sub_of_le (phaseStart_le_phaseEnd S req j.castSucc)
    (∀ p ∈ (mdhPhaseCoupled S req j.castSucc k hk).support,
      stepExpectedCost S (mdhAssignPMF S (phaseZ S req j.castSucc)
          (reqPrefix req (t₀ + k) (le_trans hk (phaseEnd_le S req j.castSucc))) (htk_eq ▸ ht₁)
          (Finset.univ \ Finset.univ.image p.1) (Finset.univ \ Finset.univ.image p.2) y) y ≤
        (stepExpectedCost S (harmonicStep S (phaseZ S req j.castSucc)
            (Finset.univ \ Finset.univ.image p.2) y) y +
          ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE
            (le_trans hk (phaseEnd_le S req j.castSucc)) q)) (p.2 q)) +
        ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
          S.dist (req (Fin.castLE (le_trans hk (phaseEnd_le S req j.castSucc)) q)) (p.1 q)) ∧
    (∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
      (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
        (stepExpectedCost S (harmonicStep S (phaseZ S req j.castSucc)
            (Finset.univ \ Finset.univ.image p.2) y) y +
          ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE
            (le_trans hk (phaseEnd_le S req j.castSucc)) q)) (p.2 q)) ≤
      harmonicBaseConst n * phaseZ S req j.castSucc) := by
  intro t₀ t₁ ht₁ k hk htk_eq
  let Z := phaseZ S req j.castSucc
  have htk_lt : t₀ + k < n := htk_eq ▸ ht₁
  have htk_le : t₀ + k ≤ n := Nat.le_of_succ_le htk_lt
  have hy_nt' : IsNonTriggerPoint S Z (reqPrefix req (t₀ + k) htk_le) htk_lt y :=
    (isNonTriggerPoint_reqPrefix_iff_of_eq S Z req htk_eq htk_lt ht₁ y).mpr hy_nt
  constructor
  · rintro ⟨σ, μ⟩ hmem
    rcases mdhPhaseCoupled_support_inv S req j.castSucc k hk hmem with ⟨hσ, hμ, hcard, hec⟩
    let Sρ := Finset.univ \ Finset.univ.image σ
    let Sι := Finset.univ \ Finset.univ.image μ
    have hSρ_ne : Sρ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hσ,
        Finset.card_univ, Fintype.card_fin]; omega
    have hSι_ne : Sι.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hSρ_ne)
    have hstep_pt : ∀ pair ∈ (mdhCoupledNonTriggerStep S Z Sρ Sι y).support,
        S.dist y pair.1 ≤ S.dist y pair.2 + optSubsetCost S Sρ Sι hcard := by
      rintro ⟨s_σ, s_γ⟩ hp
      have hsσ_supp : s_σ ∈ (mdhAssignPMF S Z (reqPrefix req (t₀ + k) htk_le)
          htk_lt Sρ Sι y).support := by
        rw [← mdhCoupledNonTriggerStep_fst S Z _ htk_lt hcard hy_nt', PMF.mem_support_map_iff]
        exact ⟨(s_σ, s_γ), hp, rfl⟩
      have hsγ_supp : s_γ ∈ (harmonicStep S Z Sι y).support := by
        rw [← mdhCoupledNonTriggerStep_snd S Z hcard y, PMF.mem_support_map_iff]
        exact ⟨(s_σ, s_γ), hp, rfl⟩
      have hsσ_mem : s_σ ∈ Sρ := mem_support_mdhAssignPMF S Z _ htk_lt hSρ_ne hsσ_supp
      have hsγ_mem : s_γ ∈ Sι := mem_support_harmonicStep_mem S Z hSι_ne y s_γ hsγ_supp
      have hcard' : (Sρ.erase s_σ).card = (Sι.erase s_γ).card := by
        rw [Finset.card_erase_of_mem hsσ_mem, Finset.card_erase_of_mem hsγ_mem, hcard]
      have h1 := ec_invariant_step S Z hcard hSρ_ne y hp hcard'
      have hnn := optSubsetCost_nonneg S (Sρ.erase s_σ) (Sι.erase s_γ) hcard'
      linarith
    have hexp_step := pmf_exp_le_of_support (mdhCoupledNonTriggerStep S Z Sρ Sι y) hstep_pt
    have hsum1 := pmf_sum_toReal_eq_one (mdhCoupledNonTriggerStep S Z Sρ Sι y)
    have hL : ∑ pair : Fin n × Fin n, (mdhCoupledNonTriggerStep S Z Sρ Sι y pair).toReal *
          S.dist y pair.1 =
        stepExpectedCost S (mdhAssignPMF S Z (reqPrefix req (t₀ + k) htk_le) htk_lt Sρ Sι y) y := by
      rw [stepExpectedCost_eq_sum]
      rw [← mdhCoupledNonTriggerStep_fst S Z _ htk_lt hcard hy_nt',
        Cslib.Probability.PMF.sum_map_mul]
    have hR : ∑ pair : Fin n × Fin n, (mdhCoupledNonTriggerStep S Z Sρ Sι y pair).toReal *
          (S.dist y pair.2 + optSubsetCost S Sρ Sι hcard) =
        stepExpectedCost S (harmonicStep S Z Sι y) y + optSubsetCost S Sρ Sι hcard := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
      congr 1
      rw [stepExpectedCost_eq_sum]
      rw [← mdhCoupledNonTriggerStep_snd S Z hcard y, Cslib.Probability.PMF.sum_map_mul]
    have hσ_ge_nn : 0 ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ t₀ ≤ q.1),
        S.dist (req (Fin.castLE htk_le q)) (σ q) :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hμ_split : ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (μ q) =
        (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
          S.dist (req (Fin.castLE htk_le q)) (μ q)) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ t₀ ≤ q.1),
          S.dist (req (Fin.castLE htk_le q)) (μ q)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin (t₀ + k) ↦ q.1 < t₀)]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext q; simp [not_lt]
    linarith
  · have hmap := Cslib.Probability.PMF.sum_map_mul (mdhPhaseCoupled S req j.castSucc k hk)
      Prod.snd
      (fun μ : Fin (t₀ + k) → Fin n ↦
        stepExpectedCost S (harmonicStep S Z (Finset.univ \ Finset.univ.image μ) y) y +
          ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (μ q))
    rw [← hmap, mdhPhaseCoupled_harmonic_marginal S req j.castSucc k hk]
    let reqY : Fin (t₀ + k + 1) → Fin n := histSnoc (reqPrefix req (t₀ + k) htk_le) y
    have hopt_reqY : optPrefixCost S.loc (S.loc ∘ reqY) htk_lt < phaseZ S req j.castSucc := hy_nt'
    have hEV := harmonic_expected_cost_le (phaseZ_pos S req j.castSucc) reqY htk_lt hopt_reqY
    suffices hEq : ∑ μ : Fin (t₀ + k) → Fin n,
          (harmonicRun S Z (reqPrefix req (t₀ + k) htk_le) μ).toReal *
            (stepExpectedCost S (harmonicStep S Z (Finset.univ \ Finset.univ.image μ) y) y +
              ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (μ q)) =
        ∑ γ : Fin (t₀ + k + 1) → Fin n,
          (harmonicRun S Z reqY γ).toReal * ∑ q : Fin (t₀ + k + 1), S.dist (reqY q) (γ q) by
      rw [hEq]; exact hEV
    rw [harmonicRun_succ]
    have hreqY_cast : (fun q : Fin (t₀ + k) ↦ reqY q.castSucc) = reqPrefix req (t₀ + k) htk_le := by
      funext q; exact histSnoc_castSucc _ _ q
    have hreqY_last : reqY (Fin.last (t₀ + k)) = y := histSnoc_last _ _
    rw [hreqY_cast, hreqY_last, Cslib.Probability.PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    rw [Cslib.Probability.PMF.sum_map_mul]
    have hsplit : ∀ s : Fin n,
        ∑ q : Fin (t₀ + k + 1), S.dist (reqY q) (Fin.snoc (α := fun _ ↦ Fin n) μ s q) =
          S.dist y s + ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (μ q) := by
      intro s
      rw [Fin.sum_univ_castSucc, add_comm]
      simp [reqY, histSnoc_last, histSnoc_castSucc, Fin.snoc_last, Fin.snoc_castSucc,
        reqPrefix_apply]
    have hsum1 := pmf_sum_toReal_eq_one (harmonicStep S Z (Finset.univ \ Finset.univ.image μ) y)
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rfl

/-- Corollary `cor:Wi` (`main.tex:725-727`): for any non-trigger point `y` at the end of phase
`j.castSucc` (estimate `Z_j`), the expected MDH cost of assigning a request at `y` is at most
`C * Z_j + E[|E_j| + ∑_{ℓ < j} |W_ℓ|]`. -/
public theorem cor_Wi (S : ServerConfig n) (req : Fin n → Fin n)
    (j : Fin (numPhases S req)) {y : Fin n}
    (hy_nt : IsNonTriggerPoint S (phaseZ S req j.castSucc)
      (reqPrefix req (phaseEnd S req j.castSucc)
        (Nat.le_of_succ_le (phaseEnd_lt_n_of_lt_last S req j)))
      (phaseEnd_lt_n_of_lt_last S req j) y) :
    let t₁ := phaseEnd S req j.castSucc
    let ht₁ : t₁ < n := phaseEnd_lt_n_of_lt_last S req j
    ∑ st : (Fin t₁ → Fin n) × Finset (Fin n),
      (mdhRun S (reqPrefix req t₁ (Nat.le_of_succ_le ht₁)) (Nat.le_of_succ_le ht₁) st).toReal *
        stepExpectedCost S (mdhAssignPMF S (phaseZ S req j.castSucc)
          (reqPrefix req t₁ (Nat.le_of_succ_le ht₁)) ht₁
          (Finset.univ \ Finset.univ.image st.1) st.2 y) y ≤
    mdhConst n * phaseZ S req j.castSucc +
      ((∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (numPhases S req + 1) ↦ ℓ.1 < j.1),
          mdhPhaseNonTriggerCost S req ℓ) +
       ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (numPhases S req) ↦ ℓ.1 < j.1),
          mdhTriggerCost S req ℓ) := by
  intro t₁ ht₁
  let t₀ := phaseStart S req j.castSucc
  have hle : t₀ ≤ t₁ := phaseStart_le_phaseEnd S req j.castSucc
  let k := t₁ - t₀
  have htk_eq : t₀ + k = t₁ := Nat.add_sub_of_le hle
  have hk : t₀ + k ≤ t₁ := le_of_eq htk_eq
  rcases anchor_pointwise_bound S req j hy_nt with ⟨hpt, hA_exp⟩
  have hexp := pmf_exp_le_of_support (mdhPhaseCoupled S req j.castSucc k hk) hpt
  have htk_le : t₀ + k ≤ n := le_trans hk (phaseEnd_le S req j.castSucc)
  have htk_lt : t₀ + k < n := htk_eq ▸ ht₁
  have hLHS : ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
          stepExpectedCost S (mdhAssignPMF S (phaseZ S req j.castSucc)
            (reqPrefix req (t₀ + k) htk_le) htk_lt
            (Finset.univ \ Finset.univ.image p.1) (Finset.univ \ Finset.univ.image p.2) y) y =
      ∑ st : (Fin t₁ → Fin n) × Finset (Fin n),
        (mdhRun S (reqPrefix req t₁ (Nat.le_of_succ_le ht₁)) (Nat.le_of_succ_le ht₁) st).toReal *
          stepExpectedCost S (mdhAssignPMF S (phaseZ S req j.castSucc)
            (reqPrefix req t₁ (Nat.le_of_succ_le ht₁)) ht₁
            (Finset.univ \ Finset.univ.image st.1) st.2 y) y := by
    have hmap := Cslib.Probability.PMF.sum_map_mul (mdhPhaseCoupled S req j.castSucc k hk)
      (fun p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n) ↦
        (p.1, Finset.univ \ Finset.univ.image p.2))
      (fun st : (Fin (t₀ + k) → Fin n) × Finset (Fin n) ↦
        stepExpectedCost S (mdhAssignPMF S (phaseZ S req j.castSucc)
          (reqPrefix req (t₀ + k) htk_le) htk_lt
          (Finset.univ \ Finset.univ.image st.1) st.2 y) y)
    rw [← hmap, mdhPhaseCoupled_mdh_marginal S req j.castSucc k hk]
    exact mdhRun_stepExpectedCost_eq_of_eq S (phaseZ S req j.castSucc) req htk_eq htk_lt ht₁ y
  have hHist : ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
            S.dist (req (Fin.castLE htk_le q)) (p.1 q) =
      mdhPrefixExpCost S req t₀ (le_trans hle (phaseEnd_le S req j.castSucc)) := by
    have hmap := Cslib.Probability.PMF.sum_map_mul (mdhPhaseCoupled S req j.castSucc k hk)
      (fun p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n) ↦
        (p.1, Finset.univ \ Finset.univ.image p.2))
      (fun st : (Fin (t₀ + k) → Fin n) × Finset (Fin n) ↦
        ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
          S.dist (req (Fin.castLE htk_le q)) (st.1 q))
    rw [← hmap, mdhPhaseCoupled_mdh_marginal S req j.castSucc k hk, mdhPrefixExpCost_eq_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_bij (fun q _ ↦ Fin.castLE (Nat.le_add_right t₀ k) q) ?_ ?_ ?_ ?_
    · intro q _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro q hq
      exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro q _
      exact mdhStepCostAt_castLE S req htk_le le_rfl (Fin.castLE (Nat.le_add_right t₀ k) q)
  have hRHS_split :
      ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
          ((stepExpectedCost S (harmonicStep S (phaseZ S req j.castSucc)
              (Finset.univ \ Finset.univ.image p.2) y) y +
            ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.2 q)) +
           ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
            S.dist (req (Fin.castLE htk_le q)) (p.1 q)) =
      (∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
          (stepExpectedCost S (harmonicStep S (phaseZ S req j.castSucc)
              (Finset.univ \ Finset.univ.image p.2) y) y +
            ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.2 q))) +
      (∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
            S.dist (req (Fin.castLE htk_le q)) (p.1 q)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hC_le := mul_le_mul_of_nonneg_right (harmonicBaseConst_le_mdhConst n)
    (le_of_lt (phaseZ_pos S req j.castSucc))
  have hstart := mdhPrefixExpCost_phaseStart S req j.castSucc
  simp only [Fin.val_castSucc] at hstart
  rw [hLHS, hRHS_split, hHist, hstart] at hexp
  linarith

/-- Lemma `lemma:bound_ei` (`main.tex:731-737`): for every trigger index
`j : Fin (numPhases S req)`, `E[|e_{j+1}|] ≤ 2 * (C * Z_{j+1} + E[|E_j| + ∑_{ℓ=0}^j |W_ℓ|])`. -/
public theorem bound_ei (S : ServerConfig n) (req : Fin n → Fin n)
    (j : Fin (numPhases S req)) :
    mdhTriggerCost S req j ≤
      2 * (mdhConst n * phaseZ S req j.succ +
        ((∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (numPhases S req + 1) ↦ ℓ.1 ≤ j.1),
            mdhPhaseNonTriggerCost S req ℓ) +
         ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (numPhases S req) ↦ ℓ.1 < j.1),
            mdhTriggerCost S req ℓ)) := by
  classical
  let t₀ := phaseStart S req j.castSucc
  let t₁ := phaseEnd S req j.castSucc
  have hle : t₀ ≤ t₁ := phaseStart_le_phaseEnd S req j.castSucc
  let k := t₁ - t₀
  have htk_eq : t₀ + k = t₁ := Nat.add_sub_of_le hle
  have hk : t₀ + k ≤ t₁ := le_of_eq htk_eq
  have ht₁ : t₁ < n := phaseEnd_lt_n_of_lt_last S req j
  have htk_lt : t₀ + k < n := htk_eq ▸ ht₁
  have htk_le : t₀ + k ≤ n := Nat.le_of_succ_le htk_lt
  let Zprev := phaseZ S req j.castSucc
  let Znext := phaseZ S req j.succ
  let r : Fin n := req ⟨t₁, ht₁⟩
  have hreq_eq : req ⟨t₀ + k, htk_lt⟩ = r := by dsimp only [r]; congr 1; exact Fin.ext htk_eq
  let hist := reqPrefix req t₁ (Nat.le_of_succ_le ht₁)
  let histk := reqPrefix req (t₀ + k) htk_le
  have htr := trigger_at_phaseEnd S req j
  have hz_prev_eq : zAt S req t₁ (Nat.le_of_succ_le ht₁) = Zprev := by
    rw [zAt_eq_pow, expAt_phaseEnd]; rfl
  have htrig_r : IsTriggerPoint S Zprev hist ht₁ r := hz_prev_eq ▸ htr.1
  have htrig_rk : IsTriggerPoint S Zprev histk htk_lt (req ⟨t₀ + k, htk_lt⟩) := by
    rw [hreq_eq]
    exact (isTriggerPoint_reqPrefix_iff_of_eq S Zprev req htk_eq htk_lt ht₁ r).mpr htrig_r
  have hopt_next : optAt S req (t₀ + k + 1) htk_lt < Znext := by
    rw [optAt_eq_of_eq S req (congrArg (· + 1) htk_eq) htk_lt ht₁]
    have h := lt_estimateZ (optAt S req (t₁ + 1) ht₁)
    rw [estimateZ_eq_pow] at h
    change optAt S req (t₁ + 1) ht₁ < (10 : ℝ) ^ expAt S req (t₁ + 1) ht₁ at h
    rw [htr.2] at h; exact h
  let Lnt := @Finset.filter (Fin n)
    (fun x ↦ x < r ∧ IsNonTriggerPoint S Zprev hist ht₁ x) (Classical.decPred _) Finset.univ
  let Rnt := @Finset.filter (Fin n)
    (fun x ↦ r < x ∧ IsNonTriggerPoint S Zprev hist ht₁ x) (Classical.decPred _) Finset.univ
  have hmemL : ∀ x, x ∈ Lnt ↔ x < r ∧ IsNonTriggerPoint S Zprev hist ht₁ x := by
    intro x; rw [@Finset.mem_filter (Fin n) _ (Classical.decPred _) Finset.univ x]; simp
  have hmemR : ∀ x, x ∈ Rnt ↔ r < x ∧ IsNonTriggerPoint S Zprev hist ht₁ x := by
    intro x; rw [@Finset.mem_filter (Fin n) _ (Classical.decPred _) Finset.univ x]; simp
  let AL (μ : Fin (t₀ + k) → Fin n) : ℝ :=
    if hL : Lnt.Nonempty then
      stepExpectedCost S (harmonicStep S Zprev (Finset.univ \ Finset.univ.image μ) (Lnt.max' hL))
        (Lnt.max' hL) +
      ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (μ q)
    else 0
  let AR (μ : Fin (t₀ + k) → Fin n) : ℝ :=
    if hR : Rnt.Nonempty then
      stepExpectedCost S (harmonicStep S Zprev (Finset.univ \ Finset.univ.image μ) (Rnt.min' hR))
        (Rnt.min' hR) +
      ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (μ q)
    else 0
  have hAL_nn : ∀ μ, 0 ≤ AL μ := fun μ ↦ by
    dsimp only [AL]; split_ifs
    · exact add_nonneg (stepExpectedCost_nonneg S _ _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    · exact le_rfl
  have hAR_nn : ∀ μ, 0 ≤ AR μ := fun μ ↦ by
    dsimp only [AR]; split_ifs
    · exact add_nonneg (stepExpectedCost_nonneg S _ _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    · exact le_rfl
  have hAL_exp : ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req j.castSucc k hk p).toReal * AL p.2 ≤
      harmonicBaseConst n * Zprev := by
    dsimp only [AL]
    by_cases hL : Lnt.Nonempty
    · simp only [hL, ↓reduceDIte]
      have hy_nt : IsNonTriggerPoint S Zprev hist ht₁ (Lnt.max' hL) :=
        ((hmemL _).mp (Finset.max'_mem Lnt hL)).2
      exact (anchor_pointwise_bound S req j hy_nt).2
    · simp only [hL, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (harmonicBaseConst_nonneg n) (le_of_lt (phaseZ_pos S req j.castSucc))
  have hAR_exp : ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req j.castSucc k hk p).toReal * AR p.2 ≤
      harmonicBaseConst n * Zprev := by
    dsimp only [AR]
    by_cases hR : Rnt.Nonempty
    · simp only [hR, ↓reduceDIte]
      have hy_nt : IsNonTriggerPoint S Zprev hist ht₁ (Rnt.min' hR) :=
        ((hmemR _).mp (Finset.min'_mem Rnt hR)).2
      exact (anchor_pointwise_bound S req j hy_nt).2
    · simp only [hR, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (harmonicBaseConst_nonneg n) (le_of_lt (phaseZ_pos S req j.castSucc))
  have hpt : ∀ p ∈ (mdhPhaseCoupled S req j.castSucc k hk).support,
      stepExpectedCost S (mdhAssignPMF S Zprev histk htk_lt
        (Finset.univ \ Finset.univ.image p.1) (Finset.univ \ Finset.univ.image p.2)
        (req ⟨t₀ + k, htk_lt⟩)) (req ⟨t₀ + k, htk_lt⟩) ≤
      2 * (AL p.2 + AR p.2 + harmonicBaseConst n * Znext +
        ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.1 q)) := by
    rintro ⟨σ, μ⟩ hmem
    rcases mdhPhaseCoupled_support_inv S req j.castSucc k hk hmem with ⟨hσ, hμ, hcard, _⟩
    let Sρ := Finset.univ \ Finset.univ.image σ
    let Sι := Finset.univ \ Finset.univ.image μ
    let Hσ : ℝ := ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (σ q)
    have hH_ge : ∑ q ∈ Finset.univ.filter (fun q : Fin (t₀ + k) ↦ q.1 < t₀),
          S.dist (req (Fin.castLE htk_le q)) (σ q) ≤ Hσ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _)
    have hSρ : Sρ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hσ,
        Finset.card_univ, Fintype.card_fin]; omega
    have hgreedy : nearestAvailDist S Sρ hSρ (req ⟨t₀ + k, htk_lt⟩) ≤
        harmonicBaseConst n * Znext + Hσ :=
      greedy_edge_pointwise S req htk_lt (phaseZ_pos S req j.succ) hopt_next hσ
    have hcrucial := ei_crucial_step S Zprev histk htk_lt hSρ htrig_rk (Sι := Sι)
    have hAL0 := hAL_nn μ
    have hAR0 := hAR_nn μ
    split at hcrucial
    · rename_i sL sR hLnb hRnb
      by_cases hr : req ⟨t₀ + k, htk_lt⟩ ∈ Sρ
      · simp only [hr, ↓reduceIte] at hcrucial; linarith
      · simp only [hr, ↓reduceIte] at hcrucial
        have hLr : sL < req ⟨t₀ + k, htk_lt⟩ := (leftNeighbor_eq_some_iff.mp hLnb).2.1
        have hrR : req ⟨t₀ + k, htk_lt⟩ < sR := (rightNeighbor_eq_some_iff.mp hRnb).2.1
        let yL := leftAnchor S Zprev histk htk_lt sL (req ⟨t₀ + k, htk_lt⟩) hLr
        let yR := rightAnchor S Zprev histk htk_lt sR (req ⟨t₀ + k, htk_lt⟩) hrR
        have hLspec := leftAnchor_spec S Zprev histk htk_lt hLr
        have hRspec := rightAnchor_spec S Zprev histk htk_lt hrR
        have hcostL : stepExpectedCost S (mdhAssignPMF S Zprev histk htk_lt Sρ Sι yL) yL ≤
            AL μ + Hσ := by
          rcases hLspec.2.2.1 with hyL_nt | hyL_eq
          · have hyL_nt1 : IsNonTriggerPoint S Zprev hist ht₁ yL :=
              (isNonTriggerPoint_reqPrefix_iff_of_eq S Zprev req htk_eq htk_lt ht₁ yL).mp hyL_nt
            have hLne : Lnt.Nonempty := ⟨yL, (hmemL yL).mpr ⟨hreq_eq ▸ hLspec.2.1, hyL_nt1⟩⟩
            have hyL_eq_max : yL = Lnt.max' hLne := by
              apply le_antisymm
              · exact Finset.le_max' Lnt yL ((hmemL yL).mpr ⟨hreq_eq ▸ hLspec.2.1, hyL_nt1⟩)
              · have hmax_mem := (hmemL (Lnt.max' hLne)).mp (Finset.max'_mem Lnt hLne)
                have hnt_k : IsNonTriggerPoint S Zprev histk htk_lt (Lnt.max' hLne) :=
                  (isNonTriggerPoint_reqPrefix_iff_of_eq S Zprev req htk_eq htk_lt ht₁ _).mpr
                    hmax_mem.2
                have hge_sL : sL ≤ Lnt.max' hLne := le_trans hLspec.1
                  (Finset.le_max' Lnt yL ((hmemL yL).mpr ⟨hreq_eq ▸ hLspec.2.1, hyL_nt1⟩))
                exact hLspec.2.2.2 (Lnt.max' hLne) hge_sL (hreq_eq.symm ▸ hmax_mem.1) (Or.inl hnt_k)
            have hbound := (anchor_pointwise_bound S req j
              ((hmemL _).mp (Finset.max'_mem Lnt hLne)).2).1 (σ, μ) hmem
            dsimp only [AL]
            simp only [hLne, ↓reduceDIte]
            rw [hyL_eq_max]
            linarith
          · have hsL_mem : yL ∈ Sρ := by
              rw [show yL = sL from hyL_eq]; exact (leftNeighbor_eq_some_iff.mp hLnb).1
            rw [mdhAssignPMF_of_mem S Zprev histk htk_lt hsL_mem,
              stepExpectedCost_pure, S.dist_self]
            have hH_nn : 0 ≤ Hσ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            linarith
        have hcostR : stepExpectedCost S (mdhAssignPMF S Zprev histk htk_lt Sρ Sι yR) yR ≤
            AR μ + Hσ := by
          rcases hRspec.2.2.1 with hyR_nt | hyR_eq
          · have hyR_nt1 : IsNonTriggerPoint S Zprev hist ht₁ yR :=
              (isNonTriggerPoint_reqPrefix_iff_of_eq S Zprev req htk_eq htk_lt ht₁ yR).mp hyR_nt
            have hRne : Rnt.Nonempty := ⟨yR, (hmemR yR).mpr ⟨hreq_eq ▸ hRspec.1, hyR_nt1⟩⟩
            have hyR_eq_min : yR = Rnt.min' hRne := by
              apply le_antisymm
              · have hmin_mem := (hmemR (Rnt.min' hRne)).mp (Finset.min'_mem Rnt hRne)
                have hnt_k : IsNonTriggerPoint S Zprev histk htk_lt (Rnt.min' hRne) :=
                  (isNonTriggerPoint_reqPrefix_iff_of_eq S Zprev req htk_eq htk_lt ht₁ _).mpr
                    hmin_mem.2
                have hle_sR : Rnt.min' hRne ≤ sR := le_trans
                  (Finset.min'_le Rnt yR ((hmemR yR).mpr ⟨hreq_eq ▸ hRspec.1, hyR_nt1⟩)) hRspec.2.1
                exact hRspec.2.2.2 (Rnt.min' hRne) (hreq_eq.symm ▸ hmin_mem.1) hle_sR (Or.inl hnt_k)
              · exact Finset.min'_le Rnt yR ((hmemR yR).mpr ⟨hreq_eq ▸ hRspec.1, hyR_nt1⟩)
            have hbound := (anchor_pointwise_bound S req j
              ((hmemR _).mp (Finset.min'_mem Rnt hRne)).2).1 (σ, μ) hmem
            dsimp only [AR]
            simp only [hRne, ↓reduceDIte]
            rw [hyR_eq_min]
            linarith
          · have hsR_mem : yR ∈ Sρ := by
              rw [show yR = sR from hyR_eq]; exact (rightNeighbor_eq_some_iff.mp hRnb).1
            rw [mdhAssignPMF_of_mem S Zprev histk htk_lt hsR_mem,
              stepExpectedCost_pure, S.dist_self]
            have hH_nn : 0 ≤ Hσ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            linarith
        have hC0_nn : 0 ≤ harmonicBaseConst n * Znext :=
          mul_nonneg (harmonicBaseConst_nonneg n) (le_of_lt (phaseZ_pos S req j.succ))
        have hmax_le :
            max (stepExpectedCost S (mdhAssignPMF S Zprev histk htk_lt Sρ Sι yL) yL)
              (max (stepExpectedCost S (mdhAssignPMF S Zprev histk htk_lt Sρ Sι yR) yR)
                (nearestAvailDist S Sρ hSρ (req ⟨t₀ + k, htk_lt⟩))) ≤
            AL μ + AR μ + harmonicBaseConst n * Znext + Hσ :=
          max_le (by linarith) (max_le (by linarith) (by linarith))
        linarith
    · linarith
  have hexp := pmf_exp_le_of_support (mdhPhaseCoupled S req j.castSucc k hk) hpt
  have hsum1 := pmf_sum_toReal_eq_one (mdhPhaseCoupled S req j.castSucc k hk)
  have hLHS : ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
          stepExpectedCost S (mdhAssignPMF S Zprev histk htk_lt
            (Finset.univ \ Finset.univ.image p.1) (Finset.univ \ Finset.univ.image p.2)
            (req ⟨t₀ + k, htk_lt⟩)) (req ⟨t₀ + k, htk_lt⟩) =
      mdhTriggerCost S req j := by
    have hmap := Cslib.Probability.PMF.sum_map_mul (mdhPhaseCoupled S req j.castSucc k hk)
      (fun p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n) ↦
        (p.1, Finset.univ \ Finset.univ.image p.2))
      (fun st : (Fin (t₀ + k) → Fin n) × Finset (Fin n) ↦
        stepExpectedCost S (mdhAssignPMF S Zprev histk htk_lt
          (Finset.univ \ Finset.univ.image st.1) st.2 (req ⟨t₀ + k, htk_lt⟩))
          (req ⟨t₀ + k, htk_lt⟩))
    rw [← hmap, mdhPhaseCoupled_mdh_marginal S req j.castSucc k hk]
    have htr_len : ∑ st : (Fin (t₀ + k) → Fin n) × Finset (Fin n),
          (mdhRun S histk htk_le st).toReal *
            stepExpectedCost S (mdhAssignPMF S Zprev histk htk_lt
              (Finset.univ \ Finset.univ.image st.1) st.2 (req ⟨t₀ + k, htk_lt⟩))
              (req ⟨t₀ + k, htk_lt⟩) =
        ∑ st : (Fin t₁ → Fin n) × Finset (Fin n),
          (mdhRun S hist (Nat.le_of_succ_le ht₁) st).toReal *
            stepExpectedCost S (mdhAssignPMF S Zprev hist ht₁
              (Finset.univ \ Finset.univ.image st.1) st.2 r) r := by
      rw [hreq_eq]
      exact mdhRun_stepExpectedCost_eq_of_eq S Zprev req htk_eq htk_lt ht₁ r
    rw [htr_len]
    have htrig_step : mdhTriggerCost S req j =
        mdhStepCostAt S req (t₁ + 1) ht₁ (Fin.last t₁) := by
      rw [mdhTriggerCost_eq_step, ← mdhStepCostAt_castLE S req ht₁ le_rfl (Fin.last t₁)]
      congr 1
    rw [htrig_step, mdhStepCostAt_eq_expect]
    rw [mdhRun_succ_trigger S (reqPrefix req (t₁ + 1) ht₁) ht₁ htr.1,
      Cslib.Probability.PMF.sum_bind_mul]
    have hz_match : estimateZ (optPrefixCost S.loc (S.loc ∘ fun q : Fin t₁ ↦
        reqPrefix req (t₁ + 1) ht₁ q.castSucc) (Nat.le_of_succ_le ht₁)) = Zprev := hz_prev_eq
    refine Finset.sum_congr rfl fun st _ ↦ ?_
    congr 1
    rw [Cslib.Probability.PMF.sum_bind_mul, hz_match]
    rw [stepExpectedCost_eq_sum]
    refine Finset.sum_congr rfl fun s_σ _ ↦ ?_
    congr 1
    rw [Cslib.Probability.PMF.sum_map_mul]
    simp only [Fin.snoc_last, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    rfl
  have hH_exp : ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
          ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.1 q) =
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (numPhases S req + 1) ↦ ℓ.1 ≤ j.1),
          mdhPhaseNonTriggerCost S req ℓ) +
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (numPhases S req) ↦ ℓ.1 < j.1),
          mdhTriggerCost S req ℓ := by
    have hmap := Cslib.Probability.PMF.sum_map_mul (mdhPhaseCoupled S req j.castSucc k hk)
      (fun p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n) ↦
        (p.1, Finset.univ \ Finset.univ.image p.2))
      (fun st : (Fin (t₀ + k) → Fin n) × Finset (Fin n) ↦
        ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (st.1 q))
    rw [← hmap, mdhPhaseCoupled_mdh_marginal S req j.castSucc k hk]
    change mdhPrefixExpCost S req (t₀ + k) htk_le = _
    have hstart_next : phaseStart S req j.succ = t₁ + 1 := phaseStart_succ S req j
    have hsplit_t1 : mdhPrefixExpCost S req (t₀ + k) htk_le + mdhTriggerCost S req j =
        mdhPrefixExpCost S req (phaseStart S req j.succ)
          (le_trans (phaseStart_le_phaseEnd S req j.succ) (phaseEnd_le S req j.succ)) := by
      rw [mdhPrefixExpCost_eq_of_eq S req htk_eq htk_le (Nat.le_of_succ_le ht₁),
        mdhPrefixExpCost_eq_of_eq S req hstart_next _ ht₁,
        mdhPrefixExpCost_eq_sum, mdhPrefixExpCost_eq_sum, Fin.sum_univ_castSucc]
      rfl
    have hps := mdhPrefixExpCost_phaseStart S req j.succ
    have hf1 : Finset.univ.filter (fun ℓ : Fin (numPhases S req + 1) ↦ ℓ.1 < j.succ.1) =
        Finset.univ.filter (fun ℓ : Fin (numPhases S req + 1) ↦ ℓ.1 ≤ j.1) := by
      ext ℓ; simp [Fin.val_succ]
    have hf2 : Finset.univ.filter (fun ℓ : Fin (numPhases S req) ↦ ℓ.1 < j.succ.1) =
        insert j (Finset.univ.filter (fun ℓ : Fin (numPhases S req) ↦ ℓ.1 < j.1)) := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.val_succ]; omega
    have hjnot : j ∉ Finset.univ.filter (fun ℓ : Fin (numPhases S req) ↦ ℓ.1 < j.1) := by simp
    rw [hf1, hf2, Finset.sum_insert hjnot] at hps
    linarith
  have hZ_ratio : 10 * Zprev ≤ Znext := by
    dsimp only [Zprev, Znext]
    rw [phaseZ_eq_pow, phaseZ_eq_pow]
    have hlt := phaseExp_strictMono S req (Fin.castSucc_lt_succ (i := j))
    calc 10 * (10 : ℝ) ^ phaseExp S req j.castSucc
        = (10 : ℝ) ^ (phaseExp S req j.castSucc + 1) := by rw [pow_succ]; ring
      _ ≤ (10 : ℝ) ^ phaseExp S req j.succ :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
  have hC_comb : 2 * (harmonicBaseConst n * Zprev) + harmonicBaseConst n * Znext ≤
      mdhConst n * Znext := by
    rw [mdhConst_eq_mul]
    have hC0_nn := harmonicBaseConst_nonneg n
    nlinarith
  have hRHS_expand :
      ∑ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
          (2 * (AL p.2 + AR p.2 + harmonicBaseConst n * Znext +
            ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.1 q))) =
      2 * ((∑ p, (mdhPhaseCoupled S req j.castSucc k hk p).toReal * AL p.2) +
           (∑ p, (mdhPhaseCoupled S req j.castSucc k hk p).toReal * AR p.2) +
           harmonicBaseConst n * Znext +
           (∑ p, (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
             ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.1 q))) := by
    have hrew : ∀ p : (Fin (t₀ + k) → Fin n) × (Fin (t₀ + k) → Fin n),
        (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
          (2 * (AL p.2 + AR p.2 + harmonicBaseConst n * Znext +
            ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.1 q))) =
        2 * ((mdhPhaseCoupled S req j.castSucc k hk p).toReal * AL p.2 +
             (mdhPhaseCoupled S req j.castSucc k hk p).toReal * AR p.2 +
             (mdhPhaseCoupled S req j.castSucc k hk p).toReal * (harmonicBaseConst n * Znext) +
             (mdhPhaseCoupled S req j.castSucc k hk p).toReal *
               ∑ q : Fin (t₀ + k), S.dist (req (Fin.castLE htk_le q)) (p.1 q)) := fun p ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hsum1, one_mul]
  rw [hLHS, hRHS_expand, hH_exp] at hexp
  linarith

end PhaseCostBounds

/-! ### Inductive Phase Bounds (`lemma:induct_Wiei`) and Theorem `thm:mdh-competitive` -/

section MainTheorem

variable {n : ℕ}

/-- Lemma `lemma:induct_Wiei` (`main.tex:743-776`): for every phase `i : Fin (numPhases S req + 1)`,
`E[|W_i|] ≤ 8 * C * Z_i`, and for every trigger `j : Fin (numPhases S req)`,
`E[|e_{j+1}|] ≤ 5 * C * Z_{j+1}`. -/
public theorem induct_Wi_ei (S : ServerConfig n) (hsep : S.UnitSeparated) (req : Fin n → Fin n) :
    (∀ i : Fin (numPhases S req + 1),
      mdhPhaseNonTriggerCost S req i ≤ 8 * mdhConst n * phaseZ S req i) ∧
    (∀ j : Fin (numPhases S req),
      mdhTriggerCost S req j ≤ 5 * mdhConst n * phaseZ S req j.succ) := by
  let m := numPhases S req
  let C := mdhConst n
  have hC_nn : 0 ≤ C := mdhConst_nonneg n
  suffices hind : ∀ k : ℕ, (hk : k ≤ m) →
      (∀ i : Fin (m + 1), i.1 ≤ k → mdhPhaseNonTriggerCost S req i ≤ 8 * C * phaseZ S req i) ∧
      (∀ j : Fin m, j.1 < k → mdhTriggerCost S req j ≤ 5 * C * phaseZ S req j.succ) by
    rcases hind m le_rfl with ⟨hW, hE⟩
    exact ⟨fun i ↦ hW i (Nat.lt_succ_iff.mp i.2), fun j ↦ hE j j.2⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim⟩
    have hi0 : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    rw [hi0, phase0_cost_eq_zero S hsep req]
    have := phaseZ_pos S req 0
    positivity
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨hW_prev, hE_prev⟩
    let jk : Fin m := ⟨k, hk⟩
    have hsum_Z := sum_phaseZ_le_div_nine S req jk
    have he_k : mdhTriggerCost S req jk ≤ 5 * C * phaseZ S req jk.succ := by
      have hbei := bound_ei S req jk
      have hW_sum : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 ≤ k),
            mdhPhaseNonTriggerCost S req ℓ ≤
          8 * C * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 ≤ k),
            phaseZ S req ℓ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have h1 := hW_prev ℓ (Finset.mem_filter.mp hℓ).2
        linarith
      have hE_sum : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < k),
            mdhTriggerCost S req ℓ ≤
          5 * C * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 ≤ k),
            phaseZ S req ℓ := by
        calc ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < k), mdhTriggerCost S req ℓ
            ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < k),
                5 * C * phaseZ S req ℓ.succ :=
              Finset.sum_le_sum fun ℓ hℓ ↦ hE_prev ℓ (Finset.mem_filter.mp hℓ).2
          _ = 5 * C * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < k),
                phaseZ S req ℓ.succ := by rw [Finset.mul_sum]
          _ ≤ 5 * C * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 ≤ k),
                phaseZ S req ℓ := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              rw [← Finset.sum_image (f := phaseZ S req) (g := Fin.succ)
                (fun a _ b _ hab ↦ Fin.succ_injective _ hab)]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun _ _ _ ↦ le_of_lt (phaseZ_pos S req _))
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨ℓ, hℓ, rfl⟩
              have hlt := (Finset.mem_filter.mp hℓ).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.val_succ]; omega⟩
      have hCZ_nn : 0 ≤ C * phaseZ S req jk.succ :=
        mul_nonneg hC_nn (le_of_lt (phaseZ_pos S req jk.succ))
      have hZ_sum_mul : 26 * C * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 ≤ k),
            phaseZ S req ℓ ≤ (26 / 9 : ℝ) * (C * phaseZ S req jk.succ) := by
        have := mul_le_mul_of_nonneg_left hsum_Z (show 0 ≤ 26 * C by linarith)
        linarith
      linarith
    have hW_k : mdhPhaseNonTriggerCost S req jk.succ ≤ 8 * C * phaseZ S req jk.succ := by
      have hbWi := bound_Wi S req jk.succ
      have hfW : Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 < jk.succ.1) =
          Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 ≤ k) := by
        ext ℓ; simp [jk]
      have hfE : Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < jk.succ.1) =
          insert jk (Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < k)) := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jk, Fin.val_succ]; omega
      have hjk_not : jk ∉ Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < k) := by simp [jk]
      rw [hfW, hfE, Finset.sum_insert hjk_not] at hbWi
      have hW_sum : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 ≤ k),
            mdhPhaseNonTriggerCost S req ℓ ≤
          8 * C * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 ≤ k),
            phaseZ S req ℓ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ℓ hℓ ↦ hW_prev ℓ (Finset.mem_filter.mp hℓ).2
      have hE_sum : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < k),
            mdhTriggerCost S req ℓ ≤
          5 * C * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 ≤ k),
            phaseZ S req ℓ := by
        calc ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < k), mdhTriggerCost S req ℓ
            ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < k),
                5 * C * phaseZ S req ℓ.succ :=
              Finset.sum_le_sum fun ℓ hℓ ↦ hE_prev ℓ (Finset.mem_filter.mp hℓ).2
          _ = 5 * C * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.1 < k),
                phaseZ S req ℓ.succ := by rw [Finset.mul_sum]
          _ ≤ 5 * C * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 ≤ k),
                phaseZ S req ℓ := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              rw [← Finset.sum_image (f := phaseZ S req) (g := Fin.succ)
                (fun a _ b _ hab ↦ Fin.succ_injective _ hab)]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun _ _ _ ↦ le_of_lt (phaseZ_pos S req _))
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨ℓ, hℓ, rfl⟩
              have hlt := (Finset.mem_filter.mp hℓ).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.val_succ]; omega⟩
      have hCZ_nn : 0 ≤ C * phaseZ S req jk.succ :=
        mul_nonneg hC_nn (le_of_lt (phaseZ_pos S req jk.succ))
      have hZ_sum_mul : 13 * C * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (m + 1) ↦ ℓ.1 ≤ k),
            phaseZ S req ℓ ≤ (13 / 9 : ℝ) * (C * phaseZ S req jk.succ) := by
        have := mul_le_mul_of_nonneg_left hsum_Z (show 0 ≤ 13 * C by linarith)
        linarith
      linarith
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rcases eq_or_lt_of_le hi with heq | hlt
      · have : i = jk.succ := Fin.ext (by simp [jk, heq])
        exact this ▸ hW_k
      · exact hW_prev i (Nat.le_of_lt_succ hlt)
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with heq | hlt
      · have : j = jk := Fin.ext heq
        exact this ▸ he_k
      · exact hE_prev j hlt

/-- **Theorem `thm:mdh-competitive`** (`main.tex:475-477,781-800`): Modified Doubled Harmonic is
$O(\log n)$-competitive for online matching on unit-separated server configurations with requests
at server locations:
$$\mathbb{E}[|W|] \le 150 \cdot C(n) \cdot \mathrm{OPT}(n) =
(720 + 2160 \log n) \cdot \mathrm{OPT}(n).$$ -/
public theorem mdh_competitive (S : ServerConfig n) (hsep : S.UnitSeparated)
    (req : Fin n → Fin n) :
    mdhTotalExpectedCost S req ≤
      150 * mdhConst n * optPrefixCost S.loc (S.loc ∘ req) le_rfl := by
  by_cases hinj : Function.Injective req
  · have hreq : reqPrefix req n le_rfl = req := rfl
    have h0 := mdhPrefixExpCost_eq_zero_of_injective S req le_rfl (hreq ▸ hinj)
    have hopt0 : optPrefixCost S.loc (S.loc ∘ req) le_rfl = 0 :=
      optPrefixCost_eq_zero_of_injective S req le_rfl hinj
    rw [mdhTotalExpectedCost_eq_prefix, h0, hopt0, mul_zero]
  · have hopt_ge1 : 1 ≤ optPrefixCost S.loc (S.loc ∘ req) le_rfl :=
      one_le_optPrefixCost_of_not_injective hsep req le_rfl hinj
    have hZm_div : phaseZ S req (Fin.last (numPhases S req)) / 10 ≤
        optPrefixCost S.loc (S.loc ∘ req) le_rfl := by
      have h := estimateZ_div_ten_le hopt_ge1
      have hZ_eq : phaseZ S req (Fin.last (numPhases S req)) =
          estimateZ (optPrefixCost S.loc (S.loc ∘ req) le_rfl) := by
        rw [phaseZ_eq_pow, estimateZ_eq_pow, phaseExp_last]
        rfl
      rwa [hZ_eq]
    rcases induct_Wi_ei S hsep req with ⟨hW, hE⟩
    let m := numPhases S req
    let C := mdhConst n
    have hC_nn : 0 ≤ C := mdhConst_nonneg n
    have hsum_W : ∑ i : Fin (m + 1), mdhPhaseNonTriggerCost S req i ≤
        8 * C * ∑ i : Fin (m + 1), phaseZ S req i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hW i
    have hsum_E : ∑ j : Fin m, mdhTriggerCost S req j ≤
        5 * C * ∑ i : Fin (m + 1), phaseZ S req i := by
      calc ∑ j : Fin m, mdhTriggerCost S req j
          ≤ ∑ j : Fin m, 5 * C * phaseZ S req j.succ := Finset.sum_le_sum fun j _ ↦ hE j
        _ = 5 * C * ∑ j : Fin m, phaseZ S req j.succ := by rw [Finset.mul_sum]
        _ ≤ 5 * C * ∑ i : Fin (m + 1), phaseZ S req i := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            rw [← Finset.sum_image (f := phaseZ S req) (g := Fin.succ)
              (fun a _ b _ hab ↦ Fin.succ_injective _ hab)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ le_of_lt (phaseZ_pos S req _))
    have hgeom := sum_all_phaseZ_le S req
    have htotal := mdhTotalExpectedCost_eq_sum_phases S req
    have hCZ_nn : 0 ≤ C * phaseZ S req (Fin.last m) :=
      mul_nonneg hC_nn (le_of_lt (phaseZ_pos S req (Fin.last m)))
    have hstep1 : 13 * C * ∑ i : Fin (m + 1), phaseZ S req i ≤
        (130 / 9 : ℝ) * (C * phaseZ S req (Fin.last m)) := by
      have := mul_le_mul_of_nonneg_left hgeom (show 0 ≤ 13 * C by linarith)
      linarith
    have hstep2 : (130 / 9 : ℝ) * (C * phaseZ S req (Fin.last m)) ≤
        150 * C * optPrefixCost S.loc (S.loc ∘ req) le_rfl := by
      have h1 : C * phaseZ S req (Fin.last m) ≤
          10 * C * optPrefixCost S.loc (S.loc ∘ req) le_rfl := by
        have := mul_le_mul_of_nonneg_left hZm_div hC_nn
        linarith
      linarith
    linarith

end MainTheorem

end Papers.arxiv_2310_12394
