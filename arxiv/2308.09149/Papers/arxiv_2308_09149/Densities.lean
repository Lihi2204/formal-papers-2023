module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie De Koninck, William Verreault,
   "On the tower factorization of integers", arXiv:2308.09149, https://arxiv.org/abs/2308.09149v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09149.EulerProducts

/-!
# Natural Densities `c_k` and `d_k` for Tower Height Level Sets

This module formalizes the density formulas in Sections 2–5 of De Koninck and Verreault,
*"On the tower factorization of integers"* (`arXiv:2308.09149`):

- `towerHeightLeDensity k` ($c_k$) and `towerHeightEqDensity k` ($d_k$):
  $$c_1 = d_1 = \frac{6}{\pi^2}, \qquad
    c_k = \prod_p \left(1 - \frac{1}{p}\right)
      \left(1 + \sum_{r=1}^\infty \frac{\lambda_{k-1}(r)}{p^r}\right) \quad (k \ge 2), \qquad
    d_k = c_k - c_{k-1} \quad (k \ge 2).$$
- `hasNatDensity_towerHeightSetLe` and `hasNatDensity_towerHeightSetEq`: existence of the
  natural densities $c_k$ of $C_k = \{n \ge 1 : h(n) \le k\}$ and $d_k$ of
  $D_k = \{n \ge 1 : h(n) = k\}$ for every $k \ge 1$, together with $c_k = d_1 + \cdots + d_k$.
- Explicit specializations for $k = 2$ (Section 3, equations (14)–(15)) and $k = 3$
  (Section 4, equations (16)–(17)).
- `towerHeightGeCount` ($T_k(N) = \#\{1 \le n \le N : h(n) \ge k\}$), its asymptotic density
  $1 - c_{k-1}$, and exact table values $T_3(10) = 0$, $T_3(100) = 4$, $T_4(10) = 0$,
  $T_4(100) = 0$ from Section 4.
-/

@[expose] public section

open Filter Topology BigOperators

namespace Papers.arxiv_2308_09149

/-- The natural density `c_k` of `C_k = {n ≥ 1 : h(n) ≤ k}` (`c_0 = 0`, `c_1 = 6 / π^2`, and
`c_k = F_k(1)` for `k ≥ 2`). -/
noncomputable def towerHeightLeDensity : ℕ → ℝ
  | 0 => 0
  | 1 => 6 / Real.pi ^ 2
  | k + 2 => eulerProdF (k + 1) 1

/-- The natural density `d_k` of `D_k = {n ≥ 1 : h(n) = k}` (`d_0 = 0`, `d_1 = 6 / π^2`, and
`d_k = c_k - c_{k-1}` for `k ≥ 2`). -/
noncomputable def towerHeightEqDensity : ℕ → ℝ
  | 0 => 0
  | 1 => 6 / Real.pi ^ 2
  | k + 2 => towerHeightLeDensity (k + 2) - towerHeightLeDensity (k + 1)

@[simp]
theorem towerHeightLeDensity_zero : towerHeightLeDensity 0 = 0 := rfl

@[simp]
theorem towerHeightLeDensity_one : towerHeightLeDensity 1 = 6 / Real.pi ^ 2 := rfl

theorem towerHeightLeDensity_succ_succ (k : ℕ) :
    towerHeightLeDensity (k + 2) = eulerProdF (k + 1) 1 := rfl

/-- Section 5 formula: `c_k = F_k(1)` for every `k ≥ 2`. -/
theorem towerHeightLeDensity_eq_eulerProdF {k : ℕ} (hk : 2 ≤ k) :
    towerHeightLeDensity k = eulerProdF (k - 1) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rfl

@[simp]
theorem towerHeightEqDensity_zero : towerHeightEqDensity 0 = 0 := rfl

@[simp]
theorem towerHeightEqDensity_one : towerHeightEqDensity 1 = 6 / Real.pi ^ 2 := rfl

/-- Section 5 formula: `d_k = c_k - c_{k-1}` for every `k ≥ 2`. -/
theorem towerHeightEqDensity_eq_sub {k : ℕ} (hk : 2 ≤ k) :
    towerHeightEqDensity k = towerHeightLeDensity k - towerHeightLeDensity (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rfl

/-- For every `k ≥ 1`, the set `C_k = {n ≥ 1 : h(n) ≤ k}` has natural density `c_k`. -/
theorem hasNatDensity_towerHeightSetLe {k : ℕ} (hk : 1 ≤ k) :
    HasNatDensity (towerHeightSetLe k) (towerHeightLeDensity k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact hasNatDensity_towerHeightSetLe_one
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    exact hasNatDensity_towerHeightSetLe_succ (by omega : 1 ≤ m + 1)

/-- For every `k ≥ 1`, the set `D_k = {n ≥ 1 : h(n) = k}` has natural density `d_k`. -/
theorem hasNatDensity_towerHeightSetEq {k : ℕ} (hk : 1 ≤ k) :
    HasNatDensity (towerHeightSetEq k) (towerHeightEqDensity k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact hasNatDensity_towerHeightSetEq_one
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [towerHeightEqDensity_eq_sub (by omega)]
    exact hasNatDensity_towerHeightSetEq_of_sub (by omega)
      (hasNatDensity_towerHeightSetLe (by omega))
      (hasNatDensity_towerHeightSetLe (by omega))

/-- Equation `(2)`: `c_k = d_1 + d_2 + ⋯ + d_k` for every `k ≥ 1`. -/
theorem towerHeightLeDensity_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    towerHeightLeDensity k = ∑ i ∈ Finset.Icc 1 k, towerHeightEqDensity i := by
  have hd : HasNatDensity (towerHeightSetLe k) (∑ i ∈ Finset.Icc 1 k, towerHeightEqDensity i) :=
    hasNatDensity_towerHeightSetLe_of_sum fun i hi ↦
      hasNatDensity_towerHeightSetEq (Finset.mem_Icc.mp hi).1
  exact (hasNatDensity_towerHeightSetLe hk).unique hd

/-- Every `d_k` is nonnegative. -/
theorem towerHeightEqDensity_nonneg (k : ℕ) : 0 ≤ towerHeightEqDensity k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hd := hasNatDensity_towerHeightSetEq (Nat.one_le_iff_ne_zero.mpr hk0)
    refine ge_of_tendsto' hd fun N ↦ ?_
    positivity

/-- Every `c_k` satisfies `0 ≤ c_k ≤ 1`. -/
theorem towerHeightLeDensity_nonneg (k : ℕ) : 0 ≤ towerHeightLeDensity k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hc := hasNatDensity_towerHeightSetLe (Nat.one_le_iff_ne_zero.mpr hk0)
    refine ge_of_tendsto' hc fun N ↦ ?_
    positivity

theorem towerHeightLeDensity_le_one (k : ℕ) : towerHeightLeDensity k ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hc := hasNatDensity_towerHeightSetLe (Nat.one_le_iff_ne_zero.mpr hk0)
    refine le_of_tendsto' hc fun N ↦ ?_
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · have hle : (towerHeightSetLe k ∩ Set.Icc 1 N).ncard ≤ N := by
        calc (towerHeightSetLe k ∩ Set.Icc 1 N).ncard
            ≤ (Set.Icc 1 N).ncard := Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 N)
          _ = ((Finset.Icc 1 N : Finset ℕ) : Set ℕ).ncard := by rw [Finset.coe_Icc]
          _ = (Finset.Icc 1 N).card := Set.ncard_coe_finset _
          _ = N := by simp
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      rw [div_le_one hNpos]
      exact_mod_cast hle

/-- Equation `(4)`: `λ_2(n) = ∏_{p ∣ n} μ(v_p(n))^2` for `n ≥ 1`. -/
theorem towerIndicator_two_eq_prod_moebius_sq {n : ℕ} (hn : 1 ≤ n) :
    towerIndicator 2 n =
      ∏ p ∈ n.primeFactors, ((ArithmeticFunction.moebius (n.factorization p) : ℝ)) ^ 2 := by
  rw [towerIndicator_recur hn]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  exact towerIndicator_one_eq_moebius_sq _

/-- Equation `(7)`: Dirichlet series factorization of `λ_2` for `s > 1`. -/
theorem LSeries_towerIndicator_two_eq_zeta_mul_eulerProdF {s : ℝ} (hs : 1 < s) :
    LSeries (fun n ↦ (towerIndicator 2 n : ℂ)) s =
      riemannZeta s * (eulerProdF 1 s : ℂ) :=
  LSeries_towerIndicator_succ_eq_zeta_mul_eulerProdF le_rfl hs

/-- Equation `(9)`: Euler product formula for `c_2`. -/
theorem towerHeightLeDensity_two_eq :
    towerHeightLeDensity 2 =
      ∏' p : Nat.Primes, (1 - (p.1 : ℝ)⁻¹) *
        (1 + ∑' r : ℕ, ((ArithmeticFunction.moebius (r + 1) : ℝ)) ^ 2 / (p.1 : ℝ) ^ (r + 1)) := by
  rw [towerHeightLeDensity_succ_succ 0, eulerProdF_eq]
  refine tprod_congr fun p ↦ ?_
  rw [eulerFactor_eq, eulerInnerSum_eq]
  congr 1
  · rw [Real.rpow_neg_one]
  · congr 1
    refine tsum_congr fun r ↦ ?_
    rw [towerIndicator_one_eq_moebius_sq, mul_one, Real.rpow_natCast]

/-- Equation `(10)`: `d_2 = c_2 - 6 / π^2`. -/
theorem towerHeightEqDensity_two_eq :
    towerHeightEqDensity 2 = towerHeightLeDensity 2 - 6 / Real.pi ^ 2 := rfl

/-- Section 4 product formula: `λ_3(n) = ∏_{p ∣ n} λ_2(v_p(n))` for `n ≥ 1`. -/
theorem towerIndicator_three_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    towerIndicator 3 n = ∏ p ∈ n.primeFactors, towerIndicator 2 (n.factorization p) :=
  towerIndicator_recur hn

/-- Equation `(11)`: Euler product formula for `c_3`. -/
theorem towerHeightLeDensity_three_eq :
    towerHeightLeDensity 3 =
      ∏' p : Nat.Primes, (1 - (p.1 : ℝ)⁻¹) *
        (1 + ∑' r : ℕ, towerIndicator 2 (r + 1) / (p.1 : ℝ) ^ (r + 1)) := by
  rw [towerHeightLeDensity_succ_succ 1, eulerProdF_eq]
  refine tprod_congr fun p ↦ ?_
  rw [eulerFactor_eq, eulerInnerSum_eq]
  congr 1
  · rw [Real.rpow_neg_one]
  · congr 1
    refine tsum_congr fun r ↦ ?_
    rw [mul_one, Real.rpow_natCast]

/-- Equation `(12)`: `d_3 = c_3 - c_2 = c_3 - d_1 - d_2`. -/
theorem towerHeightEqDensity_three_eq :
    towerHeightEqDensity 3 = towerHeightLeDensity 3 - towerHeightLeDensity 2 := rfl

theorem towerHeightEqDensity_three_eq_sub_sum :
    towerHeightEqDensity 3 =
      towerHeightLeDensity 3 - towerHeightEqDensity 1 - towerHeightEqDensity 2 := by
  have hc2 : towerHeightLeDensity 2 = towerHeightEqDensity 1 + towerHeightEqDensity 2 := by
    rw [towerHeightLeDensity_eq_sum (by omega), show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
  rw [towerHeightEqDensity_three_eq, hc2]
  ring

/-! ### Counting function `T_k(N) = #{1 ≤ n ≤ N : h(n) ≥ k}` (Section 4) -/

/-- The number `T_k(N)` of positive integers `n ≤ N` with tower height `h(n) ≥ k`. -/
def towerHeightGeCount (k N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n ↦ k ≤ towerHeight n)).card

/-- Complement identity `T_k(N) = N - #{1 ≤ n ≤ N : h(n) ≤ k - 1}` for `k ≥ 1`. -/
theorem towerHeightGeCount_eq_sub {k N : ℕ} (hk : 1 ≤ k) :
    towerHeightGeCount k N =
      N - ((Finset.Icc 1 N).filter (fun n ↦ towerHeight n ≤ k - 1)).card := by
  rw [towerHeightGeCount]
  have hpart : ((Finset.Icc 1 N).filter (fun n ↦ towerHeight n ≤ k - 1)).card +
      ((Finset.Icc 1 N).filter (fun n ↦ k ≤ towerHeight n)).card =
      (Finset.Icc 1 N).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc 1 N) (p := fun n ↦ towerHeight n ≤ k - 1)
    have h2 : (Finset.Icc 1 N).filter (fun n ↦ ¬towerHeight n ≤ k - 1) =
        (Finset.Icc 1 N).filter (fun n ↦ k ≤ towerHeight n) := by
      ext n
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      omega
    rw [← h2]
    exact h
  rw [Nat.card_Icc] at hpart
  omega

/-- For every `k ≥ 1`, `lim_{N → ∞} T_{k+1}(N) / N = 1 - c_k`. -/
theorem tendsto_towerHeightGeCount_div {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ ↦ (towerHeightGeCount (k + 1) N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 - towerHeightLeDensity k)) := by
  have hc := hasNatDensity_towerHeightSetLe hk
  rw [hasNatDensity_iff] at hc
  have h1 : Tendsto (fun N : ℕ ↦
      1 - ((towerHeightSetLe k ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ))
      atTop (𝓝 (1 - towerHeightLeDensity k)) :=
    tendsto_const_nhds.sub hc
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hcard : (towerHeightSetLe k ∩ Set.Icc 1 N).ncard =
      ((Finset.Icc 1 N).filter (fun n ↦ towerHeight n ≤ k)).card := by
    have hset : towerHeightSetLe k ∩ Set.Icc 1 N =
        ((Finset.Icc 1 N).filter (fun n ↦ towerHeight n ≤ k) : Finset ℕ) := by
      ext x
      simp only [Set.mem_inter_iff, mem_towerHeightSetLe, Set.mem_Icc,
        Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      tauto
    rw [hset, Set.ncard_coe_finset]
  have hleN : ((Finset.Icc 1 N).filter (fun n ↦ towerHeight n ≤ k)).card ≤ N := by
    calc ((Finset.Icc 1 N).filter (fun n ↦ towerHeight n ≤ k)).card
        ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by simp
  rw [towerHeightGeCount_eq_sub (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, hcard,
    Nat.cast_sub hleN, sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

private theorem towerHeight_le_succ_iff {k n : ℕ} (hn : 1 ≤ n) :
    towerHeight n ≤ k + 1 ↔
      ∀ p ∈ n.primeFactorsList, towerHeight (n.primeFactorsList.count p) ≤ k := by
  have hn0 : n ≠ 0 := by omega
  simp_rw [Nat.primeFactorsList_count_eq]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rw [towerHeight_of_two_le hn2]
    constructor
    · intro hle p hp
      have hmem : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,
          Nat.dvd_of_mem_primeFactorsList hp, hn0⟩
      have hsup : (n.primeFactors.sup fun q ↦ towerHeight (n.factorization q)) ≤ k := by omega
      exact (Finset.le_sup hmem).trans hsup
    · intro hall
      have hsup : (n.primeFactors.sup fun q ↦ towerHeight (n.factorization q)) ≤ k := by
        refine Finset.sup_le fun p hp ↦ hall p ?_
        exact (Nat.mem_primeFactorsList hn0).mpr
          ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
      omega

private theorem card_Icc_filter_eq_countP (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Icc 1 N).filter P).card = (List.range N).countP (fun i ↦ decide (P (i + 1))) := by
  have h1 : ((Finset.Icc 1 N).filter P).card =
      ((Finset.range N).filter (fun i ↦ P (i + 1))).card := by
    refine Finset.card_bij (fun n _ ↦ n - 1) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel hn.1.1]
      exact hn.2
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨i + 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hi.2⟩
  rw [h1, Finset.card_def, Finset.filter_val, Finset.range_val, ← Multiset.coe_range,
    Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]

private def multAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, p, n => if p ∣ n then 1 + multAux fuel p (n / p) else 0

private theorem multAux_eq_factorization {p : ℕ} (hp : p.Prime) :
    ∀ fuel n : ℕ, 1 ≤ n → n ≤ fuel → multAux fuel p n = n.factorization p
  | 0, n, hn1, hnf => by omega
  | fuel + 1, n, hn1, hnf => by
    simp only [multAux]
    split_ifs with hdvd
    · have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
      have hdiv_lt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
      rw [multAux_eq_factorization hp fuel (n / p) hdiv_pos (by omega)]
      have hn_eq : n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
      conv_rhs => rw [hn_eq]
      rw [Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
        hp.factorization_self, add_comm]
    · symm
      exact Nat.factorization_eq_zero_of_not_dvd hdvd

private theorem towerHeight_le_two_iff_multAux {n : ℕ} (hn1 : 1 ≤ n) (hn100 : n ≤ 100) :
    towerHeight n ≤ 2 ↔
      ∀ p ∈ [2, 3, 5, 7], p ∣ n → ∀ q ∈ [2, 3], ¬ (q * q ∣ multAux 100 p n) := by
  have hn0 : n ≠ 0 := by omega
  constructor
  · intro h2 p hp_mem hp_dvd q hq_mem hqdvd
    have hp : p.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl <;> decide
    have hq : q.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
      rcases hq_mem with rfl | rfl <;> decide
    rw [multAux_eq_factorization hp 100 n hn1 hn100] at hqdvd
    have hp_list : p ∈ n.primeFactorsList :=
      (Nat.mem_primeFactorsList hn0).mpr ⟨hp, hp_dvd⟩
    have hle1 : towerHeight (n.factorization p) ≤ 1 := by
      have h := (towerHeight_le_succ_iff hn1).mp h2 p hp_list
      rwa [Nat.primeFactorsList_count_eq] at h
    have hv_ne : n.factorization p ≠ 0 := (hp.factorization_pos_of_dvd hn0 hp_dvd).ne'
    have hsq : Squarefree (n.factorization p) :=
      (towerHeight_le_one_iff (by omega)).mp hle1
    exact hq.not_isUnit (hsq q hqdvd)
  · intro hall
    rw [towerHeight_le_succ_iff hn1]
    intro p hp_list
    rw [Nat.primeFactorsList_count_eq]
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_list
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp_list
    have hpow_le : p ^ (n.factorization p) ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    by_cases hp10 : p ≤ 10
    · have hp_mem : p ∈ [2, 3, 5, 7] := by
        have hp2 := hp.two_le
        interval_cases p <;> first | exact absurd hp (by decide) | simp
      have hnot_sq : ∀ q ∈ [2, 3], ¬ (q * q ∣ n.factorization p) := by
        intro q hq_mem hqdvd
        have hq := hall p hp_mem hp_dvd q hq_mem
        rw [multAux_eq_factorization hp 100 n hn1 hn100] at hq
        exact hq hqdvd
      have hv_ne : n.factorization p ≠ 0 :=
        (hp.factorization_pos_of_dvd hn0 hp_dvd).ne'
      apply (towerHeight_le_one_iff (by omega)).mpr
      by_contra hnsq
      have hsq_ex := Nat.squarefree_iff_prime_squarefree.not.mp hnsq
      push Not at hsq_ex
      obtain ⟨q, hq, hqdvd⟩ := hsq_ex
      have hq_le : q * q ≤ n.factorization p := Nat.le_of_dvd (Nat.pos_of_ne_zero hv_ne) hqdvd
      have hv_lt : n.factorization p < 7 := by
        by_contra hge
        have h128 : 128 ≤ n := calc
          128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (n.factorization p) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hp.two_le _
          _ ≤ n := hpow_le
        omega
      have hq_mem : q ∈ [2, 3] := by
        have hq2 := hq.two_le
        have hq_lt : q ≤ 3 := by nlinarith
        interval_cases q <;> simp
      exact hnot_sq q hq_mem hqdvd
    · have hv_le1 : n.factorization p ≤ 1 := by
        by_contra hge
        have h121 : 121 ≤ n := calc
          121 = 11 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ p ^ (n.factorization p) := Nat.pow_le_pow_right hp.pos (by omega)
          _ ≤ n := hpow_le
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv_le1 with h0 | h1
      · simp [h0]
      · simp [h1]

private theorem towerHeightGeCount_three_eq_multAux {N : ℕ} (hN : N ≤ 100) :
    towerHeightGeCount 3 N =
      (List.range N).countP (fun i ↦ decide
        (¬∀ p ∈ [2, 3, 5, 7], p ∣ (i + 1) → ∀ q ∈ [2, 3], ¬ (q * q ∣ multAux 100 p (i + 1)))) := by
  rw [towerHeightGeCount, card_Icc_filter_eq_countP]
  refine List.countP_congr fun i hi ↦ ?_
  have hi_lt : i < N := List.mem_range.mp hi
  rw [decide_eq_true_eq, decide_eq_true_eq, ← not_lt, Nat.lt_succ_iff, not_iff_not]
  exact towerHeight_le_two_iff_multAux (by omega) (by omega)

private theorem towerHeight_le_three_of_le_100 {n : ℕ} (hn1 : 1 ≤ n) (hn100 : n ≤ 100) :
    towerHeight n ≤ 3 := by
  by_contra hgt
  have hn0 : n ≠ 0 := by omega
  have h1 : ¬∀ p ∈ n.primeFactorsList, towerHeight (n.primeFactorsList.count p) ≤ 2 := by
    intro hall
    exact hgt ((towerHeight_le_succ_iff hn1).mpr hall)
  push Not at h1
  obtain ⟨p, hp_list, hp_gt⟩ := h1
  rw [Nat.primeFactorsList_count_eq] at hp_gt
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_list
  have hv_pos : 1 ≤ n.factorization p :=
    hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactorsList hp_list)
  have h2 : ¬∀ q ∈ (n.factorization p).primeFactorsList,
      towerHeight ((n.factorization p).primeFactorsList.count q) ≤ 1 := by
    intro hall
    exact absurd ((towerHeight_le_succ_iff hv_pos).mpr hall) (by omega)
  push Not at h2
  obtain ⟨q, hq_list, hq_gt⟩ := h2
  rw [Nat.primeFactorsList_count_eq] at hq_gt
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hq_list
  have hw_ne : (n.factorization p).factorization q ≠ 0 :=
    (hq.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hq_list)).ne'
  have hnsq : ¬ Squarefree ((n.factorization p).factorization q) :=
    fun hsq ↦ absurd ((towerHeight_le_one_iff (by omega)).mpr hsq) (by omega)
  have hsq_ex := Nat.squarefree_iff_prime_squarefree.not.mp hnsq
  push Not at hsq_ex
  obtain ⟨r, hr, hrdvd⟩ := hsq_ex
  have h4 : 4 ≤ (n.factorization p).factorization q := calc
    4 = 2 * 2 := by norm_num
    _ ≤ r * r := Nat.mul_self_le_mul_self hr.two_le
    _ ≤ (n.factorization p).factorization q := Nat.le_of_dvd (Nat.pos_of_ne_zero hw_ne) hrdvd
  have h16 : 16 ≤ n.factorization p := calc
    16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ ((n.factorization p).factorization q) := Nat.pow_le_pow_right (by omega) h4
    _ ≤ q ^ ((n.factorization p).factorization q) := Nat.pow_le_pow_left hq.two_le _
    _ ≤ n.factorization p := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ q)
  have h65536 : 65536 ≤ n := calc
    65536 = 2 ^ 16 := by norm_num
    _ ≤ 2 ^ (n.factorization p) := Nat.pow_le_pow_right (by omega) h16
    _ ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hp.two_le _
    _ ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
  omega

private theorem towerHeightGeCount_four_eq_zero {N : ℕ} (hN : N ≤ 100) :
    towerHeightGeCount 4 N = 0 := by
  rw [towerHeightGeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have h3 := towerHeight_le_three_of_le_100 hn.1 (by omega)
  omega

/-- Section 4 table entry: `T_3(10) = 0`. -/
theorem towerHeightGeCount_three_ten : towerHeightGeCount 3 10 = 0 := by
  rw [towerHeightGeCount_three_eq_multAux (by omega)]; decide

/-- Section 4 table entry: `T_3(100) = 4` (namely `16, 48, 80, 81`). -/
theorem towerHeightGeCount_three_hundred : towerHeightGeCount 3 100 = 4 := by
  rw [towerHeightGeCount_three_eq_multAux (by omega)]; decide

/-- Section 4 table entry: `T_4(10) = 0`. -/
theorem towerHeightGeCount_four_ten : towerHeightGeCount 4 10 = 0 :=
  towerHeightGeCount_four_eq_zero (by omega)

/-- Section 4 table entry: `T_4(100) = 0`. -/
theorem towerHeightGeCount_four_hundred : towerHeightGeCount 4 100 = 0 :=
  towerHeightGeCount_four_eq_zero (by omega)

end Papers.arxiv_2308_09149
