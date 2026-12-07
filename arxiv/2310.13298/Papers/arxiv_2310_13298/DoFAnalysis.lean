module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior",
   arXiv:2310.13298 (v2), https://arxiv.org/abs/2310.13298. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13298.DeliveryStrategies

/-!
# Degrees-of-Freedom Analysis, Optimality Regimes, and Complexity Benchmarks

This module formalizes the degrees-of-freedom ($\mathrm{DoF}$) analysis for cache-aided multi-input
single-output (MISO) networks with dynamic user behavior under both coded-caching delivery
strategies, together with the combinatorial identities, decoding completeness counts,
uniform-profile optimality regimes, non-uniform $\mathrm{DoF}$ loss formula, optimal delivery
threshold selection, and subpacketization/transmission complexity benchmarks under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2310.13298».sum_choose_sub_eq_choose`,
  `Papers.«arxiv-2310.13298».sum_choose_sub_eq_choose_rat`: hockey-stick binomial identity
  $\sum_{r=1}^{P-Q+1} \binom{P-r}{Q-1} = \binom{P}{Q}$.
* `Papers.«arxiv-2310.13298».strategyA_triples_per_user_eq`,
  `Papers.«arxiv-2310.13298».choose_pred_mul_nu2_eq`,
  `Papers.«arxiv-2310.13298».strategyA_subpackets_per_user_eq_missing`: per-user transmission
  triple count and decoding completeness identity for the first coded-caching delivery strategy.
* `Papers.«arxiv-2310.13298».ccTransmittedSubpacketsA`,
  `Papers.«arxiv-2310.13298».ccTotalTransmissionsA`,
  `Papers.«arxiv-2310.13298».ucTransmittedSubpacketsA`,
  `Papers.«arxiv-2310.13298».ucTotalTransmissionsA`: coded-caching and unicast subpacket and
  transmission counts $(J_M, T_M, J_U, T_U)$ for the first strategy.
* `Papers.«arxiv-2310.13298».strategyB_primary_quintuples_eq`,
  `Papers.«arxiv-2310.13298».strategyB_secondary_quintuples_eq`,
  `Papers.«arxiv-2310.13298».strategyB_total_quintuples_per_user_eq`,
  `Papers.«arxiv-2310.13298».strategyB_subpackets_per_user_eq_missing`: primary, secondary, and
  total per-user transmission quintuple counts and decoding completeness identity for the second
  coded-caching delivery strategy.
* `Papers.«arxiv-2310.13298».ccActiveQuintuplesB`,
  `Papers.«arxiv-2310.13298».ccActiveQuintuplesB_eq_of_all_active`,
  `Papers.«arxiv-2310.13298».ccActiveQuintuplesB_eq_of_pos`,
  `Papers.«arxiv-2310.13298».ccTransmittedSubpacketsB`,
  `Papers.«arxiv-2310.13298».ccTotalTransmissionsB`,
  `Papers.«arxiv-2310.13298».ucTransmittedSubpacketsB`,
  `Papers.«arxiv-2310.13298».ucTotalTransmissionsB`: active quintuple count $N_M$ and subpacket and
  transmission counts $(J_M, T_M, J_U, T_U)$ for the second strategy.
* `Papers.«arxiv-2310.13298».achievableDoF`, `Papers.«arxiv-2310.13298».dofStrategyA`,
  `Papers.«arxiv-2310.13298».thm_dof_strategyA`, `Papers.«arxiv-2310.13298».thm_dof_strategyA_rat`,
  `Papers.«arxiv-2310.13298».dofStrategyB`, `Papers.«arxiv-2310.13298».thm_dof_strategyB`,
  `Papers.«arxiv-2310.13298».thm_dof_strategyB_rat`: closed-form achievable $\mathrm{DoF}$
  expressions and their derivations from $(J_M + J_U) / (T_M + T_U)$.
* `Papers.«arxiv-2310.13298».cor_dof_strategyA_all_cc`,
  `Papers.«arxiv-2310.13298».cor_dof_strategyB_all_cc`: simplified $\mathrm{DoF}$ expressions when
  all users are served during the coded-caching delivery step ($K_U = 0$).
* `Papers.«arxiv-2310.13298».rem_optimal_uniform_regime1`,
  `Papers.«arxiv-2310.13298».rem_optimal_uniform_regime2_int`,
  `Papers.«arxiv-2310.13298».rem_optimal_uniform_regime3_nonint`,
  `Papers.«arxiv-2310.13298».dof_loss_nonuniform_strategyA`: optimal $\mathrm{DoF}$ values
  $\alpha(P\gamma + 1)$ and $K\gamma + \alpha$ under uniform profile distributions and the
  non-uniform $\mathrm{DoF}$ loss formula $\alpha(1 - \eta_{\mathrm{avg}} / \hat{\eta})$.
* `Papers.«arxiv-2310.13298».rem_dof_max_subpackets_eq`,
  `Papers.«arxiv-2310.13298».rem_dof_max_at_eta1`: invariance of total transmitted subpackets
  $J_M + J_U = K \binom{P-1}{\bar{t}} \beta$ for $Q = \bar{t} + 1$ and strict optimality of the
  threshold $\hat{\eta} = \eta_1$ when $\eta_1 \le \alpha$.

## Source correspondence

* Appendix B, Lemma 1 (`\label{lemma: comb}`): `sum_choose_sub_eq_choose`,
  `sum_choose_sub_eq_choose_rat`.
* Appendix B-A (`\label{subsection: proof A}`, equations (20)–(25) `\label{eq: gpk def}`,
  `\label{eq: JM A apx}`, `\label{eq: TM}`, `\label{eq: JU A apx}`, `\label{eq: TU}`,
  `\label{eq: DoF KUn0}`, `\label{eq: DoF KU0}`): `strategyA_triples_per_user_eq`,
  `choose_pred_mul_nu2_eq`, `strategyA_subpackets_per_user_eq_missing`,
  `ccTransmittedSubpacketsA`, `ccTotalTransmissionsA`, `ucTransmittedSubpacketsA`,
  `ucTransmittedSubpacketsA_eq_rat`, `ucTotalTransmissionsA`.
* Appendix B-B (`\label{subsection: proof B}`, equations (26)–(33) `\label{eq: ser1}`,
  `\label{eq: ser2}`, `\label{eq: total service k}`, `\label{eq: JM strategy B}`,
  `\label{eq: TM B}`, `\label{eq: JU B}`, `\label{eq: TU B}`, `\label{eq: DoF Ku0 B}`):
  `strategyB_primary_quintuples_eq`, `strategyB_secondary_quintuples_eq`,
  `strategyB_total_quintuples_per_user_eq`, `strategyB_subpackets_per_user_eq_missing`,
  `ccActiveQuintuplesB`, `ccActiveQuintuplesB_eq_of_all_active`, `ccActiveQuintuplesB_eq_of_pos`,
  `ccTransmittedSubpacketsB`, `ccTotalTransmissionsB`, `ucTransmittedSubpacketsB`,
  `ucTransmittedSubpacketsB_eq_rat`, `ucTotalTransmissionsB`.
* Section V, Theorem 1 (`\label{thm: DoF}`, equations (14)–(17) `\label{eq: DoF def}`,
  `\label{eq: DoF thm}`, `\label{eq: DoF thm non-int}`, `\label{eq: NM def B}`):
  `achievableDoF`, `dofStrategyA`, `thm_dof_strategyA`, `thm_dof_strategyA_rat`, `dofStrategyB`,
  `thm_dof_strategyB`, `thm_dof_strategyB_rat`.
* Section V, Corollary 1: `cor_dof_strategyA_all_cc`, `cor_dof_strategyB_all_cc`.
* Section V, Remark 2 (`\label{rem: optimal}`), Appendix C
  (`\label{apx: proof DoF alphaleta uniform}`, equations (34)–(39)
  `\label{eq: DoF alpha l eta simp}`, `\label{eq: DoF alpha l eta final}`,
  `\label{eq: DoF alpha g eta uni}`, `\label{eq: NM uniform B}`), and non-uniform $\mathrm{DoF}$
  loss: `totalActiveUsers_of_uniform`, `rem_optimal_uniform_regime1`,
  `rem_optimal_uniform_regime2_int`, `rem_optimal_uniform_regime3_nonint`,
  `dof_loss_nonuniform_strategyA`.
* Section V, Remark 3 (`\label{rem: DoF max alphaleta}`) and Appendix D
  (`\label{apx: Proof DoF max alphaleta}`, equations (40)–(43)
  `\label{eq: ineq tx alpha g eta def2}`, `\label{eq: ineq tx alpha g eta def}`,
  `\label{eq: ineq tx alpha g eta simp}`, `\label{eq: subpacket rem}`):
  `rem_dof_max_subpackets_eq`, `rem_dof_max_at_eta1`.
* Section VII-A (`\label{sec: DoF num}`, Table II `\label{tab: DoF benchmarks}`, Table III
  `\label{tab: P}`, Table IV `\label{tab: P alpha small}`): `table2_benchmark_uniform_alpha8`,
  `table2_benchmark_uniform_alpha4`, `table3_large_antenna_benchmarks`,
  `table4_small_antenna_benchmarks`.
-/

@[expose] public section

namespace Papers.arxiv_2310_13298

/-! ### Combinatorial Identities for Profile Selection and Subpacket Counting -/

/-- Auxiliary telescoping binomial sum identity: for $2 \le Q$ and $1 \le p \le P$,
$\binom{P - p}{Q - 1} + \sum_{r=1}^{p-1} \binom{P - r - 1}{Q - 2} = \binom{P - 1}{Q - 1}$. -/
private lemma choose_add_sum_choose_sub_eq (P Q : ℕ) (hQ : 2 ≤ Q) :
    ∀ {p : ℕ}, 1 ≤ p → p ≤ P →
      (P - p).choose (Q - 1) + ∑ r ∈ Finset.Icc 1 (p - 1), (P - r - 1).choose (Q - 2) =
        (P - 1).choose (Q - 1) := by
  intro p hp1
  induction p, hp1 using Nat.le_induction with
  | base =>
    intro _
    simp
  | succ k hk1 ih =>
    intro hkP
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnotMem, ← add_assoc]
    have hstep :
        (P - (k + 1)).choose (Q - 1) + (P - k - 1).choose (Q - 2) = (P - k).choose (Q - 1) := by
      have hsub1 : P - k - 1 = P - (k + 1) := by omega
      have hsub2 : P - k = (P - (k + 1)) + 1 := by omega
      have hQsub : Q - 1 = (Q - 2) + 1 := by omega
      rw [hsub1, hsub2, hQsub, add_comm, Nat.choose_succ_succ']
    rw [hstep]
    exact ih (by omega)

/-- Hockey-stick binomial identity for profile subset enumeration: for $1 \le Q \le P$,
$\sum_{r=1}^{P - Q + 1} \binom{P - r}{Q - 1} = \binom{P}{Q}$. -/
theorem sum_choose_sub_eq_choose (P Q : ℕ) (hQ : 1 ≤ Q) (hQP : Q ≤ P) :
    (∑ r ∈ Finset.Icc 1 (P - Q + 1), (P - r).choose (Q - 1)) = P.choose Q := by
  have htel :=
    choose_add_sum_choose_sub_eq (P + 1) (Q + 1) (by omega)
      (p := P - Q + 2) (by omega) (by omega)
  have hfirst : ((P + 1) - (P - Q + 2)).choose ((Q + 1) - 1) = 0 := by
    have hsub : (P + 1) - (P - Q + 2) = Q - 1 := by omega
    rw [hsub, Nat.add_sub_cancel]
    exact Nat.choose_eq_zero_of_lt (by omega)
  have hlim : (P - Q + 2) - 1 = P - Q + 1 := by omega
  rw [hfirst, zero_add, hlim, Nat.add_sub_cancel, Nat.add_sub_cancel] at htel
  have hsum :
      (∑ r ∈ Finset.Icc 1 (P - Q + 1), (P - r).choose (Q - 1)) =
        ∑ r ∈ Finset.Icc 1 (P - Q + 1), ((P + 1) - r - 1).choose ((Q + 1) - 2) := by
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    have hr : (P + 1) - r - 1 = P - r := by omega
    have hq : (Q + 1) - 2 = Q - 1 := by omega
    rw [hr, hq]
  exact hsum.trans htel

/-- Rational-cast form of the hockey-stick identity
$\sum_{r=1}^{P - Q + 1} \binom{P - r}{Q - 1} = \binom{P}{Q}$ for $1 \le Q \le P$. -/
theorem sum_choose_sub_eq_choose_rat (P Q : ℕ) (hQ : 1 ≤ Q) (hQP : Q ≤ P) :
    (∑ r ∈ Finset.Icc 1 (P - Q + 1), ((P - r).choose (Q - 1) : ℚ)) = (P.choose Q : ℚ) := by
  exact_mod_cast sum_choose_sub_eq_choose P Q hQ hQP

/-! ### First Delivery Strategy: Subpacket and Transmission Counts -/

/-- Total number of transmission triples serving a user assigned to profile $p \in \{1, \dots, P\}$
under the first coded-caching delivery strategy:
$\beta \left(\binom{P - p}{Q - 1} + \sum_{r=1}^{p-1} \binom{P - r - 1}{Q - 2}\right) =
\beta \binom{P - 1}{Q - 1}$. -/
theorem strategyA_triples_per_user_eq (P Q p β : ℕ) (hQ : 2 ≤ Q) (hp1 : 1 ≤ p) (hpP : p ≤ P) :
    β * ((P - p).choose (Q - 1) + ∑ r ∈ Finset.Icc 1 (p - 1), (P - r - 1).choose (Q - 2)) =
      β * (P - 1).choose (Q - 1) := by
  rw [choose_add_sum_choose_sub_eq P Q hQ hp1 hpP]

/-- Combinatorial product identity relating the per-user received subpacket factor
$\binom{P - 1}{Q - 1} \nu_2$ to the uncached mini-file factor
$\binom{P - 1}{\bar{t}} \binom{P - \bar{t} - 1}{Q - \bar{t} - 1}$ for $\bar{t} + 1 \le Q$. -/
theorem choose_pred_mul_nu2_eq (P tBar Q : ℕ) (ht : tBar + 1 ≤ Q) :
    (P - 1).choose (Q - 1) * nu2 Q tBar =
      (P - 1).choose tBar * (P - tBar - 1).choose (Q - tBar - 1) := by
  rw [nu2_def]
  have hle : tBar ≤ Q - 1 := by omega
  have hsub : Q - tBar - 1 = (Q - 1) - tBar := by omega
  have hsubP : P - tBar - 1 = (P - 1) - tBar := by omega
  rw [hsub, hsubP, Nat.choose_symm hle, Nat.choose_mul hle]

/-- For $P > 0$ and $\bar{t} \le P$, the uncached mini-file count $\binom{P - 1}{\bar{t}}$ per file
satisfies $\binom{P - 1}{\bar{t}} = (1 - \gamma) \binom{P}{\bar{t}}$ over $\mathbb{Q}$, where
$\gamma = \bar{t} / P$. -/
theorem choose_pred_eq_one_sub_gamma_mul_choose (P tBar : ℕ) (hP : 0 < P) (htP : tBar ≤ P)
    (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) :
    ((P - 1).choose tBar : ℚ) = (1 - γ) * (P.choose tBar : ℚ) := by
  have h := uncached_card_eq_one_sub_gamma P tBar hP htP γ hγ ⟨0, hP⟩
  rwa [card_uncachedMiniFileIndices] at h

/-- Decoding completeness identity for the first coded-caching delivery strategy: the number of
subpackets $\beta \binom{P - 1}{Q - 1} \nu_2$ received by each coded-caching user equals the total
number $(1 - \gamma) \beta \binom{P}{\bar{t}} \binom{P - \bar{t} - 1}{Q - \bar{t} - 1}$ of uncached
subpackets of its requested file. -/
theorem strategyA_subpackets_per_user_eq_missing (P tBar Q β : ℕ) (hP : 0 < P)
    (ht : tBar + 1 ≤ Q) (hQP : Q ≤ P) (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) :
    (β * (P - 1).choose (Q - 1) * nu2 Q tBar : ℚ) =
      (1 - γ) * (β : ℚ) * (P.choose tBar : ℚ) *
        ((P - tBar - 1).choose (Q - tBar - 1) : ℚ) := by
  have hnat :
      β * (P - 1).choose (Q - 1) * nu2 Q tBar =
        β * ((P - 1).choose tBar * (P - tBar - 1).choose (Q - tBar - 1)) := by
    rw [mul_assoc, choose_pred_mul_nu2_eq P tBar Q ht]
  have hrat :
      (β * (P - 1).choose (Q - 1) * nu2 Q tBar : ℚ) =
        (β : ℚ) * ((P - 1).choose tBar : ℚ) *
          ((P - tBar - 1).choose (Q - tBar - 1) : ℚ) := by
    exact_mod_cast hnat.trans (mul_assoc _ _ _).symm
  rw [hrat, choose_pred_eq_one_sub_gamma_mul_choose P tBar hP (by omega) γ hγ]
  ring

/-- Total number of subpackets $J_M = K_M \beta \binom{P - 1}{Q - 1} \nu_2$ transmitted during the
coded-caching delivery step under the first transmission strategy. -/
def ccTransmittedSubpacketsA (P tBar Q β ηHat : ℕ) (η : ℕ → ℕ) : ℕ :=
  ccUsersCount P ηHat η * β * (P - 1).choose (Q - 1) * nu2 Q tBar

/-- Definitional unfolding of `ccTransmittedSubpacketsA`. -/
lemma ccTransmittedSubpacketsA_def (P tBar Q β ηHat : ℕ) (η : ℕ → ℕ) :
    ccTransmittedSubpacketsA P tBar Q β ηHat η =
      ccUsersCount P ηHat η * β * (P - 1).choose (Q - 1) * nu2 Q tBar := rfl

/-- Total number of transmissions
$T_M = \sum_{r=1}^{P - Q + 1} D(\delta_r) \binom{P - r}{Q - 1} \nu_2$ during the coded-caching
delivery step under the first transmission strategy. -/
def ccTotalTransmissionsA (P tBar Q β ηHat : ℕ) (η : ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 1 (P - Q + 1),
    activeWindowCountA β ηHat η r * (P - r).choose (Q - 1) * nu2 Q tBar

/-- Definitional unfolding of `ccTotalTransmissionsA`. -/
lemma ccTotalTransmissionsA_def (P tBar Q β ηHat : ℕ) (η : ℕ → ℕ) :
    ccTotalTransmissionsA P tBar Q β ηHat η =
      ∑ r ∈ Finset.Icc 1 (P - Q + 1),
        activeWindowCountA β ηHat η r * (P - r).choose (Q - 1) * nu2 Q tBar := rfl

/-- Total number of subpackets $J_U = K_U \binom{P - 1}{\bar{t}} \beta'$ transmitted during the
unicast delivery step when the first coded-caching strategy is employed, where
$\beta' = \beta \binom{P - \bar{t} - 1}{Q - \bar{t} - 1}$. -/
def ucTransmittedSubpacketsA (P tBar Q β ηHat : ℕ) (η : ℕ → ℕ) : ℕ :=
  ucUsersCount P ηHat η * (P - 1).choose tBar * subpacketsPerMiniFileA P tBar Q β

/-- Definitional unfolding of `ucTransmittedSubpacketsA`. -/
lemma ucTransmittedSubpacketsA_def (P tBar Q β ηHat : ℕ) (η : ℕ → ℕ) :
    ucTransmittedSubpacketsA P tBar Q β ηHat η =
      ucUsersCount P ηHat η * (P - 1).choose tBar * subpacketsPerMiniFileA P tBar Q β := rfl

/-- Over $\mathbb{Q}$, the unicast subpacket count `ucTransmittedSubpacketsA` equals
$K_U (1 - \gamma) \binom{P}{\bar{t}} \beta'$ for $\gamma = \bar{t} / P$. -/
theorem ucTransmittedSubpacketsA_eq_rat (P tBar Q β ηHat : ℕ) (η : ℕ → ℕ) (hP : 0 < P)
    (htP : tBar ≤ P) (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) :
    (ucTransmittedSubpacketsA P tBar Q β ηHat η : ℚ) =
      (ucUsersCount P ηHat η : ℚ) * (1 - γ) * (P.choose tBar : ℚ) *
        (subpacketsPerMiniFileA P tBar Q β : ℚ) := by
  simp only [ucTransmittedSubpacketsA, Nat.cast_mul,
    choose_pred_eq_one_sub_gamma_mul_choose P tBar hP htP γ hγ]
  ring

/-- Total number of transmissions
$T_U = \lceil J_U / \min(K_U, \alpha) \rceil$ during the unicast delivery step under the first
strategy (equal to $0$ when $K_U = 0$). -/
def ucTotalTransmissionsA (P tBar Q α β ηHat : ℕ) (η : ℕ → ℕ) : ℕ :=
  if ucUsersCount P ηHat η = 0 then 0
  else ceilDiv (ucTransmittedSubpacketsA P tBar Q β ηHat η) (min (ucUsersCount P ηHat η) α)

/-- Definitional unfolding of `ucTotalTransmissionsA`. -/
lemma ucTotalTransmissionsA_def (P tBar Q α β ηHat : ℕ) (η : ℕ → ℕ) :
    ucTotalTransmissionsA P tBar Q α β ηHat η =
      if ucUsersCount P ηHat η = 0 then 0
      else ceilDiv (ucTransmittedSubpacketsA P tBar Q β ηHat η)
        (min (ucUsersCount P ηHat η) α) := rfl

/-- When $K_U = 0$, no subpackets are transmitted during the unicast step under the first strategy.
-/
lemma ucTransmittedSubpacketsA_eq_zero_of_ucUsersCount_eq_zero {P tBar Q β ηHat : ℕ} {η : ℕ → ℕ}
    (h0 : ucUsersCount P ηHat η = 0) :
    ucTransmittedSubpacketsA P tBar Q β ηHat η = 0 := by
  simp [ucTransmittedSubpacketsA, h0]

/-- When $K_U = 0$, no transmissions occur during the unicast step under the first strategy. -/
lemma ucTotalTransmissionsA_eq_zero_of_ucUsersCount_eq_zero {P tBar Q α β ηHat : ℕ} {η : ℕ → ℕ}
    (h0 : ucUsersCount P ηHat η = 0) :
    ucTotalTransmissionsA P tBar Q α β ηHat η = 0 := by
  simp [ucTotalTransmissionsA, h0]

/-! ### Second Delivery Strategy: Subpacket and Transmission Counts -/

/-- Number of transmission quintuples $(r, c, l, m, s)$ with primary profile $r = p$ serving a user
assigned to profile $p$ under the second coded-caching delivery strategy:
$\sum_{c=1}^{P - Q + 1} \binom{P - c - 1}{Q - 2} \theta \nu_2 = \theta \nu_2 \binom{P - 1}{Q - 1}$
for $2 \le Q \le P$. -/
theorem strategyB_primary_quintuples_eq (P Q θ ν2 : ℕ) (hQ : 2 ≤ Q) (hQP : Q ≤ P) :
    (∑ c ∈ Finset.Icc 1 (P - Q + 1), (P - c - 1).choose (Q - 2) * θ * ν2) =
      θ * ν2 * (P - 1).choose (Q - 1) := by
  have hsum :
      (∑ c ∈ Finset.Icc 1 (P - Q + 1), (P - c - 1).choose (Q - 2) * θ * ν2) =
        (∑ c ∈ Finset.Icc 1 ((P - 1) - (Q - 1) + 1),
          ((P - 1) - c).choose ((Q - 1) - 1)) * (θ * ν2) := by
    have hlim : P - Q + 1 = (P - 1) - (Q - 1) + 1 := by omega
    rw [hlim, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    have hc : P - c - 1 = (P - 1) - c := by omega
    have hq : Q - 2 = (Q - 1) - 1 := by omega
    rw [hc, hq, mul_assoc]
  rw [hsum, sum_choose_sub_eq_choose (P - 1) (Q - 1) (by omega) (by omega), mul_comm]

/-- Number of transmission quintuples $(r, c, l, m, s)$ with primary profile $r \ne p$ serving a
user assigned to profile $p$ (as one of the $Q - 1$ full profiles) under the second coded-caching
delivery strategy:
$\sum_{r=1}^{P - 1} \sum_{c=1}^{P - Q + 1} \binom{P - c - 2}{Q - 3} \hat{\eta} \nu_2 =
\hat{\eta} \nu_2 (P - 1) \binom{P - 2}{Q - 2}$ for $3 \le Q \le P$. -/
theorem strategyB_secondary_quintuples_eq (P Q ηHat ν2 : ℕ) (hQ : 3 ≤ Q) (hQP : Q ≤ P) :
    (∑ _r ∈ Finset.Icc 1 (P - 1),
        ∑ c ∈ Finset.Icc 1 (P - Q + 1), (P - c - 2).choose (Q - 3) * ηHat * ν2) =
      ηHat * ν2 * (P - 1) * (P - 2).choose (Q - 2) := by
  have hinner :
      (∑ c ∈ Finset.Icc 1 (P - Q + 1), (P - c - 2).choose (Q - 3) * ηHat * ν2) =
        (P - 2).choose (Q - 2) * (ηHat * ν2) := by
    have hlim : P - Q + 1 = (P - 2) - (Q - 2) + 1 := by omega
    rw [hlim, ← sum_choose_sub_eq_choose (P - 2) (Q - 2) (by omega) (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    have hc : P - c - 2 = (P - 2) - c := by omega
    have hq : Q - 3 = (Q - 2) - 1 := by omega
    rw [hc, hq, mul_assoc]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, hinner]
  ring

/-- Total number of transmission quintuples serving each coded-caching user under the second
delivery strategy with $Q = \bar{t} + \lfloor \alpha / \hat{\eta} \rfloor + 1$:
$\theta \nu_2 \binom{P - 1}{Q - 1} + \hat{\eta} \nu_2 (P - 1) \binom{P - 2}{Q - 2} =
\binom{P - 1}{Q - 1} \nu_2 (\hat{\eta} \bar{t} + \alpha)$. -/
theorem strategyB_total_quintuples_per_user_eq (P tBar Q α ηHat : ℕ) (hP : 2 ≤ P)
    (hQ_eq : Q = tBar + α / ηHat + 1) (hQ2 : 2 ≤ Q) :
    thetaB α ηHat * nu2 Q tBar * (P - 1).choose (Q - 1) +
        ηHat * nu2 Q tBar * (P - 1) * (P - 2).choose (Q - 2) =
      (P - 1).choose (Q - 1) * nu2 Q tBar * (ηHat * tBar + α) := by
  have hbin : (P - 1) * (P - 2).choose (Q - 2) = (P - 1).choose (Q - 1) * (Q - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (P - 2) (Q - 2)
    have hPsub : P - 2 + 1 = P - 1 := by omega
    have hQsub : Q - 2 + 1 = Q - 1 := by omega
    rwa [hPsub, hQsub] at h1
  have hQ_sub : Q - 1 = tBar + α / ηHat := by omega
  have hα_decomp : thetaB α ηHat + ηHat * (Q - 1) = ηHat * tBar + α := by
    rw [hQ_sub, mul_add]
    have hdiv := etaHat_mul_div_add_thetaB α ηHat
    omega
  calc
    thetaB α ηHat * nu2 Q tBar * (P - 1).choose (Q - 1) +
        ηHat * nu2 Q tBar * (P - 1) * (P - 2).choose (Q - 2) =
      thetaB α ηHat * nu2 Q tBar * (P - 1).choose (Q - 1) +
        ηHat * nu2 Q tBar * ((P - 1) * (P - 2).choose (Q - 2)) := by ring
    _ = (P - 1).choose (Q - 1) * nu2 Q tBar * (thetaB α ηHat + ηHat * (Q - 1)) := by
      rw [hbin]
      ring
    _ = (P - 1).choose (Q - 1) * nu2 Q tBar * (ηHat * tBar + α) := by
      rw [hα_decomp]

/-- Decoding completeness identity for the second coded-caching delivery strategy: the total number
of subpackets $\binom{P - 1}{Q - 1} (\hat{\eta} \bar{t} + \alpha) \nu_2 \nu_1$ received by each
coded-caching user equals the total number
$(1 - \gamma) \binom{P}{\bar{t}} \binom{P - \bar{t} - 1}{Q - \bar{t} - 1}
(\hat{\eta} \bar{t} + \alpha) \nu_1$ of uncached subpackets of its requested file. -/
theorem strategyB_subpackets_per_user_eq_missing (P tBar Q α ηHat : ℕ) (hP : 0 < P)
    (ht : tBar + 1 ≤ Q) (hQP : Q ≤ P) (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) :
    ((P - 1).choose (Q - 1) * (ηHat * tBar + α) * nu2 Q tBar * nu1 Q tBar : ℚ) =
      (1 - γ) * (P.choose tBar : ℚ) * ((P - tBar - 1).choose (Q - tBar - 1) : ℚ) *
        (ηHat * tBar + α : ℚ) * (nu1 Q tBar : ℚ) := by
  have hnat :
      (P - 1).choose (Q - 1) * (ηHat * tBar + α) * nu2 Q tBar * nu1 Q tBar =
        (P - 1).choose tBar * (P - tBar - 1).choose (Q - tBar - 1) *
          (ηHat * tBar + α) * nu1 Q tBar := by
    calc
      (P - 1).choose (Q - 1) * (ηHat * tBar + α) * nu2 Q tBar * nu1 Q tBar =
        ((P - 1).choose (Q - 1) * nu2 Q tBar) * (ηHat * tBar + α) * nu1 Q tBar := by ring
      _ = (P - 1).choose tBar * (P - tBar - 1).choose (Q - tBar - 1) *
            (ηHat * tBar + α) * nu1 Q tBar := by
        rw [choose_pred_mul_nu2_eq P tBar Q ht]
  have hrat :
      ((P - 1).choose (Q - 1) * (ηHat * tBar + α) * nu2 Q tBar * nu1 Q tBar : ℚ) =
        ((P - 1).choose tBar : ℚ) * ((P - tBar - 1).choose (Q - tBar - 1) : ℚ) *
          (ηHat * tBar + α : ℚ) * (nu1 Q tBar : ℚ) := by
    exact_mod_cast hnat
  rw [hrat, choose_pred_eq_one_sub_gamma_mul_choose P tBar hP (by omega) γ hγ]

/-- Total number of active transmission quintuples
$N_M = \sum_{r=1}^P \sum_{c=1}^{P - Q + 1} \sum_{m=1}^{\hat{\eta}} \sum_{s=1}^{\nu_2}
\binom{P - c - 1}{Q - 2} I^+(r, c, m, s)$ under the second coded-caching delivery strategy. -/
def ccActiveQuintuplesB (P tBar Q ηHat : ℕ) (Iplus : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 1 P,
    ∑ c ∈ Finset.Icc 1 (P - Q + 1),
      ∑ m ∈ Finset.Icc 1 ηHat,
        ∑ s ∈ Finset.Icc 1 (nu2 Q tBar),
          (P - c - 1).choose (Q - 2) * Iplus r c m s

/-- Definitional unfolding of `ccActiveQuintuplesB`. -/
lemma ccActiveQuintuplesB_def (P tBar Q ηHat : ℕ) (Iplus : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ccActiveQuintuplesB P tBar Q ηHat Iplus =
      ∑ r ∈ Finset.Icc 1 P,
        ∑ c ∈ Finset.Icc 1 (P - Q + 1),
          ∑ m ∈ Finset.Icc 1 ηHat,
            ∑ s ∈ Finset.Icc 1 (nu2 Q tBar),
              (P - c - 1).choose (Q - 2) * Iplus r c m s := rfl

/-- When all transmission quintuples are active ($I^+(r, c, m, s) = 1$ on the index domain), the
active quintuple count simplifies to
$N_M = P \hat{\eta} \binom{P - 1}{Q - 1} \nu_2$ for $2 \le Q \le P$. -/
theorem ccActiveQuintuplesB_eq_of_all_active (P tBar Q ηHat : ℕ)
    (Iplus : ℕ → ℕ → ℕ → ℕ → ℕ) (hQ : 2 ≤ Q) (hQP : Q ≤ P)
    (hI : ∀ r ∈ Finset.Icc 1 P, ∀ c ∈ Finset.Icc 1 (P - Q + 1),
      ∀ m ∈ Finset.Icc 1 ηHat, ∀ s ∈ Finset.Icc 1 (nu2 Q tBar), Iplus r c m s = 1) :
    ccActiveQuintuplesB P tBar Q ηHat Iplus =
      P * ηHat * (P - 1).choose (Q - 1) * nu2 Q tBar := by
  simp only [ccActiveQuintuplesB]
  have hcongr :
      (∑ r ∈ Finset.Icc 1 P,
        ∑ c ∈ Finset.Icc 1 (P - Q + 1),
          ∑ m ∈ Finset.Icc 1 ηHat,
            ∑ s ∈ Finset.Icc 1 (nu2 Q tBar),
              (P - c - 1).choose (Q - 2) * Iplus r c m s) =
      ∑ _r ∈ Finset.Icc 1 P,
        ∑ c ∈ Finset.Icc 1 (P - Q + 1),
          (P - c - 1).choose (Q - 2) * ηHat * nu2 Q tBar := by
    refine Finset.sum_congr rfl (fun r hr ↦ ?_)
    refine Finset.sum_congr rfl (fun c hc ↦ ?_)
    have hm :
        (∑ m ∈ Finset.Icc 1 ηHat,
          ∑ s ∈ Finset.Icc 1 (nu2 Q tBar),
            (P - c - 1).choose (Q - 2) * Iplus r c m s) =
        ∑ _m ∈ Finset.Icc 1 ηHat,
          (P - c - 1).choose (Q - 2) * nu2 Q tBar := by
      refine Finset.sum_congr rfl (fun m hm ↦ ?_)
      have hs :
          (∑ s ∈ Finset.Icc 1 (nu2 Q tBar),
            (P - c - 1).choose (Q - 2) * Iplus r c m s) =
          ∑ _s ∈ Finset.Icc 1 (nu2 Q tBar), (P - c - 1).choose (Q - 2) := by
        refine Finset.sum_congr rfl (fun s hs ↦ ?_)
        rw [hI r hr c hc m hm s hs, mul_one]
      rw [hs, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_comm]
    rw [hm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
    ring
  rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul,
    strategyB_primary_quintuples_eq P Q ηHat (nu2 Q tBar) hQ hQP]
  ring

/-- When all caching profiles are non-empty ($\eta_p > 0$ for all $p \in [P]$) and $\hat{\eta} > 0$,
every transmission quintuple of the second strategy is active, so the active quintuple count
evaluates directly to $N_M = P \hat{\eta} \binom{P - 1}{Q - 1} \nu_2$ for $2 \le Q \le P$. -/
theorem ccActiveQuintuplesB_eq_of_pos {P tBar Q α ηHat : ℕ} {η : ℕ → ℕ}
    (hQ : 2 ≤ Q) (hQP : Q ≤ P)
    (hηHat : 0 < ηHat) (hη_pos : ∀ p ∈ Finset.Icc 1 P, 0 < η p) :
    ccActiveQuintuplesB P tBar Q ηHat (strategyBIPlus P α ηHat η) =
      P * ηHat * (P - 1).choose (Q - 1) * nu2 Q tBar := by
  refine ccActiveQuintuplesB_eq_of_all_active P tBar Q ηHat (strategyBIPlus P α ηHat η) hQ hQP ?_
  intro r hr c hc m _ s _
  have hc' : c ∈ Finset.Icc 1 (P - 1) := by
    rw [Finset.mem_Icc] at hc ⊢
    omega
  exact strategyBIPlus_eq_one_of_pos s hr hc' hηHat hη_pos

/-- Total number of subpackets
$J_M = K_M \binom{P - 1}{Q - 1} (\hat{\eta} \bar{t} + \alpha) \nu_2 \nu_1$ transmitted during the
coded-caching delivery step under the second transmission strategy. -/
def ccTransmittedSubpacketsB (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) : ℕ :=
  ccUsersCount P ηHat η * (P - 1).choose (Q - 1) * (ηHat * tBar + α) * nu2 Q tBar * nu1 Q tBar

/-- Definitional unfolding of `ccTransmittedSubpacketsB`. -/
lemma ccTransmittedSubpacketsB_def (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) :
    ccTransmittedSubpacketsB P tBar Q α ηHat η =
      ccUsersCount P ηHat η * (P - 1).choose (Q - 1) * (ηHat * tBar + α) *
        nu2 Q tBar * nu1 Q tBar := rfl

/-- Total number of transmissions $T_M = N_M \nu_1$ during the coded-caching delivery step under
the second transmission strategy. -/
def ccTotalTransmissionsB (P tBar Q ηHat : ℕ) (Iplus : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ccActiveQuintuplesB P tBar Q ηHat Iplus * nu1 Q tBar

/-- Definitional unfolding of `ccTotalTransmissionsB`. -/
lemma ccTotalTransmissionsB_def (P tBar Q ηHat : ℕ) (Iplus : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ccTotalTransmissionsB P tBar Q ηHat Iplus =
      ccActiveQuintuplesB P tBar Q ηHat Iplus * nu1 Q tBar := rfl

/-- Total number of subpackets $J_U = K_U \binom{P - 1}{\bar{t}} \alpha'$ transmitted during the
unicast delivery step when the second coded-caching strategy is employed, where
$\alpha' = (\hat{\eta} \bar{t} + \alpha) \binom{P - \bar{t} - 1}{Q - \bar{t} - 1} \nu_1$. -/
def ucTransmittedSubpacketsB (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) : ℕ :=
  ucUsersCount P ηHat η * (P - 1).choose tBar * subpacketsPerMiniFileB P tBar Q α ηHat

/-- Definitional unfolding of `ucTransmittedSubpacketsB`. -/
lemma ucTransmittedSubpacketsB_def (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) :
    ucTransmittedSubpacketsB P tBar Q α ηHat η =
      ucUsersCount P ηHat η * (P - 1).choose tBar * subpacketsPerMiniFileB P tBar Q α ηHat := rfl

/-- Over $\mathbb{Q}$, the unicast subpacket count `ucTransmittedSubpacketsB` equals
$K_U (1 - \gamma) \binom{P}{\bar{t}} \alpha'$ for $\gamma = \bar{t} / P$. -/
theorem ucTransmittedSubpacketsB_eq_rat (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) (hP : 0 < P)
    (htP : tBar ≤ P) (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) :
    (ucTransmittedSubpacketsB P tBar Q α ηHat η : ℚ) =
      (ucUsersCount P ηHat η : ℚ) * (1 - γ) * (P.choose tBar : ℚ) *
        (subpacketsPerMiniFileB P tBar Q α ηHat : ℚ) := by
  simp only [ucTransmittedSubpacketsB, Nat.cast_mul,
    choose_pred_eq_one_sub_gamma_mul_choose P tBar hP htP γ hγ]
  ring

/-- Total number of transmissions $T_U = N_U = \lceil J_U / \min(K_U, \alpha) \rceil$ during the
unicast delivery step under the second strategy (equal to $0$ when $K_U = 0$). -/
def ucTotalTransmissionsB (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) : ℕ :=
  if ucUsersCount P ηHat η = 0 then 0
  else ceilDiv (ucTransmittedSubpacketsB P tBar Q α ηHat η) (min (ucUsersCount P ηHat η) α)

/-- Definitional unfolding of `ucTotalTransmissionsB`. -/
lemma ucTotalTransmissionsB_def (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) :
    ucTotalTransmissionsB P tBar Q α ηHat η =
      if ucUsersCount P ηHat η = 0 then 0
      else ceilDiv (ucTransmittedSubpacketsB P tBar Q α ηHat η)
        (min (ucUsersCount P ηHat η) α) := rfl

/-- When $K_U = 0$, no subpackets are transmitted during the unicast step under the second strategy.
-/
lemma ucTransmittedSubpacketsB_eq_zero_of_ucUsersCount_eq_zero {P tBar Q α ηHat : ℕ} {η : ℕ → ℕ}
    (h0 : ucUsersCount P ηHat η = 0) :
    ucTransmittedSubpacketsB P tBar Q α ηHat η = 0 := by
  simp [ucTransmittedSubpacketsB, h0]

/-- When $K_U = 0$, no transmissions occur during the unicast step under the second strategy. -/
lemma ucTotalTransmissionsB_eq_zero_of_ucUsersCount_eq_zero {P tBar Q α ηHat : ℕ} {η : ℕ → ℕ}
    (h0 : ucUsersCount P ηHat η = 0) :
    ucTotalTransmissionsB P tBar Q α ηHat η = 0 := by
  simp [ucTotalTransmissionsB, h0]

/-! ### Closed-Form Degrees-of-Freedom Characterization -/

/-- Achievable degrees of freedom $\mathrm{DoF} = (J_M + J_U) / (T_M + T_U)$, defined as the ratio
of the total number of subpackets delivered across the coded-caching and unicast steps to the total
number of channel transmissions. -/
def achievableDoF (JM JU TM TU : ℕ) : ℚ :=
  ((JM : ℚ) + (JU : ℚ)) / ((TM : ℚ) + (TU : ℚ))

/-- Definitional unfolding of `achievableDoF`. -/
lemma achievableDoF_def (JM JU TM TU : ℕ) :
    achievableDoF JM JU TM TU = ((JM : ℚ) + (JU : ℚ)) / ((TM : ℚ) + (TU : ℚ)) := rfl

/-- Closed-form achievable $\mathrm{DoF}$ for a dynamic MISO network operating with the first
coded-caching delivery strategy, branching on whether $K_U = 0$ or $K_U \ne 0$. -/
def dofStrategyA (P tBar Q α β ηHat : ℕ) (η : ℕ → ℕ) : ℚ :=
  if ucUsersCount P ηHat η = 0 then
    (totalActiveUsers P η * (P - 1).choose (Q - 1) * β : ℚ) /
      (∑ r ∈ Finset.Icc 1 (P - Q + 1),
        (activeWindowCountA β ηHat η r * (P - r).choose (Q - 1) : ℚ))
  else
    ((ccUsersCount P ηHat η * (P - 1).choose (Q - 1) * β * nu2 Q tBar : ℚ) +
        (ucTransmittedSubpacketsA P tBar Q β ηHat η : ℚ)) /
      ((∑ r ∈ Finset.Icc 1 (P - Q + 1),
          (activeWindowCountA β ηHat η r * (P - r).choose (Q - 1) * nu2 Q tBar : ℚ)) +
        (ucTotalTransmissionsA P tBar Q α β ηHat η : ℚ))

/-- Definitional unfolding of `dofStrategyA`. -/
lemma dofStrategyA_def (P tBar Q α β ηHat : ℕ) (η : ℕ → ℕ) :
    dofStrategyA P tBar Q α β ηHat η =
      if ucUsersCount P ηHat η = 0 then
        (totalActiveUsers P η * (P - 1).choose (Q - 1) * β : ℚ) /
          (∑ r ∈ Finset.Icc 1 (P - Q + 1),
            (activeWindowCountA β ηHat η r * (P - r).choose (Q - 1) : ℚ))
      else
        ((ccUsersCount P ηHat η * (P - 1).choose (Q - 1) * β * nu2 Q tBar : ℚ) +
            (ucTransmittedSubpacketsA P tBar Q β ηHat η : ℚ)) /
          ((∑ r ∈ Finset.Icc 1 (P - Q + 1),
              (activeWindowCountA β ηHat η r * (P - r).choose (Q - 1) * nu2 Q tBar : ℚ)) +
            (ucTotalTransmissionsA P tBar Q α β ηHat η : ℚ)) := rfl

/-- The ratio $(J_M + J_U) / (T_M + T_U)$ of total transmitted subpackets to total transmissions
under the first delivery strategy equals the closed-form expression `dofStrategyA` whenever
$\bar{t} + 1 \le Q$. -/
theorem thm_dof_strategyA (P tBar Q α β ηHat : ℕ) (η : ℕ → ℕ) (ht : tBar + 1 ≤ Q) :
    achievableDoF (ccTransmittedSubpacketsA P tBar Q β ηHat η)
        (ucTransmittedSubpacketsA P tBar Q β ηHat η)
        (ccTotalTransmissionsA P tBar Q β ηHat η)
        (ucTotalTransmissionsA P tBar Q α β ηHat η) =
      dofStrategyA P tBar Q α β ηHat η := by
  by_cases h0 : ucUsersCount P ηHat η = 0
  · have hJU := ucTransmittedSubpacketsA_eq_zero_of_ucUsersCount_eq_zero (P := P)
      (tBar := tBar) (Q := Q) (β := β) h0
    have hTU := ucTotalTransmissionsA_eq_zero_of_ucUsersCount_eq_zero (P := P)
      (tBar := tBar) (Q := Q) (α := α) (β := β) h0
    have hKM := ccUsersCount_eq_totalActiveUsers_of_ucUsersCount_eq_zero h0
    have hnu2_pos : 0 < nu2 Q tBar := by
      rw [nu2_def]
      exact Nat.choose_pos (by omega)
    have hnu2_ne : (nu2 Q tBar : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnu2_pos)
    simp only [achievableDoF, dofStrategyA, ite_eq_left h0, hJU, hTU, Nat.cast_zero, add_zero,
      ccTransmittedSubpacketsA, ccTotalTransmissionsA, hKM]
    have hnum :
        ((totalActiveUsers P η * β * (P - 1).choose (Q - 1) * nu2 Q tBar : ℕ) : ℚ) =
          (totalActiveUsers P η * (P - 1).choose (Q - 1) * β : ℚ) * (nu2 Q tBar : ℚ) := by
      push_cast
      ring
    have hden :
        ((∑ r ∈ Finset.Icc 1 (P - Q + 1),
            activeWindowCountA β ηHat η r * (P - r).choose (Q - 1) * nu2 Q tBar : ℕ) : ℚ) =
          (∑ r ∈ Finset.Icc 1 (P - Q + 1),
            (activeWindowCountA β ηHat η r * (P - r).choose (Q - 1) : ℚ)) *
            (nu2 Q tBar : ℚ) := by
      rw [← Finset.sum_mul]
      push_cast
      rfl
    rw [hnum, hden, mul_div_mul_right _ _ hnu2_ne]
  · simp only [achievableDoF, dofStrategyA, ite_eq_right h0, ccTransmittedSubpacketsA,
      ccTotalTransmissionsA]
    push_cast
    congr 2
    ring

/-- Rational-$\gamma$ closed form of the achievable $\mathrm{DoF}$ for the first delivery strategy,
expressing $J_U = K_U (1 - \gamma) \binom{P}{\bar{t}} \beta'$ directly in terms of
$\gamma = \bar{t} / P$. -/
theorem thm_dof_strategyA_rat (P tBar Q α β ηHat : ℕ) (η : ℕ → ℕ)
    (hP : 0 < P) (ht : tBar + 1 ≤ Q) (htP : tBar ≤ P) (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) :
    achievableDoF (ccTransmittedSubpacketsA P tBar Q β ηHat η)
        (ucTransmittedSubpacketsA P tBar Q β ηHat η)
        (ccTotalTransmissionsA P tBar Q β ηHat η)
        (ucTotalTransmissionsA P tBar Q α β ηHat η) =
      if ucUsersCount P ηHat η = 0 then
        (totalActiveUsers P η * (P - 1).choose (Q - 1) * β : ℚ) /
          (∑ r ∈ Finset.Icc 1 (P - Q + 1),
            (activeWindowCountA β ηHat η r * (P - r).choose (Q - 1) : ℚ))
      else
        ((ccUsersCount P ηHat η * (P - 1).choose (Q - 1) * β * nu2 Q tBar : ℚ) +
            (ucUsersCount P ηHat η : ℚ) * (1 - γ) * (P.choose tBar : ℚ) *
              (subpacketsPerMiniFileA P tBar Q β : ℚ)) /
          ((∑ r ∈ Finset.Icc 1 (P - Q + 1),
              (activeWindowCountA β ηHat η r * (P - r).choose (Q - 1) * nu2 Q tBar : ℚ)) +
            (ucTotalTransmissionsA P tBar Q α β ηHat η : ℚ)) := by
  rw [thm_dof_strategyA P tBar Q α β ηHat η ht, dofStrategyA_def,
    ucTransmittedSubpacketsA_eq_rat P tBar Q β ηHat η hP htP γ hγ]

/-- Closed-form achievable $\mathrm{DoF}$ for a dynamic MISO network operating with the second
coded-caching delivery strategy, branching on whether $K_U = 0$ or $K_U \ne 0$. -/
def dofStrategyB (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) : ℚ :=
  if ucUsersCount P ηHat η = 0 then
    (totalActiveUsers P η * (P - 1).choose (Q - 1) * (ηHat * tBar + α) * nu2 Q tBar : ℚ) /
      (ccActiveQuintuplesB P tBar Q ηHat (strategyBIPlus P α ηHat η) : ℚ)
  else
    ((ccUsersCount P ηHat η * (P - 1).choose (Q - 1) * (ηHat * tBar + α) *
          nu2 Q tBar * nu1 Q tBar : ℚ) +
        (ucTransmittedSubpacketsB P tBar Q α ηHat η : ℚ)) /
      ((ccActiveQuintuplesB P tBar Q ηHat (strategyBIPlus P α ηHat η) * nu1 Q tBar : ℚ) +
        (ucTotalTransmissionsB P tBar Q α ηHat η : ℚ))

/-- Definitional unfolding of `dofStrategyB`. -/
lemma dofStrategyB_def (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) :
    dofStrategyB P tBar Q α ηHat η =
      if ucUsersCount P ηHat η = 0 then
        (totalActiveUsers P η * (P - 1).choose (Q - 1) * (ηHat * tBar + α) * nu2 Q tBar : ℚ) /
          (ccActiveQuintuplesB P tBar Q ηHat (strategyBIPlus P α ηHat η) : ℚ)
      else
        ((ccUsersCount P ηHat η * (P - 1).choose (Q - 1) * (ηHat * tBar + α) *
              nu2 Q tBar * nu1 Q tBar : ℚ) +
            (ucTransmittedSubpacketsB P tBar Q α ηHat η : ℚ)) /
          ((ccActiveQuintuplesB P tBar Q ηHat (strategyBIPlus P α ηHat η) * nu1 Q tBar : ℚ) +
            (ucTotalTransmissionsB P tBar Q α ηHat η : ℚ)) := rfl

/-- The ratio $(J_M + J_U) / (T_M + T_U)$ of total transmitted subpackets to total transmissions
under the second delivery strategy equals the closed-form expression `dofStrategyB` whenever
$\bar{t} + 2 \le Q$. -/
theorem thm_dof_strategyB (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) (ht : tBar + 2 ≤ Q) :
    achievableDoF (ccTransmittedSubpacketsB P tBar Q α ηHat η)
        (ucTransmittedSubpacketsB P tBar Q α ηHat η)
        (ccTotalTransmissionsB P tBar Q ηHat (strategyBIPlus P α ηHat η))
        (ucTotalTransmissionsB P tBar Q α ηHat η) =
      dofStrategyB P tBar Q α ηHat η := by
  by_cases h0 : ucUsersCount P ηHat η = 0
  · have hJU := ucTransmittedSubpacketsB_eq_zero_of_ucUsersCount_eq_zero (P := P)
      (tBar := tBar) (Q := Q) (α := α) h0
    have hTU := ucTotalTransmissionsB_eq_zero_of_ucUsersCount_eq_zero (P := P)
      (tBar := tBar) (Q := Q) (α := α) h0
    have hKM := ccUsersCount_eq_totalActiveUsers_of_ucUsersCount_eq_zero h0
    have hnu1_pos : 0 < nu1 Q tBar := by
      rw [nu1_def]
      exact Nat.choose_pos (by omega)
    have hnu1_ne : (nu1 Q tBar : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnu1_pos)
    simp only [achievableDoF, dofStrategyB, ite_eq_left h0, hJU, hTU, Nat.cast_zero, add_zero,
      ccTransmittedSubpacketsB, ccTotalTransmissionsB, hKM]
    push_cast
    exact mul_div_mul_right _ _ hnu1_ne
  · simp only [achievableDoF, dofStrategyB, ite_eq_right h0, ccTransmittedSubpacketsB,
      ccTotalTransmissionsB]
    push_cast
    rfl

/-- Rational-$\gamma$ closed form of the achievable $\mathrm{DoF}$ for the second delivery strategy,
expressing $J_U = K_U (1 - \gamma) \binom{P}{\bar{t}} \alpha'$ directly in terms of
$\gamma = \bar{t} / P$. -/
theorem thm_dof_strategyB_rat (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ)
    (hP : 0 < P) (ht : tBar + 2 ≤ Q) (htP : tBar ≤ P) (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) :
    achievableDoF (ccTransmittedSubpacketsB P tBar Q α ηHat η)
        (ucTransmittedSubpacketsB P tBar Q α ηHat η)
        (ccTotalTransmissionsB P tBar Q ηHat (strategyBIPlus P α ηHat η))
        (ucTotalTransmissionsB P tBar Q α ηHat η) =
      if ucUsersCount P ηHat η = 0 then
        (totalActiveUsers P η * (P - 1).choose (Q - 1) * (ηHat * tBar + α) * nu2 Q tBar : ℚ) /
          (ccActiveQuintuplesB P tBar Q ηHat (strategyBIPlus P α ηHat η) : ℚ)
      else
        ((ccUsersCount P ηHat η * (P - 1).choose (Q - 1) * (ηHat * tBar + α) *
              nu2 Q tBar * nu1 Q tBar : ℚ) +
            (ucUsersCount P ηHat η : ℚ) * (1 - γ) * (P.choose tBar : ℚ) *
              (subpacketsPerMiniFileB P tBar Q α ηHat : ℚ)) /
          ((ccActiveQuintuplesB P tBar Q ηHat (strategyBIPlus P α ηHat η) * nu1 Q tBar : ℚ) +
            (ucTotalTransmissionsB P tBar Q α ηHat η : ℚ)) := by
  rw [thm_dof_strategyB P tBar Q α ηHat η ht, dofStrategyB_def,
    ucTransmittedSubpacketsB_eq_rat P tBar Q α ηHat η hP htP γ hγ]

/-! ### Full Coded-Caching Regime, Uniform Optimality, and Threshold Selection -/

/-- When $\beta = \hat{\eta} > 0$ and profile $r$ has length $0 < \eta_r \le \hat{\eta}$, its active
window count $D(\delta_r)$ under the first strategy equals $\hat{\eta}$. -/
private lemma activeWindowCountA_eq_etaHat_of_pos_le {ηHat : ℕ} {η : ℕ → ℕ} {r : ℕ}
    (hη_pos : 0 < η r) (hη_le : η r ≤ ηHat) :
    activeWindowCountA ηHat ηHat η r = ηHat := by
  have hcc : ccProfileLength ηHat η r = η r := min_eq_right hη_le
  have hcc_pos : 0 < ccProfileLength ηHat η r := by omega
  rw [activeWindowCountA_eq_windowCountA_of_pos hcc_pos, windowCountA_def, hcc]
  exact max_eq_left hη_le

/-- When all caching profiles are non-empty ($0 < \eta_p \le \hat{\eta}$ for all $p \in [P]$), so
that all users are served during the coded-caching delivery step ($K_U = 0$), and the system
operates with the first strategy using $\beta = \hat{\eta} > 0$ and $1 \le Q \le P$, the achievable
$\mathrm{DoF}$ simplifies to $K Q / P$. -/
theorem cor_dof_strategyA_all_cc (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) (hP : 0 < P)
    (hQ1 : 1 ≤ Q) (hQP : Q ≤ P) (hη_pos : ∀ p ∈ Finset.Icc 1 P, 0 < η p)
    (hη_le : ∀ p ∈ Finset.Icc 1 P, η p ≤ ηHat) (hηHat_pos : 0 < ηHat) :
    dofStrategyA P tBar Q α ηHat ηHat η = (totalActiveUsers P η * Q : ℚ) / P := by
  have hUC : ucUsersCount P ηHat η = 0 := (ucUsersCount_eq_zero_iff P ηHat η).mpr hη_le
  rw [dofStrategyA, ite_eq_left hUC]
  have hden :
      (∑ r ∈ Finset.Icc 1 (P - Q + 1),
        (activeWindowCountA ηHat ηHat η r * (P - r).choose (Q - 1) : ℚ)) =
      (ηHat : ℚ) * (P.choose Q : ℚ) := by
    have hcongr :
        (∑ r ∈ Finset.Icc 1 (P - Q + 1),
          (activeWindowCountA ηHat ηHat η r * (P - r).choose (Q - 1) : ℚ)) =
        ∑ r ∈ Finset.Icc 1 (P - Q + 1), (ηHat : ℚ) * ((P - r).choose (Q - 1) : ℚ) := by
      refine Finset.sum_congr rfl (fun r hr ↦ ?_)
      rw [Finset.mem_Icc] at hr
      have hrP : r ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨hr.1, by omega⟩
      rw [activeWindowCountA_eq_etaHat_of_pos_le (hη_pos r hrP) (hη_le r hrP)]
    rw [hcongr, ← Finset.mul_sum, sum_choose_sub_eq_choose_rat P Q hQ1 hQP]
  rw [hden]
  have hbin : P * (P - 1).choose (Q - 1) = P.choose Q * Q := by
    have h1 := Nat.add_one_mul_choose_eq (P - 1) (Q - 1)
    rwa [Nat.sub_add_cancel hP, Nat.sub_add_cancel hQ1] at h1
  have hbinQ : (P : ℚ) * ((P - 1).choose (Q - 1) : ℚ) = (P.choose Q : ℚ) * (Q : ℚ) := by
    exact_mod_cast hbin
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP)
  have hηHat_ne : (ηHat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hηHat_pos)
  have hchoose_ne : (P.choose Q : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hQP))
  rw [div_eq_div_iff (mul_ne_zero hηHat_ne hchoose_ne) hP_ne]
  calc
    (totalActiveUsers P η : ℚ) * ((P - 1).choose (Q - 1) : ℚ) * (ηHat : ℚ) * (P : ℚ) =
      (totalActiveUsers P η : ℚ) * (ηHat : ℚ) * ((P : ℚ) * ((P - 1).choose (Q - 1) : ℚ)) := by
      ring
    _ = (totalActiveUsers P η : ℚ) * (ηHat : ℚ) * ((P.choose Q : ℚ) * (Q : ℚ)) := by
      rw [hbinQ]
    _ = (totalActiveUsers P η : ℚ) * (Q : ℚ) * ((ηHat : ℚ) * (P.choose Q : ℚ)) := by
      ring

/-- When all caching profiles are non-empty ($0 < \eta_p \le \hat{\eta}$ for all $p \in [P]$, so
$K_U = 0$ and all transmission quintuples are active), the achievable $\mathrm{DoF}$ under the
second strategy simplifies to $K (\hat{\eta} \bar{t} + \alpha) / (P \hat{\eta})$. -/
theorem cor_dof_strategyB_all_cc (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ)
    (hP : 0 < P) (hQ2 : 2 ≤ Q) (hQP : Q ≤ P)
    (htd : tBar + 1 ≤ Q) (hη_pos : ∀ p ∈ Finset.Icc 1 P, 0 < η p)
    (hη_le : ∀ p ∈ Finset.Icc 1 P, η p ≤ ηHat) (hηHat_pos : 0 < ηHat) :
    dofStrategyB P tBar Q α ηHat η =
      (totalActiveUsers P η * (ηHat * tBar + α) : ℚ) / (P * ηHat) := by
  have hUC : ucUsersCount P ηHat η = 0 := (ucUsersCount_eq_zero_iff P ηHat η).mpr hη_le
  rw [dofStrategyB, ite_eq_left hUC,
    ccActiveQuintuplesB_eq_of_pos hQ2 hQP hηHat_pos hη_pos]
  have hchoose_pos : 0 < (P - 1).choose (Q - 1) := Nat.choose_pos (by omega)
  have hnu2_pos : 0 < nu2 Q tBar := by
    rw [nu2_def]
    exact Nat.choose_pos (by omega)
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP)
  have hηHat_ne : (ηHat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hηHat_pos)
  have hchoose_ne : ((P - 1).choose (Q - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hchoose_pos)
  have hnu2_ne : (nu2 Q tBar : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnu2_pos)
  push_cast
  have hden_ne :
      (P : ℚ) * (ηHat : ℚ) * ((P - 1).choose (Q - 1) : ℚ) * (nu2 Q tBar : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hP_ne hηHat_ne) hchoose_ne) hnu2_ne
  rw [div_eq_div_iff hden_ne (mul_ne_zero hP_ne hηHat_ne)]
  ring

/-- When users are uniformly distributed across all $P$ caching profiles ($\eta_p = \hat{\eta}$ for
all $p \in [P]$), the total number of active users equals $K = P \hat{\eta}$. -/
theorem totalActiveUsers_of_uniform {P ηHat : ℕ} {η : ℕ → ℕ}
    (hunif : ∀ p ∈ Finset.Icc 1 P, η p = ηHat) :
    totalActiveUsers P η = P * ηHat := by
  rw [totalActiveUsers_def, Finset.sum_congr rfl hunif, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, smul_eq_mul]

/-- Optimality of the first coded-caching strategy under a uniform profile distribution
($\eta_p = \hat{\eta}$ for all $p \in [P]$) in the small-multiplexing regime $\alpha \le \hat{\eta}$
with $\beta = \alpha$ and $Q = \bar{t} + 1$: the achievable $\mathrm{DoF}$ equals
$\alpha (P \gamma + 1)$ where $\gamma = \bar{t} / P$. -/
theorem rem_optimal_uniform_regime1 (P tBar α ηHat : ℕ) (η : ℕ → ℕ) (hP : 0 < P)
    (hηHat : 0 < ηHat) (hα_le : α ≤ ηHat) (htP : tBar + 1 ≤ P)
    (hunif : ∀ p ∈ Finset.Icc 1 P, η p = ηHat) (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) :
    dofStrategyA P tBar (tBar + 1) α α ηHat η = (α : ℚ) * ((P : ℚ) * γ + 1) := by
  have hη_le : ∀ p ∈ Finset.Icc 1 P, η p ≤ ηHat := fun p hp ↦ le_of_eq (hunif p hp)
  have hUC : ucUsersCount P ηHat η = 0 := (ucUsersCount_eq_zero_iff P ηHat η).mpr hη_le
  have hK : totalActiveUsers P η = P * ηHat := totalActiveUsers_of_uniform hunif
  rw [dofStrategyA, ite_eq_left hUC, hK]
  have hden :
      (∑ r ∈ Finset.Icc 1 (P - (tBar + 1) + 1),
        (activeWindowCountA α ηHat η r * (P - r).choose ((tBar + 1) - 1) : ℚ)) =
      (ηHat : ℚ) * (P.choose (tBar + 1) : ℚ) := by
    have hcongr :
        (∑ r ∈ Finset.Icc 1 (P - (tBar + 1) + 1),
          (activeWindowCountA α ηHat η r * (P - r).choose ((tBar + 1) - 1) : ℚ)) =
        ∑ r ∈ Finset.Icc 1 (P - (tBar + 1) + 1),
          (ηHat : ℚ) * ((P - r).choose ((tBar + 1) - 1) : ℚ) := by
      refine Finset.sum_congr rfl (fun r hr ↦ ?_)
      rw [Finset.mem_Icc] at hr
      have hrP : r ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨hr.1, by omega⟩
      have hcc : ccProfileLength ηHat η r = ηHat := by
        rw [ccProfileLength_def, hunif r hrP, min_self]
      have hact : activeWindowCountA α ηHat η r = ηHat := by
        rw [activeWindowCountA_def, hcc, ite_eq_right (Nat.ne_of_gt hηHat), windowCountA_def, hcc,
          max_eq_right hα_le]
      rw [hact]
    rw [hcongr, ← Finset.mul_sum,
      sum_choose_sub_eq_choose_rat P (tBar + 1) (by omega) htP]
  rw [hden, Nat.add_sub_cancel]
  have hbin : P * (P - 1).choose tBar = P.choose (tBar + 1) * (tBar + 1) := by
    have h1 := Nat.add_one_mul_choose_eq (P - 1) tBar
    rwa [Nat.sub_add_cancel hP] at h1
  have hbinQ :
      (P : ℚ) * ((P - 1).choose tBar : ℚ) =
        (P.choose (tBar + 1) : ℚ) * ((tBar : ℚ) + 1) := by
    exact_mod_cast hbin
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP)
  have hηHat_ne : (ηHat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hηHat)
  have hchoose_ne : (P.choose (tBar + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos htP))
  subst hγ
  rw [mul_div_cancel₀ _ hP_ne, div_eq_iff (mul_ne_zero hηHat_ne hchoose_ne)]
  push_cast
  calc
    (P : ℚ) * (ηHat : ℚ) * ((P - 1).choose tBar : ℚ) * (α : ℚ) =
      (α : ℚ) * (ηHat : ℚ) * ((P : ℚ) * ((P - 1).choose tBar : ℚ)) := by ring
    _ = (α : ℚ) * (ηHat : ℚ) * ((P.choose (tBar + 1) : ℚ) * ((tBar : ℚ) + 1)) := by
      rw [hbinQ]
    _ = (α : ℚ) * ((tBar : ℚ) + 1) * ((ηHat : ℚ) * (P.choose (tBar + 1) : ℚ)) := by
      ring

/-- Optimality of the first coded-caching strategy under a uniform profile distribution
($\eta_p = \hat{\eta}$ for all $p \in [P]$) in the large-multiplexing regime with integer ratio
$\alpha / \hat{\eta}$ ($\hat{\eta} \mid \alpha$), $\beta = \hat{\eta}$, and
$Q = \bar{t} + \alpha / \hat{\eta}$: the achievable $\mathrm{DoF}$ equals $K \gamma + \alpha$. -/
theorem rem_optimal_uniform_regime2_int (P tBar α ηHat : ℕ) (η : ℕ → ℕ) (hP : 0 < P)
    (hηHat : 0 < ηHat) (hdvd : ηHat ∣ α) (hα : 0 < α) (hQP : tBar + α / ηHat ≤ P)
    (hunif : ∀ p ∈ Finset.Icc 1 P, η p = ηHat) (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) :
    dofStrategyA P tBar (tBar + α / ηHat) α ηHat ηHat η =
      (totalActiveUsers P η : ℚ) * γ + α := by
  have hQ1 : 1 ≤ tBar + α / ηHat := by
    have hdiv_pos : 0 < α / ηHat := Nat.div_pos (Nat.le_of_dvd hα hdvd) hηHat
    omega
  have hη_pos : ∀ p ∈ Finset.Icc 1 P, 0 < η p := fun p hp ↦ by rw [hunif p hp]; exact hηHat
  have hη_le : ∀ p ∈ Finset.Icc 1 P, η p ≤ ηHat := fun p hp ↦ le_of_eq (hunif p hp)
  rw [cor_dof_strategyA_all_cc P tBar (tBar + α / ηHat) α ηHat η hP hQ1 hQP hη_pos hη_le hηHat]
  have hK : totalActiveUsers P η = P * ηHat := totalActiveUsers_of_uniform hunif
  have hmul : ηHat * (α / ηHat) = α := Nat.mul_div_cancel' hdvd
  have hmulQ : (ηHat : ℚ) * ((α / ηHat : ℕ) : ℚ) = (α : ℚ) := by exact_mod_cast hmul
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP)
  subst hγ
  rw [hK]
  push_cast
  rw [div_eq_iff hP_ne]
  have hcancel :
      (P : ℚ) * (ηHat : ℚ) * ((tBar : ℚ) / (P : ℚ)) * (P : ℚ) =
        (P : ℚ) * (ηHat : ℚ) * (tBar : ℚ) := by
    rw [mul_assoc ((P : ℚ) * (ηHat : ℚ)), div_mul_cancel₀ _ hP_ne]
  calc
    (P : ℚ) * (ηHat : ℚ) * ((tBar : ℚ) + ((α / ηHat : ℕ) : ℚ)) =
      (P : ℚ) * (ηHat : ℚ) * (tBar : ℚ) +
        (P : ℚ) * ((ηHat : ℚ) * ((α / ηHat : ℕ) : ℚ)) := by ring
    _ = (P : ℚ) * (ηHat : ℚ) * (tBar : ℚ) + (P : ℚ) * (α : ℚ) := by rw [hmulQ]
    _ = ((P : ℚ) * (ηHat : ℚ) * ((tBar : ℚ) / (P : ℚ)) + (α : ℚ)) * (P : ℚ) := by
      linarith

/-- Optimality of the second coded-caching strategy under a uniform profile distribution
($\eta_p = \hat{\eta}$ for all $p \in [P]$) in the large-multiplexing regime with non-integer ratio
$\alpha / \hat{\eta}$: the achievable $\mathrm{DoF}$ equals $K \gamma + \alpha$. -/
theorem rem_optimal_uniform_regime3_nonint (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ)
    (hP : 0 < P) (hηHat : 0 < ηHat) (hQ2 : 2 ≤ Q)
    (hQP : Q ≤ P) (htd : tBar + 1 ≤ Q) (hunif : ∀ p ∈ Finset.Icc 1 P, η p = ηHat)
    (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) :
    dofStrategyB P tBar Q α ηHat η = (totalActiveUsers P η : ℚ) * γ + α := by
  have hη_pos : ∀ p ∈ Finset.Icc 1 P, 0 < η p := fun p hp ↦ by rw [hunif p hp]; exact hηHat
  have hη_le : ∀ p ∈ Finset.Icc 1 P, η p ≤ ηHat := fun p hp ↦ le_of_eq (hunif p hp)
  rw [cor_dof_strategyB_all_cc P tBar Q α ηHat η hP hQ2 hQP htd hη_pos hη_le hηHat]
  have hK : totalActiveUsers P η = P * ηHat := totalActiveUsers_of_uniform hunif
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP)
  have hηHat_ne : (ηHat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hηHat)
  subst hγ
  rw [hK]
  push_cast
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hP_ne hηHat_ne)]
  calc
    (ηHat : ℚ) * (tBar : ℚ) + (α : ℚ) =
      (P : ℚ) * (ηHat : ℚ) * ((tBar : ℚ) / (P : ℚ)) + (α : ℚ) := by
      rw [mul_comm (P : ℚ) (ηHat : ℚ), mul_assoc, mul_div_cancel₀ _ hP_ne]

/-- Exact $\mathrm{DoF}$ loss due to non-uniform user distribution when all users are served via the
first coded-caching strategy with $\beta = \hat{\eta}$ and $Q = \bar{t} + \alpha / \hat{\eta}$
(where $\hat{\eta} \mid \alpha$ and $0 < \eta_p \le \hat{\eta}$ for all $p \in [P]$):
$(K \gamma + \alpha) - \mathrm{DoF} = \alpha (1 - \eta_{\mathrm{avg}} / \hat{\eta})$, where
$\eta_{\mathrm{avg}} = K / P$. -/
theorem dof_loss_nonuniform_strategyA (P tBar α ηHat : ℕ) (η : ℕ → ℕ) (hP : 0 < P)
    (hηHat : 0 < ηHat) (hdvd : ηHat ∣ α) (hα : 0 < α) (hQP : tBar + α / ηHat ≤ P)
    (hη_pos : ∀ p ∈ Finset.Icc 1 P, 0 < η p) (hη_le : ∀ p ∈ Finset.Icc 1 P, η p ≤ ηHat)
    (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) :
    ((totalActiveUsers P η : ℚ) * γ + α) -
        dofStrategyA P tBar (tBar + α / ηHat) α ηHat ηHat η =
      (α : ℚ) * (1 - ((totalActiveUsers P η : ℚ) / P) / ηHat) := by
  have hQ1 : 1 ≤ tBar + α / ηHat := by
    have hdiv_pos : 0 < α / ηHat := Nat.div_pos (Nat.le_of_dvd hα hdvd) hηHat
    omega
  rw [cor_dof_strategyA_all_cc P tBar (tBar + α / ηHat) α ηHat η hP hQ1 hQP hη_pos hη_le hηHat]
  have hmul : ηHat * (α / ηHat) = α := Nat.mul_div_cancel' hdvd
  have hmulQ : (ηHat : ℚ) * ((α / ηHat : ℕ) : ℚ) = (α : ℚ) := by exact_mod_cast hmul
  have hηHat_ne : (ηHat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hηHat)
  have hdivQ : ((α / ηHat : ℕ) : ℚ) = (α : ℚ) / (ηHat : ℚ) := by
    rw [eq_div_iff hηHat_ne, mul_comm, hmulQ]
  subst hγ
  push_cast
  rw [hdivQ]
  ring

/-- For $Q = \bar{t} + 1$, the sum $J_M + J_U$ of coded-caching and unicast subpackets transmitted
under the first strategy equals $K \binom{P - 1}{\bar{t}} \beta$, independently of the delivery
threshold $\hat{\eta}$. -/
theorem rem_dof_max_subpackets_eq (P tBar β ηHat : ℕ) (η : ℕ → ℕ) :
    ccTransmittedSubpacketsA P tBar (tBar + 1) β ηHat η +
        ucTransmittedSubpacketsA P tBar (tBar + 1) β ηHat η =
      totalActiveUsers P η * (P - 1).choose tBar * β := by
  have hnu2 : nu2 (tBar + 1) tBar = 1 := by
    simp [nu2_def]
  have hsubA : subpacketsPerMiniFileA P tBar (tBar + 1) β = β := by
    simp [subpacketsPerMiniFileA_def]
  simp only [ccTransmittedSubpacketsA, ucTransmittedSubpacketsA, Nat.add_sub_cancel, hnu2, hsubA,
    mul_one]
  calc
    ccUsersCount P ηHat η * β * (P - 1).choose tBar +
        ucUsersCount P ηHat η * (P - 1).choose tBar * β =
      (ccUsersCount P ηHat η + ucUsersCount P ηHat η) * (P - 1).choose tBar * β := by ring
    _ = totalActiveUsers P η * (P - 1).choose tBar * β := by
      rw [ccUsersCount_add_ucUsersCount]

/-- Normalized active window count identity: when $\beta = \hat{\eta} \ge 1$, the ratio
$D(\delta_r) / \hat{\eta}$ over $\mathbb{Q}$ equals $0$ if $\eta_r = 0$ and $1$ if $\eta_r > 0$. -/
private lemma activeWindowCountA_div_self_eq {ηHat : ℕ} (hηHat : 1 ≤ ηHat) (η : ℕ → ℕ) (r : ℕ) :
    (activeWindowCountA ηHat ηHat η r : ℚ) / (ηHat : ℚ) =
      if η r = 0 then 0 else 1 := by
  have hηHat_ne : (ηHat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hr0 : η r = 0
  · have hcc : ccProfileLength ηHat η r = 0 := by simp [ccProfileLength_def, hr0]
    simp [activeWindowCountA_def, hcc, hr0]
  · have hcc_pos : 0 < ccProfileLength ηHat η r := by
      simp only [ccProfileLength_def, lt_min_iff]
      omega
    have hcc_le : ccProfileLength ηHat η r ≤ ηHat := by
      rw [ccProfileLength_def]
      exact min_le_left ηHat (η r)
    have hact : activeWindowCountA ηHat ηHat η r = ηHat := by
      rw [activeWindowCountA_eq_windowCountA_of_pos hcc_pos, windowCountA_def, max_eq_left hcc_le]
    rw [ite_eq_right hr0, hact, div_self hηHat_ne]

/-- Strict optimality of choosing the delivery threshold $\hat{\eta} = \eta_1 = \max_p \eta_p$ for
non-uniform profile distributions when $Q = \bar{t} + 1$ and $\eta_1 \le \alpha$: for any threshold
$1 \le \hat{\eta} < \eta_1$, the achievable $\mathrm{DoF}$ at $(\beta = \hat{\eta}, \hat{\eta})$ is
strictly smaller than the achievable $\mathrm{DoF}$ at $(\beta = \eta_1, \eta_1)$. -/
theorem rem_dof_max_at_eta1 (P tBar α ηHat : ℕ) (η : ℕ → ℕ) (htP : tBar + 1 ≤ P)
    (hη_antitone : ∀ ⦃p q : ℕ⦄, p ∈ Finset.Icc 1 P → q ∈ Finset.Icc 1 P → p ≤ q → η q ≤ η p)
    (hηHat_pos : 1 ≤ ηHat) (hηHat_lt : ηHat < η 1) (hη1_le_α : η 1 ≤ α) :
    dofStrategyA P tBar (tBar + 1) α ηHat ηHat η <
      dofStrategyA P tBar (tBar + 1) α (η 1) (η 1) η := by
  have hP1 : 1 ≤ P := by omega
  have h1_memP : 1 ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨le_rfl, hP1⟩
  have hη1_pos : 1 ≤ η 1 := by omega
  have hα_pos : 0 < α := lt_of_lt_of_le (by omega : 0 < η 1) hη1_le_α
  have hUC_pos : 0 < ucUsersCount P ηHat η := ucUsersCount_pos_of_lt_first hP1 hηHat_lt
  have hUC_ne : ucUsersCount P ηHat η ≠ 0 := Nat.ne_of_gt hUC_pos
  have hη_le_η1 : ∀ p ∈ Finset.Icc 1 P, η p ≤ η 1 :=
    fun p hp ↦ hη_antitone h1_memP hp (Finset.mem_Icc.mp hp).1
  have hUC_η1 : ucUsersCount P (η 1) η = 0 :=
    (ucUsersCount_eq_zero_iff P (η 1) η).mpr hη_le_η1
  have hnu2 : nu2 (tBar + 1) tBar = 1 := by simp [nu2_def]
  have hK_pos : 0 < totalActiveUsers P η := by
    rw [totalActiveUsers_def]
    exact lt_of_lt_of_le (by omega : 0 < η 1)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1_memP)
  have hchoose_pos : 0 < (P - 1).choose tBar := Nat.choose_pos (by omega)
  have hnum_base_pos : 0 < (totalActiveUsers P η * (P - 1).choose tBar : ℚ) := by
    exact_mod_cast Nat.mul_pos hK_pos hchoose_pos
  -- Express the LHS numerator using `rem_dof_max_subpackets_eq`
  have hnum_lhs :
      ((ccUsersCount P ηHat η * (P - 1).choose ((tBar + 1) - 1) * ηHat *
          nu2 (tBar + 1) tBar : ℚ) +
        (ucTransmittedSubpacketsA P tBar (tBar + 1) ηHat ηHat η : ℚ)) =
      (totalActiveUsers P η * (P - 1).choose tBar : ℚ) * (ηHat : ℚ) := by
    have hsum := rem_dof_max_subpackets_eq P tBar ηHat ηHat η
    have hcc :
        ccUsersCount P ηHat η * (P - 1).choose ((tBar + 1) - 1) * ηHat * nu2 (tBar + 1) tBar =
          ccTransmittedSubpacketsA P tBar (tBar + 1) ηHat ηHat η := by
      simp only [ccTransmittedSubpacketsA, Nat.add_sub_cancel]
      ring
    exact_mod_cast (congrArg (· + ucTransmittedSubpacketsA P tBar (tBar + 1) ηHat ηHat η) hcc).trans
      hsum
  -- Show the normalized coded-caching transmission sum is identical for `ηHat` and `η 1`
  let S : ℚ :=
    ∑ r ∈ Finset.Icc 1 (P - (tBar + 1) + 1),
      (if η r = 0 then (0 : ℚ) else 1) * ((P - r).choose tBar : ℚ)
  have hS_pos : 0 < S := by
    dsimp only [S]
    have h1_mem : 1 ∈ Finset.Icc 1 (P - (tBar + 1) + 1) :=
      Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h1_term :
        0 < (if η 1 = 0 then (0 : ℚ) else 1) * ((P - 1).choose tBar : ℚ) := by
      rw [ite_eq_right (by omega : η 1 ≠ 0), one_mul]
      exact_mod_cast hchoose_pos
    have hle :
        (if η 1 = 0 then (0 : ℚ) else 1) * ((P - 1).choose tBar : ℚ) ≤
          ∑ r ∈ Finset.Icc 1 (P - (tBar + 1) + 1),
            (if η r = 0 then (0 : ℚ) else 1) * ((P - r).choose tBar : ℚ) :=
      Finset.single_le_sum
        (f := fun r ↦ (if η r = 0 then (0 : ℚ) else 1) * ((P - r).choose tBar : ℚ))
        (fun r _ ↦ by positivity) h1_mem
    exact lt_of_lt_of_le h1_term hle
  have hden_ηHat :
      (∑ r ∈ Finset.Icc 1 (P - (tBar + 1) + 1),
        (activeWindowCountA ηHat ηHat η r * (P - r).choose ((tBar + 1) - 1) *
          nu2 (tBar + 1) tBar : ℚ)) =
      S * (ηHat : ℚ) := by
    have hηHat_ne : (ηHat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hnu2, Nat.add_sub_cancel]
    simp only [S, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    have hdiv := activeWindowCountA_div_self_eq hηHat_pos η r
    have hact :
        (activeWindowCountA ηHat ηHat η r : ℚ) =
          (if η r = 0 then 0 else 1) * (ηHat : ℚ) :=
      (div_eq_iff hηHat_ne).mp hdiv
    rw [hact]
    ring
  have hden_η1 :
      (∑ r ∈ Finset.Icc 1 (P - (tBar + 1) + 1),
        (activeWindowCountA (η 1) (η 1) η r * (P - r).choose ((tBar + 1) - 1) : ℚ)) =
      S * (η 1 : ℚ) := by
    have hη1_ne : (η 1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.add_sub_cancel]
    simp only [S, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    have hdiv := activeWindowCountA_div_self_eq hη1_pos η r
    have hact :
        (activeWindowCountA (η 1) (η 1) η r : ℚ) =
          (if η r = 0 then 0 else 1) * (η 1 : ℚ) :=
      (div_eq_iff hη1_ne).mp hdiv
    rw [hact]
    ring
  -- Show the unicast transmission count `TU` is strictly positive for `ηHat < η 1`
  have hTU_pos : 0 < ucTotalTransmissionsA P tBar (tBar + 1) α ηHat ηHat η := by
    rw [ucTotalTransmissionsA, ite_eq_right hUC_ne, ceilDiv_def]
    have hmin_pos : 0 < min (ucUsersCount P ηHat η) α := lt_min hUC_pos hα_pos
    have hsubA : subpacketsPerMiniFileA P tBar (tBar + 1) ηHat = ηHat := by
      simp [subpacketsPerMiniFileA_def]
    have hJU_pos : 0 < ucTransmittedSubpacketsA P tBar (tBar + 1) ηHat ηHat η := by
      rw [ucTransmittedSubpacketsA, hsubA]
      exact Nat.mul_pos (Nat.mul_pos hUC_pos hchoose_pos) (by omega)
    exact Nat.div_pos (by omega) hmin_pos
  have hTU_posQ : 0 < (ucTotalTransmissionsA P tBar (tBar + 1) α ηHat ηHat η : ℚ) := by
    exact_mod_cast hTU_pos
  have hηHat_posQ : 0 < (ηHat : ℚ) := by exact_mod_cast (by omega : 0 < ηHat)
  have hη1_posQ : 0 < (η 1 : ℚ) := by exact_mod_cast (by omega : 0 < η 1)
  have hη1_ne : (η 1 : ℚ) ≠ 0 := ne_of_gt hη1_posQ
  -- Compare the two DoF expressions
  rw [dofStrategyA, ite_eq_right hUC_ne, hnum_lhs, hden_ηHat, dofStrategyA, ite_eq_left hUC_η1,
    hden_η1]
  rw [Nat.add_sub_cancel, mul_div_mul_right _ _ hη1_ne]
  rw [div_lt_div_iff₀ (by positivity) hS_pos]
  nlinarith

/-! ### Numerical DoF and Complexity Benchmarks -/

/-- Uniform 5-profile profile length vector $\eta = (6, 6, 6, 6, 6)$ with $K = 30$ total active
users. -/
def benchmarkUniformEta5 : ℕ → ℕ :=
  fun _ ↦ 6

/-- Definitional unfolding of `benchmarkUniformEta5`. -/
lemma benchmarkUniformEta5_def (p : ℕ) : benchmarkUniformEta5 p = 6 := rfl

/-- Non-uniform 5-profile profile length vector $\eta = (9, 8, 6, 5, 2)$ with $K = 30$ total active
users and standard deviation $\sigma \approx 2.45$. -/
def benchmarkNonUniformEta5 : ℕ → ℕ
  | 1 => 9
  | 2 => 8
  | 3 => 6
  | 4 => 5
  | 5 => 2
  | _ => 0

/-- Definitional unfolding of `benchmarkNonUniformEta5`. -/
lemma benchmarkNonUniformEta5_def (p : ℕ) :
    benchmarkNonUniformEta5 p =
      match p with
      | 1 => 9
      | 2 => 8
      | 3 => 6
      | 4 => 5
      | 5 => 2
      | _ => 0 := rfl

/-- Helper evaluating `dofStrategyA` from concrete natural-number subpacket and transmission counts.
-/
private lemma dofStrategyA_eq_of_counts {P tBar Q α β ηHat jm ju tm tu : ℕ} {η : ℕ → ℕ}
    (ht : tBar + 1 ≤ Q)
    (hJM : ccTransmittedSubpacketsA P tBar Q β ηHat η = jm)
    (hJU : ucTransmittedSubpacketsA P tBar Q β ηHat η = ju)
    (hTM : ccTotalTransmissionsA P tBar Q β ηHat η = tm)
    (hTU : ucTotalTransmissionsA P tBar Q α β ηHat η = tu) :
    dofStrategyA P tBar Q α β ηHat η = ((jm : ℚ) + (ju : ℚ)) / ((tm : ℚ) + (tu : ℚ)) := by
  rw [← thm_dof_strategyA P tBar Q α β ηHat η ht, achievableDoF, hJM, hJU, hTM, hTU]

/-- Helper evaluating `dofStrategyB` from concrete natural-number subpacket and transmission counts.
-/
private lemma dofStrategyB_eq_of_counts {P tBar Q α ηHat jm ju tm tu : ℕ} {η : ℕ → ℕ}
    (ht : tBar + 2 ≤ Q)
    (hJM : ccTransmittedSubpacketsB P tBar Q α ηHat η = jm)
    (hJU : ucTransmittedSubpacketsB P tBar Q α ηHat η = ju)
    (hTM : ccTotalTransmissionsB P tBar Q ηHat (strategyBIPlus P α ηHat η) = tm)
    (hTU : ucTotalTransmissionsB P tBar Q α ηHat η = tu) :
    dofStrategyB P tBar Q α ηHat η = ((jm : ℚ) + (ju : ℚ)) / ((tm : ℚ) + (tu : ℚ)) := by
  rw [← thm_dof_strategyB P tBar Q α ηHat η ht, achievableDoF, hJM, hJU, hTM, hTU]

/-- Verification of the benchmark configurations for $K = 30, P = 5, \bar{t} = 1, \gamma = 1 / 5$:
for uniform user distribution $(6, 6, 6, 6, 6)$ with $\alpha = 8, \hat{\eta} = 6, Q = 3$, the
second strategy achieves the optimal $\mathrm{DoF} = 14$; for non-uniform user distribution
$(9, 8, 6, 5, 2)$ with $\alpha = 8, \beta = 8, \hat{\eta} = 9, Q = 2$, the first strategy achieves
$\mathrm{DoF} = 80 / 7 \approx 11.43$. -/
theorem table2_benchmark_uniform_alpha8 :
    totalActiveUsers 5 benchmarkUniformEta5 = 30 ∧
      dofStrategyB 5 1 3 8 6 benchmarkUniformEta5 = 14 ∧
      totalActiveUsers 5 benchmarkNonUniformEta5 = 30 ∧
      dofStrategyA 5 1 2 8 8 9 benchmarkNonUniformEta5 = 80 / 7 := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · have hTM : ccTotalTransmissionsB 5 1 3 6 (strategyBIPlus 5 8 6 benchmarkUniformEta5) = 360 := by
      rw [ccTotalTransmissionsB_def, ccActiveQuintuplesB_eq_of_pos (by decide)
        (by decide) (by decide) (fun _ _ ↦ by simp [benchmarkUniformEta5])]
      decide
    rw [dofStrategyB_eq_of_counts (jm := 5040) (ju := 0) (tm := 360) (tu := 0)
      (by decide) (by decide) (by decide) hTM (by decide)]
    norm_num
  · rw [dofStrategyA_eq_of_counts (jm := 960) (ju := 0) (tm := 84) (tu := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num

/-- Verification of the small-multiplexing benchmark configurations for
$K = 30, P = 5, \bar{t} = 1, \gamma = 1 / 5, \alpha = 4$: for uniform user distribution
$(6, 6, 6, 6, 6)$ with $\hat{\eta} = 6, \beta = 4, Q = 2$, the first strategy achieves the optimal
$\mathrm{DoF} = 8$; for non-uniform user distribution $(9, 8, 6, 5, 2)$ with
$\hat{\eta} = 9, \beta = 4, Q = 2$, the first strategy achieves
$\mathrm{DoF} = 480 / 77 \approx 6.23$. -/
theorem table2_benchmark_uniform_alpha4 :
    dofStrategyA 5 1 2 4 4 6 benchmarkUniformEta5 = 8 ∧
      dofStrategyA 5 1 2 4 4 9 benchmarkNonUniformEta5 = 480 / 77 := by
  refine ⟨?_, ?_⟩
  · rw [dofStrategyA_eq_of_counts (jm := 480) (ju := 0) (tm := 60) (tu := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [dofStrategyA_eq_of_counts (jm := 480) (ju := 0) (tm := 77) (tu := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num

/-- Verification of the large-antenna array complexity and $\mathrm{DoF}$ benchmarks for
$K = 30, \gamma = 1 / 5, \alpha = 9$ under uniform profile association:
(1) $P = 5, \bar{t} = 1, \hat{\eta} = 6$ with the first strategy ($Q = 2$) yields
$\mathrm{DoF} = 12$, subpacketization $\binom{5}{1} \beta' = 30$, and $T_M = 60$ transmissions;
(2) $P = 5, \bar{t} = 1, \hat{\eta} = 6$ with the second strategy ($Q = 3$) yields
$\mathrm{DoF} = 15$, subpacketization $\binom{5}{1} \alpha' = 225$, and $T_M = 360$ transmissions;
(3) $P = 10, \bar{t} = 2, \hat{\eta} = 3$ with the first strategy ($Q = 5$) yields
$\mathrm{DoF} = 15$, subpacketization $\binom{10}{2} \beta' = 2835$, and $T_M = 4536$
transmissions. -/
theorem table3_large_antenna_benchmarks :
    dofStrategyA 5 1 2 9 6 6 (fun _ ↦ 6) = 12 ∧
      (5 : ℕ).choose 1 * subpacketsPerMiniFileA 5 1 2 6 = 30 ∧
      ccTotalTransmissionsA 5 1 2 6 6 (fun _ ↦ 6) = 60 ∧
      dofStrategyB 5 1 3 9 6 (fun _ ↦ 6) = 15 ∧
      (5 : ℕ).choose 1 * subpacketsPerMiniFileB 5 1 3 9 6 = 225 ∧
      ccTotalTransmissionsB 5 1 3 6 (strategyBIPlus 5 9 6 (fun _ ↦ 6)) = 360 ∧
      dofStrategyA 10 2 5 9 3 3 (fun _ ↦ 3) = 15 ∧
      (10 : ℕ).choose 2 * subpacketsPerMiniFileA 10 2 5 3 = 2835 ∧
      ccTotalTransmissionsA 10 2 5 3 3 (fun _ ↦ 3) = 4536 := by
  have hTM3 :
      ccTotalTransmissionsB 5 1 3 6 (strategyBIPlus 5 9 6 (fun _ ↦ 6)) = 360 := by
    rw [ccTotalTransmissionsB_def, ccActiveQuintuplesB_eq_of_pos (by decide)
      (by decide) (by decide) (fun _ _ ↦ by decide)]
    decide
  refine ⟨?_, by decide, by decide, ?_, by decide, hTM3, ?_, by decide, by decide⟩
  · rw [dofStrategyA_eq_of_counts (jm := 720) (ju := 0) (tm := 60) (tu := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [dofStrategyB_eq_of_counts (jm := 5400) (ju := 0) (tm := 360) (tu := 0)
      (by decide) (by decide) (by decide) hTM3 (by decide)]
    norm_num
  · rw [dofStrategyA_eq_of_counts (jm := 68040) (ju := 0) (tm := 4536) (tu := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num

/-- Verification of the small-antenna array complexity and $\mathrm{DoF}$ benchmarks for
$K = 30, \gamma = 1 / 5, \alpha = 2$ under uniform profile association:
(1) $P = 5, \bar{t} = 1, \hat{\eta} = 6, \beta = 2, Q = 2$ yields $\mathrm{DoF} = 4$,
subpacketization $10$, and $T_M = 60$ transmissions;
(2) $P = 10, \bar{t} = 2, \hat{\eta} = 3, \beta = 2, Q = 3$ yields $\mathrm{DoF} = 6$,
subpacketization $90$, and $T_M = 360$ transmissions;
(3) $P = 15, \bar{t} = 3, \hat{\eta} = 2, \beta = 2, Q = 4$ yields $\mathrm{DoF} = 8$,
subpacketization $910$, and $T_M = 2730$ transmissions. -/
theorem table4_small_antenna_benchmarks :
    dofStrategyA 5 1 2 2 2 6 (fun _ ↦ 6) = 4 ∧
      (5 : ℕ).choose 1 * subpacketsPerMiniFileA 5 1 2 2 = 10 ∧
      ccTotalTransmissionsA 5 1 2 2 6 (fun _ ↦ 6) = 60 ∧
      dofStrategyA 10 2 3 2 2 3 (fun _ ↦ 3) = 6 ∧
      (10 : ℕ).choose 2 * subpacketsPerMiniFileA 10 2 3 2 = 90 ∧
      ccTotalTransmissionsA 10 2 3 2 3 (fun _ ↦ 3) = 360 ∧
      dofStrategyA 15 3 4 2 2 2 (fun _ ↦ 2) = 8 ∧
      (15 : ℕ).choose 3 * subpacketsPerMiniFileA 15 3 4 2 = 910 ∧
      ccTotalTransmissionsA 15 3 4 2 2 (fun _ ↦ 2) = 2730 := by
  refine ⟨?_, by decide, by decide, ?_, by decide, by decide, ?_, by decide, by decide⟩
  · rw [dofStrategyA_eq_of_counts (jm := 240) (ju := 0) (tm := 60) (tu := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [dofStrategyA_eq_of_counts (jm := 2160) (ju := 0) (tm := 360) (tu := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [dofStrategyA_eq_of_counts (jm := 21840) (ju := 0) (tm := 2730) (tu := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num

end Papers.arxiv_2310_13298

end
