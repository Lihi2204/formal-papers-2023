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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2310_13298.DoFAnalysis

/-!
# Beamforming Design, Delivery-Time Equivalence, and Symmetric Rate Analysis

This module formalizes the SIC-free transmission enumeration set, physical-layer SINR and user
rates, delivery-time vs. weighted-rate max-min equivalence, SINR target reformulation, and
per-transmission and symmetric rate monotonicity properties under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2310.13298».transmissionSetA`,
  `Papers.«arxiv-2310.13298».card_transmissionSetA_eq_ccTotalTransmissionsA`,
  `Papers.«arxiv-2310.13298».card_transmissionSetA_eq_of_pos`: SIC-free transmission set $\Pi$
  and exact cardinality $N_{\mathrm{A}} = T_M$.
* `Papers.«arxiv-2310.13298».sinr`, `Papers.«arxiv-2310.13298».sinr_antitone_interferers`,
  `Papers.«arxiv-2310.13298».sinr_zf_eq`, `Papers.«arxiv-2310.13298».sinr_smul_invariant`,
  `Papers.«arxiv-2310.13298».userRate`, `Papers.«arxiv-2310.13298».userRate_ge_iff_rpow`:
  post-cancellation SINR $\Gamma_k$, rate $R_k = \log_2(1 + \Gamma_k)$, and monotonicity.
* `Papers.«arxiv-2310.13298».totalFileSubpacketsA`, `Papers.«arxiv-2310.13298».deliveryTime`,
  `Papers.«arxiv-2310.13298».totalBeamformerPower`, `Papers.«arxiv-2310.13298».minWeightedRate`,
  `Papers.«arxiv-2310.13298».maxDeliveryTime`,
  `Papers.«arxiv-2310.13298».maxDeliveryTime_eq_inv_minWeightedRate`,
  `Papers.«arxiv-2310.13298».minimax_deliveryTime_iff_maximin_rate`,
  `Papers.«arxiv-2310.13298».sinrTarget`,
  `Papers.«arxiv-2310.13298».minWeightedRate_ge_iff_sinr_ge_target`: subpacket factor $\mu_k$,
  delivery time $T_k = (\mu_k R_k)^{-1}$, max-min equivalence, and SINR targets $\omega_k$.
* `Papers.«arxiv-2310.13298».transmissionRate`, `Papers.«arxiv-2310.13298».symmetricRate`,
  `Papers.«arxiv-2310.13298».symmetricRate_mono`,
  `Papers.«arxiv-2310.13298».symmetricRate_eq_div_of_const`,
  `Papers.«arxiv-2310.13298».symmetricRate_le_of_interferers_subset`: per-transmission rate
  $R_n^{\mathrm{A}}$ and symmetric rate $R_{\mathrm{sym}}$ under interference reduction.

## Source correspondence

* Section VI (lines 605–611): `transmissionSetA`, `mem_transmissionSetA`,
  `card_transmissionSetA_eq_ccTotalTransmissionsA`, `card_transmissionSetA_eq_of_pos`.
* Section VI, eq. (18) (`\label{eq: gammaj def}`): `sinr`, `userRate`, and their properties.
* Section VI, eq. (19) (`\label{eq: opt prob rate def}`), lines 625–645: `totalFileSubpacketsA`,
  `deliveryTime`, `totalBeamformerPower`, `minWeightedRate`, `maxDeliveryTime`,
  `maxDeliveryTime_eq_inv_minWeightedRate`, `minimax_deliveryTime_iff_maximin_rate`, `sinrTarget`,
  `minWeightedRate_ge_iff_sinr_ge_target`.
* Section VI, eq. (21) (`\label{eq: Rsym def}`), lines 648–655: `transmissionRate`,
  `symmetricRate`, and monotonicity under cache-aided interference reduction.
-/

@[expose] public section

namespace Papers.arxiv_2310_13298

/-! ### SIC-Free Transmission Enumeration Set -/

/-- Set $\Pi$ of SIC-free coded-caching transmissions $((r, c, l), d)$ under the first delivery
strategy, ranging over primary profile $r \in [P - Q + 1]$, active window
$c \in [D(\delta_r)]$, secondary profile subset $l \in [\binom{P - r}{Q - 1}]$, and
sub-transmission index $d \in [\nu_2]$. -/
def transmissionSetA (P tBar Q β ηHat : ℕ) (η : ℕ → ℕ) : Finset ((ℕ × ℕ × ℕ) × ℕ) :=
  (Finset.Icc 1 (P - Q + 1)).biUnion fun r ↦
    ((({r} : Finset ℕ) ×ˢ Finset.Icc 1 (activeWindowCountA β ηHat η r) ×ˢ
      Finset.Icc 1 ((P - r).choose (Q - 1))) ×ˢ Finset.Icc 1 (nu2 Q tBar))

/-- Definitional unfolding of `transmissionSetA`. -/
lemma transmissionSetA_def (P tBar Q β ηHat : ℕ) (η : ℕ → ℕ) :
    transmissionSetA P tBar Q β ηHat η =
      (Finset.Icc 1 (P - Q + 1)).biUnion fun r ↦
        ((({r} : Finset ℕ) ×ˢ Finset.Icc 1 (activeWindowCountA β ηHat η r) ×ˢ
          Finset.Icc 1 ((P - r).choose (Q - 1))) ×ˢ Finset.Icc 1 (nu2 Q tBar)) := rfl

/-- Membership characterization for `transmissionSetA`. -/
@[simp]
lemma mem_transmissionSetA {P tBar Q β ηHat : ℕ} {η : ℕ → ℕ} {x : (ℕ × ℕ × ℕ) × ℕ} :
    x ∈ transmissionSetA P tBar Q β ηHat η ↔
      x.1.1 ∈ Finset.Icc 1 (P - Q + 1) ∧
        x.1.2.1 ∈ Finset.Icc 1 (activeWindowCountA β ηHat η x.1.1) ∧
        x.1.2.2 ∈ Finset.Icc 1 ((P - x.1.1).choose (Q - 1)) ∧
        x.2 ∈ Finset.Icc 1 (nu2 Q tBar) := by
  simp only [transmissionSetA, Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨r, hr, ⟨⟨rfl, hc, hl⟩, hd⟩⟩
    exact ⟨hr, hc, hl, hd⟩
  · rintro ⟨hr, hc, hl, hd⟩
    exact ⟨x.1.1, hr, ⟨⟨rfl, hc, hl⟩, hd⟩⟩

/-- The cardinality $|\Pi|$ of the SIC-free transmission set equals the total coded-caching
transmission count $T_M$ under the first delivery strategy. -/
theorem card_transmissionSetA_eq_ccTotalTransmissionsA (P tBar Q β ηHat : ℕ) (η : ℕ → ℕ) :
    (transmissionSetA P tBar Q β ηHat η).card = ccTotalTransmissionsA P tBar Q β ηHat η := by
  rw [transmissionSetA_def, Finset.card_biUnion]
  · simp only [Finset.card_product, Finset.card_singleton, one_mul, Nat.card_Icc,
      Nat.add_sub_cancel, ccTotalTransmissionsA_def]
  · intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [Finset.mem_product, Finset.mem_singleton] at hx₁ hx₂
      exact hne (hx₁.1.1.symm.trans hx₂.1.1)

/-- When $\hat{\eta} > 0$ and every profile has positive length ($\eta_p > 0$ for all $p \in [P]$)
with $P > 0$ and $Q \ge 1$, the cardinality $|\Pi|$ simplifies to
$\nu_2 \sum_{r=1}^{P - Q + 1} \phi_r \binom{P - r}{Q - 1}$. -/
theorem card_transmissionSetA_eq_of_pos {P tBar Q β ηHat : ℕ} {η : ℕ → ℕ}
    (hP : 0 < P) (hQ : 1 ≤ Q) (hηHat : 0 < ηHat)
    (hη_pos : ∀ p ∈ Finset.Icc 1 P, 0 < η p) :
    (transmissionSetA P tBar Q β ηHat η).card =
      nu2 Q tBar *
        ∑ r ∈ Finset.Icc 1 (P - Q + 1), windowCountA β ηHat η r * (P - r).choose (Q - 1) := by
  rw [card_transmissionSetA_eq_ccTotalTransmissionsA, ccTotalTransmissionsA_def,
    ← Finset.sum_mul, mul_comm _ (nu2 Q tBar)]
  congr 1
  refine Finset.sum_congr rfl (fun r hr ↦ ?_)
  rw [Finset.mem_Icc] at hr
  have hrP : r ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨hr.1, by omega⟩
  have hcc_pos : 0 < ccProfileLength ηHat η r := by
    rw [ccProfileLength_def]
    exact lt_min hηHat (hη_pos r hrP)
  rw [activeWindowCountA_eq_windowCountA_of_pos hcc_pos]

/-! ### Physical-Layer SINR and Achievable User Rate -/

/-- Post-cancellation signal-to-interference-plus-noise ratio $\Gamma_k$ for user $k$ with channel
$\mathbf{h}$, beamformers $\mathbf{w}$, interfering user set $\mathcal{G}$, and noise variance
$N_0$: $\Gamma_k = |\langle \mathbf{h}, \mathbf{w}_k \rangle|^2 /
(\sum_{j \in \mathcal{G}} |\langle \mathbf{h}, \mathbf{w}_j \rangle|^2 + N_0)$. -/
noncomputable def sinr {L : ℕ} {User : Type*} (h : EuclideanSpace ℂ (Fin L))
    (w : User → EuclideanSpace ℂ (Fin L)) (G : Finset User) (N₀ : ℝ) (k : User) : ℝ :=
  ‖inner ℂ h (w k)‖ ^ 2 / ((∑ j ∈ G, ‖inner ℂ h (w j)‖ ^ 2) + N₀)

/-- Definitional unfolding of `sinr`. -/
lemma sinr_def {L : ℕ} {User : Type*} (h : EuclideanSpace ℂ (Fin L))
    (w : User → EuclideanSpace ℂ (Fin L)) (G : Finset User) (N₀ : ℝ) (k : User) :
    sinr h w G N₀ k =
      ‖inner ℂ h (w k)‖ ^ 2 / ((∑ j ∈ G, ‖inner ℂ h (w j)‖ ^ 2) + N₀) := rfl

/-- The SINR $\Gamma_k$ is non-negative whenever the noise variance satisfies $N_0 \ge 0$. -/
lemma sinr_nonneg {L : ℕ} {User : Type*} (h : EuclideanSpace ℂ (Fin L))
    (w : User → EuclideanSpace ℂ (Fin L)) (G : Finset User) {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (k : User) :
    0 ≤ sinr h w G N₀ k :=
  div_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) hN₀)

/-- The SINR $\Gamma_k$ is strictly positive when $N_0 > 0$ and the desired channel inner product
$\langle \mathbf{h}, \mathbf{w}_k \rangle$ is non-zero. -/
lemma sinr_pos {L : ℕ} {User : Type*} (h : EuclideanSpace ℂ (Fin L))
    (w : User → EuclideanSpace ℂ (Fin L)) (G : Finset User) {N₀ : ℝ} (hN₀ : 0 < N₀) {k : User}
    (hk : inner ℂ h (w k) ≠ 0) :
    0 < sinr h w G N₀ k := by
  rw [sinr_def]
  have hnum : 0 < ‖inner ℂ h (w k)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  have hden : 0 < (∑ j ∈ G, ‖inner ℂ h (w j)‖ ^ 2) + N₀ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) hN₀
  exact div_pos hnum hden

/-- Shrinking the interfering user set ($\mathcal{G}_1 \subseteq \mathcal{G}_2$) increases the
SINR $\Gamma_k$ when $N_0 > 0$. -/
theorem sinr_antitone_interferers {L : ℕ} {User : Type*} (h : EuclideanSpace ℂ (Fin L))
    (w : User → EuclideanSpace ℂ (Fin L)) {G₁ G₂ : Finset User} (hsub : G₁ ⊆ G₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (k : User) :
    sinr h w G₂ N₀ k ≤ sinr h w G₁ N₀ k := by
  rw [sinr_def, sinr_def]
  have hsum : ∑ j ∈ G₁, ‖inner ℂ h (w j)‖ ^ 2 ≤ ∑ j ∈ G₂, ‖inner ℂ h (w j)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
  have hden₁ : 0 < (∑ j ∈ G₁, ‖inner ℂ h (w j)‖ ^ 2) + N₀ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) hN₀
  exact div_le_div_of_nonneg_left (sq_nonneg _) hden₁ (add_le_add hsum le_rfl)

/-- Under zero-forcing nulling ($\langle \mathbf{h}, \mathbf{w}_j \rangle = 0$ for all
$j \in \mathcal{G}$), the SINR simplifies to the interference-free SNR
$|\langle \mathbf{h}, \mathbf{w}_k \rangle|^2 / N_0$. -/
theorem sinr_zf_eq {L : ℕ} {User : Type*} (h : EuclideanSpace ℂ (Fin L))
    (w : User → EuclideanSpace ℂ (Fin L)) {G : Finset User}
    (hzf : ∀ j ∈ G, inner ℂ h (w j) = 0) (N₀ : ℝ) (k : User) :
    sinr h w G N₀ k = ‖inner ℂ h (w k)‖ ^ 2 / N₀ := by
  rw [sinr_def]
  have hzero : ∑ j ∈ G, ‖inner ℂ h (w j)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun j hj ↦ ?_)
    rw [hzf j hj, norm_zero, sq, mul_zero]
  rw [hzero, zero_add]

/-- Joint scaling invariance of the SINR: scaling all beamforming vectors by a non-zero complex
scalar $c$ and the noise variance by $\|c\|^2$ leaves $\Gamma_k$ unchanged. -/
theorem sinr_smul_invariant {L : ℕ} {User : Type*} (h : EuclideanSpace ℂ (Fin L))
    (w : User → EuclideanSpace ℂ (Fin L)) (G : Finset User) (N₀ : ℝ) (k : User)
    {c : ℂ} (hc : c ≠ 0) :
    sinr h (fun j ↦ c • w j) G (‖c‖ ^ 2 * N₀) k = sinr h w G N₀ k := by
  simp only [sinr_def, inner_smul_right, norm_mul, mul_pow, ← Finset.mul_sum, ← mul_add]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  exact mul_div_mul_left _ _ hc2

/-- Achievable user rate $R_k = \log_2(1 + \Gamma_k)$ for SINR $\Gamma_k$. -/
noncomputable def userRate (Γ : ℝ) : ℝ := Real.logb 2 (1 + Γ)

/-- Definitional unfolding of `userRate`. -/
lemma userRate_def (Γ : ℝ) : userRate Γ = Real.logb 2 (1 + Γ) := rfl

/-- The achievable user rate $\log_2(1 + \Gamma)$ is non-negative when $\Gamma \ge 0$. -/
lemma userRate_nonneg {Γ : ℝ} (hΓ : 0 ≤ Γ) : 0 ≤ userRate Γ :=
  Real.logb_nonneg (by norm_num) (by linarith)

/-- The achievable user rate $\log_2(1 + \Gamma)$ is strictly positive when $\Gamma > 0$. -/
lemma userRate_pos {Γ : ℝ} (hΓ : 0 < Γ) : 0 < userRate Γ :=
  Real.logb_pos (by norm_num) (by linarith)

/-- `userRate` is strictly increasing on $(-1, \infty)$. -/
lemma userRate_strictMono {Γ₁ Γ₂ : ℝ} (hΓ₁ : -1 < Γ₁) (hlt : Γ₁ < Γ₂) :
    userRate Γ₁ < userRate Γ₂ :=
  Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)

/-- `userRate` is monotone non-decreasing on $(-1, \infty)$. -/
lemma userRate_mono {Γ₁ Γ₂ : ℝ} (hΓ₁ : -1 < Γ₁) (hle : Γ₁ ≤ Γ₂) :
    userRate Γ₁ ≤ userRate Γ₂ :=
  Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Exponential threshold equivalence $R \le \log_2(1 + \Gamma) \iff 2^R - 1 \le \Gamma$ for
$\Gamma > -1$. -/
lemma userRate_ge_iff_rpow {Γ : ℝ} (hΓ : -1 < Γ) (R : ℝ) :
    R ≤ userRate Γ ↔ (2 : ℝ) ^ R - 1 ≤ Γ := by
  rw [userRate_def, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  exact sub_le_iff_le_add'.symm

/-! ### Delivery-Time Min-Max and Weighted-Rate Max-Min Equivalence -/

/-- Total number of subpackets $\mu_k = \beta \binom{P - \bar{t} - 1}{Q - \bar{t} - 1}
\binom{P}{\bar{t}}$ into which each file is partitioned under the first delivery strategy. -/
def totalFileSubpacketsA (P tBar Q β : ℕ) : ℕ :=
  subpacketsPerMiniFileA P tBar Q β * (miniFileIndices P tBar).card

/-- Definitional unfolding of `totalFileSubpacketsA`. -/
lemma totalFileSubpacketsA_def (P tBar Q β : ℕ) :
    totalFileSubpacketsA P tBar Q β =
      subpacketsPerMiniFileA P tBar Q β * (miniFileIndices P tBar).card := rfl

/-- Closed-form binomial expression $\mu_k = \beta \binom{P - \bar{t} - 1}{Q - \bar{t} - 1}
\binom{P}{\bar{t}}$ for `totalFileSubpacketsA`. -/
theorem totalFileSubpacketsA_eq (P tBar Q β : ℕ) :
    totalFileSubpacketsA P tBar Q β =
      β * (P - tBar - 1).choose (Q - tBar - 1) * P.choose tBar := by
  rw [totalFileSubpacketsA_def, subpacketsPerMiniFileA_def, card_miniFileIndices]

/-- Required delivery time $T_k = (\mu_k R_k)^{-1}$ to deliver a subpacket representing a
$1 / \mu_k$ fraction of a file at rate $R_k$. -/
noncomputable def deliveryTime (μ : ℕ) (R : ℝ) : ℝ := 1 / ((μ : ℝ) * R)

/-- Definitional unfolding of `deliveryTime`. -/
lemma deliveryTime_def (μ : ℕ) (R : ℝ) : deliveryTime μ R = 1 / ((μ : ℝ) * R) := rfl

/-- Subpacket delivery time is strictly positive when $\mu > 0$ and $R > 0$. -/
lemma deliveryTime_pos {μ : ℕ} {R : ℝ} (hμ : 0 < μ) (hR : 0 < R) : 0 < deliveryTime μ R :=
  one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr hμ) hR)

/-- Subpacket delivery time is antitone in the user rate $R$ for $R_1 > 0$. -/
lemma deliveryTime_anti_rate {μ : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hle : R₁ ≤ R₂) :
    deliveryTime μ R₂ ≤ deliveryTime μ R₁ := by
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · simp [deliveryTime_def]
  · rw [deliveryTime_def, deliveryTime_def]
    have hμpos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr hμ
    exact one_div_le_one_div_of_le (mul_pos hμpos hR₁) (mul_le_mul_of_nonneg_left hle hμpos.le)

/-- Total transmit power $\sum_{k \in \mathcal{T}} \|\mathbf{w}_k\|^2$ summed across all served
users in $\mathcal{T}$. -/
noncomputable def totalBeamformerPower {L : ℕ} {User : Type*} (T : Finset User)
    (w : User → EuclideanSpace ℂ (Fin L)) : ℝ :=
  ∑ k ∈ T, ‖w k‖ ^ 2

/-- Definitional unfolding of `totalBeamformerPower`. -/
lemma totalBeamformerPower_def {L : ℕ} {User : Type*} (T : Finset User)
    (w : User → EuclideanSpace ℂ (Fin L)) :
    totalBeamformerPower T w = ∑ k ∈ T, ‖w k‖ ^ 2 := rfl

/-- Total beamformer transmit power is always non-negative. -/
lemma totalBeamformerPower_nonneg {L : ℕ} {User : Type*} (T : Finset User)
    (w : User → EuclideanSpace ℂ (Fin L)) : 0 ≤ totalBeamformerPower T w :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

/-- Worst-user weighted rate $\min_{k \in \mathcal{T}} \mu_k R_k$ over a non-empty served user
set $\mathcal{T}$. -/
noncomputable def minWeightedRate {User : Type*} (T : Finset User) (hT : T.Nonempty)
    (μ : User → ℕ) (R : User → ℝ) : ℝ :=
  T.inf' hT (fun k ↦ (μ k : ℝ) * R k)

/-- Definitional unfolding of `minWeightedRate`. -/
lemma minWeightedRate_def {User : Type*} (T : Finset User) (hT : T.Nonempty)
    (μ : User → ℕ) (R : User → ℝ) :
    minWeightedRate T hT μ R = T.inf' hT (fun k ↦ (μ k : ℝ) * R k) := rfl

/-- The minimum weighted rate over $\mathcal{T}$ is strictly positive when $\mu_k > 0$ and
$R_k > 0$ for all $k \in \mathcal{T}$. -/
lemma minWeightedRate_pos {User : Type*} (T : Finset User) (hT : T.Nonempty)
    (μ : User → ℕ) (R : User → ℝ) (hμ : ∀ k ∈ T, 0 < μ k) (hR : ∀ k ∈ T, 0 < R k) :
    0 < minWeightedRate T hT μ R :=
  (Finset.lt_inf'_iff hT).mpr fun k hk ↦ mul_pos (Nat.cast_pos.mpr (hμ k hk)) (hR k hk)

/-- Maximum subpacket delivery time $\max_{k \in \mathcal{T}} T_k$ over a non-empty served user
set $\mathcal{T}$. -/
noncomputable def maxDeliveryTime {User : Type*} (T : Finset User) (hT : T.Nonempty)
    (μ : User → ℕ) (R : User → ℝ) : ℝ :=
  T.sup' hT (fun k ↦ deliveryTime (μ k) (R k))

/-- Definitional unfolding of `maxDeliveryTime`. -/
lemma maxDeliveryTime_def {User : Type*} (T : Finset User) (hT : T.Nonempty)
    (μ : User → ℕ) (R : User → ℝ) :
    maxDeliveryTime T hT μ R = T.sup' hT (fun k ↦ deliveryTime (μ k) (R k)) := rfl

/-- The maximum delivery time $\max_{k \in \mathcal{T}} (\mu_k R_k)^{-1}$ equals the reciprocal
$(\min_{k \in \mathcal{T}} \mu_k R_k)^{-1}$ of the worst-user weighted rate when all $\mu_k > 0$
and $R_k > 0$ on $\mathcal{T}$. -/
theorem maxDeliveryTime_eq_inv_minWeightedRate {User : Type*} (T : Finset User) (hT : T.Nonempty)
    (μ : User → ℕ) (R : User → ℝ) (hμ : ∀ k ∈ T, 0 < μ k) (hR : ∀ k ∈ T, 0 < R k) :
    maxDeliveryTime T hT μ R = (minWeightedRate T hT μ R)⁻¹ := by
  have hmin_pos : 0 < minWeightedRate T hT μ R := minWeightedRate_pos T hT μ R hμ hR
  refine le_antisymm ?_ ?_
  · rw [maxDeliveryTime_def, Finset.sup'_le_iff]
    intro k hk
    rw [deliveryTime_def, one_div]
    exact inv_anti₀ hmin_pos (Finset.inf'_le (fun j ↦ (μ j : ℝ) * R j) hk)
  · obtain ⟨k₀, hk₀, hEq⟩ := Finset.exists_mem_eq_inf' hT (fun j ↦ (μ j : ℝ) * R j)
    have hEq' : (μ k₀ : ℝ) * R k₀ = minWeightedRate T hT μ R := hEq.symm
    rw [← hEq', ← one_div, ← deliveryTime_def, maxDeliveryTime_def]
    exact Finset.le_sup' (fun j ↦ deliveryTime (μ j) (R j)) hk₀

/-- Equivalence between minimizing the maximum delivery time and maximizing the minimum weighted
rate $\mu_k R_k$ across any two positive rate profiles on $\mathcal{T}$. -/
theorem minimax_deliveryTime_iff_maximin_rate {User : Type*} (T : Finset User) (hT : T.Nonempty)
    (μ : User → ℕ) (R₁ R₂ : User → ℝ)
    (hμ : ∀ k ∈ T, 0 < μ k) (hR₁ : ∀ k ∈ T, 0 < R₁ k) (hR₂ : ∀ k ∈ T, 0 < R₂ k) :
    maxDeliveryTime T hT μ R₁ ≤ maxDeliveryTime T hT μ R₂ ↔
      minWeightedRate T hT μ R₂ ≤ minWeightedRate T hT μ R₁ := by
  rw [maxDeliveryTime_eq_inv_minWeightedRate T hT μ R₁ hμ hR₁,
    maxDeliveryTime_eq_inv_minWeightedRate T hT μ R₂ hμ hR₂]
  exact inv_le_inv₀ (minWeightedRate_pos T hT μ R₁ hμ hR₁)
    (minWeightedRate_pos T hT μ R₂ hμ hR₂)

/-- SINR target $\omega_k = 2^{R_{\mathrm{e}} / \mu_k} - 1$ corresponding to weighted target
rate $R_{\mathrm{e}} = \mu_k R_k$ in the Lagrangian-duality bisection search. -/
noncomputable def sinrTarget (R_e : ℝ) (μ_k : ℕ) : ℝ := (2 : ℝ) ^ (R_e / (μ_k : ℝ)) - 1

/-- Definitional unfolding of `sinrTarget`. -/
lemma sinrTarget_def (R_e : ℝ) (μ_k : ℕ) :
    sinrTarget R_e μ_k = (2 : ℝ) ^ (R_e / (μ_k : ℝ)) - 1 := rfl

/-- The SINR target $\omega_k = 2^{R_{\mathrm{e}} / \mu_k} - 1$ is non-negative whenever
$R_{\mathrm{e}} \ge 0$. -/
lemma sinrTarget_nonneg {R_e : ℝ} (hRe : 0 ≤ R_e) (μ_k : ℕ) : 0 ≤ sinrTarget R_e μ_k :=
  sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hRe (Nat.cast_nonneg μ_k)))

/-- Bisection feasibility equivalence: a weighted rate $R_{\mathrm{e}}$ is achievable by every user
in $\mathcal{T}$ ($\min_{k \in \mathcal{T}} \mu_k \log_2(1 + \Gamma_k) \ge R_{\mathrm{e}}$) if
and only if each user meets its SINR target $\Gamma_k \ge 2^{R_{\mathrm{e}} / \mu_k} - 1$. -/
theorem minWeightedRate_ge_iff_sinr_ge_target {User : Type*} (T : Finset User) (hT : T.Nonempty)
    (μ : User → ℕ) (Γ : User → ℝ) (R_e : ℝ)
    (hμ : ∀ k ∈ T, 0 < μ k) (hΓ : ∀ k ∈ T, 0 ≤ Γ k) :
    R_e ≤ minWeightedRate T hT μ (fun k ↦ userRate (Γ k)) ↔
      ∀ k ∈ T, sinrTarget R_e (μ k) ≤ Γ k := by
  rw [minWeightedRate_def, Finset.le_inf'_iff]
  refine forall₂_congr (fun k hk ↦ ?_)
  have hμpos : (0 : ℝ) < (μ k : ℝ) := Nat.cast_pos.mpr (hμ k hk)
  have hΓlt : -1 < Γ k := by linarith [hΓ k hk]
  rw [← div_le_iff₀' hμpos, userRate_ge_iff_rpow hΓlt, sinrTarget_def]

/-! ### Per-Transmission Rate and Symmetric Rate per User -/

/-- Achievable per-transmission rate $R_n = \min_{k \in \mathcal{T}} \log_2(1 + \Gamma_k)$ for a
non-empty set of concurrently served users $\mathcal{T}$. -/
noncomputable def transmissionRate {User : Type*} (T : Finset User) (hT : T.Nonempty)
    (Γ : User → ℝ) : ℝ :=
  T.inf' hT (fun k ↦ userRate (Γ k))

/-- Definitional unfolding of `transmissionRate`. -/
lemma transmissionRate_def {User : Type*} (T : Finset User) (hT : T.Nonempty) (Γ : User → ℝ) :
    transmissionRate T hT Γ = T.inf' hT (fun k ↦ userRate (Γ k)) := rfl

/-- The per-transmission rate is strictly positive when every user in $\mathcal{T}$ has strictly
positive SINR. -/
theorem transmissionRate_pos {User : Type*} (T : Finset User) (hT : T.Nonempty) (Γ : User → ℝ)
    (hΓ : ∀ k ∈ T, 0 < Γ k) : 0 < transmissionRate T hT Γ :=
  (Finset.lt_inf'_iff hT).mpr fun k hk ↦ userRate_pos (hΓ k hk)

/-- Shrinking each user's interfering set ($\mathcal{G}_1(k) \subseteq \mathcal{G}_2(k)$ for
$k \in \mathcal{T}$) increases the per-transmission rate when $N_0 > 0$. -/
theorem transmissionRate_mono_interferers {L : ℕ} {User : Type*} (T : Finset User)
    (hT : T.Nonempty) (h : User → EuclideanSpace ℂ (Fin L))
    (w : User → EuclideanSpace ℂ (Fin L)) (G₁ G₂ : User → Finset User)
    (N₀ : ℝ) (hN₀ : 0 < N₀) (hsub : ∀ k ∈ T, G₁ k ⊆ G₂ k) :
    transmissionRate T hT (fun k ↦ sinr (h k) w (G₂ k) N₀ k) ≤
      transmissionRate T hT (fun k ↦ sinr (h k) w (G₁ k) N₀ k) := by
  rw [transmissionRate_def, transmissionRate_def, Finset.le_inf'_iff]
  intro k hk
  refine le_trans (Finset.inf'_le (fun j ↦ userRate (sinr (h j) w (G₂ j) N₀ j)) hk) ?_
  have hΓ : -1 < sinr (h k) w (G₂ k) N₀ k := by
    linarith [sinr_nonneg (h k) w (G₂ k) (le_of_lt hN₀) k]
  exact userRate_mono hΓ (sinr_antitone_interferers (h k) w (hsub k hk) hN₀ k)

/-- Symmetric rate per user
$R_{\mathrm{sym}} = \left(\sum_{n=1}^{N_{\mathrm{A}}} (R_n^{\mathrm{A}})^{-1} +
\sum_{j=1}^{\tilde{N}_{\mathrm{UC}}} (R_j^{\mathrm{UC}})^{-1}\right)^{-1}$
across $N_{\mathrm{A}}$ coded-caching and $\tilde{N}_{\mathrm{UC}}$ unicast transmissions. -/
noncomputable def symmetricRate (NA NUC : ℕ) (rCC : Fin NA → ℝ) (rUC : Fin NUC → ℝ) : ℝ :=
  ((∑ n : Fin NA, (rCC n)⁻¹) + (∑ j : Fin NUC, (rUC j)⁻¹))⁻¹

/-- Definitional unfolding of `symmetricRate`. -/
lemma symmetricRate_def (NA NUC : ℕ) (rCC : Fin NA → ℝ) (rUC : Fin NUC → ℝ) :
    symmetricRate NA NUC rCC rUC =
      ((∑ n : Fin NA, (rCC n)⁻¹) + (∑ j : Fin NUC, (rUC j)⁻¹))⁻¹ := rfl

private lemma symmetricRate_denom_pos {NA NUC : ℕ} {rCC : Fin NA → ℝ} {rUC : Fin NUC → ℝ}
    (hN : 0 < NA + NUC) (hCC : ∀ n, 0 < rCC n) (hUC : ∀ j, 0 < rUC j) :
    0 < (∑ n : Fin NA, (rCC n)⁻¹) + (∑ j : Fin NUC, (rUC j)⁻¹) := by
  have h1 : 0 ≤ ∑ n : Fin NA, (rCC n)⁻¹ :=
    Finset.sum_nonneg (fun n _ ↦ inv_nonneg.mpr (le_of_lt (hCC n)))
  have h2 : 0 ≤ ∑ j : Fin NUC, (rUC j)⁻¹ :=
    Finset.sum_nonneg (fun j _ ↦ inv_nonneg.mpr (le_of_lt (hUC j)))
  by_cases hNA : 0 < NA
  · have hle := Finset.single_le_sum (f := fun n ↦ (rCC n)⁻¹)
      (fun n _ ↦ inv_nonneg.mpr (le_of_lt (hCC n))) (Finset.mem_univ ⟨0, hNA⟩)
    linarith [inv_pos.mpr (hCC ⟨0, hNA⟩)]
  · have hNUC : 0 < NUC := by omega
    have hle := Finset.single_le_sum (f := fun j ↦ (rUC j)⁻¹)
      (fun j _ ↦ inv_nonneg.mpr (le_of_lt (hUC j))) (Finset.mem_univ ⟨0, hNUC⟩)
    linarith [inv_pos.mpr (hUC ⟨0, hNUC⟩)]

/-- The symmetric rate $R_{\mathrm{sym}}$ is strictly positive whenever at least one transmission
occurs ($N_{\mathrm{A}} + \tilde{N}_{\mathrm{UC}} > 0$) and every transmission has positive rate. -/
theorem symmetricRate_pos {NA NUC : ℕ} {rCC : Fin NA → ℝ} {rUC : Fin NUC → ℝ}
    (hN : 0 < NA + NUC) (hCC : ∀ n, 0 < rCC n) (hUC : ∀ j, 0 < rUC j) :
    0 < symmetricRate NA NUC rCC rUC :=
  inv_pos.mpr (symmetricRate_denom_pos hN hCC hUC)

/-- Monotonicity of the symmetric rate: increasing every per-transmission rate while keeping
positive rates increases $R_{\mathrm{sym}}$. -/
theorem symmetricRate_mono {NA NUC : ℕ} {rCC₁ rCC₂ : Fin NA → ℝ} {rUC₁ rUC₂ : Fin NUC → ℝ}
    (hN : 0 < NA + NUC) (hCC₁ : ∀ n, 0 < rCC₁ n) (hUC₁ : ∀ j, 0 < rUC₁ j)
    (hCC : ∀ n, rCC₁ n ≤ rCC₂ n) (hUC : ∀ j, rUC₁ j ≤ rUC₂ j) :
    symmetricRate NA NUC rCC₁ rUC₁ ≤ symmetricRate NA NUC rCC₂ rUC₂ := by
  have hCC₂ : ∀ n, 0 < rCC₂ n := fun n ↦ lt_of_lt_of_le (hCC₁ n) (hCC n)
  have hUC₂ : ∀ j, 0 < rUC₂ j := fun j ↦ lt_of_lt_of_le (hUC₁ j) (hUC j)
  have hden₂ : 0 < (∑ n : Fin NA, (rCC₂ n)⁻¹) + (∑ j : Fin NUC, (rUC₂ j)⁻¹) :=
    symmetricRate_denom_pos hN hCC₂ hUC₂
  have hsumCC : ∑ n : Fin NA, (rCC₂ n)⁻¹ ≤ ∑ n : Fin NA, (rCC₁ n)⁻¹ :=
    Finset.sum_le_sum (fun n _ ↦ inv_anti₀ (hCC₁ n) (hCC n))
  have hsumUC : ∑ j : Fin NUC, (rUC₂ j)⁻¹ ≤ ∑ j : Fin NUC, (rUC₁ j)⁻¹ :=
    Finset.sum_le_sum (fun j _ ↦ inv_anti₀ (hUC₁ j) (hUC j))
  rw [symmetricRate_def, symmetricRate_def]
  exact inv_anti₀ hden₂ (add_le_add hsumCC hsumUC)

/-- When all users are served in the coded-caching step ($\tilde{N}_{\mathrm{UC}} = 0$) and every
coded-caching transmission achieves constant rate $R$, the symmetric rate equals
$R / N_{\mathrm{A}}$. -/
theorem symmetricRate_eq_div_of_const (NA : ℕ) (R : ℝ) (rUC : Fin 0 → ℝ) :
    symmetricRate NA 0 (fun _ ↦ R) rUC = R / (NA : ℝ) := by
  simp only [symmetricRate_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fin.sum_univ_zero, add_zero, nsmul_eq_mul, mul_inv_rev, inv_inv, div_eq_mul_inv]

/-- Cache-aided interference cancellation improves finite-SNR symmetric rate: shrinking the
interfering user sets across coded-caching and unicast transmissions yields a higher symmetric
rate $R_{\mathrm{sym}}$. -/
theorem symmetricRate_le_of_interferers_subset {L NA NUC : ℕ} {User : Type*}
    (h : User → EuclideanSpace ℂ (Fin L))
    (TCC : Fin NA → Finset User) (hTCC : ∀ n, (TCC n).Nonempty)
    (wCC : Fin NA → User → EuclideanSpace ℂ (Fin L))
    (GCC₁ GCC₂ : Fin NA → User → Finset User)
    (TUC : Fin NUC → Finset User) (hTUC : ∀ j, (TUC j).Nonempty)
    (wUC : Fin NUC → User → EuclideanSpace ℂ (Fin L))
    (GUC₁ GUC₂ : Fin NUC → User → Finset User)
    (N₀ : ℝ) (hN₀ : 0 < N₀) (hN : 0 < NA + NUC)
    (hSigCC : ∀ n, ∀ k ∈ TCC n, inner ℂ (h k) (wCC n k) ≠ 0)
    (hSigUC : ∀ j, ∀ k ∈ TUC j, inner ℂ (h k) (wUC j k) ≠ 0)
    (hSubCC : ∀ n, ∀ k ∈ TCC n, GCC₁ n k ⊆ GCC₂ n k)
    (hSubUC : ∀ j, ∀ k ∈ TUC j, GUC₁ j k ⊆ GUC₂ j k) :
    symmetricRate NA NUC
        (fun n ↦ transmissionRate (TCC n) (hTCC n)
          (fun k ↦ sinr (h k) (wCC n) (GCC₂ n k) N₀ k))
        (fun j ↦ transmissionRate (TUC j) (hTUC j)
          (fun k ↦ sinr (h k) (wUC j) (GUC₂ j k) N₀ k)) ≤
      symmetricRate NA NUC
        (fun n ↦ transmissionRate (TCC n) (hTCC n)
          (fun k ↦ sinr (h k) (wCC n) (GCC₁ n k) N₀ k))
        (fun j ↦ transmissionRate (TUC j) (hTUC j)
          (fun k ↦ sinr (h k) (wUC j) (GUC₁ j k) N₀ k)) := by
  refine symmetricRate_mono hN ?_ ?_ ?_ ?_
  · exact fun n ↦ transmissionRate_pos _ _ _ (fun k hk ↦ sinr_pos _ _ _ hN₀ (hSigCC n k hk))
  · exact fun j ↦ transmissionRate_pos _ _ _ (fun k hk ↦ sinr_pos _ _ _ hN₀ (hSigUC j k hk))
  · exact fun n ↦ transmissionRate_mono_interferers (TCC n) (hTCC n) h (wCC n)
      (GCC₁ n) (GCC₂ n) N₀ hN₀ (hSubCC n)
  · exact fun j ↦ transmissionRate_mono_interferers (TUC j) (hTUC j) h (wUC j)
      (GUC₁ j) (GUC₂ j) N₀ hN₀ (hSubUC j)

end Papers.arxiv_2310_13298

end
