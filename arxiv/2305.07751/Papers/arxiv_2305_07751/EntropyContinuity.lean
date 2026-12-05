module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Entropy $L^1$ Continuity, 1-Bit Rademacher Channel, and Simplex Projection

Foundational $L^1$ continuity and local privacy components for Section 5.1 of Bravo-Hermsdorff,
Busa-Fekete, Ghavamzadeh, Muñoz Medina, and Syed (*Private and Communication-Efficient Algorithms
for Entropy Estimation*, `arXiv:2305.07751v1`).

## Main declarations

- `Papers.arxiv_2305_07751.abs_negMulLog_sub_le`,
  `Papers.arxiv_2305_07751.abs_finiteShannonEntropy_sub_le_of_nonneg`,
  `Papers.arxiv_2305_07751.abs_finiteShannonEntropy_sub_le`: Cover–Thomas $L^1$ continuity
  inequality $|H(p) - H(q)| \le \|p - q\|_1 \log(c / \|p - q\|_1)$ for $\|p - q\|_1 \le 1/2$.
- `Papers.arxiv_2305_07751.RademacherObs`,
  `Papers.arxiv_2305_07751.rademacherChannel`,
  `Papers.arxiv_2305_07751.rademacherChannel_isDiscreteMarkovKernel`,
  `Papers.arxiv_2305_07751.rademacherChannel_isPureDP`,
  `Papers.arxiv_2305_07751.rademacherProdChannel_isPureDP`: 1-bit Rademacher $\alpha$-LDP local
  randomizer on $\mathrm{Fin}\, c$ and its $n$-user independent product channel.
- `Papers.arxiv_2305_07751.clampSimplexProj`,
  `Papers.arxiv_2305_07751.isProbDist_clampSimplexProj`,
  `Papers.arxiv_2305_07751.l1_clampSimplexProj_sub_le`: clamped simplex projection and its
  factor-of-$2$ $L^1$ stability bound.
- `Papers.arxiv_2305_07751.rademacherRawEst`,
  `Papers.arxiv_2305_07751.rademacherDistEst`,
  `Papers.arxiv_2305_07751.isProbDist_rademacherDistEst`,
  `Papers.arxiv_2305_07751.rademacherEntropyEst`: 1-bit $\alpha$-LDP empirical distribution and
  Shannon entropy estimators.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2305_07751

/-! ### 1. Cover–Thomas $L^1$ continuity of discrete Shannon entropy -/

section CoverThomasContinuity

private lemma negMulLog_increment_antitone {x₁ x₂ t : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂)
    (ht : 0 ≤ t) :
    Real.negMulLog (x₂ + t) - Real.negMulLog x₂ ≤
      Real.negMulLog (x₁ + t) - Real.negMulLog x₁ := by
  set Δ := (x₂ - x₁) + t
  rcases eq_or_lt_of_le (by positivity : 0 ≤ Δ) with hΔ0 | hΔ_pos
  · have h3 : x₁ = x₂ := by linarith
    have h2 : t = 0 := by linarith
    subst h3 h2; simp
  · set a := (x₂ - x₁) / Δ
    set b := t / Δ
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hx) hΔ_pos.le
    have hb : 0 ≤ b := div_nonneg ht hΔ_pos.le
    have hab : a + b = 1 := by dsimp [a, b, Δ]; rw [← add_div, div_self hΔ_pos.ne']
    have hx₂t : 0 ≤ x₂ + t := by linarith
    have hcomb₁ : a * x₁ + b * (x₂ + t) = x₁ + t := by
      dsimp [a, b, Δ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ_pos.ne']
      ring
    have hcomb₂ : b * x₁ + a * (x₂ + t) = x₂ := by
      dsimp [a, b, Δ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ_pos.ne']
      ring
    have hc₁ := Real.concaveOn_negMulLog.2 hx₁ hx₂t ha hb hab
    have hc₂ := Real.concaveOn_negMulLog.2 hx₁ hx₂t hb ha (by linarith)
    simp only [smul_eq_mul, hcomb₁, hcomb₂] at hc₁ hc₂
    have hadd : (a + b) * Real.negMulLog x₁ + (a + b) * Real.negMulLog (x₂ + t) ≤
        Real.negMulLog (x₁ + t) + Real.negMulLog x₂ := by linarith
    rw [hab, one_mul, one_mul] at hadd
    linarith

private lemma negMulLog_sub_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.negMulLog b - Real.negMulLog a ≤ Real.negMulLog (b - a) := by
  simpa [zero_add, add_sub_cancel] using
    negMulLog_increment_antitone le_rfl ha (sub_nonneg.2 hab)

private lemma negMulLog_one_sub_le {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    Real.negMulLog (1 - t) ≤ Real.negMulLog t := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
  · simp
  have h1t_pos : 0 < 1 - t := by linarith
  rcases le_or_gt t (Real.exp (-1)) with hte | het
  · have hlog₁ := Real.one_sub_inv_le_log_of_pos h1t_pos
    have hmul₁ := mul_le_mul_of_nonpos_left hlog₁ (by linarith : -(1 - t) ≤ 0)
    have hid : -(1 - t) * (1 - (1 - t)⁻¹) = t := by field_simp [h1t_pos.ne']; ring
    have hexp : Real.exp 1 ≤ t⁻¹ := by
      rw [show (1 : ℝ) = -(-1 : ℝ) by norm_num, Real.exp_neg]
      exact inv_anti₀ ht_pos hte
    have hlog₂ : 1 ≤ -Real.log t := by
      have hle := Real.log_le_log (Real.exp_pos 1) hexp; rwa [Real.log_exp, Real.log_inv] at hle
    have hmul₂ : t ≤ Real.negMulLog t := by rw [Real.negMulLog]; nlinarith
    rw [Real.negMulLog]; linarith
  · have hdiv_pos : 0 < (1 - t) / t := div_pos h1t_pos ht_pos
    have hlog₁ := Real.one_sub_inv_le_log_of_pos hdiv_pos
    have hmul₁ := mul_le_mul_of_nonneg_left hlog₁ h1t_pos.le
    have hid₁ : (1 - t) * (1 - ((1 - t) / t)⁻¹) = 1 - 2 * t := by
      field_simp [h1t_pos.ne', ht_pos.ne']; ring
    have hid₂ : Real.log ((1 - t) / t) = Real.log (1 - t) - Real.log t :=
      Real.log_div h1t_pos.ne' ht_pos.ne'
    have hlog₂ : -1 ≤ Real.log t := by
      have hle := Real.log_le_log (Real.exp_pos (-1)) het.le; rwa [Real.log_exp] at hle
    have hmul₂ : -(1 - 2 * t) ≤ (1 - 2 * t) * Real.log t := by nlinarith
    rw [hid₁, hid₂] at hmul₁
    rw [Real.negMulLog, Real.negMulLog]; linarith

/-- Pointwise modulus of continuity for $x \mapsto -x \log x$ on $[0, 1]$: whenever
$a, b \in [0, 1]$ satisfy $|a - b| \le 1 / 2$,
$|\mathrm{negMulLog}(a) - \mathrm{negMulLog}(b)| \le \mathrm{negMulLog}(|a - b|)$. -/
theorem abs_negMulLog_sub_le {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : |a - b| ≤ 1 / 2) :
    |Real.negMulLog a - Real.negMulLog b| ≤ Real.negMulLog |a - b| := by
  suffices h : ∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 → u ≤ v → v - u ≤ 1 / 2 →
      |Real.negMulLog u - Real.negMulLog v| ≤ Real.negMulLog (v - u) by
    rcases le_total a b with huv | huv
    · have hba : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
      exact hba ▸ h a b ha hb huv (hba ▸ hab)
    · have hab' : |a - b| = a - b := abs_of_nonneg (sub_nonneg.2 huv)
      rw [abs_sub_comm, hab']; exact h b a hb ha huv (hab' ▸ hab)
  intro u v hu hv huv hvu
  set t := v - u
  have ht₀ : 0 ≤ t := sub_nonneg.2 huv
  have h1 : Real.negMulLog v - Real.negMulLog u ≤ Real.negMulLog t :=
    negMulLog_sub_le_of_le hu.1 huv
  have hinc := negMulLog_increment_antitone hu.1 (show u ≤ 1 - t by linarith [hv.2]) ht₀
  have hut : u + t = v := by dsimp [t]; ring
  rw [show (1 - t) + t = 1 by ring, Real.negMulLog_one, hut] at hinc
  have h2 : Real.negMulLog u - Real.negMulLog v ≤ Real.negMulLog t :=
    le_trans (by linarith) (negMulLog_one_sub_le ht₀ hvu)
  exact abs_sub_le_iff.2 ⟨h2, h1⟩

/-- Cover–Thomas $L^1$ continuity bound for discrete Shannon entropy on $\mathrm{Fin}\, c$ when
$\|p - q\|_1 \le 1 / 2$, including the degenerate case $\|p - q\|_1 = 0$. -/
theorem abs_finiteShannonEntropy_sub_le_of_nonneg {c : ℕ} {p q : Fin c → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q)
    (hη : ∑ x : Fin c, |p x - q x| ≤ 1 / 2) :
    |finiteShannonEntropy p - finiteShannonEntropy q| ≤
      (∑ x : Fin c, |p x - q x|) * Real.log (c / ∑ x : Fin c, |p x - q x|) := by
  set η : ℝ := ∑ x : Fin c, |p x - q x|
  have hη₀ : 0 ≤ η := Finset.sum_nonneg fun x _ ↦ abs_nonneg (p x - q x)
  rcases eq_or_lt_of_le hη₀ with hη_eq | hη_pos
  · have hpq : p = q := by
      ext x
      have hx : |p x - q x| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ abs_nonneg (p y - q y)).1
          hη_eq.symm x (Finset.mem_univ x)
      exact sub_eq_zero.1 (abs_eq_zero.1 hx)
    subst hpq; simp [← hη_eq]
  · have hcoord : ∀ x : Fin c,
        |Real.negMulLog (p x) - Real.negMulLog (q x)| ≤ Real.negMulLog |p x - q x| := fun x ↦
      abs_negMulLog_sub_le (hp.mem_Icc x) (hq.mem_Icc x)
        ((Finset.single_le_sum (fun y _ ↦ abs_nonneg (p y - q y)) (Finset.mem_univ x)).trans hη)
    rw [finiteShannonEntropy_eq_sum_negMulLog, finiteShannonEntropy_eq_sum_negMulLog,
      ← Finset.sum_sub_distrib]
    have hsum_le : |∑ x : Fin c, (Real.negMulLog (p x) - Real.negMulLog (q x))| ≤
        ∑ x : Fin c, Real.negMulLog |p x - q x| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ hcoord x)
    set r : Fin c → ℝ := fun x ↦ |p x - q x| / η
    have hr : IsProbDist r := isProbDist_iff.2 ⟨fun x ↦ div_nonneg (abs_nonneg _) hη_pos.le,
      by dsimp [r]; rw [← Finset.sum_div, div_self hη_pos.ne']⟩
    have hsplit : ∑ x : Fin c, Real.negMulLog |p x - q x| =
        Real.negMulLog η + η * finiteShannonEntropy r := by
      have hterm : ∀ x : Fin c, Real.negMulLog |p x - q x| =
          r x * Real.negMulLog η + η * Real.negMulLog (r x) := fun x ↦ by
        rw [show |p x - q x| = η * r x by dsimp [r]; field_simp [hη_pos.ne'], Real.negMulLog_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hr.sum_eq_one, one_mul,
        ← Finset.mul_sum, ← finiteShannonEntropy_eq_sum_negMulLog]
    have hent_le : finiteShannonEntropy r ≤ Real.log (c : ℝ) := by
      simpa [Fintype.card_fin] using finiteShannonEntropy_le_log_card hr
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hp.nonempty.elim fun x ↦ Fin.pos x
    have hbound : Real.negMulLog η + η * finiteShannonEntropy r ≤ η * Real.log ((c : ℝ) / η) := by
      rw [Real.negMulLog, Real.log_div hc_pos.ne' hη_pos.ne']; nlinarith
    exact hsum_le.trans (hsplit ▸ hbound)

/-- **Cover–Thomas Theorem 17.3.3** ($L^1$ continuity of discrete Shannon entropy): for any two
probability distributions $p, q : \mathrm{Fin}\, c \to \mathbb{R}$ with $c \ge 1$ and
$\eta = \sum_x |p(x) - q(x)| \in (0, 1/2]$, $|H(p) - H(q)| \le \eta \log(c / \eta)$. -/
theorem abs_finiteShannonEntropy_sub_le {c : ℕ} (_ : 1 ≤ c) {p q : Fin c → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q)
    (_ : 0 < ∑ x : Fin c, |p x - q x|)
    (hη₁ : ∑ x : Fin c, |p x - q x| ≤ 1 / 2) :
    |finiteShannonEntropy p - finiteShannonEntropy q| ≤
      (∑ x : Fin c, |p x - q x|) * Real.log (c / ∑ x : Fin c, |p x - q x|) :=
  abs_finiteShannonEntropy_sub_le_of_nonneg hp hq hη₁

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1; norm_num at h; exact h
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
  exact (mul_le_mul h2 h2 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

/-- Monotonicity of $t \mapsto t \log(c / t)$ on $[0, 1/2]$ for $c \ge 2$. -/
theorem mul_log_div_mono {c : ℕ} (hc : 2 ≤ c) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1 / 2) :
    t₁ * Real.log ((c : ℝ) / t₁) ≤ t₂ * Real.log ((c : ℝ) / t₂) := by
  have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · simp only [zero_mul]
    rcases eq_or_lt_of_le ht₁₂ with rfl | ht₂_pos
    · simp
    · exact mul_nonneg ht₂_pos.le (Real.log_nonneg (by rw [le_div_iff₀ ht₂_pos]; linarith))
  · have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos ht₁₂
    have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
    have hratio : Real.exp 1 ≤ (c : ℝ) / t₂ := by
      rw [le_div_iff₀ ht₂_pos]; nlinarith [exp_one_le_four]
    have hlog₁ : 1 ≤ Real.log ((c : ℝ) / t₂) := by
      have hle := Real.log_le_log (Real.exp_pos 1) hratio; rwa [Real.log_exp] at hle
    have hmul₂ : t₁ * Real.log (t₂ / t₁) ≤ t₂ - t₁ := by
      have hm := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos ht₂_pos ht₁_pos)) ht₁_pos.le
      have hid : t₁ * (t₂ / t₁ - 1) = t₂ - t₁ := by field_simp [ht₁_pos.ne']
      linarith
    have hdiff : t₂ * Real.log ((c : ℝ) / t₂) - t₁ * Real.log ((c : ℝ) / t₁) =
        (t₂ - t₁) * Real.log ((c : ℝ) / t₂) - t₁ * Real.log (t₂ / t₁) := by
      rw [Real.log_div hc_pos.ne' ht₂_pos.ne', Real.log_div hc_pos.ne' ht₁_pos.ne',
        Real.log_div ht₂_pos.ne' ht₁_pos.ne']
      ring
    have hmul₁ : t₂ - t₁ ≤ (t₂ - t₁) * Real.log ((c : ℝ) / t₂) := by
      nlinarith [sub_nonneg.2 ht₁₂]
    linarith

/-- Calibration of the $L^1$ error threshold $\eta_0 = \varepsilon / (2 \log(2c / \varepsilon))$
for Cover–Thomas continuity: $0 < \eta_0 \le 1/2$ and $\eta_0 \log(c / \eta_0) \le \varepsilon$. -/
theorem errorThreshold_props {c : ℕ} (hc : 2 ≤ c) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1 / 2) :
    let η₀ := ε / (2 * Real.log (2 * (c : ℝ) / ε))
    0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ η₀ * Real.log ((c : ℝ) / η₀) ≤ ε := by
  intro η₀
  have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hu_ge : Real.exp 1 ≤ 2 * (c : ℝ) / ε := by
    rw [le_div_iff₀ hε₀]; nlinarith [exp_one_le_four]
  have hlog_ge1 : 1 ≤ Real.log (2 * (c : ℝ) / ε) := by
    have hle := Real.log_le_log (Real.exp_pos 1) hu_ge; rwa [Real.log_exp] at hle
  have hlog_pos : 0 < Real.log (2 * (c : ℝ) / ε) := by linarith
  have hη₀_pos : 0 < η₀ := div_pos hε₀ (by positivity)
  have hη₀_le : η₀ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlog_le_u : Real.log (2 * (c : ℝ) / ε) ≤ 2 * (c : ℝ) / ε := by
    linarith [Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 2 * (c : ℝ)) hε₀)]
  have hc_div_le : (c : ℝ) / η₀ ≤ (2 * (c : ℝ) / ε) ^ 2 := by
    have hid : (c : ℝ) / η₀ = (2 * (c : ℝ) / ε) * Real.log (2 * (c : ℝ) / ε) := by
      dsimp [η₀]; field_simp [hε₀.ne', hlog_pos.ne']
    rw [hid, sq]; exact mul_le_mul_of_nonneg_left hlog_le_u (by positivity)
  have hlog_c_div : Real.log ((c : ℝ) / η₀) ≤ 2 * Real.log (2 * (c : ℝ) / ε) := by
    have hle := Real.log_le_log (div_pos (by linarith) hη₀_pos) hc_div_le
    rwa [Real.log_pow] at hle
  have hmul_le : η₀ * Real.log ((c : ℝ) / η₀) ≤ ε := by
    have hm := mul_le_mul_of_nonneg_left hlog_c_div hη₀_pos.le
    have hid : η₀ * (2 * Real.log (2 * (c : ℝ) / ε)) = ε := by
      dsimp [η₀]; field_simp [hlog_pos.ne']
    linarith
  exact ⟨hη₀_pos, hη₀_le, hmul_le⟩

end CoverThomasContinuity

/-! ### 2. 1-Bit Rademacher/Hadamard $\alpha$-LDP channel and simplex-projected estimator -/

section RademacherChannel

/-- Observation transcript $(s, \hat{z}) \in (\mathrm{Fin}\, c \to \mathrm{Bool}) \times
\mathrm{Bool}$ of a single user in the 1-bit Rademacher local randomizer: public random sign vector
$s$ and 1-bit randomized response $\hat{z}$. -/
abbrev RademacherObs (c : ℕ) : Type := (Fin c → Bool) × Bool

/-- Rademacher sign $\sigma(\mathrm{true}) = 1$, $\sigma(\mathrm{false}) = -1$. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `rademacherSign`. -/
lemma rademacherSign_def (b : Bool) : rademacherSign b = if b then 1 else -1 := rfl

@[simp, grind =] lemma rademacherSign_true : rademacherSign true = 1 := rfl
@[simp, grind =] lemma rademacherSign_false : rademacherSign false = -1 := rfl
@[simp] lemma rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by cases b <;> norm_num
@[simp] lemma abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by cases b <;> norm_num
@[simp] lemma rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by
  cases b <;> norm_num

/-- 1-bit user message kernel on `Bool` given public sign vector `s : Fin c → Bool`: keeps `s x`
with probability $e^\alpha / (e^\alpha + 1)$ and flips with probability $1 / (e^\alpha + 1)$. -/
def rademacherBitKernel (c : ℕ) (α : ℝ) (s : Fin c → Bool) (x : Fin c) (zHat : Bool) : ℝ :=
  if zHat = s x then Real.exp α / (Real.exp α + 1) else 1 / (Real.exp α + 1)

/-- Definitional unfolding of `rademacherBitKernel`. -/
lemma rademacherBitKernel_def (c : ℕ) (α : ℝ) (s : Fin c → Bool) (x : Fin c) (zHat : Bool) :
    rademacherBitKernel c α s x zHat =
      if zHat = s x then Real.exp α / (Real.exp α + 1) else 1 / (Real.exp α + 1) := rfl

/-- Pointwise evaluation of `rademacherBitKernel`. -/
@[simp, grind =]
lemma rademacherBitKernel_apply (c : ℕ) (α : ℝ) (s : Fin c → Bool) (x : Fin c) (zHat : Bool) :
    rademacherBitKernel c α s x zHat =
      if zHat = s x then Real.exp α / (Real.exp α + 1) else 1 / (Real.exp α + 1) := rfl

/-- Full transcript transition kernel of the 1-bit Rademacher $\alpha$-LDP channel on
$\mathrm{Fin}\, c$: uniform public coin $s \in (\mathrm{Fin}\, c \to \mathrm{Bool})$ paired with
the 1-bit randomized response $\hat{z} \in \mathrm{Bool}$. -/
def rademacherChannel (c : ℕ) (α : ℝ) (x : Fin c) (obs : RademacherObs c) : ℝ :=
  (1 / (2 : ℝ) ^ c) * rademacherBitKernel c α obs.1 x obs.2

/-- Definitional unfolding of `rademacherChannel`. -/
lemma rademacherChannel_def (c : ℕ) (α : ℝ) (x : Fin c) (obs : RademacherObs c) :
    rademacherChannel c α x obs = (1 / (2 : ℝ) ^ c) * rademacherBitKernel c α obs.1 x obs.2 := rfl

/-- Pointwise evaluation of `rademacherChannel`. -/
@[simp, grind =]
lemma rademacherChannel_apply (c : ℕ) (α : ℝ) (x : Fin c) (obs : RademacherObs c) :
    rademacherChannel c α x obs = (1 / (2 : ℝ) ^ c) * rademacherBitKernel c α obs.1 x obs.2 := rfl

private lemma rademacherBitKernel_isDiscreteMarkovKernel (c : ℕ) (α : ℝ) (s : Fin c → Bool) :
    IsDiscreteMarkovKernel (rademacherBitKernel c α s) := by
  have hden : 0 < Real.exp α + 1 := by positivity
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x zHat ↦ ?_, fun x ↦ ?_⟩
  · rw [rademacherBitKernel_apply]; split_ifs <;> positivity
  · rw [Fintype.sum_bool, rademacherBitKernel_apply, rademacherBitKernel_apply]
    cases hsx : s x <;> simp <;> field_simp [hden.ne']; ring

/-- For every $\alpha \in \mathbb{R}$, `rademacherChannel c α` is a discrete Markov kernel. -/
theorem rademacherChannel_isDiscreteMarkovKernel (c : ℕ) (α : ℝ) :
    IsDiscreteMarkovKernel (rademacherChannel c α) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x obs ↦ ?_, fun x ↦ ?_⟩
  · rw [rademacherChannel_apply]
    exact mul_nonneg (by positivity)
      ((rademacherBitKernel_isDiscreteMarkovKernel c α obs.1).nonneg _ _)
  · rw [Fintype.sum_prod_type]
    have hsum_s : ∀ s : Fin c → Bool,
        (∑ zHat : Bool, rademacherChannel c α x (s, zHat)) = 1 / (2 : ℝ) ^ c := fun s ↦ by
      simp_rw [rademacherChannel_apply]
      rw [← Finset.mul_sum, (rademacherBitKernel_isDiscreteMarkovKernel c α s).sum_eq_one x,
        mul_one]
    simp_rw [hsum_s]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel (by positivity)

private lemma rademacherBitKernel_isPureDP (c : ℕ) {α : ℝ} (hα : 0 ≤ α) (s : Fin c → Bool) :
    IsPureDP (fun _ _ : Fin c ↦ True) (rademacherBitKernel c α s) α := by
  rw [isPureDP_iff_pointwise]
  intro x x' _ zHat
  have h1 : 1 ≤ Real.exp α := Real.one_le_exp hα
  have hden : 0 < Real.exp α + 1 := by positivity
  rw [rademacherBitKernel_apply, rademacherBitKernel_apply]
  split_ifs
  · exact le_mul_of_one_le_left (by positivity) h1
  · exact le_of_eq (by ring)
  · exact (div_le_div_of_nonneg_right h1 hden.le).trans (le_mul_of_one_le_left (by positivity) h1)
  · exact le_mul_of_one_le_left (by positivity) h1

/-- For $\alpha \ge 0$, `rademacherChannel c α` satisfies $\alpha$-local differential privacy
(`IsPureDP`) across all pairs of inputs in $\mathrm{Fin}\, c$, while each user transmits a single
bit `obs.2 : Bool` (`Fintype.card Bool = 2`). -/
theorem rademacherChannel_isPureDP (c : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    IsPureDP (fun _ _ : Fin c ↦ True) (rademacherChannel c α) α := by
  rw [isPureDP_iff_pointwise]
  intro x x' _ obs
  rw [rademacherChannel_apply, rademacherChannel_apply]
  have hbit := (rademacherBitKernel_isPureDP c hα obs.1).pointwise (x := x) (x' := x') trivial obs.2
  calc (1 / (2 : ℝ) ^ c) * rademacherBitKernel c α obs.1 x obs.2
      ≤ (1 / (2 : ℝ) ^ c) * (Real.exp α * rademacherBitKernel c α obs.1 x' obs.2) :=
        mul_le_mul_of_nonneg_left hbit (by positivity)
    _ = Real.exp α * ((1 / (2 : ℝ) ^ c) * rademacherBitKernel c α obs.1 x' obs.2) := by ring

/-- $n$-user independent product channel applying `rademacherChannel c α` to each user's sample
in $\mathrm{Fin}\, c$. -/
def rademacherProdChannel (c : ℕ) (α : ℝ) (n : ℕ) (S : Fin n → Fin c)
    (T : Fin n → RademacherObs c) : ℝ :=
  ∏ i : Fin n, rademacherChannel c α (S i) (T i)

/-- Pointwise evaluation of `rademacherProdChannel`. -/
@[simp, grind =]
lemma rademacherProdChannel_apply (c : ℕ) (α : ℝ) (n : ℕ) (S : Fin n → Fin c)
    (T : Fin n → RademacherObs c) :
    rademacherProdChannel c α n S T = ∏ i : Fin n, rademacherChannel c α (S i) (T i) := rfl

/-- `rademacherProdChannel c α n` is a discrete Markov kernel for every $n \in \mathbb{N}$. -/
theorem rademacherProdChannel_isDiscreteMarkovKernel (c : ℕ) (α : ℝ) (n : ℕ) :
    IsDiscreteMarkovKernel (rademacherProdChannel c α n) := by
  have hK := rademacherChannel_isDiscreteMarkovKernel c α
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun S T ↦ Finset.prod_nonneg fun i _ ↦ hK.nonneg (S i) (T i), fun S ↦ ?_⟩
  simp_rw [rademacherProdChannel_apply]
  rw [← Fintype.prod_sum (fun (i : Fin n) (obs : RademacherObs c) ↦
    rademacherChannel c α (S i) obs)]
  exact Finset.prod_eq_one fun i _ ↦ hK.sum_eq_one (S i)

/-- For $\alpha \ge 0$, the $n$-user channel `rademacherProdChannel c α n` satisfies pure
$\alpha$-differential privacy under single-user dataset adjacency (`AdjacentDatasets`). -/
theorem rademacherProdChannel_isPureDP (c : ℕ) {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    IsPureDP AdjacentDatasets (rademacherProdChannel c α n) α := by
  have hK := rademacherChannel_isDiscreteMarkovKernel c α
  have hDP := rademacherChannel_isPureDP c hα
  rw [isPureDP_iff_pointwise]
  intro S S' hAdj T
  rw [adjacentDatasets_iff] at hAdj
  obtain ⟨i₀, hEq⟩ := hAdj
  simp_rw [rademacherProdChannel_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ rademacherChannel c α (S i) (T i))
      (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ rademacherChannel c α (S' i) (T i))
      (Finset.mem_univ i₀)]
  have hrest : (∏ i ∈ Finset.univ.erase i₀, rademacherChannel c α (S i) (T i)) =
      ∏ i ∈ Finset.univ.erase i₀, rademacherChannel c α (S' i) (T i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [hEq i (Finset.ne_of_mem_erase hi)]
  have hrest_nn : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, rademacherChannel c α (S' i) (T i) :=
    Finset.prod_nonneg fun i _ ↦ hK.nonneg (S' i) (T i)
  rw [hrest]
  have h0 := hDP.pointwise (x := S i₀) (x' := S' i₀) trivial (T i₀)
  calc rademacherChannel c α (S i₀) (T i₀) *
        ∏ i ∈ Finset.univ.erase i₀, rademacherChannel c α (S' i) (T i)
      ≤ (Real.exp α * rademacherChannel c α (S' i₀) (T i₀)) *
          ∏ i ∈ Finset.univ.erase i₀, rademacherChannel c α (S' i) (T i) :=
        mul_le_mul_of_nonneg_right h0 hrest_nn
    _ = Real.exp α * (rademacherChannel c α (S' i₀) (T i₀) *
          ∏ i ∈ Finset.univ.erase i₀, rademacherChannel c α (S' i) (T i)) := by ring

/-- Clamped and normalized simplex projection mapping any vector $v : \mathrm{Fin}\, c \to
\mathbb{R}$ onto the probability simplex on $\mathrm{Fin}\, c$. -/
def clampSimplexProj {c : ℕ} (v : Fin c → ℝ) : Fin c → ℝ :=
  let S : ℝ := ∑ y : Fin c, max (v y) 0
  if S = 0 then fun _ ↦ (c : ℝ)⁻¹ else fun y ↦ max (v y) 0 / S

/-- Unfolding formula for `clampSimplexProj`. -/
lemma clampSimplexProj_def {c : ℕ} (v : Fin c → ℝ) :
    clampSimplexProj v =
      let S : ℝ := ∑ y : Fin c, max (v y) 0
      if S = 0 then fun _ ↦ (c : ℝ)⁻¹ else fun y ↦ max (v y) 0 / S := rfl

/-- Whenever $c \ge 1$, `clampSimplexProj v` is a valid probability distribution on
$\mathrm{Fin}\, c$. -/
theorem isProbDist_clampSimplexProj {c : ℕ} (hc : 1 ≤ c) (v : Fin c → ℝ) :
    IsProbDist (clampSimplexProj v) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  rw [clampSimplexProj_def, isProbDist_iff]
  split_ifs with hS
  · exact ⟨fun _ ↦ by positivity, by simp [hc_pos.ne']⟩
  · have hS_pos : 0 < ∑ y : Fin c, max (v y) 0 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun y _ ↦ le_max_right _ _) (Ne.symm hS)
    exact ⟨fun y ↦ div_nonneg (le_max_right _ _) hS_pos.le,
      by rw [← Finset.sum_div, div_self hS_pos.ne']⟩

/-- Simplex projection via clamping and normalization expands $L^1$ error to any true
probability distribution $p$ by at most a factor of $2$:
$\|\Pi_{\Delta}(v) - p\|_1 \le 2 \|v - p\|_1$. -/
theorem l1_clampSimplexProj_sub_le {c : ℕ} (hc : 1 ≤ c) (v : Fin c → ℝ) {p : Fin c → ℝ}
    (hp : IsProbDist p) :
    ∑ y : Fin c, |clampSimplexProj v y - p y| ≤ 2 * ∑ y : Fin c, |v y - p y| := by
  set vPos : Fin c → ℝ := fun y ↦ max (v y) 0
  set S : ℝ := ∑ y : Fin c, vPos y
  have hclamp : ∀ y : Fin c, |vPos y - p y| ≤ |v y - p y| := fun y ↦ by
    dsimp [vPos]
    rcases le_total 0 (v y) with hv | hv
    · rw [max_eq_left hv]
    · rw [max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg (hp.nonneg y), abs_sub_comm,
        abs_of_nonneg (by linarith [hp.nonneg y])]
      linarith
  have hvPos_l1 : ∑ y : Fin c, |vPos y - p y| ≤ ∑ y : Fin c, |v y - p y| :=
    Finset.sum_le_sum fun y _ ↦ hclamp y
  rw [clampSimplexProj_def]
  dsimp only
  split_ifs with hS
  · have hvPos_zero : ∀ y : Fin c, vPos y = 0 := fun y ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ le_max_right (v z) 0).1
        hS y (Finset.mem_univ y)
    have hl1_eq : ∑ y : Fin c, |vPos y - p y| = 1 := by
      calc ∑ y : Fin c, |vPos y - p y| = ∑ y : Fin c, p y :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [hvPos_zero y, zero_sub, abs_neg, abs_of_nonneg (hp.nonneg y)]
        _ = 1 := hp.sum_eq_one
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have htri : ∑ y : Fin c, |(c : ℝ)⁻¹ - p y| ≤ 2 := by
      calc ∑ y : Fin c, |(c : ℝ)⁻¹ - p y| ≤ ∑ y : Fin c, ((c : ℝ)⁻¹ + p y) :=
          Finset.sum_le_sum fun y _ ↦ by
            simpa [abs_of_nonneg (by positivity : 0 ≤ (c : ℝ)⁻¹),
              abs_of_nonneg (hp.nonneg y)] using abs_sub ((c : ℝ)⁻¹) (p y)
        _ = (∑ _ : Fin c, (c : ℝ)⁻¹) + ∑ y : Fin c, p y := Finset.sum_add_distrib
        _ = 2 := by simp [hc_pos.ne', hp.sum_eq_one]; norm_num
    linarith
  · have hS_pos : 0 < S :=
      lt_of_le_of_ne (Finset.sum_nonneg fun y _ ↦ le_max_right _ _) (Ne.symm hS)
    have hscale : ∑ y : Fin c, |vPos y / S - vPos y| = |1 - S| := by
      have hterm : ∀ y : Fin c, |vPos y / S - vPos y| = vPos y * |1 / S - 1| := fun y ↦ by
        calc |vPos y / S - vPos y| = |vPos y * (1 / S - 1)| := by congr 1; ring
          _ = |vPos y| * |1 / S - 1| := abs_mul _ _
          _ = vPos y * |1 / S - 1| := by rw [abs_of_nonneg (le_max_right _ _)]
      simp_rw [hterm, ← Finset.sum_mul]
      calc S * |1 / S - 1| = |S| * |1 / S - 1| := by rw [abs_of_nonneg hS_pos.le]
        _ = |S * (1 / S - 1)| := (abs_mul _ _).symm
        _ = |1 - S| := by congr 1; field_simp [hS_pos.ne']
    have hS_diff : |1 - S| ≤ ∑ y : Fin c, |vPos y - p y| := by
      rw [show 1 - S = ∑ y : Fin c, (p y - vPos y) by rw [Finset.sum_sub_distrib, hp.sum_eq_one]]
      simpa [abs_sub_comm] using
        Finset.abs_sum_le_sum_abs (fun y : Fin c ↦ p y - vPos y) Finset.univ
    have htri : ∑ y : Fin c, |vPos y / S - p y| ≤
        ∑ y : Fin c, |vPos y / S - vPos y| + ∑ y : Fin c, |vPos y - p y| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ ↦ abs_sub_le (vPos y / S) (vPos y) (p y)
    linarith

/-- Unprojected empirical Rademacher estimator $\tilde{p}_y(\omega)$ on $\mathrm{Fin}\, c$ from
$n$ user transcripts $\omega : \mathrm{Fin}\, n \to \mathrm{RademacherObs}\, c$. -/
def rademacherRawEst (c : ℕ) (α : ℝ) (n : ℕ) (ω : Fin n → RademacherObs c) (y : Fin c) : ℝ :=
  ((Real.exp α + 1) / (Real.exp α - 1)) *
    ((1 / (n : ℝ)) * ∑ i : Fin n, rademacherSign ((ω i).1 y) * rademacherSign (ω i).2)

/-- Unfolding formula for `rademacherRawEst`. -/
lemma rademacherRawEst_def (c : ℕ) (α : ℝ) (n : ℕ) (ω : Fin n → RademacherObs c) (y : Fin c) :
    rademacherRawEst c α n ω y =
      ((Real.exp α + 1) / (Real.exp α - 1)) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, rademacherSign ((ω i).1 y) * rademacherSign (ω i).2) := rfl

/-- Simplex-projected 1-bit $\alpha$-LDP empirical distribution estimator $\hat{p}$ on
$\mathrm{Fin}\, c$. -/
def rademacherDistEst (c : ℕ) (α : ℝ) (n : ℕ) (ω : Fin n → RademacherObs c) : Fin c → ℝ :=
  clampSimplexProj (rademacherRawEst c α n ω)

/-- Unfolding formula for `rademacherDistEst`. -/
lemma rademacherDistEst_def (c : ℕ) (α : ℝ) (n : ℕ) (ω : Fin n → RademacherObs c) :
    rademacherDistEst c α n ω = clampSimplexProj (rademacherRawEst c α n ω) := rfl

/-- Whenever $c \ge 1$, `rademacherDistEst c α n ω` is a probability distribution on
$\mathrm{Fin}\, c$. -/
theorem isProbDist_rademacherDistEst {c : ℕ} (hc : 1 ≤ c) (α : ℝ) (n : ℕ)
    (ω : Fin n → RademacherObs c) :
    IsProbDist (rademacherDistEst c α n ω) :=
  isProbDist_clampSimplexProj hc _

/-- 1-bit $\alpha$-LDP Shannon entropy estimator $\hat{H}(\omega) = H(\hat{p}(\omega))$. -/
def rademacherEntropyEst (c : ℕ) (α : ℝ) (n : ℕ) (ω : Fin n → RademacherObs c) : ℝ :=
  finiteShannonEntropy (rademacherDistEst c α n ω)

/-- Unfolding formula for `rademacherEntropyEst`. -/
lemma rademacherEntropyEst_def (c : ℕ) (α : ℝ) (n : ℕ) (ω : Fin n → RademacherObs c) :
    rademacherEntropyEst c α n ω = finiteShannonEntropy (rademacherDistEst c α n ω) := rfl

end RademacherChannel

end Papers.arxiv_2305_07751
