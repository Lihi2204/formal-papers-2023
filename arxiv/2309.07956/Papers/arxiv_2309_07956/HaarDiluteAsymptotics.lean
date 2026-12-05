module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v1, https://arxiv.org/abs/2309.07956v1, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2309_07956.HaarPurity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dilute Poisson Asymptotics of Haar-Averaged Twisted Purity

This module formalizes the dilute / fixed-$k$ Poisson asymptotic analysis of the Haar-averaged
twisted purity $\langle \omega_k \rangle$ and its generating polynomial from Appendix E
(Eqs. (59)–(60), lines 698–707) of *Classifying fermionic states via many-body correlation measures*
(`arXiv:2309.07956v1`). All results are proved under standard Lean axioms.

## Main declarations

* `tendsto_haarAvgTwistedPurity_div_dilute`: dilute Poisson scaling
  $\langle \omega_k \rangle / \frac{(\rho(1 - \rho) l)^k}{k!} \to 1$ at fixed $k$ (Eq. (59)).
* `tendsto_haarAvgTwistedPurity_one_div`: first-order dilute limit
  $\langle \omega_1 \rangle / (\rho(1 - \rho) l) \to 1$.
* `tendsto_haarAvgTwistedPurity_div_one_pow`: Poisson factorial scaling
  $\langle \omega_k \rangle / (\langle \omega_1 \rangle^k / k!) \to 1$ (Eq. (59)).
* `tendsto_haarAvgTwistedPurity_genTerm_div_expTerm`,
  `tendsto_haarAvgTwistedPurity_genTrunc_div_expTrunc`: termwise and truncated generating-function
  comparisons with $\exp(\beta^2 \langle \omega_1 \rangle)$ (Eq. (60), line 704).

## Source correspondence

* Appendix E (`\label{app:Haar_purity}`, lines 698–707, Eqs. (59)–(60)):
  `tendsto_haarAvgTwistedPurity_div_dilute`, `tendsto_haarAvgTwistedPurity_one_div`,
  `tendsto_haarAvgTwistedPurity_div_one_pow`, `tendsto_haarAvgTwistedPurity_genTerm_div_expTerm`,
  `tendsto_haarAvgTwistedPurity_genTrunc_div_expTrunc`.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators Topology

/-! ### Dilute / small-$k$ Poisson limit (Eqs. (59)–(60)) -/

section DilutePoissonLimit

private lemma choose_cast_eq_factorial {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hk)
  push_cast at h; field_simp; linarith

private lemma cast_sub_div {l a : ℕ} (hal : a ≤ l) (hl : 0 < l) :
    ((l - a : ℕ) : ℝ) / (l : ℝ) = 1 - (a : ℝ) / (l : ℝ) := by
  rw [Nat.cast_sub hal, sub_div, div_self (Nat.cast_pos.mpr hl).ne']

private lemma tendsto_nat_of_div_tendsto_pos {l a : ℕ → ℕ} {α : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (ha : Filter.Tendsto (fun m ↦ (a m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 α))
    (hα : 0 < α) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine (Filter.Tendsto.pos_mul_atTop hα ha (tendsto_natCast_atTop_atTop.comp hl)).congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with m hm
  exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hm).ne'

private lemma eventually_lt_and_sub_tendsto {l a : ℕ → ℕ} {α : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (ha : Filter.Tendsto (fun m ↦ (a m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 α)) (hα1 : α < 1) :
    (∀ᶠ m in Filter.atTop, a m < l m) ∧
      Filter.Tendsto (fun m ↦ l m - a m) Filter.atTop Filter.atTop := by
  have hev : ∀ᶠ m in Filter.atTop, a m < l m := by
    filter_upwards [hl.eventually_gt_atTop 0, ha.eventually (Iio_mem_nhds hα1)] with m hm hlt
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hm)).mp hlt
  have hsub : Filter.Tendsto (fun m ↦ ((l m - a m : ℕ) : ℝ) / (l m : ℝ))
      Filter.atTop (𝓝 (1 - α)) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub ha).congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0, hev] with m hm hal
    exact (cast_sub_div hal.le hm).symm
  exact ⟨hev, tendsto_nat_of_div_tendsto_pos hl hsub (sub_pos.mpr hα1)⟩

private lemma tendsto_choose_atTop {l n : ℕ → ℕ} {ρ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun m ↦ ((l m).choose (n m) : ℝ)) Filter.atTop Filter.atTop := by
  have hchoose_ge : ∀ a b : ℕ, 1 ≤ b → b < a → a ≤ a.choose b := fun a b hb hba ↦ by
    induction a generalizing b with
    | zero => omega
    | succ a ih =>
      rcases (by omega : b = 1 ∨ b = a ∨ (2 ≤ b ∧ b < a)) with rfl | rfl | ⟨hb2, hba'⟩
      · simp
      · simp
      · cases b with | zero => omega | succ b' =>
          rw [Nat.choose_succ_succ]
          have h1 := ih b' (by omega) (by omega)
          have h2 := ih (b' + 1) (by omega) hba'
          rcases b' with _ | b''
          · omega
          · have : 1 ≤ a.choose (b'' + 1) := Nat.choose_pos (by omega); linarith
  have hn_top := tendsto_nat_of_div_tendsto_pos hl hn hρ0
  obtain ⟨hnl_ev, _⟩ := eventually_lt_and_sub_tendsto hl hn hρ1
  refine Filter.tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hl)
  filter_upwards [hn_top.eventually_ge_atTop 1, hnl_ev] with m hm1 hnl
  exact Nat.cast_le.mpr (hchoose_ge (l m) (n m) hm1 hnl)

private lemma choose_le_choose_of_add_le {l k n : ℕ} (hkn : k ≤ n) (hnkl : n + k ≤ l) :
    l.choose k ≤ l.choose n := by
  have hstep : ∀ {j : ℕ}, 2 * j + 1 ≤ l → l.choose j ≤ l.choose (j + 1) := fun {j} hj ↦ by
    have hle : l.choose j * (j + 1) ≤ l.choose j * (l - j) := Nat.mul_le_mul_left _ (by omega)
    rw [← Nat.choose_succ_right_eq l j] at hle
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos j)
  have hmono : ∀ {a b : ℕ}, a ≤ b → 2 * b ≤ l → l.choose a ≤ l.choose b := fun {a b} hab hb ↦ by
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; rfl
    | succ b ih =>
      rcases hab.eq_or_lt with rfl | hlt
      · rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans (hstep (by omega))
  by_cases h2n : 2 * n ≤ l
  · exact hmono hkn h2n
  · rw [← Nat.choose_symm (by omega : n ≤ l)]; exact hmono (by omega) (by omega)

private lemma term1_choose_eq_descFactorial {l n k : ℕ} (hkn : k ≤ n) (hnkl : n + k ≤ l) :
    ((n.choose k * (l - k).choose n : ℕ) : ℝ) / (l.choose n : ℝ) =
      (n.descFactorial k : ℝ) * ((l - n).descFactorial k : ℝ) /
        ((k.factorial : ℝ) * (l.descFactorial k : ℝ)) := by
  have hd : ∀ {a b : ℕ}, b ≤ a → (a.descFactorial b : ℝ) =
      (a.factorial : ℝ) / ((a - b).factorial : ℝ) := fun {a b} hba ↦ by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.factorial_mul_descFactorial hba)
    push_cast at h; field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (a - b))).ne']; linarith
  have hnlk : ((l - k).choose n : ℝ) =
      ((l - k).factorial : ℝ) / ((n.factorial : ℝ) * ((l - n - k).factorial : ℝ)) := by
    rw [choose_cast_eq_factorial (by omega : n ≤ l - k), show l - k - n = l - n - k by omega]
  have hne : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 :=
    fun m ↦ (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  push_cast
  rw [choose_cast_eq_factorial (by omega : n ≤ l), choose_cast_eq_factorial hkn, hnlk, hd hkn,
    hd (by omega : k ≤ l - n), hd (by omega : k ≤ l)]
  field_simp [hne l, hne k, hne n, hne (l - k), hne (l - n), hne (n - k), hne (l - n - k)]

private lemma tendsto_descFactorial_ratio (k : ℕ) {l n : ℕ → ℕ} {ρ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto
      (fun m ↦ (n m : ℕ).descFactorial k / ((l m).descFactorial k : ℝ) *
        (((l m - n m : ℕ).descFactorial k : ℝ) / (l m : ℝ) ^ k))
      Filter.atTop (𝓝 ((ρ * (1 - ρ)) ^ k)) := by
  have hlR : Filter.Tendsto (fun m ↦ (l m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hl
  obtain ⟨hnl_ev, hln_top⟩ := eventually_lt_and_sub_tendsto hl hn hρ1
  have hn_top := tendsto_nat_of_div_tendsto_pos hl hn hρ0
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_div : Filter.Tendsto (fun m ↦ (k : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (k : ℝ))).mul (tendsto_inv_atTop_zero.comp hlR)
    have h1 : Filter.Tendsto (fun m ↦ ((n m : ℝ) - k) / (l m : ℝ)) Filter.atTop (𝓝 ρ) := by
      simpa [sub_div] using hn.sub hk_div
    have h2 : Filter.Tendsto (fun m ↦ (((l m - n m : ℕ) : ℝ) - k) / (l m : ℝ))
        Filter.atTop (𝓝 (1 - ρ)) := by
      have hln : Filter.Tendsto (fun m ↦ ((l m - n m : ℕ) : ℝ) / (l m : ℝ))
          Filter.atTop (𝓝 (1 - ρ)) := by
        refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hn).congr' ?_
        filter_upwards [hl.eventually_gt_atTop 0, hnl_ev] with m hm hnl
        exact (cast_sub_div hnl.le hm).symm
      simpa [sub_div] using hln.sub hk_div
    have h3 : Filter.Tendsto (fun m ↦ ((l m : ℝ) - k) / (l m : ℝ)) Filter.atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hk_div; rw [sub_zero] at h
      refine h.congr' ?_; filter_upwards [hl.eventually_gt_atTop 0] with m hm
      rw [sub_div, div_self (Nat.cast_pos.mpr hm).ne']
    have hstep := (h1.mul h2).div h3 one_ne_zero; rw [div_one] at hstep
    have hmul := ih.mul hstep; rw [← pow_succ] at hmul
    refine hmul.congr' ?_
    filter_upwards [hl.eventually_gt_atTop k, hn_top.eventually_ge_atTop k,
      hln_top.eventually_ge_atTop k] with m hm hkn hln
    have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr (by omega)
    change ((n m : ℕ).descFactorial k : ℝ) / ((l m).descFactorial k : ℝ) *
        (((l m - n m : ℕ).descFactorial k : ℝ) / (l m : ℝ) ^ k) * _ = _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    push_cast; rw [Nat.cast_sub hkn, Nat.cast_sub hln, Nat.cast_sub hm.le]
    dsimp only [Pi.div_apply]
    field_simp [hmR.ne', sub_ne_zero.mpr (by exact_mod_cast (by omega : l m ≠ k) :
      (l m : ℝ) ≠ (k : ℝ))]

private lemma tendsto_choose_div_pow_atTop (k : ℕ) {l : ℕ → ℕ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m ↦ ((l m).choose (k + 1) : ℝ) / (l m : ℝ) ^ k)
      Filter.atTop Filter.atTop := by
  have hlR : Filter.Tendsto (fun m ↦ (l m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hl
  have hdesc : ∀ j : ℕ, Filter.Tendsto (fun m ↦ ((l m).descFactorial j : ℝ) / (l m : ℝ) ^ j)
      Filter.atTop (𝓝 1) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : Filter.Tendsto (fun m ↦ ((l m : ℝ) - j) / (l m : ℝ)) Filter.atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (j : ℝ))).mul (tendsto_inv_atTop_zero.comp hlR))
        rw [mul_zero, sub_zero] at h
        refine h.congr' ?_; filter_upwards [hl.eventually_gt_atTop 0] with m hm
        dsimp only [Function.comp_apply]; field_simp [(Nat.cast_pos.mpr hm).ne']
      have hmul := ih.mul hj; rw [one_mul] at hmul
      refine hmul.congr' ?_; filter_upwards [hl.eventually_gt_atTop j] with m hm
      rw [Nat.descFactorial_succ, pow_succ]; push_cast; rw [Nat.cast_sub hm.le]
      field_simp [(Nat.cast_pos.mpr (by omega : 0 < l m)).ne']
  have htop := (hlR.atTop_mul_pos one_pos (hdesc (k + 1))).atTop_mul_const
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))))
  refine htop.congr' ?_; filter_upwards [hl.eventually_gt_atTop (k + 1)] with m hm
  have hch : ((l m).choose (k + 1) : ℝ) =
      ((l m).descFactorial (k + 1) : ℝ) / ((k + 1).factorial : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ))
      (Nat.descFactorial_eq_factorial_mul_choose (l m) (k + 1))
    push_cast at h; field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))).ne']; linarith
  rw [hch, pow_succ]
  field_simp [(Nat.cast_pos.mpr (by omega : 0 < l m)).ne',
    (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))).ne']

/-- Dilute Poisson limit for $\langle \omega_k \rangle$ at fixed $k$ (Eq. (59)):
$\langle \omega_k \rangle / \frac{(\rho(1-\rho) l)^k}{k!} \to 1$. -/
theorem tendsto_haarAvgTwistedPurity_div_dilute (k : ℕ) {l n : ℕ → ℕ} {ρ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto
      (fun m ↦ haarAvgTwistedPurity (l m) (n m) k /
        ((ρ * (1 - ρ)) ^ k * (l m : ℝ) ^ k / (k.factorial : ℝ)))
      Filter.atTop (𝓝 1) := by
  have hn_top := tendsto_nat_of_div_tendsto_pos hl hn hρ0
  obtain ⟨hnl_ev, hln_top⟩ := eventually_lt_and_sub_tendsto hl hn hρ1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnl_ev] with m hnl; rw [haarAvgTwistedPurity_zero hnl.le]; simp
  · have hden := tendsto_choose_atTop hl hn hρ0 hρ1
    have hden_lim : Filter.Tendsto (fun m ↦ ((l m).choose (n m) : ℝ) /
        (((l m).choose (n m) : ℝ) + 2)) Filter.atTop (𝓝 1) := by
      have h2 : Filter.Tendsto (fun m ↦ 2 / ((l m).choose (n m) : ℝ)) Filter.atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hden)
      have hq := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add h2)
        (by norm_num : (1 : ℝ) + 0 ≠ 0)
      rw [add_zero, div_one] at hq
      refine hq.congr' ?_; filter_upwards [hden.eventually_gt_atTop 0] with m hd
      dsimp only [Pi.div_apply]; field_simp [hd.ne']
    have ht1_lim : Filter.Tendsto
        (fun m ↦ ((n m).choose k * (l m - k).choose (n m) : ℝ) / ((l m).choose (n m) : ℝ) /
          ((ρ * (1 - ρ)) ^ k * (l m : ℝ) ^ k / (k.factorial : ℝ)))
        Filter.atTop (𝓝 1) := by
      have hq := (tendsto_descFactorial_ratio k hl hn hρ0 hρ1).div_const ((ρ * (1 - ρ)) ^ k)
      rw [div_self (pow_ne_zero k (mul_pos hρ0 (sub_pos.mpr hρ1)).ne')] at hq
      refine hq.congr' ?_
      filter_upwards [hl.eventually_gt_atTop k, hn_top.eventually_ge_atTop k,
        hln_top.eventually_ge_atTop k, hnl_ev] with m hm hkn hln hnl
      have hnkl : n m + k ≤ l m := by have : k ≤ l m - n m := hln; omega
      rw [← Nat.cast_mul, term1_choose_eq_descFactorial hkn hnkl]
      field_simp [(Nat.cast_pos.mpr (by omega : 0 < l m)).ne',
        (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm.le)).ne',
        (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne',
        (pow_ne_zero k (mul_pos hρ0 (sub_pos.mpr hρ1)).ne')]
    have ht2_lim : Filter.Tendsto
        (fun m ↦ ((-1 : ℝ) ^ k * ((n m).choose k * (l m - n m).choose k : ℝ) /
            ((l m).choose (n m) : ℝ)) /
          ((ρ * (1 - ρ)) ^ k * (l m : ℝ) ^ k / (k.factorial : ℝ)))
        Filter.atTop (𝓝 0) := by
      have hbd0 := (tendsto_inv_atTop_zero.comp (tendsto_choose_div_pow_atTop k hl)).const_mul
        ((k.factorial : ℝ) / (ρ * (1 - ρ)) ^ k)
      rw [mul_zero] at hbd0
      refine squeeze_zero_norm' ?_ hbd0
      filter_upwards [hl.eventually_gt_atTop (k + 1), hn_top.eventually_ge_atTop (k + 1),
        hln_top.eventually_ge_atTop (k + 1), hnl_ev] with m hm hkn hln hnl
      have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbd1 : ((n m).choose k : ℝ) ≤ (l m : ℝ) ^ k := by
        have h1 : (n m).choose k ≤ (n m).descFactorial k :=
          Nat.descFactorial_eq_factorial_mul_choose _ _ ▸
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
        exact_mod_cast
          h1.trans ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hnl.le k))
      have hbd2 : ((l m - n m).choose k : ℝ) ≤ (l m : ℝ) ^ k := by
        have h1 : (l m - n m).choose k ≤ (l m - n m).descFactorial k :=
          Nat.descFactorial_eq_factorial_mul_choose _ _ ▸
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
        exact_mod_cast h1.trans ((Nat.descFactorial_le_pow _ _).trans
          (Nat.pow_le_pow_left (Nat.sub_le _ _) k))
      have hbd3 : ((l m).choose (k + 1) : ℝ) ≤ ((l m).choose (n m) : ℝ) :=
        Nat.cast_le.mpr (choose_le_choose_of_add_le hkn (by omega))
      have hch_pos : (0 : ℝ) < ((l m).choose (k + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hm.le)
      rw [Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by positivity), abs_of_pos (Nat.cast_pos.mpr
          (Nat.choose_pos hnl.le)), abs_of_pos (div_pos (mul_pos (pow_pos (mul_pos hρ0
          (sub_pos.mpr hρ1)) k) (pow_pos hmR k)) (Nat.cast_pos.mpr (Nat.factorial_pos k)))]
      calc ((n m).choose k : ℝ) * ((l m - n m).choose k : ℝ) / ((l m).choose (n m) : ℝ) /
            ((ρ * (1 - ρ)) ^ k * (l m : ℝ) ^ k / (k.factorial : ℝ))
          ≤ (l m : ℝ) ^ k * (l m : ℝ) ^ k / ((l m).choose (k + 1) : ℝ) /
              ((ρ * (1 - ρ)) ^ k * (l m : ℝ) ^ k / (k.factorial : ℝ)) := by gcongr
        _ = (k.factorial : ℝ) / (ρ * (1 - ρ)) ^ k *
              (((l m).choose (k + 1) : ℝ) / (l m : ℝ) ^ k)⁻¹ := by
            field_simp [hmR.ne', hch_pos.ne', (pow_ne_zero k (mul_pos hρ0 (sub_pos.mpr hρ1)).ne')]
    have hsum := (ht1_lim.add ht2_lim).mul hden_lim; rw [add_zero, one_mul] at hsum
    refine hsum.congr' ?_; filter_upwards [hnl_ev, hl.eventually_gt_atTop 0] with m hnl hm
    rw [haarAvgTwistedPurity_eq_cancelled hk hnl.le]
    field_simp [(Nat.cast_pos.mpr (Nat.choose_pos hnl.le)).ne',
      (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne',
      (pow_ne_zero k (mul_pos hρ0 (sub_pos.mpr hρ1)).ne'), (Nat.cast_pos.mpr hm).ne']

/-- First-order dilute limit $\langle \omega_1 \rangle / (\rho(1-\rho) l) \to 1$ (Eq. (59)). -/
theorem tendsto_haarAvgTwistedPurity_one_div {l n : ℕ → ℕ} {ρ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto
      (fun m ↦ haarAvgTwistedPurity (l m) (n m) 1 / (ρ * (1 - ρ) * (l m : ℝ)))
      Filter.atTop (𝓝 1) := by
  simpa using tendsto_haarAvgTwistedPurity_div_dilute 1 hl hn hρ0 hρ1

/-- Poisson factorial scaling $\langle \omega_k \rangle / (\langle \omega_1 \rangle^k / k!)
\to 1$ for fixed $k$ (Eq. (59)). -/
theorem tendsto_haarAvgTwistedPurity_div_one_pow (k : ℕ) {l n : ℕ → ℕ} {ρ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto
      (fun m ↦ haarAvgTwistedPurity (l m) (n m) k /
        ((haarAvgTwistedPurity (l m) (n m) 1) ^ k / (k.factorial : ℝ)))
      Filter.atTop (𝓝 1) := by
  have hk_lim := tendsto_haarAvgTwistedPurity_div_dilute k hl hn hρ0 hρ1
  have h1_lim := (tendsto_haarAvgTwistedPurity_one_div hl hn hρ0 hρ1).pow k
  rw [one_pow] at h1_lim
  have hq := hk_lim.div h1_lim one_ne_zero; rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0,
    (tendsto_haarAvgTwistedPurity_one_div hl hn hρ0 hρ1).eventually (Ioi_mem_nhds
      (by norm_num : (1 : ℝ) / 2 < 1))] with m hm h1pos
  have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
  have hw1 : 0 < haarAvgTwistedPurity (l m) (n m) 1 := by
    have : 0 < ρ * (1 - ρ) * (l m : ℝ) := mul_pos (mul_pos hρ0 (sub_pos.mpr hρ1)) hmR
    exact (div_pos_iff_of_pos_right this).mp (lt_trans (by norm_num) h1pos)
  dsimp only [Pi.div_apply, Pi.pow_apply]
  simp only [div_pow, mul_pow]
  field_simp [hmR.ne', (mul_pos hρ0 (sub_pos.mpr hρ1)).ne',
    (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne', hw1.ne']

/-- Termwise generating-polynomial comparison for fixed cutoff $K$ (line 704):
for $\beta \neq 0$, $(\langle \omega_k \rangle \beta^{2k}) /
((\beta^2 \langle \omega_1 \rangle)^k / k!) \to 1$. -/
theorem tendsto_haarAvgTwistedPurity_genTerm_div_expTerm (k : ℕ) (β : ℝ) (hβ : β ≠ 0)
    {l n : ℕ → ℕ} {ρ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto
      (fun m ↦ (haarAvgTwistedPurity (l m) (n m) k * β ^ (2 * k)) /
        ((β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ k / (k.factorial : ℝ)))
      Filter.atTop (𝓝 1) := by
  refine (tendsto_haarAvgTwistedPurity_div_one_pow k hl hn hρ0 hρ1).congr fun m ↦ ?_
  rw [mul_pow, show (β ^ 2) ^ k = β ^ (2 * k) by rw [← pow_mul]]
  field_simp [pow_ne_zero (2 * k) hβ]

private lemma tendsto_sum_range {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (N : ℕ)
    (hf : ∀ k, k < N → Filter.Tendsto (f k) Filter.atTop (𝓝 (g k))) :
    Filter.Tendsto (fun m ↦ ∑ k ∈ Finset.range N, f k m)
      Filter.atTop (𝓝 (∑ k ∈ Finset.range N, g k)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf N (Nat.lt_succ_self N))

/-- Truncated generating-polynomial comparison with the Taylor partial sum of
$\exp(\beta^2 \langle \omega_1 \rangle)$ (line 704). -/
theorem tendsto_haarAvgTwistedPurity_genTrunc_div_expTrunc (K : ℕ) (β : ℝ)
    {l n : ℕ → ℕ} {ρ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto
      (fun m ↦
        (∑ k ∈ Finset.range (K + 1), haarAvgTwistedPurity (l m) (n m) k * β ^ (2 * k)) /
          (∑ k ∈ Finset.range (K + 1),
            (β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ k / (k.factorial : ℝ)))
      Filter.atTop (𝓝 1) := by
  by_cases hβ : β = 0
  · subst hβ; obtain ⟨hnl_ev, _⟩ := eventually_lt_and_sub_tendsto hl hn hρ1
    refine tendsto_const_nhds.congr' ?_; filter_upwards [hnl_ev] with m hnl
    have hs1 : (∑ k ∈ Finset.range (K + 1),
        haarAvgTwistedPurity (l m) (n m) k * (0 : ℝ) ^ (2 * k)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [haarAvgTwistedPurity_zero hnl.le]
      · intro k _ hk; simp [show 2 * k ≠ 0 by omega]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos K)))
    have hs2 : (∑ k ∈ Finset.range (K + 1),
        ((0 : ℝ) ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ k / (k.factorial : ℝ)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos K)))
    rw [hs1, hs2, div_one]
  · have hlR : Filter.Tendsto (fun m ↦ (l m : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hl
    have hw1_top : Filter.Tendsto (fun m ↦ haarAvgTwistedPurity (l m) (n m) 1)
        Filter.atTop Filter.atTop := by
      have hmul := Filter.Tendsto.pos_mul_atTop one_pos
        (tendsto_haarAvgTwistedPurity_one_div hl hn hρ0 hρ1)
        (hlR.const_mul_atTop (mul_pos hρ0 (sub_pos.mpr hρ1)))
      refine hmul.congr' ?_; filter_upwards [hl.eventually_gt_atTop 0] with m hm
      field_simp [(Nat.cast_pos.mpr hm).ne', (mul_pos hρ0 (sub_pos.mpr hρ1)).ne']
    have hw_top := hw1_top.const_mul_atTop (sq_pos_of_ne_zero hβ)
    have hlow : ∀ k < K, Filter.Tendsto (fun m ↦
          ((β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ k / (k.factorial : ℝ)) /
            ((β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ K / (K.factorial : ℝ)))
          Filter.atTop (𝓝 0) := fun k hkK ↦ by
      have hinv := (tendsto_inv_atTop_zero.comp hw_top).pow (K - k)
      rw [zero_pow (by omega : K - k ≠ 0)] at hinv
      have hmul := hinv.const_mul ((K.factorial : ℝ) / (k.factorial : ℝ)); rw [mul_zero] at hmul
      refine hmul.congr' ?_; filter_upwards [hw_top.eventually_gt_atTop 0] with m hwm
      dsimp only [Function.comp_apply]
      rw [inv_pow, show (β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ K =
          (β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ k *
            (β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ (K - k) by
          rw [← pow_add, Nat.add_sub_cancel' hkK.le]]
      field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos k)).ne',
        (Nat.cast_pos.mpr (Nat.factorial_pos K)).ne', hwm.ne']
    have hnum_lim : Filter.Tendsto
        (fun m ↦ (∑ k ∈ Finset.range (K + 1), haarAvgTwistedPurity (l m) (n m) k * β ^ (2 * k)) /
          ((β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ K / (K.factorial : ℝ)))
        Filter.atTop (𝓝 1) := by
      have hs := tendsto_sum_range (K + 1) (f := fun k m ↦
          (haarAvgTwistedPurity (l m) (n m) k * β ^ (2 * k)) /
            ((β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ K / (K.factorial : ℝ)))
        (g := fun k ↦ if k = K then 1 else 0) fun k hkmem ↦ by
        rcases eq_or_ne k K with rfl | hkK
        · simpa using tendsto_haarAvgTwistedPurity_genTerm_div_expTerm k β hβ hl hn hρ0 hρ1
        · have h0 := (tendsto_haarAvgTwistedPurity_genTerm_div_expTerm k β hβ hl hn hρ0 hρ1).mul
            (hlow k (by omega))
          rw [one_mul] at h0
          simpa [hkK] using h0.congr' (by
            filter_upwards [hw_top.eventually_gt_atTop 0] with m hwm
            field_simp [pow_ne_zero k hwm.ne'])
      simpa [Finset.sum_div, Finset.sum_ite_eq'] using hs
    have hden_lim : Filter.Tendsto
        (fun m ↦ (∑ k ∈ Finset.range (K + 1),
            (β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ k / (k.factorial : ℝ)) /
          ((β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ K / (K.factorial : ℝ)))
        Filter.atTop (𝓝 1) := by
      have hs := tendsto_sum_range (K + 1) (f := fun k m ↦
          ((β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ k / (k.factorial : ℝ)) /
            ((β ^ 2 * haarAvgTwistedPurity (l m) (n m) 1) ^ K / (K.factorial : ℝ)))
        (g := fun k ↦ if k = K then 1 else 0) fun k hkmem ↦ by
        rcases eq_or_ne k K with rfl | hkK
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hw_top.eventually_gt_atTop 0] with m hwm
          simp [div_self (div_pos (pow_pos hwm k)
            (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne']
        · simpa [hkK] using hlow k (by omega)
      simpa [Finset.sum_div, Finset.sum_ite_eq'] using hs
    have hq := hnum_lim.div hden_lim one_ne_zero; rw [div_one] at hq
    refine hq.congr' ?_; filter_upwards [hw_top.eventually_gt_atTop 0] with m hwm
    dsimp only [Pi.div_apply]
    field_simp [(div_pos (pow_pos hwm K) (Nat.cast_pos.mpr (Nat.factorial_pos K))).ne']

end DilutePoissonLimit

end Papers.arxiv_2309_07956
