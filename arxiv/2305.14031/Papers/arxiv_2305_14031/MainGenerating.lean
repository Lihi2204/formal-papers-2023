module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Lu Yan, "Generating functions
   of multiple $t$-star values of general level", arXiv:2305.14031,
   https://arxiv.org/abs/2305.14031, DOI: https://doi.org/10.1016/j.aam.2025.102853. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14031.BetaKernel
public import Papers.arxiv_2305_14031.Defs
public import Papers.arxiv_2305_14031.FiniteGenerating
public import Papers.arxiv_2305_14031.LimitTransfer

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Main Generating Function and Explicit Evaluation Theorems (Theorems 3.4 and 3.5)

This module proves the two main theorems of Section 3 of Li and Yan's
*Generating functions of multiple $t$-star values of general level* (`arXiv:2305.14031`):
* **Lemma 3.3 (sharp domain)** (`lemma_3_3_general`, `main.tex:521-529`): growth estimate for
  $\widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{z})$ on the sharp domain $d \ge 1 \lor 2a < N$;
* **Theorem 3.4** (`theorem_3_4`, `theorem_3_4_general`, `main.tex:568-576`): explicit series
  representation of $D(\boldsymbol{c}; \boldsymbol{z})$ (absolutely convergent for $d \ge 1$, and
  convergent in the sharp domain $d \ge 1 \lor a < N$ via Abel summation);
* **Theorem 3.5** (`theorem_3_5`, `theorem_3_5_general`, `main.tex:580-588`): explicit series
  representation of $t_{N,a}^\star(\{2\}^{b_0}, c_1, \{2\}^{b_1}, \ldots, c_d, \{2\}^{b_d})$
  (absolutely convergent for $d \ge 1 \lor b_0 \ge 1$, and convergent in the sharp domain
  $d \ge 1 \lor b_0 \ge 1 \lor a < N$).

## Main declarations

- `tendsto_alt_poch_div_mul_of_lt`
- `lemma_3_3_general`
- `theorem_3_4`, `theorem_3_4_hasSum`, `theorem_3_4_general`
- `theorem_3_5`, `theorem_3_5_hasSum`, `theorem_3_5_general`
-/

@[expose] public section

namespace Papers.arxiv_2305_14031

open Filter Finset Topology

/-! ### Leibniz Alternating Series Test and Depth-$0$ ($a < N$) Convergence -/

private theorem leibniz_alternating_converges {u : ℕ → ℝ} (hu_nonneg : ∀ k, 0 ≤ u k)
    (hu_anti : Antitone u) (hu_zero : Tendsto u atTop (𝓝 0)) :
    ∃ S : ℝ, Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * u k)
      atTop (𝓝 S) := by
  let s : ℕ → ℝ := fun K => ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * u k
  let e : ℕ → ℝ := fun m => s (2 * m)
  let o : ℕ → ℝ := fun m => s (2 * m + 1)
  have he_step : ∀ m, e (m + 1) ≤ e m := by
    intro m
    have h1 : e (m + 1) = e m - u (2 * m + 1) + u (2 * m + 2) := by
      dsimp only [e, s]
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hpow1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      have hpow2 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, hpow1, hpow2]
      ring
    have hle : u (2 * m + 2) ≤ u (2 * m + 1) := hu_anti (by omega)
    linarith
  have ho_step : ∀ m, o m ≤ o (m + 1) := by
    intro m
    have h1 : o (m + 1) = o m + u (2 * m + 2) - u (2 * m + 3) := by
      dsimp only [o, s]
      rw [show 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hpow2 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
      have hpow3 : (-1 : ℝ) ^ (2 * m + 3) = -1 := by
        rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega,
        show 2 * m + 2 + 1 = 2 * m + 3 by omega, hpow2, hpow3]
      ring
    have hle : u (2 * m + 3) ≤ u (2 * m + 2) := hu_anti (by omega)
    linarith
  have heo : ∀ m, o m ≤ e m := by
    intro m
    have h1 : o m = e m - u (2 * m + 1) := by
      simp only [o, e, s, Finset.sum_range_succ]
      have hpow1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hpow1]; ring
    linarith [hu_nonneg (2 * m + 1)]
  have ho_mono : Monotone o := monotone_nat_of_le_succ ho_step
  have he_anti : Antitone e := antitone_nat_of_succ_le he_step
  have ho_bdd : BddAbove (Set.range o) := by
    refine ⟨e 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (heo m).trans (he_anti (Nat.zero_le m))
  set S := ⨆ m, o m
  have ho_tend : Tendsto o atTop (𝓝 S) := tendsto_atTop_ciSup ho_mono ho_bdd
  have hdiff : Tendsto (fun m => e m - o m) atTop (𝓝 0) := by
    have hsub : ∀ m, e m - o m = u (2 * m + 1) := by
      intro m
      simp only [o, e, s, Finset.sum_range_succ]
      have hpow1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hpow1]; ring
    simp_rw [hsub]
    have h2m1 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m => by change m ≤ 2 * m + 1; omega) tendsto_id
    exact hu_zero.comp h2m1
  have he_tend : Tendsto e atTop (𝓝 S) := by
    have h1 := ho_tend.add hdiff
    simpa [add_sub_cancel] using h1
  refine ⟨S, ?_⟩
  rw [Metric.tendsto_atTop] at ho_tend he_tend ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := ho_tend ε hε
  obtain ⟨M₂, hM₂⟩ := he_tend ε hε
  refine ⟨2 * max M₁ M₂ + 1, fun K hK => ?_⟩
  rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : M₂ ≤ m := by omega
    simpa [e, two_mul] using hM₂ m hm
  · have hm : M₁ ≤ m := by omega
    simpa [o] using hM₁ m hm

private theorem poch_div_fact_mul_antitone {N a : ℕ} (ha : 1 ≤ a) (haN : a < N) :
    Antitone (fun k : ℕ =>
      (ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) / ((k.factorial : ℝ) * (N * k + a : ℝ))) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have h2aN : (0 : ℝ) < (2 * a : ℝ) / N := by positivity
  have hpoch := ascPochhammer_eval_pos h2aN k
  have hfact : (0 : ℝ) < k.factorial := by positivity
  have hNk : (0 : ℝ) < N * k + a := by positivity
  have hNk1 : (0 : ℝ) < N * (k + 1 : ℕ) + a := by positivity
  have hfact1 : (0 : ℝ) < (k + 1).factorial := by positivity
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hlt : ((2 * a : ℝ) / N + k) * (N * k + a : ℝ) ≤
      ((k : ℝ) + 1) * (N * ((k : ℝ) + 1) + a) := by
    have hdiff :
        ((k : ℝ) + 1) * (N * ((k : ℝ) + 1) + a) -
          ((2 * a : ℝ) / N + k) * (N * k + a : ℝ) =
        ((N : ℝ) - a) * (2 * (k : ℝ) + 1 + 2 * (a : ℝ) / N) := by
      field_simp [hN.ne']; ring
    have hNa : (0 : ℝ) < (N : ℝ) - a := by
      have : (a : ℝ) < N := by exact_mod_cast haN
      linarith
    have hfac : (0 : ℝ) < 2 * (k : ℝ) + 1 + 2 * (a : ℝ) / N := by positivity
    linarith [mul_pos hNa hfac]
  have hprod_nonneg : 0 ≤ (ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) * (k.factorial : ℝ) := by
    positivity
  have hkey := mul_le_mul_of_nonneg_left hlt hprod_nonneg
  linarith

private theorem prod_range_eq_ascPochhammer (s : ℝ) (k : ℕ) :
    ∏ j ∈ Finset.range k, (s + j) = (ascPochhammer ℝ k).eval s := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ascPochhammer_succ_eval]

private theorem poch_div_fact_mul_tendsto_zero {N a : ℕ} (ha : 1 ≤ a) (haN : a < N) :
    Tendsto (fun k : ℕ =>
      (ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) / ((k.factorial : ℝ) * (N * k + a : ℝ)))
      atTop (𝓝 0) := by
  set s : ℝ := (2 * a : ℝ) / N
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_lt : s < 2 := by
    dsimp only [s]
    rw [div_lt_iff₀ hN]
    have : (a : ℝ) < N := by exact_mod_cast haN
    linarith
  have hGamma : Tendsto (Real.GammaSeq s) atTop (𝓝 (Real.Gamma s)) :=
    Real.GammaSeq_tendsto_Gamma s
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  have heq : ∀ᶠ k : ℕ in atTop,
      (ascPochhammer ℝ k).eval s / ((k.factorial : ℝ) * (N * k + a : ℝ)) =
        (Real.GammaSeq s k)⁻¹ *
          (((k : ℝ) ^ (s - 2)) *
            (((k : ℝ) / ((k : ℝ) + s)) * ((k : ℝ) / (N * k + a : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hGeq : Real.GammaSeq s k =
        (k : ℝ) ^ s * (k.factorial : ℝ) / (ascPochhammer ℝ (k + 1)).eval s := by
      rw [Real.GammaSeq, prod_range_eq_ascPochhammer]
    have hks : (0 : ℝ) < (k : ℝ) + s := by positivity
    have hNk : (0 : ℝ) < N * k + a := by positivity
    have hpoch1 : (ascPochhammer ℝ (k + 1)).eval s =
        (ascPochhammer ℝ k).eval s * (s + k) := by
      rw [ascPochhammer_succ_eval]
    rw [hGeq, hpoch1, inv_div]
    have hrpow : (k : ℝ) ^ (s - 2) = (k : ℝ) ^ s / ((k : ℝ) * (k : ℝ)) := by
      rw [Real.rpow_sub hk_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [hrpow]
    have hpow_ne : ((k : ℝ) ^ s) ≠ 0 := (Real.rpow_pos_of_pos hk_pos s).ne'
    have hfact_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hk_pos.ne', hks.ne', hNk.ne', hpow_ne, hfact_ne]
    ring
  have h1 : Tendsto (fun k : ℕ => (Real.GammaSeq s k)⁻¹) atTop (𝓝 (Real.Gamma s)⁻¹) :=
    hGamma.inv₀ hG_pos.ne'
  have h2 : Tendsto (fun k : ℕ => (k : ℝ) ^ (s - 2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 2 - s by linarith)).comp
      tendsto_natCast_atTop_atTop
    refine h.congr fun k => ?_
    dsimp only [Function.comp_apply]
    congr 1; ring
  have h3 : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + s)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) + s / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    have hinv' : Tendsto (fun k : ℕ => ((1 : ℝ) + s / (k : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using hinv.inv₀ one_ne_zero
    refine hinv'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    field_simp [hk_pos.ne']
  have h4 : Tendsto (fun k : ℕ => (k : ℝ) / (N * k + a : ℝ)) atTop (𝓝 (1 / N : ℝ)) := by
    have hinv : Tendsto (fun k : ℕ => (N : ℝ) + (a : ℝ) / (k : ℝ)) atTop (𝓝 ((N : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    have hinv' := hinv.inv₀ hN.ne'
    rw [← one_div] at hinv'
    refine hinv'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    field_simp [hk_pos.ne']
  have hprod := h1.mul (h2.mul (h3.mul h4))
  simp only [zero_mul, mul_zero] at hprod
  exact hprod.congr' (heq.mono fun k hk => hk.symm)

/-- Convergence of the alternating Pochhammer series
$\sum_{k=0}^\infty (-1)^k \frac{(2a/N)_k}{k!(Nk+a)}$ for $1 \le a < N$. -/
theorem tendsto_alt_poch_div_mul_of_lt {N a : ℕ} (ha : 1 ≤ a) (haN : a < N) :
    ∃ S : ℝ, Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1),
      (-1 : ℝ) ^ k * ((ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) /
        ((k.factorial : ℝ) * (N * k + a : ℝ)))) atTop (𝓝 S) := by
  refine leibniz_alternating_converges (fun k => ?_) (poch_div_fact_mul_antitone ha haN)
    (poch_div_fact_mul_tendsto_zero ha haN)
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2aN : (0 : ℝ) < (2 * a : ℝ) / N := by positivity
  exact div_nonneg (ascPochhammer_eval_pos h2aN k).le (by positivity)

private theorem tildeD_d_zero_eq {N a : ℕ} (c : Fin 0 → ℕ) (z : Fin 1 → ℂ) (k₀ : ℕ) :
    tildeD N a c z k₀ =
      (((ascPochhammer ℝ k₀).eval ((2 * a : ℝ) / N) /
          ((k₀.factorial : ℝ) * (N * k₀ + a : ℝ)) : ℝ) : ℂ) *
        (2 * (-1 : ℂ) ^ k₀ * ((N * k₀ + a : ℂ) ^ 2 / ((N * k₀ + a : ℂ) ^ 2 - (z 0) ^ 2))) := by
  rw [tildeD_def]
  let e : AntitoneChain 0 k₀ ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => ⟨k₀, Nat.lt_succ_self k₀⟩, fun _ _ _ => le_rfl, rfl⟩
      left_inv := fun k => by
        ext i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        exact k.2.2.symm
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e _ (fun _ : Unit =>
    (((ascPochhammer ℝ k₀).eval ((2 * a : ℝ) / N) /
        ((k₀.factorial : ℝ) * (N * k₀ + a : ℝ)) : ℝ) : ℂ) *
      (2 * (-1 : ℂ) ^ k₀ * ((N * k₀ + a : ℂ) ^ 2 / ((N * k₀ + a : ℂ) ^ 2 - (z 0) ^ 2))))]
  · simp
  · intro k
    have hk0 : (k.1 0 : ℕ) = k₀ := k.2.2
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast, hk0, Fin.prod_univ_one]
    rw [prevIndex_zero, deltaIdx_d_zero, hk0]
    have hc0 : cExt c (0 : Fin 1).castSucc = 1 := cExt_zero c
    rw [hc0]
    simp only [Nat.reduceSub, List.replicate_zero, wHash_neg_one, Complex.ofReal_ofNat]
    have hpow : (-1 : ℂ) ^ (k₀ * 3) = (-1 : ℂ) ^ k₀ := by
      rw [mul_comm, pow_mul]; norm_num
    have hzpow : ((N * k₀ + a : ℂ) ^ (((3 : ℕ) : ℤ) - 1)) = (N * k₀ + a : ℂ) ^ 2 := by
      have h2 : (((3 : ℕ) : ℤ) - 1) = ((2 : ℕ) : ℤ) := by norm_num
      rw [h2, zpow_natCast]
    rw [hpow, hzpow]
    ring

/-- **Lemma 3.3 (sharp domain)** (`main.tex:521-529`):
for $1 \le a \le N$, $d \in \mathbb{N}_0$, $\boldsymbol{c} \in (\mathbb{N}\setminus\{2\})^d$ with
$c_1 \ge 3$ (when $d \ge 1$), $\boldsymbol{z} \in \mathbb{C}^{d+1}$ with $\|z_j\| < 1$, and under
the sharp condition $d \ge 1 \lor 2a < N$, there exist $\varepsilon, p, q, C \in \mathbb{R}$ with
$p > 1$ and $\varepsilon, C > 0$ such that
$$\|\widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{z})\|
  < \frac{C \log^q(Nk_0 + N + a)}{k_0^p + \varepsilon}$$
for all $k_0 \in \mathbb{N}_0$. (At $d = 0$ with $2a \ge N$, $|\widetilde{D}_{k_0}|$ decays only
like $k_0^{2a/N - 2}$ with exponent $2 - 2a/N \le 1$; see `Errata.lean`.) -/
theorem lemma_3_3_general {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (hc0 : ∀ h : 0 < d, 3 ≤ c ⟨0, h⟩)
    (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) (hsharp : 1 ≤ d ∨ 2 * a < N) :
    ∃ ε p q C : ℝ, 1 < p ∧ 0 < ε ∧ 0 < C ∧ ∀ k₀ : ℕ,
      ‖tildeD N a c z k₀‖ < C * (Real.log (N * k₀ + N + a : ℝ)) ^ q / ((k₀ : ℝ) ^ p + ε) := by
  cases d with
  | succ d => exact lemma_3_3 ha1 haN (Nat.succ_pos d) c hc (hc0 (Nat.succ_pos d)) z hz
  | zero =>
    have h2aN : 2 * a < N := hsharp.resolve_left (by omega)
    set s : ℝ := (2 * a : ℝ) / N
    set p : ℝ := 2 - s
    have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hs_pos : 0 < s := by dsimp only [s]; positivity
    have hs_lt_one : s < 1 := by
      dsimp only [s]; rw [div_lt_one hN]; exact_mod_cast h2aN
    have hp : 1 < p := by dsimp only [p]; linarith
    have hp_pos : 0 < p := by linarith
    have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
    have hpoch_lim : Tendsto (fun k : ℕ =>
        (k : ℝ) ^ p * ((ascPochhammer ℝ k).eval s / ((k.factorial : ℝ) * (N * k + a : ℝ))))
        atTop (𝓝 ((Real.Gamma s)⁻¹ * (1 * (1 / (N : ℝ))))) := by
      have h1 : Tendsto (fun k : ℕ => (Real.GammaSeq s k)⁻¹) atTop (𝓝 (Real.Gamma s)⁻¹) :=
        (Real.GammaSeq_tendsto_Gamma s).inv₀ hG_pos.ne'
      have h3 : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + s)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun k : ℕ => (1 : ℝ) + s / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at hinv
        refine (by simpa using hinv.inv₀ one_ne_zero :
          Tendsto (fun k : ℕ => ((1 : ℝ) + s / (k : ℝ))⁻¹) atTop (𝓝 1)).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk1
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
        field_simp [hk_pos.ne']
      have h4 : Tendsto (fun k : ℕ => (k : ℝ) / (N * k + a : ℝ)) atTop (𝓝 (1 / (N : ℝ))) := by
        have hinv : Tendsto (fun k : ℕ => (N : ℝ) + (a : ℝ) / (k : ℝ)) atTop (𝓝 ((N : ℝ) + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at hinv
        have hinv' := hinv.inv₀ hN.ne'
        rw [← one_div] at hinv'
        refine hinv'.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk1
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
        field_simp [hk_pos.ne']
      refine (h1.mul (h3.mul h4)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hGeq : Real.GammaSeq s k =
          (k : ℝ) ^ s * (k.factorial : ℝ) / (ascPochhammer ℝ (k + 1)).eval s := by
        rw [Real.GammaSeq, prod_range_eq_ascPochhammer]
      have hpoch1 : (ascPochhammer ℝ (k + 1)).eval s = (ascPochhammer ℝ k).eval s * (s + k) :=
        ascPochhammer_succ_eval k s
      have hrpow : (k : ℝ) ^ p * (k : ℝ) ^ s = (k : ℝ) * (k : ℝ) := by
        rw [← Real.rpow_add hk_pos, show p + s = ((2 : ℕ) : ℝ) by dsimp only [p]; ring,
          Real.rpow_natCast, sq]
      have hks : (0 : ℝ) < (k : ℝ) + s := by positivity
      have hNk : (0 : ℝ) < N * k + a := by positivity
      have hpow_ne : ((k : ℝ) ^ s) ≠ 0 := (Real.rpow_pos_of_pos hk_pos s).ne'
      have hfact_ne : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [hGeq, hpoch1, inv_div]
      field_simp [hk_pos.ne', hks.ne', hNk.ne', hpow_ne, hfact_ne]
      rw [sq, ← hrpow]
      ring
    have hfac_lim : Tendsto (fun k : ℕ => ((k : ℝ) ^ p + 1) / (k : ℝ) ^ p) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) + (k : ℝ) ^ (-p)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add ((tendsto_rpow_neg_atTop hp_pos).comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hkp : (k : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hk_pos p).ne'
      rw [Real.rpow_neg hk_pos.le]
      field_simp [hkp]
    have hprod_lim : Tendsto (fun k : ℕ =>
        ((k : ℝ) ^ p + 1) * ((ascPochhammer ℝ k).eval s / ((k.factorial : ℝ) * (N * k + a : ℝ))))
        atTop (𝓝 (1 * ((Real.Gamma s)⁻¹ * (1 * (1 / (N : ℝ)))))) := by
      refine (hfac_lim.mul hpoch_lim).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hkp : (k : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hk_pos p).ne'
      field_simp [hkp]
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hprod_lim).subset_closedBall 0
    have hz_pos : 0 < 1 - ‖z 0‖ ^ 2 := by nlinarith [hz 0, norm_nonneg (z 0)]
    let α : ℝ := 2 * (1 - ‖z 0‖ ^ 2)⁻¹
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    let C : ℝ := α * (|B| + 1)
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    refine ⟨1, p, 0, C, hp, one_pos, hC_pos, fun k₀ => ?_⟩
    rw [Real.rpow_zero, mul_one]
    have hden_pos : 0 < (k₀ : ℝ) ^ p + 1 := by
      have : 0 ≤ (k₀ : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg k₀) p
      linarith
    rw [lt_div_iff₀ hden_pos]
    have hpoch_nn : 0 ≤ (ascPochhammer ℝ k₀).eval s / ((k₀.factorial : ℝ) * (N * k₀ + a : ℝ)) :=
      div_nonneg (ascPochhammer_eval_pos hs_pos k₀).le (by positivity)
    have hnorm_tilde : ‖tildeD N a c z k₀‖ ≤
        α * ((ascPochhammer ℝ k₀).eval s / ((k₀.factorial : ℝ) * (N * k₀ + a : ℝ))) := by
      rw [tildeD_d_zero_eq, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        mul_one, Complex.norm_ofNat, Complex.norm_of_nonneg hpoch_nn, norm_div, norm_pow]
      have hNk_pos : (0 : ℝ) < N * k₀ + a := by positivity
      have hNk_ge : (1 : ℝ) ≤ N * k₀ + a := by
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
        have : (0 : ℝ) ≤ N * k₀ := by positivity
        linarith
      have hNk_norm : ‖(N * k₀ + a : ℂ)‖ = (N * k₀ + a : ℝ) := by
        have : (N * k₀ + a : ℂ) = (((N * k₀ + a : ℝ) : ℂ)) := by push_cast; rfl
        rw [this, Complex.norm_of_nonneg hNk_pos.le]
      rw [hNk_norm]
      have hsub_ge : (N * k₀ + a : ℝ) ^ 2 * (1 - ‖z 0‖ ^ 2) ≤
          ‖(N * k₀ + a : ℂ) ^ 2 - (z 0) ^ 2‖ := by
        have hrev := norm_sub_norm_le ((N * k₀ + a : ℂ) ^ 2) ((z 0) ^ 2)
        rw [norm_pow, norm_pow, hNk_norm] at hrev
        have hsq : (1 : ℝ) ≤ (N * k₀ + a : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ‖z 0‖]
      have hfrac_le : (N * k₀ + a : ℝ) ^ 2 / ‖(N * k₀ + a : ℂ) ^ 2 - (z 0) ^ 2‖ ≤
          (1 - ‖z 0‖ ^ 2)⁻¹ := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hsub_ge)]
        have : (N * k₀ + a : ℝ) ^ 2 * (1 - ‖z 0‖ ^ 2) * (1 - ‖z 0‖ ^ 2)⁻¹ =
            (N * k₀ + a : ℝ) ^ 2 := by field_simp [hz_pos.ne']
        nlinarith [inv_pos.mpr hz_pos]
      dsimp only [α]
      have hstep := mul_le_mul_of_nonneg_left hfrac_le (show 0 ≤ 2 *
        ((ascPochhammer ℝ k₀).eval s / ((k₀.factorial : ℝ) * (N * k₀ + a : ℝ))) by positivity)
      linarith
    have hmem := hB ⟨k₀, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have hB_le : ((k₀ : ℝ) ^ p + 1) *
        ((ascPochhammer ℝ k₀).eval s / ((k₀.factorial : ℝ) * (N * k₀ + a : ℝ))) ≤ |B| :=
      (le_abs_self _).trans (hmem.trans (le_abs_self B))
    calc
      ‖tildeD N a c z k₀‖ * ((k₀ : ℝ) ^ p + 1)
          ≤ α * ((ascPochhammer ℝ k₀).eval s / ((k₀.factorial : ℝ) * (N * k₀ + a : ℝ))) *
              ((k₀ : ℝ) ^ p + 1) := mul_le_mul_of_nonneg_right hnorm_tilde hden_pos.le
      _ = α * (((k₀ : ℝ) ^ p + 1) *
            ((ascPochhammer ℝ k₀).eval s / ((k₀.factorial : ℝ) * (N * k₀ + a : ℝ)))) := by ring
      _ ≤ α * |B| := mul_le_mul_of_nonneg_left hB_le hα_pos.le
      _ < α * (|B| + 1) := by nlinarith

private theorem tildeDCoef_d_zero_eq {N a : ℕ} (c : Fin 0 → ℕ) (b : Fin 1 → ℕ) (k₀ : ℕ) :
    tildeDCoef N a c b k₀ =
      2 * ((-1 : ℝ) ^ k₀ * ((ascPochhammer ℝ k₀).eval ((2 * a : ℝ) / N) /
        ((k₀.factorial : ℝ) * (N * k₀ + a : ℝ))) /
        ((N * k₀ + a : ℝ) ^ (2 * b 0))) := by
  rw [tildeDCoef_def]
  let e : AntitoneChain 0 k₀ ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => ⟨k₀, Nat.lt_succ_self k₀⟩, fun _ _ _ => le_rfl, rfl⟩
      left_inv := fun k => by
        ext i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        exact k.2.2.symm
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e _ (fun _ : Unit =>
    2 * ((-1 : ℝ) ^ k₀ * ((ascPochhammer ℝ k₀).eval ((2 * a : ℝ) / N) /
      ((k₀.factorial : ℝ) * (N * k₀ + a : ℝ))) /
      ((N * k₀ + a : ℝ) ^ (2 * b 0))))]
  · simp
  · intro k
    have hk0 : (k.1 0 : ℕ) = k₀ := k.2.2
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast, hk0, Fin.prod_univ_one]
    rw [prevIndex_zero, deltaIdx_d_zero, hk0]
    have hc0 : cExt c (0 : Fin 1).castSucc = 1 := cExt_zero c
    rw [hc0]
    simp only [Nat.reduceSub, List.replicate_zero, wHash_neg_one, Nat.add_sub_cancel]
    have hpow : (-1 : ℝ) ^ (k₀ * 3) = (-1 : ℝ) ^ k₀ := by
      rw [mul_comm, pow_mul]; norm_num
    rw [hpow]
    ring

private theorem tendsto_sum_tildeD_d_zero_of_lt {N a : ℕ} (ha : 1 ≤ a) (haN : a < N)
    (c : Fin 0 → ℕ) (z : Fin 1 → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    ∃ S : ℂ, Tendsto (fun K : ℕ => ∑ k₀ ∈ Finset.range (K + 1), tildeD N a c z k₀)
      atTop (𝓝 S) := by
  let u : ℕ → ℝ := fun k =>
    (ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) / ((k.factorial : ℝ) * (N * k + a : ℝ))
  let f₁ : ℕ → ℂ := fun k => (2 : ℂ) * ((-1 : ℂ) ^ k * (u k : ℂ))
  let f₂ : ℕ → ℂ := fun k =>
    (2 : ℂ) * ((-1 : ℂ) ^ k * (u k : ℂ)) * ((z 0) ^ 2 / ((N * k + a : ℂ) ^ 2 - (z 0) ^ 2))
  have hsplit : ∀ k, tildeD N a c z k = f₁ k + f₂ k := by
    intro k
    rw [tildeD_d_zero_eq]
    have hNk : (1 : ℝ) ≤ N * k + a := by
      exact_mod_cast (by omega : 1 ≤ N * k + a)
    have hden_ne : (N * k + a : ℂ) ^ 2 - (z 0) ^ 2 ≠ 0 := by
      intro h0
      have hsq : (N * k + a : ℂ) ^ 2 = (z 0) ^ 2 := sub_eq_zero.1 h0
      have hnorm := congrArg norm hsq
      simp only [norm_pow] at hnorm
      have h1 : (1 : ℝ) ≤ ‖(N * k + a : ℂ)‖ := by
        rw [show (N * k + a : ℂ) = ((N * k + a : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact hNk
      have hz0 : ‖z 0‖ < 1 := hz 0
      nlinarith [norm_nonneg (z 0)]
    dsimp only [f₁, f₂, u]
    field_simp [hden_ne]
    ring
  obtain ⟨S₁, hS₁⟩ := tendsto_alt_poch_div_mul_of_lt ha haN
  have hconv₁ : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), f₁ k)
      atTop (𝓝 ((2 : ℂ) * (S₁ : ℂ))) := by
    have hc := (Complex.continuous_ofReal.tendsto S₁).comp hS₁
    have h2 := tendsto_const_nhds (x := (2 : ℂ)) |>.mul hc
    refine h2.congr fun K => ?_
    dsimp only [Function.comp_apply, f₁]
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  have hsum₂ : Summable f₂ := by
    have hhz0 : ‖z 0‖ < 1 := hz 0
    have hε : 0 < 1 - ‖z 0‖ ^ 2 := by nlinarith [norm_nonneg (z 0)]
    have hcomp : Summable (fun k : ℕ => (2 * ‖z 0‖ ^ 2 / (1 - ‖z 0‖ ^ 2)) *
        (1 / ((k + 1 : ℝ) ^ 2))) := by
      have hbase : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ 2)⁻¹) := by
        have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ (2 : ℕ))⁻¹) :=
          Real.summable_nat_pow_inv.2 one_lt_two
        exact ((summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) 1).2 h1).congr
          fun k => by push_cast; rfl
      simpa [one_div] using hbase.mul_left (2 * ‖z 0‖ ^ 2 / (1 - ‖z 0‖ ^ 2))
    refine Summable.of_norm_bounded hcomp fun k => ?_
    dsimp only [f₂]
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_pow,
      Complex.norm_ofNat, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real]
    have hu_le : ‖u k‖ ≤ 1 := by
      have hu_nn : 0 ≤ u k := by
        have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have h2aN : (0 : ℝ) < (2 * a : ℝ) / N := by positivity
        exact div_nonneg (ascPochhammer_eval_pos h2aN k).le (by positivity)
      rw [Real.norm_of_nonneg hu_nn]
      exact poch_div_factorial_mul_le_one ha haN.le k
    have hNk_ge : (k + 1 : ℝ) ≤ (N * k + a : ℝ) := by
      have : 1 ≤ N := by omega
      exact_mod_cast (by nlinarith : k + 1 ≤ N * k + a)
    have hden_ge : (1 - ‖z 0‖ ^ 2) * (k + 1 : ℝ) ^ 2 ≤ ‖(N * k + a : ℂ) ^ 2 - (z 0) ^ 2‖ := by
      have htri : ‖(N * k + a : ℂ) ^ 2‖ - ‖(z 0) ^ 2‖ ≤ ‖(N * k + a : ℂ) ^ 2 - (z 0) ^ 2‖ :=
        norm_sub_norm_le _ _
      have hnormN : ‖(N * k + a : ℂ) ^ 2‖ = (N * k + a : ℝ) ^ 2 := by
        rw [norm_pow, show (N * k + a : ℂ) = ((N * k + a : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hnormN, norm_pow] at htri
      have hsq : (k + 1 : ℝ) ^ 2 ≤ (N * k + a : ℝ) ^ 2 := by nlinarith
      have h1le : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hden_pos : 0 < (1 - ‖z 0‖ ^ 2) * (k + 1 : ℝ) ^ 2 := by positivity
    calc
      2 * ‖u k‖ * (‖z 0‖ ^ 2 / ‖(N * k + a : ℂ) ^ 2 - (z 0) ^ 2‖)
          ≤ 2 * 1 * (‖z 0‖ ^ 2 / ((1 - ‖z 0‖ ^ 2) * (k + 1 : ℝ) ^ 2)) := by
            gcongr
      _ = 2 * ‖z 0‖ ^ 2 / (1 - ‖z 0‖ ^ 2) * (1 / (k + 1 : ℝ) ^ 2) := by
            have hk1 : (k + 1 : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [hε.ne', hk1]
  have hconv₂ : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), f₂ k)
      atTop (𝓝 (∑' k, f₂ k)) :=
    (hsum₂.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine ⟨(2 : ℂ) * (S₁ : ℂ) + ∑' k, f₂ k, ?_⟩
  have hadd := hconv₁.add hconv₂
  refine hadd.congr fun K => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => (hsplit k).symm

/-! ### Theorem 3.4 (`main.tex:568-576`) -/

/-- **Theorem 3.4** (`main.tex:568-576`, `HasSum` form for $d \ge 1$):
for $1 \le a \le N$, $d \ge 1$, $c_i \in \mathbb{N} \setminus \{2\}$ with $c_1 \ge 3$, and
$|z_j| < 1$, the series
$\frac{N}{B(a/N,a/N)} \sum_{k_0=0}^\infty \widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{z})$
converges absolutely to $D(\boldsymbol{c}; \boldsymbol{z})$. -/
theorem theorem_3_4_hasSum {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ} (hd : 1 ≤ d)
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (hc0 : 3 ≤ c ⟨0, by omega⟩)
    (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    HasSum
      (fun k₀ : ℕ =>
        (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N) : ℝ) : ℂ) *
          tildeD N a c z k₀)
      (genFun N a c z) := by
  have hsum_norm := summable_norm_tildeD ha haN hd c hc hc0 z hz
  have hsum : Summable (tildeD N a c z) := hsum_norm.of_norm
  have hlim₁ : Tendsto (fun n : ℕ => finiteGenFun N a n c z) atTop (𝓝 (genFun N a c z)) :=
    lemma_3_1 ha haN c hc (fun _ => hc0) z hz
  have hlim₂ :
      Tendsto (fun n : ℕ => finiteGenFunRHS N a n c z) atTop
        (𝓝 ((((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N) : ℝ) : ℂ) *
          ∑' k₀ : ℕ, tildeD N a c z k₀)) := by
    rw [Complex.ofReal_div]
    exact tendsto_sum_betaKernel_mul_of_summable ha haN (tildeD N a c z) hsum
  have heq : ∀ n : ℕ, finiteGenFun N a n c z = finiteGenFunRHS N a n c z :=
    fun n => theorem_2_3 N a n ha haN c hc z hz
  have hval :
      genFun N a c z =
        (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N) : ℝ) : ℂ) *
          ∑' k₀ : ℕ, tildeD N a c z k₀ :=
    tendsto_nhds_unique hlim₁ (hlim₂.congr fun n => (heq n).symm)
  rw [hval]
  exact hsum.hasSum.mul_left _

/-- **Theorem 3.4** (`main.tex:568-576`, `tsum` form for $d \ge 1$):
$$D(\boldsymbol{c}; \boldsymbol{z}) =
  \frac{N}{B(a/N, a/N)} \sum_{k_0 = 0}^\infty \widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{z}).$$
-/
theorem theorem_3_4 {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ} (hd : 1 ≤ d)
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (hc0 : 3 ≤ c ⟨0, by omega⟩)
    (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    genFun N a c z =
      (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N) : ℝ) : ℂ) *
        ∑' k₀ : ℕ, tildeD N a c z k₀ := by
  have h := (theorem_3_4_hasSum ha haN hd c hc hc0 z hz).tsum_eq
  rw [tsum_mul_left] at h
  exact h.symm

/-- **Theorem 3.4** (sharp general form for $d \ge 1 \lor a < N$):
partial sums
$\frac{N}{B(a/N, a/N)} \sum_{k_0 = 0}^K \widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{z})$
converge to $D(\boldsymbol{c}; \boldsymbol{z})$. (At $d = 0, a = N$, the series diverges; see
`Errata.lean`.) -/
theorem theorem_3_4_general {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2)
    (hc0 : ∀ h : 0 < d, 3 ≤ c ⟨0, h⟩) (hsharp : 1 ≤ d ∨ a < N)
    (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    Tendsto
      (fun K : ℕ =>
        (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N) : ℝ) : ℂ) *
          ∑ k₀ ∈ Finset.range (K + 1), tildeD N a c z k₀)
      atTop (𝓝 (genFun N a c z)) := by
  rcases hsharp with hd | hlt
  · have hhas := theorem_3_4_hasSum ha haN hd c hc (hc0 hd) z hz
    have ht := (hhas.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine ht.congr fun K => ?_
    dsimp only [Function.comp_apply]
    rw [Finset.mul_sum]
  · cases d with
    | zero =>
      obtain ⟨S, hS⟩ := tendsto_sum_tildeD_d_zero_of_lt ha hlt c z hz
      have hlim₁ : Tendsto (fun n : ℕ => finiteGenFun N a n c z) atTop (𝓝 (genFun N a c z)) :=
        lemma_3_1 ha haN c hc hc0 z hz
      have hlim₂ :
          Tendsto (fun n : ℕ => finiteGenFunRHS N a n c z) atTop
            (𝓝 ((((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N) : ℝ) : ℂ) * S)) := by
        rw [Complex.ofReal_div]
        exact tendsto_sum_betaKernel_mul_of_tendsto_sum ha haN (tildeD N a c z) S hS
      have heq : ∀ n : ℕ, finiteGenFun N a n c z = finiteGenFunRHS N a n c z :=
        fun n => theorem_2_3 N a n ha haN c hc z hz
      have hval :
          genFun N a c z =
            (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N) : ℝ) : ℂ) * S :=
        tendsto_nhds_unique hlim₁ (hlim₂.congr fun n => (heq n).symm)
      rw [hval]
      exact tendsto_const_nhds.mul hS
    | succ d' =>
      have hd : 1 ≤ d' + 1 := Nat.succ_pos d'
      have hhas := theorem_3_4_hasSum ha haN hd c hc (hc0 hd) z hz
      have ht := (hhas.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      refine ht.congr fun K => ?_
      dsimp only [Function.comp_apply]
      rw [Finset.mul_sum]

/-! ### Theorem 3.5 (`main.tex:580-588`) -/

private theorem twoBlockList_mem_pos {d : ℕ} (c : Fin d → ℕ)
    (hc : ∀ i, 1 ≤ c i) (b : Fin (d + 1) → ℕ) :
    ∀ r ∈ twoBlockList c b, 1 ≤ r := by
  induction d with
  | zero =>
    intro r hr
    simp only [twoBlockList_zero, List.mem_replicate] at hr
    omega
  | succ d' ih =>
    intro r hr
    rw [twoBlockList_succ, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · rw [List.mem_replicate] at hr; omega
    · exact hc 0
    · exact ih (fun i => c i.succ) (fun i => hc i.succ) (fun i => b i.succ) r hr

private theorem twoBlockList_admissible {d : ℕ} (c : Fin d → ℕ)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ)
    (hc1 : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) :
    (∀ r ∈ twoBlockList c b, 1 ≤ r) ∧
      (∀ hne : twoBlockList c b ≠ [], 2 ≤ (twoBlockList c b).head hne) := by
  refine ⟨twoBlockList_mem_pos c (fun i => (hc i).1) b, ?_⟩
  intro hne
  cases d with
  | zero =>
    cases hb0 : b 0 with
    | zero => simp [twoBlockList_zero, hb0] at hne
    | succ k => simp [twoBlockList_zero, hb0, List.replicate_succ]
  | succ d' =>
    cases hb0 : b 0 with
    | zero =>
      have hc3 : 3 ≤ c 0 := hc1 (Nat.succ_pos d') hb0
      simp [twoBlockList_succ, hb0]
      omega
    | succ k =>
      simp [twoBlockList_succ, hb0, List.replicate_succ]

/-- **Theorem 3.5** (`main.tex:580-588`, `HasSum` form for $d \ge 1 \lor b_0 \ge 1$):
for $1 \le a \le N$, $c_i \in \mathbb{N} \setminus \{2\}$ with $c_1 \ge 3$ if $b_0 = 0$ and
$d \ge 1$, and $d \ge 1 \lor b_0 \ge 1$, the series
$\frac{N}{B(a/N, a/N)} \sum_{k_0=0}^\infty \widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{b})$
converges absolutely to $t_{N,a}^\star(\{2\}^{b_0}, c_1, \{2\}^{b_1}, \ldots, c_d, \{2\}^{b_d})$. -/
theorem theorem_3_5_hasSum {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ)
    (hc1 : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) (hpos : 1 ≤ d ∨ 1 ≤ b 0) :
    HasSum
      (fun k₀ : ℕ =>
        ((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
          tildeDCoef N a c b k₀)
      (tStarLevelN N a (twoBlockList c b)) := by
  have hadm := twoBlockList_admissible c hc b hc1
  have hsum_abs := summable_abs_tildeDCoef ha haN c hc b hc1 hpos
  have hsum : Summable (tildeDCoef N a c b) := hsum_abs.of_abs
  have hlim₁ :
      Tendsto (fun n : ℕ => finiteTStarLevelN N a n (twoBlockList c b)) atTop
        (𝓝 (tStarLevelN N a (twoBlockList c b))) :=
    tendsto_finiteTStarLevelN ha haN hadm.1 hadm.2
  have hlim₂ :
      Tendsto (fun n : ℕ => finiteCoefRHS N a n c b) atTop
        (𝓝 (((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
          ∑' k₀ : ℕ, tildeDCoef N a c b k₀)) :=
    tendsto_sum_betaKernel_mul_real_of_summable ha haN (tildeDCoef N a c b) hsum
  have heq : ∀ n : ℕ, finiteTStarLevelN N a n (twoBlockList c b) = finiteCoefRHS N a n c b :=
    fun n => corollary_2_4 N a n ha haN c hc b
  have hval :
      tStarLevelN N a (twoBlockList c b) =
        ((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
          ∑' k₀ : ℕ, tildeDCoef N a c b k₀ :=
    tendsto_nhds_unique hlim₁ (hlim₂.congr fun n => (heq n).symm)
  rw [hval]
  exact hsum.hasSum.mul_left _

/-- **Theorem 3.5** (`main.tex:580-588`, `tsum` form for $d \ge 1 \lor b_0 \ge 1$):
$$t_{N,a}^\star(\{2\}^{b_0}, c_1, \{2\}^{b_1}, \ldots, c_d, \{2\}^{b_d}) =
  \frac{N}{B(a/N, a/N)} \sum_{k_0 = 0}^\infty \widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{b}).$$
-/
theorem theorem_3_5 {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ)
    (hc1 : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) (hpos : 1 ≤ d ∨ 1 ≤ b 0) :
    tStarLevelN N a (twoBlockList c b) =
      ((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
        ∑' k₀ : ℕ, tildeDCoef N a c b k₀ := by
  have h := (theorem_3_5_hasSum ha haN c hc b hc1 hpos).tsum_eq
  rw [tsum_mul_left] at h
  exact h.symm

/-- **Theorem 3.5** (sharp general form for $d \ge 1 \lor b_0 \ge 1 \lor a < N$):
partial sums
$\frac{N}{B(a/N, a/N)} \sum_{k_0=0}^K \widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{b})$
converge to $t_{N,a}^\star(\{2\}^{b_0}, c_1, \{2\}^{b_1}, \ldots, c_d, \{2\}^{b_d})$. (At
$d = 0, b_0 = 0, a = N$, the series diverges; see `Errata.lean`.) -/
theorem theorem_3_5_general {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ)
    (hc1 : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) (hsharp : 1 ≤ d ∨ 1 ≤ b 0 ∨ a < N) :
    Tendsto
      (fun K : ℕ =>
        ((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
          ∑ k₀ ∈ Finset.range (K + 1), tildeDCoef N a c b k₀)
      atTop (𝓝 (tStarLevelN N a (twoBlockList c b))) := by
  rcases hsharp with hd | hb0 | hlt
  · have hhas := theorem_3_5_hasSum ha haN c hc b hc1 (Or.inl hd)
    have ht := (hhas.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine ht.congr fun K => ?_
    dsimp only [Function.comp_apply]; rw [Finset.mul_sum]
  · have hhas := theorem_3_5_hasSum ha haN c hc b hc1 (Or.inr hb0)
    have ht := (hhas.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine ht.congr fun K => ?_
    dsimp only [Function.comp_apply]; rw [Finset.mul_sum]
  · by_cases hpos : 1 ≤ d ∨ 1 ≤ b 0
    · have hhas := theorem_3_5_hasSum ha haN c hc b hc1 hpos
      have ht := (hhas.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      refine ht.congr fun K => ?_
      dsimp only [Function.comp_apply]; rw [Finset.mul_sum]
    · push Not at hpos
      have hd0 : d = 0 := by omega
      have hb0 : b 0 = 0 := by omega
      subst hd0
      obtain ⟨S, hS⟩ := tendsto_alt_poch_div_mul_of_lt ha hlt
      have hS2 : Tendsto (fun K : ℕ => ∑ k₀ ∈ Finset.range (K + 1), tildeDCoef N a c b k₀)
          atTop (𝓝 (2 * S)) := by
        have h := tendsto_const_nhds (x := (2 : ℝ)) |>.mul hS
        refine h.congr fun K => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₀ _ => ?_
        rw [tildeDCoef_d_zero_eq, hb0]
        simp
      have hadm := twoBlockList_admissible c hc b hc1
      have hlim₁ :
          Tendsto (fun n : ℕ => finiteTStarLevelN N a n (twoBlockList c b)) atTop
            (𝓝 (tStarLevelN N a (twoBlockList c b))) :=
        tendsto_finiteTStarLevelN ha haN hadm.1 hadm.2
      have hlim₂ := tendsto_sum_betaKernel_mul_real_of_tendsto_sum ha haN
        (tildeDCoef N a c b) (2 * S) hS2
      have heq : ∀ n : ℕ, finiteTStarLevelN N a n (twoBlockList c b) = finiteCoefRHS N a n c b :=
        fun n => corollary_2_4 N a n ha haN c hc b
      have hval :
          tStarLevelN N a (twoBlockList c b) =
            ((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) * (2 * S) :=
        tendsto_nhds_unique hlim₁ (hlim₂.congr fun n => (heq n).symm)
      rw [hval]
      exact tendsto_const_nhds.mul hS2

end Papers.arxiv_2305_14031
