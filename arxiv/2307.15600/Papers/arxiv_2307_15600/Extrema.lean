module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2307_15600.CandidateSets
public import Papers.arxiv_2307_15600.ZetaOrdering

import Mathlib.Topology.Order.IntermediateValue

/-!
# Closed-Form Extrema $z_{\min}(c)$, $z_{\max}(c)$, and Exact Range of $z(x)$

Formalizes the second half of Section 4.3 (*Finding the extrema of $z(x)$*) of Mike Day,
*Generalising the Fast Reciprocal Square Root Algorithm* (`arXiv:2307.15600v1`): closed-form
index and extremum functions $z_{\min}(c)$ and $z_{\max}(c)$, ordering across $\zeta_{r,k}(c)$,
universal bounds, attainment under coprimality, and the exact closed-interval range
$z((0, \infty)) = [z_{\min}(c), z_{\max}(c)]$.

## Main declarations

- `Papers.arxiv_2307_15600.alphaParam`, `Papers.arxiv_2307_15600.betaParam`,
  `Papers.arxiv_2307_15600.gammaParam`, `Papers.arxiv_2307_15600.rAlpha`,
  `Papers.arxiv_2307_15600.rGamma`, `Papers.arxiv_2307_15600.zMin`,
  `Papers.arxiv_2307_15600.zMax`: closed-form index and extremum functions with positivity and
  integer-shift scaling identities.
- `Papers.arxiv_2307_15600.zeta_pred_strictMono`,
  `Papers.arxiv_2307_15600.zeta_pred_mono`, `Papers.arxiv_2307_15600.zMin_le_zeta`,
  `Papers.arxiv_2307_15600.zeta_le_zMax`, `Papers.arxiv_2307_15600.zMin_lt_zMax`: ordering
  across $\zeta_{r,k}(c)$ and strict inequality $z_{\min}(c) < z_{\max}(c)$.
- `Papers.arxiv_2307_15600.zMin_le_auxZOfX`, `Papers.arxiv_2307_15600.auxZOfX_le_zMax`,
  `Papers.arxiv_2307_15600.zMin_le_auxZ`, `Papers.arxiv_2307_15600.auxZ_le_zMax`: universal
  bounds on `auxZOfX` and `auxZ`.
- `Papers.arxiv_2307_15600.zMin_mem_cand`, `Papers.arxiv_2307_15600.zMax_mem_candD`,
  `Papers.arxiv_2307_15600.exists_auxZ_eq_zMin`,
  `Papers.arxiv_2307_15600.exists_auxZ_eq_zMax`,
  `Papers.arxiv_2307_15600.range_auxZOfX_eq_Icc`,
  `Papers.arxiv_2307_15600.image_auxZ_Ioi_eq_Icc`: attainment and exact closed-interval range
  under $\gcd(a, b) = 1$.

## Source correspondence

- Section 4.3 (`finding_extrema.tex`, Eqs. `\eqref{eq:alpha-beta-gamma}`,
  `\eqref{eq:zmin-candidates}`, `\eqref{eq:zmax-candidates}`,
  `\eqref{eq:z_min}`–`\eqref{eq:r_gamma}`):
  `alphaParam`, `betaParam`, `gammaParam`, `rAlpha`, `rGamma`, `zMin`, `zMax`, `zMin_lt_zMax`,
  `zMin_le_auxZOfX`, `auxZOfX_le_zMax`, `zMin_le_auxZ`, `auxZ_le_zMax`, `zMin_mem_cand`,
  `zMax_mem_candD`, `exists_auxZ_eq_zMin`, `exists_auxZ_eq_zMax`, `range_auxZOfX_eq_Icc`,
  `image_auxZ_Ioi_eq_Icc`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_15600

@[expose] public section

/-! ### Closed-form expressions for $z_{\min}(c)$ and $z_{\max}(c)$ -/

/-- The smaller integer exponent parameter $\alpha = \min(a, b)$. -/
def alphaParam (a b : ℕ) : ℕ :=
  min a b

/-- The larger integer exponent parameter $\beta = \max(a, b)$. -/
def betaParam (a b : ℕ) : ℕ :=
  max a b

/-- The sum exponent parameter $\gamma = a + b$. -/
def gammaParam (a b : ℕ) : ℕ :=
  a + b

/-- The minimizing residue index $r_\alpha(c)$ for $z_{\min}(c)$: $0$ if $\{c\} < t_0(\alpha)$
and $\alpha - 1$ otherwise. -/
noncomputable def rAlpha (a b : ℕ) (c : ℝ) : ℕ :=
  if Int.fract c < t0 (min a b : ℝ) then 0 else min a b - 1

/-- The maximizing residue index $r_\gamma(c)$ for $z_{\max}(c)$: $\bar{r}(\gamma)$ if
$\{c\} < t_1(\gamma)$ and $\bar{r}(\gamma) - 1$ otherwise. -/
noncomputable def rGamma (a b : ℕ) (c : ℝ) : ℕ :=
  if Int.fract c < t1 (a + b) then rBar (a + b) else rBar (a + b) - 1

/-- Closed-form minimum $z_{\min}(c) = \zeta_{r_\alpha(c), \min(a, b)}(c)$ of the auxiliary
function $z$. -/
noncomputable def zMin (a b : ℕ) (c : ℝ) : ℝ :=
  zeta (rAlpha a b c) (min a b) c

/-- Closed-form maximum $z_{\max}(c) = \zeta_{r_\gamma(c), a + b}(c)$ of the auxiliary
function $z$. -/
noncomputable def zMax (a b : ℕ) (c : ℝ) : ℝ :=
  zeta (rGamma a b c) (a + b) c

lemma alphaParam_def (a b : ℕ) : alphaParam a b = min a b := rfl

lemma betaParam_def (a b : ℕ) : betaParam a b = max a b := rfl

lemma gammaParam_def (a b : ℕ) : gammaParam a b = a + b := rfl

lemma rAlpha_def (a b : ℕ) (c : ℝ) :
    rAlpha a b c = if Int.fract c < t0 (min a b : ℝ) then 0 else min a b - 1 := rfl

lemma rGamma_def (a b : ℕ) (c : ℝ) :
    rGamma a b c = if Int.fract c < t1 (a + b) then rBar (a + b) else rBar (a + b) - 1 := rfl

lemma zMin_def (a b : ℕ) (c : ℝ) : zMin a b c = zeta (rAlpha a b c) (min a b) c := rfl

lemma zMax_def (a b : ℕ) (c : ℝ) : zMax a b c = zeta (rGamma a b c) (a + b) c := rfl

/-- For $a, b > 0$, $\alpha = \min(a, b) > 0$. -/
lemma alphaParam_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < alphaParam a b :=
  lt_min ha hb

/-- Ordering $\alpha \le \beta$. -/
lemma alphaParam_le_betaParam (a b : ℕ) : alphaParam a b ≤ betaParam a b :=
  min_le_max

/-- Strict ordering $\beta < \gamma$ when $a, b > 0$. -/
lemma betaParam_lt_gammaParam {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    betaParam a b < gammaParam a b := by
  rw [betaParam_def, gammaParam_def]
  omega

/-- Identity $\alpha + \beta = \gamma$. -/
@[simp, grind =]
lemma alphaParam_add_betaParam (a b : ℕ) : alphaParam a b + betaParam a b = gammaParam a b :=
  min_add_max a b

/-- For $a, b > 0$, the minimizing residue index satisfies $r_\alpha(c) < \min(a, b)$. -/
theorem rAlpha_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    rAlpha a b c < min a b := by
  have hmin : 0 < min a b := lt_min ha hb
  rw [rAlpha_def]
  split_ifs <;> omega

/-- Bounds $\bar{r}(a + b) - 1 \le r_\gamma(c) \le \bar{r}(a + b)$ on the maximizing index. -/
theorem rGamma_bounds (a b : ℕ) (c : ℝ) :
    rBar (a + b) - 1 ≤ rGamma a b c ∧ rGamma a b c ≤ rBar (a + b) := by
  rw [rGamma_def]
  split_ifs <;> omega

/-- For $a, b > 0$, the maximizing residue index satisfies $r_\gamma(c) < a + b$. -/
theorem rGamma_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    rGamma a b c < a + b := by
  have h2 : 2 ≤ a + b := by omega
  obtain ⟨_, hr_hi⟩ := rBar_bounds h2
  obtain ⟨_, hrg_hi⟩ := rGamma_bounds a b c
  omega

/-- Strict positivity of $\zeta_{r,k}(c)$ for all $r, k \in \mathbb{N}$ and $c \in \mathbb{R}$. -/
theorem zeta_pos (r k : ℕ) (c : ℝ) : 0 < zeta r k c := by
  rw [zeta_def]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (⌊c⌋ - (r : ℤ)) := by positivity
  have hfr : 0 ≤ Int.fract c := Int.fract_nonneg c
  have hdiv : 0 ≤ ((r : ℝ) + Int.fract c) / (k : ℝ) := by positivity
  have hbase : 0 < 1 + ((r : ℝ) + Int.fract c) / (k : ℝ) := by linarith
  exact mul_pos h2 (pow_pos hbase k)

/-- `zMin a b c` is strictly positive for all $a, b \in \mathbb{N}$ and $c \in \mathbb{R}$. -/
theorem zMin_pos (a b : ℕ) (c : ℝ) : 0 < zMin a b c :=
  zeta_pos _ _ c

/-- `zMax a b c` is strictly positive for all $a, b \in \mathbb{N}$ and $c \in \mathbb{R}$. -/
theorem zMax_pos (a b : ℕ) (c : ℝ) : 0 < zMax a b c :=
  zeta_pos _ _ c

/-- Shifting $c$ by an integer $s$ scales $\zeta_{r,k}(c)$ by $2^s$. -/
@[simp, grind =]
theorem zeta_add_int (r k : ℕ) (c : ℝ) (s : ℤ) :
    zeta r k (c + (s : ℝ)) = (2 : ℝ) ^ s * zeta r k c := by
  rw [zeta_def, zeta_def, Int.floor_add_intCast, Int.fract_add_intCast]
  have hexp : ⌊c⌋ + s - (r : ℤ) = s + (⌊c⌋ - (r : ℤ)) := by ring
  rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]

/-- `rAlpha` is periodic with period $1$ (invariant under integer shifts of $c$). -/
@[simp, grind =]
theorem rAlpha_add_int (a b : ℕ) (c : ℝ) (s : ℤ) :
    rAlpha a b (c + (s : ℝ)) = rAlpha a b c := by
  rw [rAlpha_def, rAlpha_def, Int.fract_add_intCast]

/-- `rGamma` is periodic with period $1$ (invariant under integer shifts of $c$). -/
@[simp, grind =]
theorem rGamma_add_int (a b : ℕ) (c : ℝ) (s : ℤ) :
    rGamma a b (c + (s : ℝ)) = rGamma a b c := by
  rw [rGamma_def, rGamma_def, Int.fract_add_intCast]

/-- Shifting $c$ by an integer $s$ scales $z_{\min}(c)$ by $2^s$. -/
@[simp, grind =]
theorem zMin_add_int (a b : ℕ) (c : ℝ) (s : ℤ) :
    zMin a b (c + (s : ℝ)) = (2 : ℝ) ^ s * zMin a b c := by
  rw [zMin_def, zMin_def, rAlpha_add_int, zeta_add_int]

/-- Shifting $c$ by an integer $s$ scales $z_{\max}(c)$ by $2^s$. -/
@[simp, grind =]
theorem zMax_add_int (a b : ℕ) (c : ℝ) (s : ℤ) :
    zMax a b (c + (s : ℝ)) = (2 : ℝ) ^ s * zMax a b c := by
  rw [zMax_def, zMax_def, rGamma_add_int, zeta_add_int]

/-! ### Ordering across $\zeta_{r,k}(c)$, universal bounds, attainment, and exact range -/

private lemma zeta_pred_lt_succ {k : ℕ} (hk : 0 < k) (c : ℝ) :
    zeta (k - 1) k c < zeta k (k + 1) c := by
  set t : ℝ := Int.fract c
  have ht0 : 0 ≤ t := Int.fract_nonneg c
  have ht1 : t < 1 := Int.fract_lt_one c
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set A : ℝ := 1 + (((k - 1 : ℕ) : ℝ) + t) / (k : ℝ)
  set B : ℝ := 1 + ((k : ℝ) + t) / ((k + 1 : ℕ) : ℝ)
  have hA_eq : A = (2 * (k : ℝ) - 1 + t) / (k : ℝ) := by
    simp only [A, Nat.cast_sub hk]
    field_simp [hk_pos.ne']
    ring
  have hB_eq : B = (2 * (k : ℝ) + 1 + t) / ((k : ℝ) + 1) := by
    simp only [B, Nat.cast_add, Nat.cast_one]
    field_simp [hk1_pos.ne']
    ring
  have hnumA_pos : 0 < 2 * (k : ℝ) - 1 + t := by linarith
  have hA_pos : 0 < A := by rw [hA_eq]; exact div_pos hnumA_pos hk_pos
  set x : ℝ := (1 - t) / (((k : ℝ) + 1) * (2 * (k : ℝ) - 1 + t))
  have hx_pos : 0 < x := div_pos (by linarith) (mul_pos hk1_pos hnumA_pos)
  have hBA : B = A * (1 + x) := by
    rw [hA_eq, hB_eq]
    simp only [x]
    field_simp [hk_pos.ne', hk1_pos.ne', hnumA_pos.ne']
    ring
  have hbern : 1 + ((k + 1 : ℕ) : ℝ) * x < (1 + x) ^ (k + 1) := by
    have hk2 : 2 ≤ k + 1 := by omega
    rw [add_comm (1 : ℝ) x, add_pow]
    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (k + 1 + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      omega
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i ↦ x ^ i * 1 ^ (k + 1 - i) * ((k + 1).choose i : ℝ))
      (fun i _ _ ↦ by positivity)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      at hsum_ge
    have h0 : x ^ 0 * 1 ^ (k + 1 - 0) * ((k + 1).choose 0 : ℝ) = 1 := by simp
    have h1 : x ^ 1 * 1 ^ (k + 1 - 1) * ((k + 1).choose 1 : ℝ) = ((k + 1 : ℕ) : ℝ) * x := by
      simp [mul_comm]
    have h2_pos : 0 < x ^ 2 * 1 ^ (k + 1 - 2) * ((k + 1).choose 2 : ℝ) := by
      have hch_pos : 0 < (k + 1).choose 2 := Nat.choose_pos hk2
      positivity
    linarith
  have h1kx : 1 + ((k + 1 : ℕ) : ℝ) * x = 2 / A := by
    have hnum_ne : 2 * (k : ℝ) - 1 + t ≠ 0 := hnumA_pos.ne'
    have hd_ne : ((k : ℝ) + 1) * (2 * (k : ℝ) - 1 + t) ≠ 0 := mul_ne_zero hk1_pos.ne' hnum_ne
    have hlhs : 1 + ((k + 1 : ℕ) : ℝ) * x = 2 * (k : ℝ) / (2 * (k : ℝ) - 1 + t) := by
      simp only [x, Nat.cast_add, Nat.cast_one]
      rw [eq_div_iff hnum_ne, add_mul, one_mul, mul_comm _ (2 * (k : ℝ) - 1 + t), ← mul_assoc,
        mul_comm (2 * (k : ℝ) - 1 + t) ((k : ℝ) + 1), mul_div_cancel₀ _ hd_ne]
      ring
    have hrhs : 2 / A = 2 * (k : ℝ) / (2 * (k : ℝ) - 1 + t) := by
      rw [hA_eq, div_div_eq_mul_div]
    rw [hlhs, hrhs]
  have hpow_lt : 2 * A ^ k < B ^ (k + 1) := by
    calc 2 * A ^ k = A ^ (k + 1) * (2 / A) := by
          rw [pow_succ]
          field_simp [hA_pos.ne']
      _ = A ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * x) := by rw [h1kx]
      _ < A ^ (k + 1) * (1 + x) ^ (k + 1) :=
          mul_lt_mul_of_pos_left hbern (pow_pos hA_pos (k + 1))
      _ = B ^ (k + 1) := by rw [hBA, mul_pow]
  rw [zeta_def, zeta_def]
  have hzpow : (2 : ℝ) ^ (⌊c⌋ - ((k - 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (⌊c⌋ - (k : ℤ)) * 2 := by
    have hexp : ⌊c⌋ - ((k - 1 : ℕ) : ℤ) = (⌊c⌋ - (k : ℤ)) + 1 := by omega
    rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hzpow, mul_assoc]
  exact mul_lt_mul_of_pos_left hpow_lt (by positivity)

/-- Strict monotonicity of $k \mapsto \zeta_{k - 1, k}(c)$ for positive integers $k$. -/
theorem zeta_pred_strictMono {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (h12 : k₁ < k₂) (c : ℝ) :
    zeta (k₁ - 1) k₁ c < zeta (k₂ - 1) k₂ c := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
    have hm_pos : 0 < m := by omega
    have hstep := zeta_pred_lt_succ hm_pos c
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h12) with rfl | hlt
    · simpa using hstep
    · exact lt_trans (ih hlt) (by simpa using hstep)

/-- Weak monotonicity of $k \mapsto \zeta_{k - 1, k}(c)$ for positive integers $k$. -/
theorem zeta_pred_mono {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (h12 : k₁ ≤ k₂) (c : ℝ) :
    zeta (k₁ - 1) k₁ c ≤ zeta (k₂ - 1) k₂ c := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact (zeta_pred_strictMono hk₁ hlt c).le

/-- Lower bound $z_{\min}(c) \le \zeta_{r, k}(c)$ whenever $\min(a, b) \le k$ and $r < k$. -/
theorem zMin_le_zeta {a b k r : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : min a b ≤ k) (hr : r < k)
    (c : ℝ) : zMin a b c ≤ zeta r k c := by
  have hmin_pos : 0 < min a b := lt_min ha hb
  have hk_ge1 : 1 ≤ k := le_trans hmin_pos hk
  have hcast_min : (min (a : ℝ) (b : ℝ)) = ((min a b : ℕ) : ℝ) := by simp [Nat.cast_min]
  have hzMin_le_both : zMin a b c ≤ zeta 0 (min a b) c ∧
      zMin a b c ≤ zeta (min a b - 1) (min a b) c := by
    have h0 := min_zeta_le hmin_pos hmin_pos c
    have hpred := min_zeta_le hmin_pos (by omega : min a b - 1 < min a b) c
    rw [zMin_def, rAlpha_def, hcast_min]
    split_ifs with hlt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at h0 hpred
      exact ⟨h0, hpred⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at h0 hpred
      exact ⟨h0, hpred⟩
  have hk_min := min_zeta_le hk_ge1 hr c
  split_ifs at hk_min with hlt
  · exact le_trans hzMin_le_both.1 (le_trans (zeta_mono_k hmin_pos hk c) hk_min)
  · exact le_trans hzMin_le_both.2 (le_trans (zeta_pred_mono hmin_pos hk c) hk_min)

/-- Upper bound $\zeta_{r, k}(c) \le z_{\max}(c)$ whenever $0 < k \le a + b$. -/
theorem zeta_le_zMax {a b k : ℕ} (r : ℕ) (ha : 0 < a) (hb : 0 < b) (hk0 : 0 < k) (hk : k ≤ a + b)
    (c : ℝ) : zeta r k c ≤ zMax a b c := by
  have hγ2 : 2 ≤ a + b := by omega
  have hmono : zeta r k c ≤ zeta r (a + b) c := zeta_mono_k hk0 hk c
  have hmax := zeta_le_max r hγ2 c
  rw [zMax_def, rGamma_def]
  split_ifs with hlt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hmax
    exact le_trans hmono hmax
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hmax
    exact le_trans hmono hmax

/-- Strict inequality $z_{\min}(c) < z_{\max}(c)$ for all $a, b > 0$ and $c \in \mathbb{R}$. -/
theorem zMin_lt_zMax {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    zMin a b c < zMax a b c := by
  have hmin_pos : 0 < min a b := lt_min ha hb
  have hmin_lt_γ : min a b < a + b := by omega
  have hγ2 : 2 ≤ a + b := by omega
  have hrα_lt : rAlpha a b c < min a b := rAlpha_lt ha hb c
  have hsum_nonneg : 0 ≤ (rAlpha a b c : ℝ) + Int.fract c :=
    add_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg c)
  rcases eq_or_lt_of_le hsum_nonneg with hsum_zero | hsum_pos
  · have hfr0 : Int.fract c = 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) (rAlpha a b c), Int.fract_nonneg c]
    have hrα0 : rAlpha a b c = 0 := by
      have hr0 : (rAlpha a b c : ℝ) = 0 := by linarith
      exact_mod_cast hr0
    have hzMin_eq : zMin a b c = (2 : ℝ) ^ (⌊c⌋ : ℤ) := by
      rw [zMin_def, hrα0, zeta_def, hfr0]
      simp
    have ht1_pos : 0 < t1 (a + b) := (t1_mem_Ioo hγ2).1
    have hrγ_eq : rGamma a b c = rBar (a + b) := by
      rw [rGamma_def, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : Int.fract c < t1 (a + b)) h]
    obtain ⟨hrBar_ge1, _⟩ := rBar_bounds hγ2
    have heta_gt1 : 1 < eta ((rBar (a + b) : ℝ) / ((a + b : ℕ) : ℝ)) := by
      have hlt := eta_div_strictMono_le_rBar hγ2 (by omega : 0 < rBar (a + b)) le_rfl
      simpa using hlt
    have hzMax_eq :
        zMax a b c =
          (2 : ℝ) ^ (⌊c⌋ : ℤ) * (eta ((rBar (a + b) : ℝ) / ((a + b : ℕ) : ℝ))) ^ (a + b) := by
      rw [zMax_def, hrγ_eq, zeta_eq_two_zpow_mul_zetaHat_pow (by omega : 0 < a + b) c,
        hfr0, zetaHat_zero]
    rw [hzMin_eq, hzMax_eq]
    exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ heta_gt1 (by omega))
  · have hlt : zMin a b c < zeta (rAlpha a b c) (a + b) c := by
      rw [zMin_def]
      exact zeta_strictMono_k hmin_pos hmin_lt_γ c hsum_pos
    have hle : zeta (rAlpha a b c) (a + b) c ≤ zMax a b c :=
      zeta_le_zMax (rAlpha a b c) ha hb (by omega) le_rfl c
    exact lt_of_lt_of_le hlt hle

private lemma zMin_le_of_mem_cand {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c z : ℝ}
    (hz : z ∈ candH a b c ∪ candV a b c ∪ candD a b c) : zMin a b c ≤ z := by
  rcases hz with (hH | hV) | hD
  · obtain ⟨r, hr, rfl⟩ := candH_subset_image_zeta hb c hH
    exact zMin_le_zeta ha hb (min_le_right a b) hr c
  · obtain ⟨r, hr, rfl⟩ := candV_subset_image_zeta ha hb c hV
    exact zMin_le_zeta ha hb (min_le_left a b) hr c
  · obtain ⟨r, hr, rfl⟩ := candD_subset_image_zeta ha hb c hD
    exact zMin_le_zeta ha hb (by omega) hr c

private lemma le_zMax_of_mem_cand {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c z : ℝ}
    (hz : z ∈ candH a b c ∪ candV a b c ∪ candD a b c) : z ≤ zMax a b c := by
  rcases hz with (hH | hV) | hD
  · obtain ⟨r, _, rfl⟩ := candH_subset_image_zeta hb c hH
    exact zeta_le_zMax r ha hb hb (Nat.le_add_left b a) c
  · obtain ⟨r, _, rfl⟩ := candV_subset_image_zeta ha hb c hV
    exact zeta_le_zMax r ha hb ha (Nat.le_add_right a b) c
  · obtain ⟨r, _, rfl⟩ := candD_subset_image_zeta ha hb c hD
    exact zeta_le_zMax r ha hb (add_pos ha hb) le_rfl c

/-- Universal lower bound $z_{\min}(c) \le z(X)$ for all $a, b > 0$ and $c, X \in \mathbb{R}$. -/
theorem zMin_le_auxZOfX {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c X : ℝ) :
    zMin a b c ≤ auxZOfX a b c X := by
  obtain ⟨z₀, hz₀_cand, hz₀_least⟩ := exists_isLeast_range_auxZOfX ha hb c
  exact le_trans (zMin_le_of_mem_cand ha hb hz₀_cand) (hz₀_least.2 ⟨X, rfl⟩)

/-- Universal upper bound $z(X) \le z_{\max}(c)$ for all $a, b > 0$ and $c, X \in \mathbb{R}$. -/
theorem auxZOfX_le_zMax {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c X : ℝ) :
    auxZOfX a b c X ≤ zMax a b c := by
  obtain ⟨z₁, hz₁_cand, hz₁_greatest⟩ := exists_isGreatest_range_auxZOfX ha hb c
  exact le_trans (hz₁_greatest.2 ⟨X, rfl⟩) (le_zMax_of_mem_cand ha hb hz₁_cand)

/-- For all $a, b > 0$ and $c, X \in \mathbb{R}$, `auxZOfX a b c X` lies in
$[z_{\min}(c), z_{\max}(c)]$. -/
theorem auxZOfX_mem_Icc_zMin_zMax {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c X : ℝ) :
    auxZOfX a b c X ∈ Set.Icc (zMin a b c) (zMax a b c) :=
  ⟨zMin_le_auxZOfX ha hb c X, auxZOfX_le_zMax ha hb c X⟩

/-- Universal lower bound $z_{\min}(c) \le z(x)$ for all $a, b > 0$, $c \in \mathbb{R}$,
and $x > 0$. -/
theorem zMin_le_auxZ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    zMin a b c ≤ auxZ a b c x := by
  rw [auxZ_eq_auxZOfX hx]
  exact zMin_le_auxZOfX ha hb c (pseudolog x)

/-- Universal upper bound $z(x) \le z_{\max}(c)$ for all $a, b > 0$, $c \in \mathbb{R}$,
and $x > 0$. -/
theorem auxZ_le_zMax {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    auxZ a b c x ≤ zMax a b c := by
  rw [auxZ_eq_auxZOfX hx]
  exact auxZOfX_le_zMax ha hb c (pseudolog x)

/-- For all $a, b > 0$, $c \in \mathbb{R}$, and $x > 0$, $z(x) \in [z_{\min}(c), z_{\max}(c)]$. -/
theorem auxZ_mem_Icc_zMin_zMax {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    auxZ a b c x ∈ Set.Icc (zMin a b c) (zMax a b c) :=
  ⟨zMin_le_auxZ ha hb c hx, auxZ_le_zMax ha hb c hx⟩

/-! ### Attainment and exact range under coprimality -/

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, $z_{\min}(c)$ belongs to $V$ if $a \le b$ and to $H$
otherwise. -/
theorem zMin_mem_cand {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (c : ℝ) :
    zMin a b c ∈ if a ≤ b then candV a b c else candH a b c := by
  have hrα : rAlpha a b c < min a b := rAlpha_lt ha hb c
  split_ifs with hab
  · rw [candV_eq_image_zeta ha hb hcop c, zMin_def, min_eq_left hab]
    exact ⟨rAlpha a b c, by simpa [min_eq_left hab] using hrα, rfl⟩
  · have hle : b ≤ a := le_of_not_ge hab
    rw [candH_eq_image_zeta hb hcop c, zMin_def, min_eq_right hle]
    exact ⟨rAlpha a b c, by simpa [min_eq_right hle] using hrα, rfl⟩

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, $z_{\max}(c)$ belongs to the diagonal candidate set
$D$. -/
theorem zMax_mem_candD {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (c : ℝ) :
    zMax a b c ∈ candD a b c := by
  rw [candD_eq_image_zeta ha hb hcop c, zMax_def]
  exact ⟨rGamma a b c, rGamma_lt ha hb c, rfl⟩

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, `auxZOfX a b c` attains $z_{\min}(c)$ on $[0, b)$. -/
theorem exists_auxZOfX_eq_zMin {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (c : ℝ) : ∃ X ∈ Set.Ico (0 : ℝ) b, auxZOfX a b c X = zMin a b c := by
  have hmem := zMin_mem_cand ha hb hcop c
  split_ifs at hmem with hab
  · rcases hmem with ⟨X, hX, _, hval⟩
    exact ⟨X, hX, hval.symm⟩
  · rcases hmem with ⟨X, hX, _, hval⟩
    exact ⟨X, hX, hval.symm⟩

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, `auxZOfX a b c` attains $z_{\max}(c)$ on $[0, b)$. -/
theorem exists_auxZOfX_eq_zMax {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (c : ℝ) : ∃ X ∈ Set.Ico (0 : ℝ) b, auxZOfX a b c X = zMax a b c := by
  rcases zMax_mem_candD ha hb hcop c with ⟨X, hX, _, hval⟩
  exact ⟨X, hX, hval.symm⟩

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, there exists $x > 0$ with $z(x) = z_{\min}(c)$. -/
theorem exists_auxZ_eq_zMin {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (c : ℝ) : ∃ x > 0, auxZ a b c x = zMin a b c := by
  obtain ⟨X, _, hX⟩ := exists_auxZOfX_eq_zMin ha hb hcop c
  refine ⟨pseudologInv X, pseudologInv_pos X, ?_⟩
  rw [auxZ_eq_auxZOfX (pseudologInv_pos X), pseudolog_pseudologInv, hX]

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, there exists $x > 0$ with $z(x) = z_{\max}(c)$. -/
theorem exists_auxZ_eq_zMax {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (c : ℝ) : ∃ x > 0, auxZ a b c x = zMax a b c := by
  obtain ⟨X, _, hX⟩ := exists_auxZOfX_eq_zMax ha hb hcop c
  refine ⟨pseudologInv X, pseudologInv_pos X, ?_⟩
  rw [auxZ_eq_auxZOfX (pseudologInv_pos X), pseudolog_pseudologInv, hX]

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, $z_{\min}(c)$ is the least element of the range of
`auxZOfX a b c`. -/
theorem isLeast_range_auxZOfX_zMin {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (c : ℝ) : IsLeast (Set.range (auxZOfX a b c)) (zMin a b c) := by
  obtain ⟨X, _, hX⟩ := exists_auxZOfX_eq_zMin ha hb hcop c
  refine ⟨⟨X, hX⟩, ?_⟩
  rintro _ ⟨Y, rfl⟩
  exact zMin_le_auxZOfX ha hb c Y

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, $z_{\max}(c)$ is the greatest element of the range of
`auxZOfX a b c`. -/
theorem isGreatest_range_auxZOfX_zMax {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (c : ℝ) : IsGreatest (Set.range (auxZOfX a b c)) (zMax a b c) := by
  obtain ⟨X, _, hX⟩ := exists_auxZOfX_eq_zMax ha hb hcop c
  refine ⟨⟨X, hX⟩, ?_⟩
  rintro _ ⟨Y, rfl⟩
  exact auxZOfX_le_zMax ha hb c Y

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, the global range of `auxZOfX a b c` is the closed
interval $[z_{\min}(c), z_{\max}(c)]$. -/
theorem range_auxZOfX_eq_Icc {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (c : ℝ) : Set.range (auxZOfX a b c) = Set.Icc (zMin a b c) (zMax a b c) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨X, rfl⟩
    exact auxZOfX_mem_Icc_zMin_zMax ha hb c X
  · obtain ⟨X₀, _, hX₀⟩ := exists_auxZOfX_eq_zMin ha hb hcop c
    obtain ⟨X₁, _, hX₁⟩ := exists_auxZOfX_eq_zMax ha hb hcop c
    intro z hz
    have hcont : ContinuousOn (auxZOfX a b c) (Set.uIcc X₀ X₁) :=
      (continuous_auxZOfX a b c).continuousOn
    have huIcc : z ∈ Set.uIcc (auxZOfX a b c X₀) (auxZOfX a b c X₁) := by
      rw [hX₀, hX₁]
      exact Set.Icc_subset_uIcc hz
    obtain ⟨X, _, hX⟩ := intermediate_value_uIcc hcont huIcc
    exact ⟨X, hX⟩

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, the image of $(0, \infty)$ under $z(x)$ is the closed
interval $[z_{\min}(c), z_{\max}(c)]$. -/
theorem image_auxZ_Ioi_eq_Icc {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (c : ℝ) : auxZ a b c '' Set.Ioi 0 = Set.Icc (zMin a b c) (zMax a b c) := by
  rw [image_auxZ_Ioi_eq_image_Icc hb c, ← range_auxZOfX_eq_image_Icc hb c,
    range_auxZOfX_eq_Icc ha hb hcop c]

end

end Papers.arxiv_2307_15600
