module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, "An extension of the
   Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case",
   arXiv:2309.07148, https://arxiv.org/abs/2309.07148. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07148.CartwrightMcMullen
public import Papers.arxiv_2309_07148.StieltjesIntegral

/-!
# Smooth Stieltjes Cartwright–McMullen Theorem on $L^p[a, b]$

Formalizes Section 3 and Theorem 3.1 (`\label{Theo}`, ll. 167–207) of Daniel Cao Labora,
*"An extension of the Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes
case"*, `arXiv:2309.07148v1`:

1. **Integer-order conjugation**: for $n \ge 1$,
   $(I_{h, a^+}^1)^n = I_{h, a^+}^n = R_h \circ (I_{h(a)^+}^1)^n \circ R_h^{-1}$.
2. **Pullback conjugation of admissible families**: given any family
   $J : \mathbb{R} \to \mathcal{B}(L^p[a, b])$ ($1 \le p \le \infty$) satisfying the Stieltjes
   interpolation property $J(1) = I_{h, a^+}^1$, the Index Law $J(\alpha) \circ J(\beta) =
   J(\alpha + \beta)$ ($\alpha, \beta > 0$), and norm continuity on $(0, \infty)$, the conjugated
   family $K(\alpha) := R_h^{-1} \circ J(\alpha) \circ R_h \in \mathcal{B}(L^p[h(a), h(b)])$
   satisfies the three Cartwright–McMullen hypotheses of Theorem 2.1 (`\label{TheoO}`), using
   Remark 1.6 (`compProdLeft` / `compProdRight`) for continuity.
3. **Theorem 3.1 (`\label{Theo}`)**: uniqueness `stieltjes_cartwright_mcmullen_unique`,
   existence-and-uniqueness `existsUnique_stieltjes_cartwright_mcmullen` on $\mathbb{R}^+$,
   injectivity of $I_{h, a^+}^\alpha$, and a joint non-vacuity witness for $h = \exp$ on
   $L^2[0, 1]$.

## Main declarations

* `Papers.«arxiv-2309.07148».injective_stieltjesRiemannLiouvilleLpCLM`
* `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleLpCLM_pow_eq`,
  `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleLpCLM_pow_eq_conj`
* `Papers.«arxiv-2309.07148».stieltjes_cartwright_mcmullen_unique`,
  `Papers.«arxiv-2309.07148».existsUnique_stieltjes_cartwright_mcmullen`
* `Papers.«arxiv-2309.07148».exists_witness_stieltjes_cartwright_mcmullen_exp`

## Source correspondence

* `StieltjesInterpolation.tex` (`arXiv:2309.07148v1`, Section 3):
  * Conjugation at integer orders (l. 196): `stieltjesRiemannLiouvilleLpCLM_pow_eq`,
    `stieltjesRiemannLiouvilleLpCLM_pow_eq_conj`.
  * Theorem 3.1 (`\label{Theo}`, ll. 171–207): `stieltjes_cartwright_mcmullen_unique`,
    `existsUnique_stieltjes_cartwright_mcmullen`.

## Formalization notes

See `README.md#formalization-notes` for the $L^p$ vs. $L^1$ norm bound on $R_h$ inside the proof
of Theorem 3.1 (`ll. 182–183`), already resolved cleanly in `Pullback.lean`.
-/

public section

namespace Papers.arxiv_2309_07148

open Filter MeasureTheory Set
open scoped ENNReal Topology

section StieltjesCartwrightMcMullen

/-- Injectivity of the smooth Stieltjes Riemann–Liouville operator $I_{h, a^+}^\alpha$ on
$L^p[a, b]$ ($1 \le p \le \infty$) for every $\alpha > 0$. -/
theorem injective_stieltjesRiemannLiouvilleLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) {α : ℝ} (hα : 0 < α) :
    Function.Injective (stieltjesRiemannLiouvilleLpCLM p hab hh hh' α) := by
  rw [stieltjesRiemannLiouvilleLpCLM_eq_conj p hab hh hh' hα]
  let R := stieltjesPullbackLpCLE p hab hh hh'
  exact R.injective.comp
    ((injective_riemannLiouvilleLpCLM p (h a) (h b) hα).comp R.symm.injective)

/-- Integer power formula $(I_{h, a^+}^1)^n = I_{h, a^+}^n$ in $\mathcal{B}(L^p[a, b])$ for
$n \ge 1$. -/
theorem stieltjesRiemannLiouvilleLpCLM_pow_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) {n : ℕ} (hn : 1 ≤ n) :
    (stieltjesRiemannLiouvilleLpCLM p hab hh hh' 1) ^ n =
      stieltjesRiemannLiouvilleLpCLM p hab hh hh' (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => simp [pow_one]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ih (Nat.succ_pos k),
      ← stieltjesRiemannLiouvilleLpCLM_add p hab hh hh' zero_lt_one (by positivity)]
    congr 1; push_cast; ring

/-- Iterated integer-order conjugation identity
$I_{h, a^+}^n = R_h \circ (I_{h(a)^+}^1)^n \circ R_h^{-1}$ for $n \ge 1$. -/
theorem stieltjesRiemannLiouvilleLpCLM_pow_eq_conj (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ}
    {h : ℝ → ℝ} (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) {n : ℕ} (hn : 1 ≤ n) :
    stieltjesRiemannLiouvilleLpCLM p hab hh hh' (n : ℝ) =
      (stieltjesPullbackLpCLE p hab hh hh').toContinuousLinearMap.comp
        (((riemannLiouvilleLpCLM p (h a) (h b) 1) ^ n).comp
          (stieltjesPullbackLpCLE p hab hh hh').symm.toContinuousLinearMap) := by
  have hpow : (riemannLiouvilleLpCLM p (h a) (h b) 1) ^ n =
      riemannLiouvilleLpCLM p (h a) (h b) (n : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction k with
    | zero => simp [pow_one]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ih (Nat.succ_pos k),
        ← riemannLiouvilleLpCLM_add p (h a) (h b) zero_lt_one (by positivity)]
      congr 1; push_cast; ring
  rw [hpow]
  exact stieltjesRiemannLiouvilleLpCLM_eq_conj p hab hh hh' (by positivity : (0 : ℝ) < n)

/-- **Smooth Stieltjes Cartwright–McMullen Theorem (real $L^p$ version)**: for
$1 \le p \le \infty$ and $h \in C^1([a, b])$ with $h' > 0$ on $[a, b]$ ($a < b$), if a family
$J : \mathbb{R} \to \mathcal{B}(L^p[a, b])$ satisfies $J(1) = I_{h, a^+}^1$, the Index Law
$J(\alpha) \circ J(\beta) = J(\alpha + \beta)$ for $\alpha, \beta > 0$, and operator-norm
continuity on $(0, \infty)$, then $J(\alpha) = I_{h, a^+}^\alpha$ for every $\alpha > 0$. -/
theorem stieltjes_cartwright_mcmullen_unique (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    (J : ℝ → Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)))
    (h1 : J 1 = stieltjesRiemannLiouvilleLpCLM p hab hh hh' 1)
    (hadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (J α).comp (J β) = J (α + β))
    (hcont : ContinuousOn J (Ioi 0)) :
    ∀ {α : ℝ}, 0 < α → J α = stieltjesRiemannLiouvilleLpCLM p hab hh hh' α := by
  let R := stieltjesPullbackLpCLE p hab hh hh'
  let K : ℝ → Lp ℝ p (volume.restrict (Icc (h a) (h b))) →L[ℝ]
      Lp ℝ p (volume.restrict (Icc (h a) (h b))) :=
    fun α ↦ R.symm.toContinuousLinearMap.comp ((J α).comp R.toContinuousLinearMap)
  have hK1 : K 1 = riemannLiouvilleLpCLM p (h a) (h b) 1 := by
    dsimp only [K]
    rw [h1, stieltjesRiemannLiouvilleLpCLM_one_eq_conj]
    ext1 f
    simp [R]
  have hKadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (K α).comp (K β) = K (α + β) := by
    intro α β hα hβ
    dsimp only [K]
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [R.apply_symm_apply, ← ContinuousLinearMap.comp_apply, hadd hα hβ]
  have hKcont : ContinuousOn K (Ioi 0) := by
    have hEq : K = fun α ↦ compProdLeft R.symm.toContinuousLinearMap
        (compProdRight R.toContinuousLinearMap (J α)) := by
      ext1 α; dsimp only [K]; simp
    rw [hEq]
    exact ((continuous_compProdLeft R.symm.toContinuousLinearMap).comp
      (continuous_compProdRight R.toContinuousLinearMap)).continuousOn.comp hcont
        (mapsTo_univ _ _)
  intro α hα
  have hK_eq := cartwright_mcmullen_unique p (h a) (h b) K hK1 (fun {α β} ↦ hKadd) hKcont hα
  rw [stieltjesRiemannLiouvilleLpCLM_eq_conj p hab hh hh' hα, ← hK_eq]
  dsimp only [K]
  ext1 f
  simp [R]

/-- Existence-and-uniqueness formulation of the smooth Stieltjes Cartwright–McMullen theorem over
$\mathbb{R}^+ = (0, \infty)$ on $L^p[a, b]$. -/
theorem existsUnique_stieltjes_cartwright_mcmullen (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ}
    {h : ℝ → ℝ} (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    ∃! J : Ioi (0 : ℝ) →
        (Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b))),
      J ⟨1, zero_lt_one⟩ = stieltjesRiemannLiouvilleLpCLM p hab hh hh' 1 ∧
        (∀ α β : Ioi (0 : ℝ), (J α).comp (J β) = J ⟨α.1 + β.1, add_pos α.2 β.2⟩) ∧
        Continuous J := by
  refine ⟨fun α ↦ stieltjesRiemannLiouvilleLpCLM p hab hh hh' α.1,
    ⟨rfl, fun α β ↦ (stieltjesRiemannLiouvilleLpCLM_add p hab hh hh' α.2 β.2).symm,
      continuous_stieltjesRiemannLiouvilleLpCLM p hab hh hh'⟩, fun J ⟨hJ1, hJadd, hJcont⟩ ↦ ?_⟩
  classical
  let J_ext : ℝ → Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)) :=
    fun α ↦ if h : 0 < α then J ⟨α, h⟩ else 0
  have h1' : J_ext 1 = stieltjesRiemannLiouvilleLpCLM p hab hh hh' 1 := by
    dsimp [J_ext]; split_ifs with h
    · exact hJ1
    · exact False.elim (h zero_lt_one)
  have hadd' : ∀ {α β : ℝ}, 0 < α → 0 < β → (J_ext α).comp (J_ext β) = J_ext (α + β) :=
    fun {α β} hα hβ ↦ by
      dsimp [J_ext]; split_ifs <;> first | exact hJadd ⟨α, hα⟩ ⟨β, hβ⟩ | linarith
  have hcont' : ContinuousOn J_ext (Ioi 0) :=
    continuousOn_iff_continuous_domRestrict.mpr <| by
      have hdom : (Ioi (0 : ℝ)).domRestrict J_ext = J := funext fun x ↦ by
        dsimp [Set.domRestrict, J_ext]
        split_ifs with h
        · rfl
        · exact False.elim (h x.2)
      rw [hdom]
      exact hJcont
  ext1 ⟨α, hα⟩
  have hres := stieltjes_cartwright_mcmullen_unique p hab hh hh' J_ext h1'
    (fun {α β} ↦ hadd') hcont' hα
  dsimp [J_ext] at hres
  split_ifs at hres with h
  · exact hres
  · exact False.elim (h hα)

/-- Joint non-vacuity witness for the smooth Stieltjes Cartwright–McMullen theorem: on $L^2[0, 1]$
with the nonlinear integrator $h(t) = \mathrm{e}^t$, the family $I_{\exp, 0^+}^\alpha$ jointly
satisfies all three hypotheses, maps $1 \in L^2[0, 1]$ to $t \mapsto \mathrm{e}^t - 1 \ne 0$, and
uniquely realizes the conclusion. -/
theorem exists_witness_stieltjes_cartwright_mcmullen_exp :
    ∃ (hh : ContDiffOn ℝ 1 Real.exp (Icc (0 : ℝ) 1))
      (hh' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin Real.exp (Icc 0 1) t),
      let J := stieltjesRiemannLiouvilleLpCLM 2 (zero_lt_one' ℝ) hh hh'
      J 1 = stieltjesRiemannLiouvilleLpCLM 2 (zero_lt_one' ℝ) hh hh' 1 ∧
        (∀ α β : ℝ, 0 < α → 0 < β → (J α).comp (J β) = J (α + β)) ∧
        ContinuousOn J (Ioi 0) ∧
        J 1 (Lp.const 2 (volume.restrict (Icc (0 : ℝ) 1)) 1) ≠ 0 := by
  obtain ⟨hh, hh', -⟩ := stieltjesRiemannLiouvilleIntegral_exp_one_const 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨hh, hh', rfl,
    fun α β hα hβ ↦ (stieltjesRiemannLiouvilleLpCLM_add 2 (zero_lt_one' ℝ) hh hh' hα hβ).symm,
    continuousOn_stieltjesRiemannLiouvilleLpCLM 2 (zero_lt_one' ℝ) hh hh', fun hzero ↦ ?_⟩
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have hc := Lp.coeFn_const 2 μ (1 : ℝ)
  have h0 : ((stieltjesRiemannLiouvilleLpCLM 2 (zero_lt_one' ℝ) hh hh' 1
      (Lp.const 2 μ 1) : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] 0 := by
    rw [hzero]; exact Lp.coeFn_zero ℝ 2 μ
  have hfalse : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), False := by
    have hsub : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self
    have h0' := ae_restrict_of_ae_restrict_of_subset hsub h0
    have hcoe := coeFn_stieltjesRiemannLiouvilleLpCLM 2 (zero_lt_one' ℝ) hh hh' zero_lt_one
      (Lp.const 2 μ 1)
    have hcoe' := ae_restrict_of_ae_restrict_of_subset hsub hcoe
    filter_upwards [hcoe', h0', ae_restrict_mem measurableSet_Ioo] with t ht_rl ht0 ht_mem
    have hval : stieltjesRiemannLiouvilleIntegral Real.exp 1 0 1 (Lp.const 2 μ 1) t =
        stieltjesRiemannLiouvilleIntegral Real.exp 1 0 1 (fun _ ↦ 1) t :=
      stieltjesRiemannLiouvilleIntegral_congr_ae hc (hsub ht_mem)
    have hexp_t := (stieltjesRiemannLiouvilleIntegral_exp_one_const 1 (hsub ht_mem)).2.2
    rw [ht_rl, hval, hexp_t, one_mul] at ht0
    rw [Pi.zero_apply] at ht0
    have hpos : (0 : ℝ) < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_mem.1)
    exact hpos.ne' ht0
  rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo, sub_zero] at hfalse
  exact (ENNReal.ofReal_pos.mpr zero_lt_one).ne' hfalse

end StieltjesCartwrightMcMullen

end Papers.arxiv_2309_07148
