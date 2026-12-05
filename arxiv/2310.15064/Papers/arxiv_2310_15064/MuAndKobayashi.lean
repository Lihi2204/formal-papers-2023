module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Arseny M. Shur, Stefan
   Zorcic, "Power-free complementary binary morphisms", arXiv:2310.15064,
   https://arxiv.org/abs/2310.15064v3, DOI: https://doi.org/10.1016/j.jcta.2024.105910. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15064.Defs

/-!
# Thue's Theorem, Kobayashi's Criterion, and Rational Refinement

This module proves the foundational morphism power-freeness results for
`Papers.arxiv_2310_15064` under standard Lean axioms:
1. Thue's theorem that `tmMorph` ($\mu$) is $2^+$-free (`thue_tmMorph_two_plus_free`), and the
   extension to all $\alpha > 2$ in $\hat{\mathbb{R}}$ (`tmMorph_extPowerFree`).
2. Kobayashi's sufficient criterion for $\alpha$-free uniform morphisms (`kobayashi_theorem`) and
   its binary specialization (`kobayashi_bool`), plus `HasNoShiftedBlock` and
   `extPowerFree_of_hasNoShiftedBlock`.
3. Exact rational minimal-exponent refinement of Kobayashi's criterion (`l:minkobayashi`:
   `KobayashiCondC`, `KobayashiConds`, `exists_isLeast_kobayashiCondC`,
   `exists_isLeast_kobayashi`, `exists_plus_rat_le_of_kobayashi`, and
   `exists_lt_three_of_kobayashi_three`).
-/

public section

namespace Papers.arxiv_2310_15064

/-! ### 1. General Uniform-Morphism and Power-Freeness Helpers -/

section UniformHelpers

private def Violates (α : ExtReal) (L p : ℕ) : Prop :=
  match α with
  | .ofReal r => r ≤ (L : ℝ) / (p : ℝ)
  | .plus r => r < (L : ℝ) / (p : ℝ)

private lemma exists_violates_of_not_isExtPowerFreeWord {β : Type*} {α : ExtReal}
    {w : List β} (hw : ¬ IsExtPowerFreeWord α w) :
    ∃ (u : List β) (p : ℕ), u <:+: w ∧ List.HasBoundedPeriod u p ∧ Violates α u.length p := by
  cases α with
  | ofReal r =>
    rw [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod] at hw
    push Not at hw; rcases hw with ⟨u, hu, p, hp, hle⟩; exact ⟨u, p, hu, hp, hle⟩
  | plus r =>
    rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at hw
    push Not at hw; rcases hw with ⟨u, hu, p, hp, hlt⟩; exact ⟨u, p, hu, hp, hlt⟩

private lemma not_violates_of_isExtPowerFreeWord {β : Type*} {α : ExtReal}
    {w : List β} (hw : IsExtPowerFreeWord α w) {u : List β} (hu : u <:+: w) {p : ℕ}
    (hp : List.HasBoundedPeriod u p) : ¬ Violates α u.length p := by
  cases α with
  | ofReal r =>
    rw [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod] at hw
    exact hw u hu p hp
  | plus r =>
    rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at hw
    exact hw u hu p hp

private lemma Violates.two_mul_lt {α : ExtReal} (hα : ExtReal.ofReal 2 < α)
    {L p : ℕ} (hp : 0 < p) (hv : Violates α L p) : 2 * p < L := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h2_lt : (2 : ℝ) < (L : ℝ) / (p : ℝ) := by
    cases α with
    | ofReal r => exact (ExtReal.ofReal_lt_ofReal.mp hα).trans_le hv
    | plus r => exact (ExtReal.ofReal_lt_plus_iff.mp hα).trans_lt hv
  rw [lt_div_iff₀ hp_pos] at h2_lt; exact_mod_cast h2_lt

private lemma Violates.mono_ratio {α : ExtReal} {L₁ p₁ L₂ p₂ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hle : L₁ * p₂ ≤ L₂ * p₁) (hv : Violates α L₁ p₁) :
    Violates α L₂ p₂ := by
  have hdiv : (L₁ : ℝ) / (p₁ : ℝ) ≤ (L₂ : ℝ) / (p₂ : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hp₁) (by exact_mod_cast hp₂)]; exact_mod_cast hle
  cases α with
  | ofReal r => exact hv.trans hdiv
  | plus r => exact hv.trans_le hdiv

private lemma getElem_expand_of_isUniform {β : Type*} {k : ℕ} {h : WordMorphism β}
    (hunif : IsUniformMorphism k h) (w : List β) (i q r : ℕ)
    (hi : i < (h.expand w).length) (hq : q < w.length) (hr : r < k) (hi_eq : i = q * k + r) :
    (h.expand w)[i]'hi = (h.mapLetter (w[q]'hq))[r]'(by rw [hunif]; exact hr) := by
  simp only [hi_eq, WordMorphism.expand_def]
  exact List.getElem_subst_of_isUniformSubst hunif w hq hr

private lemma getElem_infix_eq {β : Type*} {pref U suff W : List β}
    (hfull : pref ++ U ++ suff = W) (j i : ℕ) (hj : j < U.length) (hi : i < W.length)
    (hij : i = pref.length + j) : U[j]'hj = W[i]'hi := by
  simp only [← hfull, hij, List.append_assoc, List.getElem_append_right (by omega :
    pref.length ≤ pref.length + j), Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hj]

private lemma drop_take_infix {β : Type*} (w : List β) (a len : ℕ) : (w.drop a).take len <:+: w :=
  ((List.take_prefix len (w.drop a)).isInfix).trans (List.drop_suffix a w).isInfix

private lemma block_idx_lt {j r k n : ℕ} (hj : j < n) (hr : r < k) : j * k + r < n * k :=
  calc j * k + r < j * k + k := by omega
    _ = (j + 1) * k := (Nat.succ_mul j k).symm
    _ ≤ n * k := Nat.mul_le_mul_right k hj

private lemma le_ceilDiv_mul {x k : ℕ} (hk : 1 ≤ k) : x ≤ ((x + k - 1) / k) * k := by
  have := Nat.lt_div_mul_add hk (a := x + k - 1); omega

private lemma ceilDiv_sub_one_mul_lt {x k : ℕ} (hx : 1 ≤ x) (hk : 1 ≤ k) :
    ((x + k - 1) / k - 1) * k < x := by
  have h1 := Nat.div_mul_le_self (x + k - 1) k
  have h2 : 1 ≤ (x + k - 1) / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have h3 : k ≤ ((x + k - 1) / k) * k := Nat.le_mul_of_pos_left k h2
  rw [Nat.sub_mul, Nat.one_mul]; omega

private lemma mul_add_div_lt {a b k : ℕ} (hb : b < k) : (a * k + b) / k = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]

private lemma length_append_expand_of_isUniform {β : Type*} {k : ℕ} {h : WordMorphism β}
    (hunif : IsUniformMorphism k h) {w pref U suff : List β}
    (hfull : pref ++ U ++ suff = h.expand w) :
    pref.length + U.length + suff.length = w.length * k := by
  have h1 := congrArg List.length hfull
  simpa only [List.length_append, hunif.length_expand, Nat.mul_comm k w.length] using h1

private lemma block_getElem_eq_of_period {β : Type*} {k : ℕ} {h : WordMorphism β}
    (hunif : IsUniformMorphism k h) {w pref U suff : List β}
    (hfull : pref ++ U ++ suff = h.expand w) {p : ℕ} (hp : List.HasBoundedPeriod U p)
    {i₁ r₁ i₂ r₂ : ℕ} (hi₁ : i₁ < w.length) (hr₁ : r₁ < k)
    (hi₂ : i₂ < w.length) (hr₂ : r₂ < k)
    (hlo : pref.length ≤ i₁ * k + r₁) (hhi : i₂ * k + r₂ < pref.length + U.length)
    (hdiff : i₁ * k + r₁ + p = i₂ * k + r₂) :
    (h.mapLetter (w[i₁]'hi₁))[r₁]'(by rw [hunif]; exact hr₁) =
      (h.mapLetter (w[i₂]'hi₂))[r₂]'(by rw [hunif]; exact hr₂) := by
  have hW_len : (h.expand w).length = w.length * k := by rw [hunif.length_expand, Nat.mul_comm]
  have hlen := length_append_expand_of_isUniform hunif hfull
  have hU1 : i₁ * k + r₁ - pref.length < U.length := by omega
  have hU2 : i₁ * k + r₁ - pref.length + p < U.length := by omega
  have hW1 : i₁ * k + r₁ < (h.expand w).length := by rw [hW_len]; exact block_idx_lt hi₁ hr₁
  have hW2 : i₂ * k + r₂ < (h.expand w).length := by rw [hW_len]; exact block_idx_lt hi₂ hr₂
  have heq := hp.getElem_eq_add hU2
  rw [getElem_infix_eq hfull (i₁ * k + r₁ - pref.length) (i₁ * k + r₁) hU1 hW1 (by omega),
    getElem_infix_eq hfull (i₁ * k + r₁ - pref.length + p) (i₂ * k + r₂) hU2 hW2 (by omega),
    getElem_expand_of_isUniform hunif w (i₁ * k + r₁) i₁ r₁ hW1 hi₁ hr₁ rfl,
    getElem_expand_of_isUniform hunif w (i₂ * k + r₂) i₂ r₂ hW2 hi₂ hr₂ rfl] at heq
  exact heq

end UniformHelpers

/-! ### 2. Thue's Theorem and Arbitrary $\alpha > 2$ for $\mu$ -/

section ThueMorseMorphism

/-- Thue's theorem (1912): `tmMorph` ($\mu : 0 \mapsto 01, 1 \mapsto 10$) is $2^+$-free. -/
theorem thue_tmMorph_two_plus_free : IsExtPowerFreeMorphism (ExtReal.plus 2) tmMorph := by
  intro w hw
  rw [isExtPowerFreeWord_two_plus_iff, expand_tmMorph_eq,
    List.isOverlapFreeWord_expandWord_thueMorseMorphism_iff]
  exact isExtPowerFreeWord_two_plus_iff.mp hw

private lemma getElem_tmMorph_even (w : List Bool) (j i : ℕ)
    (hj : j < (tmMorph.expand w).length) (hi : i < w.length) (hji : j = 2 * i) :
    (tmMorph.expand w)[j]'hj = w[i]'hi := by
  simpa [tmMorph_mapLetter] using getElem_expand_of_isUniform
    isUniformMorphism_tmMorph w j i 0 hj hi (by omega : 0 < 2) (by omega)

private lemma getElem_tmMorph_odd (w : List Bool) (j i : ℕ)
    (hj : j < (tmMorph.expand w).length) (hi : i < w.length) (hji : j = 2 * i + 1) :
    (tmMorph.expand w)[j]'hj = !(w[i]'hi) := by
  simpa [tmMorph_mapLetter] using getElem_expand_of_isUniform
    isUniformMorphism_tmMorph w j i 1 hj hi (by omega : 1 < 2) (by omega)

private lemma getElem_tmMorph_even_ne_succ (w : List Bool) (k : ℕ)
    (hk_even : k % 2 = 0) (hk1 : k + 1 < (tmMorph.expand w).length) :
    (tmMorph.expand w)[k]'(by omega) ≠ (tmMorph.expand w)[k + 1]'hk1 := by
  have hlen : (tmMorph.expand w).length = 2 * w.length :=
    isUniformMorphism_tmMorph.length_expand w
  have hi : k / 2 < w.length := by omega
  rw [getElem_tmMorph_even w k (k / 2) (by omega) hi (by omega),
    getElem_tmMorph_odd w (k + 1) (k / 2) hk1 hi (by omega)]
  cases w[k / 2] <;> decide

private lemma tmMorph_odd_period_contradiction {w pref U suff : List Bool} {p : ℕ}
    (hfull : pref ++ U ++ suff = tmMorph.expand w) (hp : List.HasBoundedPeriod U p)
    (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p) (h2p : 2 * p < U.length) :
    ∃ (v : List Bool), v <:+: w ∧ List.HasBoundedPeriod v 1 ∧ U.length ≤ 2 * v.length := by
  set s := pref.length; set L := U.length
  have hW_len : (tmMorph.expand w).length = 2 * w.length :=
    isUniformMorphism_tmMorph.length_expand w
  have hsL : s + L ≤ 2 * w.length := by
    have h := congrArg List.length hfull; simp only [List.length_append, hW_len] at h; omega
  have halt : ∀ j : ℕ, ∀ hj : j + 1 < L, U[j]'(by omega) ≠ U[j + 1]'hj := by
    intro j hj
    by_cases hpar : (s + j) % 2 = 0
    · rw [getElem_infix_eq hfull j (s + j) (by omega) (by omega) rfl,
        getElem_infix_eq hfull (j + 1) (s + j + 1) hj (by omega) (by omega)]
      exact getElem_tmMorph_even_ne_succ w (s + j) hpar (by omega)
    · by_cases hj_hi : j + p + 1 < L
      · have hU1 : U[j]'(by omega) = U[j + p]'(by omega) := hp.getElem_eq_add (by omega)
        have hU2 : U[j + 1]'hj = U[j + p + 1]'hj_hi := by
          simpa [Nat.add_right_comm] using hp.getElem_eq_add (i := j + 1) (by omega)
        rw [hU1, hU2, getElem_infix_eq hfull (j + p) (s + j + p) (by omega) (by omega) (by omega),
          getElem_infix_eq hfull (j + p + 1) (s + j + p + 1) hj_hi (by omega) (by omega)]
        exact getElem_tmMorph_even_ne_succ w (s + j + p) (by omega) (by omega)
      · have hjp : p ≤ j := by omega
        have hU1 : U[j - p]'(by omega) = U[j]'(by omega) := by
          simpa [show j - p + p = j by omega] using hp.getElem_eq_add (i := j - p) (by omega)
        have hU2 : U[j - p + 1]'(by omega) = U[j + 1]'hj := by
          simpa [show j - p + 1 + p = j + 1 by omega] using
            hp.getElem_eq_add (i := j - p + 1) (by omega)
        rw [← hU1, ← hU2,
          getElem_infix_eq hfull (j - p) (s + (j - p)) (by omega) (by omega) rfl,
          getElem_infix_eq hfull (j - p + 1) (s + (j - p) + 1) (by omega) (by omega) (by omega)]
        exact getElem_tmMorph_even_ne_succ w (s + (j - p)) (by omega) (by omega)
  set a := s / 2; set b := (s + L - 1) / 2
  have hb_lt_w : b < w.length := by omega
  let v := (w.drop a).take (b - a + 1)
  have hv_len : v.length = b - a + 1 := by
    simp only [v, List.length_take, List.length_drop]; omega
  refine ⟨v, drop_take_infix w a (b - a + 1), ?_, by omega⟩
  rw [List.hasBoundedPeriod_iff_getElem]; refine ⟨by omega, by omega, fun j hj ↦ ?_⟩
  have hai0 : a + j < w.length := by omega
  have hai1 : a + j + 1 < w.length := by omega
  have hget0 : v[j]'(by omega) = w[a + j]'hai0 := by
    simp [v, List.getElem_take, List.getElem_drop]
  have hget1 : v[j + 1]'hj = w[a + j + 1]'hai1 := by
    simp [v, List.getElem_take, List.getElem_drop, Nat.add_assoc]
  rw [hget0, hget1]
  set k := 2 * (a + j) + 1 - s
  have hne_U := halt k (by omega)
  have hW1 : 2 * (a + j) + 1 < (tmMorph.expand w).length := by omega
  have hW2 : 2 * (a + j + 1) < (tmMorph.expand w).length := by omega
  rw [getElem_infix_eq hfull k (2 * (a + j) + 1) (by omega) hW1 (by omega),
    getElem_infix_eq hfull (k + 1) (2 * (a + j + 1)) (by omega) hW2 (by omega),
    getElem_tmMorph_odd w (2 * (a + j) + 1) (a + j) hW1 hai0 (by omega),
    getElem_tmMorph_even w (2 * (a + j + 1)) (a + j + 1) hW2 hai1 (by omega)] at hne_U
  cases h0 : w[a + j] <;> cases h1 : w[a + j + 1] <;> simp_all [Bool.not_false, Bool.not_true]

private lemma tmMorph_even_period_reduction {w pref U suff : List Bool} {q : ℕ}
    (hfull : pref ++ U ++ suff = tmMorph.expand w) (hp : List.HasBoundedPeriod U (2 * q))
    (hq : 1 ≤ q) (h2p : 2 * (2 * q) < U.length) :
    ∃ (v : List Bool), v <:+: w ∧ List.HasBoundedPeriod v q ∧ U.length ≤ 2 * v.length := by
  set s := pref.length; set L := U.length
  have hW_len : (tmMorph.expand w).length = 2 * w.length :=
    isUniformMorphism_tmMorph.length_expand w
  have hsL : s + L ≤ 2 * w.length := by
    have h := congrArg List.length hfull; simp only [List.length_append, hW_len] at h; omega
  set a := s / 2; set b' := (s + L + 1) / 2
  have hb'_le : b' ≤ w.length := by omega
  let v := (w.drop a).take (b' - a)
  have hv_len : v.length = b' - a := by simp only [v, List.length_take, List.length_drop]; omega
  refine ⟨v, drop_take_infix w a (b' - a), ?_, by omega⟩
  rw [List.hasBoundedPeriod_iff_getElem]; refine ⟨hq, by omega, fun j hj ↦ ?_⟩
  have hij : a + j + q < b' := by omega
  have hget0 : v[j]'(by omega) = w[a + j]'(by omega) := by
    simp [v, List.getElem_take, List.getElem_drop]
  have hgetq : v[j + q]'hj = w[a + j + q]'(by omega) := by
    simp [v, List.getElem_take, List.getElem_drop, Nat.add_assoc]
  rw [hget0, hgetq]; set i := a + j
  have hi_w : i < w.length := by omega
  have hiq_w : i + q < w.length := by omega
  by_cases hle : s ≤ 2 * i
  · set idx := 2 * i - s
    have hW1 : 2 * i < (tmMorph.expand w).length := by omega
    have hW2 : 2 * (i + q) < (tmMorph.expand w).length := by omega
    have heq := hp.getElem_eq_add (by omega : idx + 2 * q < L)
    rw [getElem_infix_eq hfull idx (2 * i) (by omega) hW1 (by omega),
      getElem_infix_eq hfull (idx + 2 * q) (2 * (i + q)) (by omega) hW2 (by omega),
      getElem_tmMorph_even w (2 * i) i hW1 hi_w (by omega),
      getElem_tmMorph_even w (2 * (i + q)) (i + q) hW2 hiq_w (by omega)] at heq
    exact heq
  · have hW1 : 2 * i + 1 < (tmMorph.expand w).length := by omega
    have hW2 : 2 * (i + q) + 1 < (tmMorph.expand w).length := by omega
    have heq := hp.getElem_eq_add (i := 0) (by omega : 0 + 2 * q < L)
    rw [getElem_infix_eq hfull 0 (2 * i + 1) (by omega) hW1 (by omega),
      getElem_infix_eq hfull (0 + 2 * q) (2 * (i + q) + 1) (by omega) hW2 (by omega),
      getElem_tmMorph_odd w (2 * i + 1) i hW1 hi_w (by omega),
      getElem_tmMorph_odd w (2 * (i + q) + 1) (i + q) hW2 hiq_w (by omega)] at heq
    exact Bool.not_inj heq

/-- Theorem `t:muexponents`: `tmMorph` is $\alpha$-free for every $\alpha \in \hat{\mathbb{R}}$
with $\alpha > 2$. -/
theorem tmMorph_extPowerFree {α : ExtReal} (hα : ExtReal.ofReal 2 < α) :
    IsExtPowerFreeMorphism α tmMorph := by
  intro w hw; by_contra hnot
  obtain ⟨U, p, hU_inf, hp, hv⟩ := exists_violates_of_not_isExtPowerFreeWord hnot
  have h2p : 2 * p < U.length := hv.two_mul_lt hα hp.pos
  rcases hU_inf with ⟨pref, suff, hfull⟩
  rcases Nat.even_or_odd p with ⟨q, hq_eq⟩ | ⟨q, hq_eq⟩
  · have hp_eq : p = 2 * q := by omega
    subst hp_eq; have hq1 : 1 ≤ q := by have := hp.pos; omega
    obtain ⟨v, hv_inf, hv_per, hlen⟩ := tmMorph_even_period_reduction hfull hp hq1 h2p
    exact not_violates_of_isExtPowerFreeWord hw hv_inf hv_per
      (hv.mono_ratio hp.pos (by omega) (by nlinarith))
  · by_cases hp1 : p = 1
    · subst hp1; set s := pref.length
      have hW_len : (tmMorph.expand w).length = 2 * w.length :=
        isUniformMorphism_tmMorph.length_expand w
      have hs3 : s + 3 ≤ (tmMorph.expand w).length := by
        have h := congrArg List.length hfull; simp only [List.length_append] at h; omega
      by_cases hpar : s % 2 = 0
      · have hne := getElem_tmMorph_even_ne_succ w s hpar (by omega)
        rw [← getElem_infix_eq hfull 0 s (by omega) (by omega) (by omega),
          ← getElem_infix_eq hfull 1 (s + 1) (by omega) (by omega) (by omega)] at hne
        exact hne (hp.getElem_eq_add (i := 0) (by omega))
      · have hne := getElem_tmMorph_even_ne_succ w (s + 1) (by omega) (by omega)
        rw [← getElem_infix_eq hfull 1 (s + 1) (by omega) (by omega) (by omega),
          ← getElem_infix_eq hfull 2 (s + 2) (by omega) (by omega) (by omega)] at hne
        exact hne (hp.getElem_eq_add (i := 1) (by omega))
    · have hp3 : 3 ≤ p := by omega
      obtain ⟨v, hv_inf, hv_per, hlen⟩ :=
        tmMorph_odd_period_contradiction hfull hp (by omega) hp3 h2p
      exact not_violates_of_isExtPowerFreeWord hw hv_inf hv_per
        (hv.mono_ratio hp.pos (by omega) (by nlinarith))

end ThueMorseMorphism

/-! ### 3. Kobayashi's Criterion (`t:kobayashi`) -/

section Kobayashi

private structure SyncEnds {β : Type*} (k : ℕ) (h : WordMorphism β) : Prop where
  hk : 1 ≤ k
  hunif : IsUniformMorphism k h
  hb1 : ∀ a b : β, a ≠ b → (h.mapLetter a).head? ≠ (h.mapLetter b).head?
  hb2 : ∀ a b : β, a ≠ b → (h.mapLetter a).getLast? ≠ (h.mapLetter b).getLast?

private lemma SyncEnds.reverse {β : Type*} {k : ℕ} {h : WordMorphism β}
    (E : SyncEnds k h) : SyncEnds k h.reverse where
  hk := E.hk
  hunif a := by simp [WordMorphism.reverse_mapLetter, E.hunif a]
  hb1 a b hab := by
    simp only [WordMorphism.reverse_mapLetter, List.head?_reverse]; exact E.hb2 a b hab
  hb2 a b hab := by
    simp only [WordMorphism.reverse_mapLetter, List.getLast?_reverse]; exact E.hb1 a b hab

private lemma SyncEnds.eq_of_head_eq {β : Type*} {k : ℕ} {h : WordMorphism β}
    (E : SyncEnds k h) {a b : β}
    (heq : (h.mapLetter a)[0]'(by rw [E.hunif a]; exact E.hk) =
      (h.mapLetter b)[0]'(by rw [E.hunif b]; exact E.hk)) : a = b := by
  by_contra hab; apply E.hb1 a b hab
  have hk := E.hk; have ha_len := E.hunif a; have hb_len := E.hunif b
  cases ha : h.mapLetter a with
  | nil => simp [ha] at ha_len; omega
  | cons x xs =>
    cases hb : h.mapLetter b with
    | nil => simp [hb] at hb_len; omega
    | cons y ys =>
      simp only [ha, hb, List.getElem_cons_zero] at heq; simp only [List.head?_cons, heq]

private lemma SyncEnds.eq_of_last_eq {β : Type*} {k : ℕ} {h : WordMorphism β}
    (E : SyncEnds k h) {a b : β}
    (heq : (h.mapLetter a)[k - 1]'(by rw [E.hunif a]; exact Nat.sub_lt E.hk Nat.one_pos) =
      (h.mapLetter b)[k - 1]'(by rw [E.hunif b]; exact Nat.sub_lt E.hk Nat.one_pos)) : a = b := by
  by_contra hab; apply E.hb2 a b hab
  have hk := E.hk; have ha_len := E.hunif a; have hb_len := E.hunif b
  have ha_ne : h.mapLetter a ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hb_ne : h.mapLetter b ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.getLast?_eq_some_getLast ha_ne, List.getLast?_eq_some_getLast hb_ne,
    List.getLast_eq_getElem, List.getLast_eq_getElem]
  congr 1; simpa only [ha_len, hb_len] using heq

private structure KobayashiHyp {β : Type*} (k : ℕ) (h : WordMorphism β) : Prop where
  ends : SyncEnds k h
  hexp : ∀ a : β, ∀ p : ℕ, List.HasBoundedPeriod (h.mapLetter a) p → k < 2 * p
  hb3 : ∀ a b : β, ∀ u v v' : List β, a ≠ b → h.mapLetter a = u ++ v →
    h.mapLetter b = v' ++ u → k ≤ 2 * u.length → v = v'

private lemma KobayashiHyp.reverse {β : Type*} {k : ℕ} {h : WordMorphism β}
    (H : KobayashiHyp k h) : KobayashiHyp k h.reverse where
  ends := H.ends.reverse
  hexp a p hp := by
    rw [WordMorphism.reverse_mapLetter] at hp
    exact H.hexp a p (by simpa only [List.reverse_reverse] using hp.reverse)
  hb3 a b u v v' hab ha hb hlen := by
    rw [WordMorphism.reverse_mapLetter] at ha hb
    have ha' : h.mapLetter a = v.reverse ++ u.reverse := by
      simpa only [List.reverse_reverse, List.reverse_append] using congrArg List.reverse ha
    have hb' : h.mapLetter b = u.reverse ++ v'.reverse := by
      simpa only [List.reverse_reverse, List.reverse_append] using congrArg List.reverse hb
    have hrev := H.hb3 b a u.reverse v'.reverse v.reverse hab.symm hb' ha' (by simpa using hlen)
    simpa only [List.reverse_reverse] using (congrArg List.reverse hrev).symm

private lemma KobayashiHyp.hasBoundedPeriod_of_shift {β : Type*} {k : ℕ} {h : WordMorphism β}
    (H : KobayashiHyp k h) (a : β) {d : ℕ} (hd1 : 1 ≤ d) (hdk : d < k)
    (heq : ∀ (t : ℕ) (ht : t < k - d),
      (h.mapLetter a)[t]'(by have := H.ends.hk; rw [H.ends.hunif a]; omega) =
        (h.mapLetter a)[d + t]'(by have := H.ends.hk; rw [H.ends.hunif a]; omega)) :
    List.HasBoundedPeriod (h.mapLetter a) d := by
  have hk := H.ends.hk; have ha_len := H.ends.hunif a
  rw [List.hasBoundedPeriod_iff_getElem]
  refine ⟨hd1, by omega, fun t ht ↦ ?_⟩; simpa [Nat.add_comm] using heq t (by omega)

private lemma KobayashiHyp.b3_pref_suff {β : Type*} {k : ℕ} {h : WordMorphism β}
    (H : KobayashiHyp k h) {a b : β} (hab : a ≠ b) {m : ℕ} (hmk : m ≤ k) (hm2 : k ≤ 2 * m)
    (heq : ∀ (t : ℕ) (ht : t < m),
      (h.mapLetter a)[t]'(by have := H.ends.hk; rw [H.ends.hunif a]; omega) =
        (h.mapLetter b)[k - m + t]'(by have := H.ends.hk; rw [H.ends.hunif b]; omega)) :
    h.mapLetter b = (h.mapLetter a).drop m ++ (h.mapLetter a).take m := by
  have ha_len := H.ends.hunif a; have hb_len := H.ends.hunif b
  set u := (h.mapLetter a).take m; set v := (h.mapLetter a).drop m
  set v' := (h.mapLetter b).take (k - m); set u' := (h.mapLetter b).drop (k - m)
  have hu_eq : u = u' := by
    refine List.ext_getElem (by simp [u, u', List.length_drop, ha_len, hb_len, hmk]; omega)
      fun t ht1 ht2 ↦ ?_
    simpa [u, u', List.getElem_take, List.getElem_drop] using
      heq t (by simp [u, ha_len, hmk] at ht1; omega)
  have ha_split : h.mapLetter a = u ++ v := (List.take_append_drop m (h.mapLetter a)).symm
  have hb_split : h.mapLetter b = v' ++ u := by
    rw [hu_eq]; exact (List.take_append_drop (k - m) (h.mapLetter b)).symm
  rw [hb_split, ← H.hb3 a b u v v' hab ha_split hb_split (by simp [u, ha_len, hmk]; omega)]

private lemma KobayashiHyp.b3_suff_pref {β : Type*} {k : ℕ} {h : WordMorphism β}
    (H : KobayashiHyp k h) {a b : β} (hab : a ≠ b) {m : ℕ} (hmk : m ≤ k) (hm2 : k ≤ 2 * m)
    (heq : ∀ (t : ℕ) (ht : t < m),
      (h.mapLetter a)[k - m + t]'(by have := H.ends.hk; rw [H.ends.hunif a]; omega) =
        (h.mapLetter b)[t]'(by have := H.ends.hk; rw [H.ends.hunif b]; omega)) :
    h.mapLetter b = (h.mapLetter a).drop (k - m) ++ (h.mapLetter a).take (k - m) := by
  have hb_len := H.ends.hunif b
  have ha_eq := H.b3_pref_suff hab.symm hmk hm2 (fun t ht ↦ (heq t ht).symm)
  have hdrop_len : ((h.mapLetter b).drop m).length = k - m := by simp [List.length_drop, hb_len]
  have htake_a : (h.mapLetter a).take (k - m) = (h.mapLetter b).drop m := by
    rw [ha_eq, List.take_append_of_le_length hdrop_len.ge, List.take_of_length_le hdrop_len.le]
  have hdrop_a : (h.mapLetter a).drop (k - m) = (h.mapLetter b).take m := by
    rw [ha_eq, List.drop_append, hdrop_len, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le hdrop_len.le, List.nil_append]
  rw [htake_a, hdrop_a]; exact (List.take_append_drop m (h.mapLetter b)).symm

/-- No letter image `h.mapLetter a` occurs straddling a block boundary inside `h(b₁) ++ h(b₂)`
at offset `0 < r < k`. -/
def HasNoShiftedBlock {β : Type*} (k : ℕ) (h : WordMorphism β) : Prop :=
  ∀ (a b₁ b₂ : β) (r : ℕ), 0 < r → r < k →
    h.mapLetter a ≠ (h.mapLetter b₁).drop r ++ (h.mapLetter b₂).take r

lemma hasNoShiftedBlock_def {β : Type*} (k : ℕ) (h : WordMorphism β) :
    HasNoShiftedBlock k h =
      (∀ (a b₁ b₂ : β) (r : ℕ), 0 < r → r < k →
        h.mapLetter a ≠ (h.mapLetter b₁).drop r ++ (h.mapLetter b₂).take r) := by
  unfold HasNoShiftedBlock; rfl

private lemma HasNoShiftedBlock.reverse {β : Type*} {k : ℕ} {h : WordMorphism β}
    (hunif : IsUniformMorphism k h) (H : HasNoShiftedBlock k h) :
    HasNoShiftedBlock k h.reverse := by
  intro a b₁ b₂ r hr0 hrk heq
  have hrev := congrArg List.reverse heq
  simp only [WordMorphism.reverse_mapLetter, List.reverse_reverse, List.reverse_append] at hrev
  have hb2_len : (h.mapLetter b₂).length = k := hunif b₂
  have hb1_len : (h.mapLetter b₁).length = k := hunif b₁
  have h1 : ((h.mapLetter b₂).reverse.take r).reverse = (h.mapLetter b₂).drop (k - r) := by
    refine List.ext_getElem (by simp [hb2_len, Nat.min_eq_left hrk.le]; omega) fun t ht1 ht2 ↦ ?_
    have htr : t < r := by
      simp only [List.length_reverse, List.length_take, hb2_len, Nat.min_eq_left hrk.le] at ht1
      exact ht1
    simp only [List.getElem_reverse, List.length_reverse, List.length_take, hb2_len,
      Nat.min_eq_left hrk.le, List.getElem_take, List.getElem_drop]; congr 1; omega
  have h2 : ((h.mapLetter b₁).reverse.drop r).reverse = (h.mapLetter b₁).take (k - r) := by
    refine List.ext_getElem (by simp [hb1_len]) fun t ht1 ht2 ↦ ?_
    have htk : t < k - r := by
      simp only [List.length_reverse, List.length_drop, hb1_len] at ht1; exact ht1
    simp only [List.getElem_reverse, List.length_reverse, List.length_drop, hb1_len,
      List.getElem_drop, List.getElem_take]; congr 1; omega
  rw [h1, h2] at hrev; exact H a b₂ b₁ (k - r) (by omega) (by omega) hrev

private lemma getElem_drop_append_take {β : Type*} {u v : List β} {k m : ℕ} (i j : ℕ)
    (hu : u.length = k) (hv : v.length = k) (hmk : m ≤ k)
    (h : v = u.drop m ++ u.take m) (hi : i < k) (hj : j < k)
    (hij : (i < k - m ∧ j = m + i) ∨ (k - m ≤ i ∧ j = i - (k - m))) :
    v[i]'(by rw [hv]; exact hi) = u[j]'(by rw [hu]; exact hj) := by
  have hd_len : (u.drop m).length = k - m := by simp [List.length_drop, hu]
  have hopt := congrArg (fun l : List β ↦ l[i]?) h
  rw [List.getElem?_eq_getElem (by rw [hv]; exact hi)] at hopt
  rcases hij with ⟨hlt, hjeq⟩ | ⟨hle, hjeq⟩
  · rw [List.getElem?_eq_getElem
        (by rw [List.length_append, List.length_take, hd_len, hu]; omega),
      List.getElem_append_left (by rw [hd_len]; exact hlt), List.getElem_drop] at hopt
    refine (Option.some.inj hopt).trans ?_; congr 1; exact hjeq.symm
  · rw [List.getElem?_eq_getElem
        (by rw [List.length_append, List.length_take, hd_len, hu]; omega),
      List.getElem_append_right (by rw [hd_len]; exact hle)] at hopt
    simp only [hd_len, List.getElem_take] at hopt
    refine (Option.some.inj hopt).trans ?_; congr 1; exact hjeq.symm

private lemma kobayashi_shifted_match {β : Type*} {k : ℕ} {h : WordMorphism β}
    (hk : 1 ≤ k) (hunif : IsUniformMorphism k h) {w pref U suff : List β}
    (hfull : pref ++ U ++ suff = h.expand w) {p q r : ℕ}
    (hp : List.HasBoundedPeriod U p) (hp_eq : p = q * k + r) (hr0 : 0 < r) (hrk : r < k)
    {j : ℕ} (hj0 : pref.length ≤ j * k)
    (hj1 : (j + q + 1) * k + r ≤ pref.length + U.length) :
    ∃ (hj_w : j < w.length) (hjq_w : j + q < w.length) (hjq1_w : j + q + 1 < w.length),
      h.mapLetter (w[j]'hj_w) =
        (h.mapLetter (w[j + q]'hjq_w)).drop r ++ (h.mapLetter (w[j + q + 1]'hjq1_w)).take r := by
  have hlen := length_append_expand_of_isUniform hunif hfull
  have hjq1_w : j + q + 1 < w.length :=
    (Nat.mul_lt_mul_right hk).mp (by omega : (j + q + 1) * k < w.length * k)
  have hj_w : j < w.length := by omega
  have hjq_w : j + q < w.length := by omega
  have ha_len : (h.mapLetter (w[j]'hj_w)).length = k := hunif _
  have hb1_len : (h.mapLetter (w[j + q]'hjq_w)).length = k := hunif _
  have hb2_len : (h.mapLetter (w[j + q + 1]'hjq1_w)).length = k := hunif _
  refine ⟨hj_w, hjq_w, hjq1_w, List.ext_getElem ?_ fun t ht1 ht2 ↦ ?_⟩
  · simp only [List.length_append, List.length_drop, List.length_take, ha_len, hb1_len, hb2_len]
    omega
  · have htk : t < k := by rw [ha_len] at ht1; exact ht1
    have hdrop_len : ((h.mapLetter (w[j + q]'hjq_w)).drop r).length = k - r := by
      simp [List.length_drop, hb1_len]
    by_cases htr : t < k - r
    · rw [List.getElem_append_left (by rw [hdrop_len]; exact htr), List.getElem_drop]
      refine block_getElem_eq_of_period hunif hfull hp hj_w htk hjq_w (by omega) (by omega) ?_
        (by rw [hp_eq, Nat.add_mul]; ring)
      have : (j + q) * k + k = (j + q + 1) * k := by ring
      omega
    · rw [List.getElem_append_right (by rw [hdrop_len]; omega)]
      simp only [hdrop_len, List.getElem_take]
      refine block_getElem_eq_of_period hunif hfull hp hj_w htk hjq1_w (by omega) (by omega) ?_
        (by rw [hp_eq]; simp only [Nat.add_mul, Nat.one_mul]; omega)
      have : (j + q + 1) * k + (t - (k - r)) < (j + q + 1) * k + r := by omega
      omega

private lemma kobayashi_block_step {β : Type*} {k : ℕ} {h : WordMorphism β}
    (H : KobayashiHyp k h) {w pref U suff : List β}
    (hfull : pref ++ U ++ suff = h.expand w) {p q r : ℕ}
    (hp : List.HasBoundedPeriod U p) (hp_eq : p = q * k + r) (hr0 : 0 < r) (hrk : r < k)
    {j : ℕ} (hj0 : pref.length ≤ j * k)
    (hj1 : (j + q + 1) * k + r ≤ pref.length + U.length) :
    ∃ (hj_w : j < w.length) (hjq_w : j + q < w.length) (hjq1_w : j + q + 1 < w.length),
      w[j]'hj_w ≠ w[j + q]'hjq_w ∧ w[j + q]'hjq_w = w[j + q + 1]'hjq1_w ∧
        h.mapLetter (w[j + q]'hjq_w) =
          (h.mapLetter (w[j]'hj_w)).drop (k - r) ++ (h.mapLetter (w[j]'hj_w)).take (k - r) := by
  have hk := H.ends.hk
  obtain ⟨hj_w, hjq_w, hjq1_w, hm⟩ :=
    kobayashi_shifted_match hk H.ends.hunif hfull hp hp_eq hr0 hrk hj0 hj1
  set a := w[j]'hj_w; set b₁ := w[j + q]'hjq_w; set b₂ := w[j + q + 1]'hjq1_w
  have ha_len := H.ends.hunif a; have hb1_len := H.ends.hunif b₁; have hb2_len := H.ends.hunif b₂
  have hdrop_len : ((h.mapLetter b₁).drop r).length = k - r := by simp [List.length_drop, hb1_len]
  have hpref : ∀ (t : ℕ) (ht : t < k - r),
      (h.mapLetter a)[t]'(by rw [ha_len]; omega) =
        (h.mapLetter b₁)[r + t]'(by rw [hb1_len]; omega) := fun t ht ↦ by
    have := congrArg (fun l : List β ↦ l[t]?) hm
    rw [List.getElem?_eq_getElem (by rw [ha_len]; omega),
      List.getElem?_eq_getElem (by simp [List.length_append, hdrop_len]; omega),
      List.getElem_append_left (by rw [hdrop_len]; exact ht), List.getElem_drop] at this
    exact Option.some.inj this
  have hsuff : ∀ (t : ℕ) (ht : t < r),
      (h.mapLetter a)[k - r + t]'(by rw [ha_len]; omega) =
        (h.mapLetter b₂)[t]'(by rw [hb2_len]; omega) := fun t ht ↦ by
    have := congrArg (fun l : List β ↦ l[k - r + t]?) hm
    rw [List.getElem?_eq_getElem (by rw [ha_len]; omega),
      List.getElem?_eq_getElem
        (by simp [List.length_append, List.length_take, hb2_len, hdrop_len]; omega),
      List.getElem_append_right (by rw [hdrop_len]; omega)] at this
    simp only [hdrop_len, Nat.add_sub_cancel_left, List.getElem_take] at this
    exact Option.some.inj this
  have hab1 : a ≠ b₁ := by
    intro heq
    have hper_r := H.hasBoundedPeriod_of_shift a (d := r) hr0 hrk fun t ht ↦ by
      simpa [heq] using hpref t ht
    have hk2r : k < 2 * r := H.hexp a r hper_r
    by_cases heq2 : a = b₂
    · have hper_kr := H.hasBoundedPeriod_of_shift a (d := k - r) (by omega) (by omega)
        fun t ht ↦ by simpa [heq2] using (hsuff t (by omega)).symm
      have hk2kr := H.hexp a (k - r) hper_kr; omega
    · have hb2 := H.b3_suff_pref heq2 hrk.le (by omega) hsuff
      have hlast_a : (h.mapLetter a)[k - 1]'(by rw [ha_len]; omega) =
          (h.mapLetter a)[k - r - 1]'(by rw [ha_len]; omega) := by
        simpa [show k - r - 1 + r = k - 1 by omega] using
          (hper_r.getElem_eq_add (i := k - r - 1) (by rw [ha_len]; omega)).symm
      have hlast_b2 := getElem_drop_append_take (k - 1) (k - r - 1) ha_len hb2_len (by omega) hb2
        (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
      exact heq2 (H.ends.eq_of_last_eq (hlast_a.trans hlast_b2.symm))
  have hab2 : a ≠ b₂ := by
    intro heq
    have hper_kr := H.hasBoundedPeriod_of_shift a (d := k - r) (by omega) (by omega)
      fun t ht ↦ by simpa [heq] using (hsuff t (by omega)).symm
    have hk2kr := H.hexp a (k - r) hper_kr
    have hb1 := H.b3_pref_suff hab1 (m := k - r) (by omega) (by omega) fun t ht ↦ by
      simpa [show k - (k - r) = r by omega] using hpref t ht
    have h0_a : (h.mapLetter a)[0]'(by rw [ha_len]; exact hk) =
        (h.mapLetter a)[k - r]'(by rw [ha_len]; omega) := by
      simpa only [Nat.zero_add] using hper_kr.getElem_eq_add (i := 0) (by rw [ha_len]; omega)
    have h0_b1 := getElem_drop_append_take 0 (k - r) ha_len hb1_len (by omega) hb1 hk
      (by omega) (Or.inl ⟨by omega, by omega⟩)
    exact hab1 (H.ends.eq_of_head_eq (h0_a.trans h0_b1.symm))
  refine ⟨hj_w, hjq_w, hjq1_w, hab1, ?_⟩
  by_cases hkr2 : k ≤ 2 * (k - r)
  · have hb1 := H.b3_pref_suff hab1 (m := k - r) (by omega) hkr2 fun t ht ↦ by
      simpa [show k - (k - r) = r by omega] using hpref t ht
    have h0_b1 := getElem_drop_append_take 0 (k - r) ha_len hb1_len (by omega) hb1 hk
      (by omega) (Or.inl ⟨by omega, by omega⟩)
    have h0_b2 : (h.mapLetter b₂)[0]'(by rw [hb2_len]; exact hk) =
        (h.mapLetter a)[k - r]'(by rw [ha_len]; omega) := (hsuff 0 hr0).symm
    exact ⟨H.ends.eq_of_head_eq (h0_b1.trans h0_b2.symm), hb1⟩
  · have hb2 := H.b3_suff_pref hab2 hrk.le (by omega) hsuff
    have hlast_b1 : (h.mapLetter b₁)[k - 1]'(by rw [hb1_len]; omega) =
        (h.mapLetter a)[k - r - 1]'(by rw [ha_len]; omega) := by
      simpa [show r + (k - r - 1) = k - 1 by omega] using (hpref (k - r - 1) (by omega)).symm
    have hlast_b2 := getElem_drop_append_take (k - 1) (k - r - 1) ha_len hb2_len (by omega) hb2
      (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
    have hb12 : b₁ = b₂ := H.ends.eq_of_last_eq (hlast_b1.trans hlast_b2.symm)
    refine ⟨hb12, ?_⟩; rw [show w[j + q]'hjq_w = b₂ from hb12]; exact hb2

private lemma kobayashi_contra_head_b_eq_a {β : Type*} {k : ℕ} {h : WordMorphism β}
    (E : SyncEnds k h) {w pref U suff : List β}
    (hfull : pref ++ U ++ suff = h.expand w) {p q r : ℕ}
    (hp : List.HasBoundedPeriod U p) (hp_eq : p = q * k + r) (hr0 : 0 < r) (hrk : r < k)
    {a b : β} (hab : a ≠ b)
    (hb_form : h.mapLetter b = (h.mapLetter a).drop (k - r) ++ (h.mapLetter a).take (k - r))
    {i : ℕ} (hi0 : pref.length ≤ i * k) (hi1 : (i + q) * k + r < pref.length + U.length)
    (hi_w : i < w.length) (hiq_w : i + q < w.length) (hwi : w[i]'hi_w = b)
    (hwiq : w[i + q]'hiq_w = b) : False := by
  have hk := E.hk
  have hs := block_getElem_eq_of_period E.hunif hfull hp hi_w hk hiq_w hrk (by omega) hi1
    (by rw [hp_eq]; ring)
  rw [hwi, hwiq] at hs
  have hb_r := getElem_drop_append_take r 0 (E.hunif a) (E.hunif b) (by omega) hb_form hrk hk
    (Or.inr ⟨by omega, by omega⟩)
  exact hab (E.eq_of_head_eq (hs.trans hb_r).symm)

private lemma kobayashi_contra_a0 {β : Type*} {k : ℕ} {h : WordMorphism β}
    (E : SyncEnds k h) {w pref U suff : List β}
    (hfull : pref ++ U ++ suff = h.expand w) {p q r : ℕ}
    (hp : List.HasBoundedPeriod U p) (hp_eq : p = q * k + r) (hr0 : 0 < r) (hrk : r < k)
    {a b : β}
    (hb_form : h.mapLetter b = (h.mapLetter a).drop (k - r) ++ (h.mapLetter a).take (k - r))
    (hr0_sum : pref.length % k + r < k) (haq1_w : pref.length / k + q + 1 < w.length)
    (haq1_bound : (pref.length / k + q + 1) * k + r ≤ pref.length + U.length)
    (hw_aq1 : w[pref.length / k + q + 1]'haq1_w = b) :
    w[pref.length / k + q]'(by omega) = b := by
  have hk := E.hk; have ha_len := E.hunif a; have hb_len := E.hunif b
  set a₀ := pref.length / k
  have ha₀_eq : pref.length = a₀ * k + pref.length % k := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod pref.length k).symm
  have ha₀_w : a₀ < w.length := by omega
  have haq_w : a₀ + q < w.length := by omega
  have hs1 := block_getElem_eq_of_period E.hunif hfull hp ha₀_w (by omega : k - 1 < k)
    haq1_w (by omega : r - 1 < k) (by omega)
    (lt_of_lt_of_le (by omega : (a₀ + q + 1) * k + (r - 1) < (a₀ + q + 1) * k + r) haq1_bound)
    (by rw [hp_eq]; simp only [Nat.add_mul, Nat.one_mul]; omega)
  rw [hw_aq1] at hs1
  have hb_r1 := getElem_drop_append_take (r - 1) (k - 1) ha_len hb_len (by omega) hb_form
    (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
  have hwa0 : w[a₀]'ha₀_w = a := E.eq_of_last_eq (hs1.trans hb_r1)
  have hs2 := block_getElem_eq_of_period E.hunif hfull hp ha₀_w (by omega : k - r - 1 < k)
    haq_w (by omega : k - 1 < k) (by omega)
    (by
      have hmul : (a₀ + q + 1) * k = (a₀ + q) * k + k := by rw [Nat.add_mul, Nat.one_mul]
      omega)
    (by rw [hp_eq]; simp only [Nat.add_mul]; omega)
  rw [hwa0] at hs2
  have hb_last := getElem_drop_append_take (k - 1) (k - r - 1) ha_len hb_len (by omega) hb_form
    (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
  exact E.eq_of_last_eq (hs2.symm.trans hb_last.symm)

private lemma kobayashi_fullShiftBlock_contra {β : Type*} {k : ℕ} {h : WordMorphism β}
    (H : KobayashiHyp k h) {w pref U suff : List β}
    (hfull : pref ++ U ++ suff = h.expand w) {p q r : ℕ}
    (hp : List.HasBoundedPeriod U p) (hp_eq : p = q * k + r) (hr0 : 0 < r) (hrk : r < k)
    (h2p : 2 * p < U.length) (hq1 : 1 ≤ q)
    {j0 : ℕ} (hj0_lo : pref.length ≤ j0 * k)
    (hj0_hi : (j0 + q + 1) * k + r ≤ pref.length + U.length)
    (hr_edge : pref.length % k = 0 ∨ 0 < (pref.length + U.length) % k) : False := by
  have hk := H.ends.hk; have hlen := length_append_expand_of_isUniform H.ends.hunif hfull
  set x₀ := pref.length; set x₁ := pref.length + U.length
  set a₀ := x₀ / k; set r₀ := x₀ % k; set r₁ := x₁ % k
  have hx0_eq : x₀ = a₀ * k + r₀ := by rw [Nat.mul_comm]; exact (Nat.div_add_mod x₀ k).symm
  have hr₀_lt : r₀ < k := Nat.mod_lt x₀ hk; have hr₁_lt : r₁ < k := Nat.mod_lt x₁ hk
  set j_min := (x₀ + k - 1) / k
  have hj_min_eq_ite : j_min = if r₀ = 0 then a₀ else a₀ + 1 := by
    dsimp only [j_min]; split_ifs with hr0z
    · rw [show x₀ + k - 1 = a₀ * k + (k - 1) by omega, mul_add_div_lt (by omega)]
    · rw [show x₀ + k - 1 = (a₀ + 1) * k + (r₀ - 1) by rw [Nat.add_mul, Nat.one_mul]; omega,
        mul_add_div_lt (by omega)]
  have hj_min_lo : x₀ ≤ j_min * k := by
    rw [hj_min_eq_ite]; split_ifs <;> [omega; (rw [Nat.add_mul, Nat.one_mul]; omega)]
  have hj_min_le_j0 : j_min ≤ j0 := by
    have hlt : j_min * k < (j0 + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul, hj_min_eq_ite]
      split_ifs <;> [omega; (rw [Nat.add_mul, Nat.one_mul]; omega)]
    exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hk).mp hlt)
  set j_max := (x₁ - r) / k - q - 1
  have hdiv_r : j0 + q + 1 ≤ (x₁ - r) / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hj_min_le_max : j_min ≤ j_max := by omega
  have hj_max_hi : (j_max + q + 1) * k + r ≤ x₁ := by
    have h1 : (j_max + q + 1) * k ≤ ((x₁ - r) / k) * k := Nat.mul_le_mul_right k (by omega)
    have h2 := Nat.div_mul_le_self (x₁ - r) k; omega
  have hx1_lt : x₁ < (j_max + q + 2) * k + r := by
    have h2 := Nat.lt_div_mul_add hk (a := x₁ - r)
    rw [show ((x₁ - r) / k) * k + k = ((x₁ - r) / k + 1) * k by rw [Nat.add_mul, Nat.one_mul],
      show (x₁ - r) / k + 1 = j_max + q + 2 by omega] at h2; omega
  obtain ⟨hjm_w, hjmq_w, hjmq1_w, hab, hjm_eq, hb_form⟩ := kobayashi_block_step H hfull hp hp_eq
    hr0 hrk hj_min_lo (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right k (by omega)) r)
      hj_max_hi)
  set a := w[j_min]'hjm_w; set b := w[j_min + q]'hjmq_w
  have hprop : ∀ i : ℕ, j_min ≤ i → i ≤ j_max →
      ∃ (hi_w : i < w.length) (hiq_w : i + q < w.length) (hiq1_w : i + q + 1 < w.length),
        w[i]'hi_w = a ∧ w[i + q]'hiq_w = b ∧ w[i + q + 1]'hiq1_w = b := by
    intro i hi_lo hi_hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi_lo
    induction m with
    | zero => exact ⟨hjm_w, hjmq_w, hjmq1_w, rfl, rfl, hjm_eq.symm⟩
    | succ m ih =>
      obtain ⟨_, _, _, _, _, hprev_q1⟩ := ih (by omega) (by omega)
      have hi_lo' : x₀ ≤ (j_min + m + 1) * k := by
        have := Nat.mul_le_mul_right k (show j_min ≤ j_min + m + 1 by omega); omega
      have hi_hi' : (j_min + m + 1 + q + 1) * k + r ≤ x₁ := by
        have := Nat.mul_le_mul_right k (show j_min + m + 1 + q + 1 ≤ j_max + q + 1 by omega)
        omega
      obtain ⟨hi_w, hiq_w, hiq1_w, _, hst_eq, hst_form⟩ :=
        kobayashi_block_step H hfull hp hp_eq hr0 hrk hi_lo' hi_hi'
      have hwq_eq : w[j_min + m + 1 + q]'hiq_w = b := by convert hprev_q1 using 2; omega
      have h0_a := getElem_drop_append_take r 0 (H.ends.hunif a) (H.ends.hunif b) (by omega)
        hb_form hrk hk (Or.inr ⟨by omega, by omega⟩)
      rw [hwq_eq] at hst_form
      have h0_w := getElem_drop_append_take r 0 (H.ends.hunif _) (H.ends.hunif b) (by omega)
        hst_form hrk hk (Or.inr ⟨by omega, by omega⟩)
      have hwa' : w[j_min + m + 1]'hi_w = a := H.ends.eq_of_head_eq (h0_w.symm.trans h0_a)
      exact ⟨hi_w, hiq_w, hiq1_w, hwa', hwq_eq, hwq_eq ▸ hst_eq.symm⟩
  have hj_max_lt : j_max < j_min + q := by
    by_contra hnot
    obtain ⟨_, _, _, hwa, _⟩ := hprop (j_min + q) (by omega) (by omega)
    exact hab hwa.symm
  by_cases h_hi : (j_min + 2 * q) * k + r < x₁
  · have hjm_ge : j_min + q - 1 ≤ j_max := by
      have hmul := Nat.lt_of_mul_lt_mul_right
        (by omega : (j_min + 2 * q) * k < (j_max + q + 2) * k)
      omega
    have hj_max_eq : j_max = j_min + q - 1 := by omega
    obtain ⟨_, _, hwm_q1_w, _, _, hwm_q1⟩ := hprop j_max hj_min_le_max le_rfl
    have hhi_w : j_min + q < w.length := by omega
    have hhiq_w : j_min + q + q < w.length := by omega
    have hwiq_b : w[j_min + q + q]'hhiq_w = b := by convert hwm_q1 using 2; omega
    have hlo_i : x₀ ≤ (j_min + q) * k := by
      have := Nat.mul_le_mul_right k (show j_min ≤ j_min + q by omega); omega
    have hhi_i : (j_min + q + q) * k + r < x₁ := by
      rwa [show j_min + q + q = j_min + 2 * q by omega]
    exact kobayashi_contra_head_b_eq_a H.ends hfull hp hp_eq hr0 hrk hab hb_form hlo_i hhi_i
      hhi_w hhiq_w rfl hwiq_b
  · have hr0_pos : 0 < r₀ := by
      by_contra hr0z
      have hjm_eq : j_min = a₀ := by simp [hj_min_eq_ite, show r₀ = 0 by omega]
      have : (a₀ + 2 * q) * k + 2 * r < x₁ := by
        rw [show (a₀ + 2 * q) * k = a₀ * k + 2 * (q * k) by ring]; omega
      rw [hjm_eq] at h_hi; omega
    have hjm_eq : j_min = a₀ + 1 := by simp [hj_min_eq_ite, show r₀ ≠ 0 by omega]
    have hr1_pos : 0 < r₁ := hr_edge.resolve_left (by omega)
    have hr0_sum : r₀ + r < k := by
      have h1 : (a₀ + 2 * q) * k + r₀ + 2 * r < x₁ := by
        rw [show (a₀ + 2 * q) * k = a₀ * k + 2 * (q * k) by ring]; omega
      have h2 : (j_min + 2 * q) * k + r = (a₀ + 2 * q) * k + k + r := by rw [hjm_eq]; ring
      omega
    have haq1_w : a₀ + q + 1 < w.length := by omega
    have haq1_bound : (a₀ + q + 1) * k + r ≤ x₁ :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right k (by omega)) r).trans hj_max_hi
    have hw_aq1 : w[a₀ + q + 1]'haq1_w = b := by
      convert (rfl : w[j_min + q]'hjmq_w = b) using 2; omega
    have haq_b : w[a₀ + q]'(by omega) = b :=
      kobayashi_contra_a0 H.ends hfull hp hp_eq hr0 hrk hb_form hr0_sum haq1_w haq1_bound hw_aq1
    have hlt_x1 : (a₀ + 2 * q) * k + 2 * r < x₁ := by
      rw [show (a₀ + 2 * q) * k = a₀ * k + 2 * (q * k) by ring]; omega
    have hj_max_ge : a₀ + q - 1 ≤ j_max := by
      have hmul := Nat.lt_of_mul_lt_mul_right (by omega : (a₀ + 2 * q) * k < (j_max + q + 2) * k)
      omega
    by_cases hjm_eq2 : j_max = a₀ + q
    · obtain ⟨_, _, _, haq_a, _⟩ := hprop (a₀ + q) (by omega) (by omega)
      exact hab (haq_a.symm.trans haq_b)
    · obtain ⟨_, _, hwm_q1_w, _, _, hwm_q1⟩ := hprop j_max hj_min_le_max le_rfl
      have hhi_w : a₀ + q < w.length := by omega
      have hhiq_w : a₀ + q + q < w.length := by omega
      have hwiq_b : w[a₀ + q + q]'hhiq_w = b := by convert hwm_q1 using 2; omega
      have hlo_i : x₀ ≤ (a₀ + q) * k := by
        have := Nat.mul_le_mul_right k (show a₀ + 1 ≤ a₀ + q by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hhi_i : (a₀ + q + q) * k + r < x₁ := by
        rw [show a₀ + q + q = a₀ + 2 * q by omega]; omega
      exact kobayashi_contra_head_b_eq_a H.ends hfull hp hp_eq hr0 hrk hab hb_form hlo_i hhi_i
        hhi_w hhiq_w haq_b hwiq_b

private lemma kobayashi_not_dvd_find {β : Type*} {k : ℕ} {h : WordMorphism β}
    (hk : 1 ≤ k) (hunif : IsUniformMorphism k h) {w pref U suff : List β}
    (hfull : pref ++ U ++ suff = h.expand w) {p : ℕ} (hndvd : ¬ k ∣ p)
    (h2p : 2 * p < U.length) (h4blocks : 4 * k ≤
      ((pref.length + U.length + k - 1) / k - pref.length / k) * k) :
    (p / k = 0 ∧ ∃ j : ℕ, pref.length ≤ j * k ∧
        (j + 1) * k + p % k ≤ pref.length + U.length) ∨
      (1 ≤ p / k ∧
        ((∃ j0 : ℕ, pref.length ≤ j0 * k ∧
            (j0 + p / k + 1) * k + p % k ≤ pref.length + U.length ∧
            (pref.length % k = 0 ∨ 0 < (pref.length + U.length) % k)) ∨
          (∃ j0 : ℕ, suff.reverse.length ≤ j0 * k ∧
            (j0 + p / k + 1) * k + p % k ≤ suff.reverse.length + U.reverse.length ∧
            (suff.reverse.length % k = 0 ∨
              0 < (suff.reverse.length + U.reverse.length) % k)))) := by
  have hlen := length_append_expand_of_isUniform hunif hfull
  set q := p / k; set r := p % k
  have hp_eq : p = q * k + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod p k).symm
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hrk : r < k := Nat.mod_lt p hk
  by_cases hq0 : q = 0
  · refine Or.inl ⟨hq0, pref.length / k + 1, ?_, ?_⟩
    · have h1 := Nat.lt_div_mul_add hk (a := pref.length)
      rw [Nat.add_mul, Nat.one_mul]; omega
    · have hb4 : 4 ≤ (pref.length + U.length + k - 1) / k - pref.length / k :=
        Nat.le_of_mul_le_mul_right h4blocks hk
      have hdiv : (pref.length / k + 4) * k ≤ pref.length + U.length + k - 1 := by
        rw [← Nat.le_div_iff_mul_le hk]; omega
      have hmul : (pref.length / k + 1 + 1) * k + 2 * k = (pref.length / k + 4) * k := by ring
      omega
  · have hq1 : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq0)
    refine Or.inr ⟨hq1, ?_⟩
    set x₀ := pref.length; set x₁ := pref.length + U.length
    by_cases hcond : ∃ j0 : ℕ, x₀ ≤ j0 * k ∧ (j0 + q + 1) * k + r ≤ x₁ ∧
        (x₀ % k = 0 ∨ 0 < x₁ % k)
    · exact Or.inl (by rcases hcond with ⟨j0, h1, h2, h3⟩; exact ⟨j0, h1, h2, h3⟩)
    · right
      set x₀' := suff.reverse.length; set x₁' := suff.reverse.length + U.reverse.length
      have hx_rev_0 : x₀' = w.length * k - x₁ := by simp only [x₀', List.length_reverse]; omega
      have hx_rev_1 : x₁' = w.length * k - x₀ := by simp only [x₁', List.length_reverse]; omega
      have ha0_eq : x₀ = (x₀ / k) * k + x₀ % k := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod x₀ k).symm
      have hb0_eq : x₁ = (x₁ / k) * k + x₁ % k := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod x₁ k).symm
      have hmod0 : x₀ % k < k := Nat.mod_lt x₀ hk
      have hmod1 : x₁ % k < k := Nat.mod_lt x₁ hk
      have h2p' : 2 * (q * k) + 2 * r < x₁ - x₀ := by rw [hp_eq] at h2p; omega
      have hqk_le : k ≤ q * k := Nat.le_mul_of_pos_left k hq1
      have hx0_ne : x₀ % k ≠ 0 := by
        intro hx0z; apply hcond; refine ⟨x₀ / k, by omega, ?_, Or.inl hx0z⟩
        have h1 : (x₀ / k + q + 1) * k + r = (x₀ / k) * k + q * k + k + r := by ring
        omega
      by_cases hx1z : x₁ % k = 0
      · have hx1_eq : x₁ = (x₁ / k) * k := by omega
        have hx1_div : x₁ / k ≤ w.length :=
          Nat.le_of_mul_le_mul_right (by omega : (x₁ / k) * k ≤ w.length * k) hk
        have hq_sub : q + 1 ≤ x₁ / k := Nat.le_of_mul_le_mul_right
          (by rw [Nat.add_mul, Nat.one_mul]; omega : (q + 1) * k ≤ (x₁ / k) * k) hk
        refine ⟨w.length - x₁ / k, by rw [Nat.sub_mul]; omega, ?_, ?_⟩
        · have h2 : (w.length - x₁ / k + q + 1) * k =
              w.length * k - (x₁ / k) * k + q * k + k := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.sub_mul]
          omega
        · left
          rw [show x₀' = (w.length - x₁ / k) * k by rw [Nat.sub_mul]; omega, Nat.mul_mod_left]
      · have hx1p : 0 < x₁ % k := by omega
        have hlt_w : x₀ / k < w.length :=
          (Nat.mul_lt_mul_right hk).mp (by omega : (x₀ / k) * k < w.length * k)
        have hr_edge' : x₀' % k = 0 ∨ 0 < x₁' % k := by
          right
          have hmul_w : (x₀ / k) * k + k ≤ w.length * k := by
            have := Nat.mul_le_mul_right k hlt_w; rwa [Nat.succ_mul] at this
          have hx1'_eq : x₁' = (w.length - 1 - x₀ / k) * k + (k - x₀ % k) := by
            rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]; omega
          rw [hx1'_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        have hno : ¬ ((x₀ / k + 1 + q + 1) * k + r ≤ x₁) := fun h ↦
          hcond ⟨x₀ / k + 1, by rw [Nat.add_mul, Nat.one_mul]; omega, h, Or.inr hx1p⟩
        have hno' : x₁ < (x₀ / k + q + 2) * k + r := by
          have : (x₀ / k + 1 + q + 1) * k = (x₀ / k + q + 2) * k := by ring
          omega
        have hb4 : 4 ≤ (x₁ + k - 1) / k - x₀ / k := Nat.le_of_mul_le_mul_right h4blocks hk
        have hdiv_hi : (x₁ + k - 1) / k = x₁ / k + 1 := by
          have h1 : x₁ + k - 1 = (x₁ / k + 1) * k + (x₁ % k - 1) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [h1, mul_add_div_lt (by omega)]
        have hdiff_ge : 3 ≤ x₁ / k - x₀ / k := by omega
        have ha0_le_b0 : x₀ / k ≤ x₁ / k := by omega
        have hmul_diff : (x₁ / k - x₀ / k) * k = (x₁ / k) * k - (x₀ / k) * k := by
          rw [Nat.sub_mul]
        have hdiff_ge2 : 2 * q ≤ x₁ / k - x₀ / k := by
          have hlt_mul : (2 * q) * k < (x₁ / k - x₀ / k + 1) * k := by
            have h1 : (2 * q) * k = 2 * (q * k) := by ring
            have h2 : (x₁ / k - x₀ / k + 1) * k = (x₁ / k - x₀ / k) * k + k := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
          exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hk).mp hlt_mul)
        have hq_eq1 : q = 1 := by
          by_contra hq2
          have hq2_ge : 2 ≤ q := by omega
          have hlt_b0 : (x₁ / k) * k < (x₀ / k + q + 3) * k := by
            have : (x₀ / k + q + 3) * k = (x₀ / k + q + 2) * k + k := by ring
            omega
          have hb0_le : x₁ / k ≤ x₀ / k + q + 2 :=
            Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hk).mp hlt_b0)
          have hq_is_2 : q = 2 := by omega
          have hb0_is : x₁ / k = x₀ / k + 4 := by omega
          have hmul4 : (x₁ / k) * k = (x₀ / k) * k + 4 * k := by rw [hb0_is, Nat.add_mul]
          have hq2_mul : 2 * (q * k) = 4 * k := by rw [hq_is_2]; ring
          have hno4 : (x₀ / k + 1 + q + 1) * k = (x₁ / k) * k := by rw [hq_is_2, hb0_is]
          omega
        have hdiff_eq : x₁ / k = x₀ / k + 3 := by
          have hlt_b0 : (x₁ / k) * k < (x₀ / k + 4) * k := by
            have h1 : (x₀ / k + 4) * k = (x₀ / k + q + 2) * k + k := by rw [hq_eq1]; ring
            omega
          have hb0_le := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hk).mp hlt_b0)
          omega
        have hmul3 : (x₁ / k) * k = (x₀ / k) * k + 3 * k := by rw [hdiff_eq, Nat.add_mul]
        have hr1_lt : x₁ % k < r := by
          by_contra hr1_ge
          have : (x₀ / k + 1 + q + 1) * k = (x₁ / k) * k := by rw [hq_eq1, hdiff_eq]
          omega
        have hx0_r : x₀ % k + r < k := by
          have : 2 * (q * k) = 2 * k := by rw [hq_eq1, Nat.one_mul]
          omega
        have hx1_lt_w : x₁ / k ≤ w.length :=
          Nat.le_of_mul_le_mul_right (by omega : (x₁ / k) * k ≤ w.length * k) hk
        have hx1_mul_le : (x₁ / k) * k ≤ w.length * k := Nat.mul_le_mul_right k hx1_lt_w
        refine ⟨w.length - x₁ / k, by rw [Nat.sub_mul]; omega, ?_, hr_edge'⟩
        have h2 : q + 1 ≤ x₁ / k := by
          rw [hq_eq1, hdiff_eq]; exact (Nat.le_add_left 2 (x₀ / k)).trans (Nat.le_succ _)
        have h3 : (w.length - x₁ / k + q + 1) * k = w.length * k - (x₁ / k) * k + 2 * k := by
          rw [Nat.add_mul, Nat.add_mul, Nat.sub_mul, hq_eq1]; ring
        rw [hx_rev_1, h3]; omega

private lemma kobayashi_dvd_reduction {β : Type*} {k : ℕ} {h : WordMorphism β}
    (E : SyncEnds k h) {w pref U suff : List β}
    (hfull : pref ++ U ++ suff = h.expand w) {c : ℕ} (hc : 1 ≤ c)
    (hp : List.HasBoundedPeriod U (c * k)) (h2p : 2 * (c * k) < U.length) :
    ∃ v : List β, v <:+: w ∧ List.HasBoundedPeriod v c ∧ U.length ≤ k * v.length := by
  have hk := E.hk; have hlen := length_append_expand_of_isUniform E.hunif hfull
  set x₀ := pref.length; set x₁ := pref.length + U.length
  set a₀ := x₀ / k; set b₁ := (x₁ + k - 1) / k
  have ha0_mul : a₀ * k ≤ x₀ := Nat.div_mul_le_self x₀ k
  have hx0_lt : x₀ < a₀ * k + k := Nat.lt_div_mul_add hk (a := x₀)
  have hx1_le : x₁ ≤ b₁ * k := le_ceilDiv_mul hk
  have hb1_pos : 1 ≤ b₁ := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hb1_lt' : b₁ * k - k < x₁ := by
    have := ceilDiv_sub_one_mul_lt (x := x₁) (by omega) hk; rwa [Nat.sub_mul, Nat.one_mul] at this
  have hb1_le_w : b₁ ≤ w.length := by
    have hle : x₁ + k - 1 < (w.length + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr hle)
  have h2c : 2 * c < b₁ - a₀ := by
    have h1 : 2 * (c * k) < (b₁ - a₀) * k := by rw [Nat.sub_mul]; omega
    exact (Nat.mul_lt_mul_right hk).mp (by rw [Nat.mul_assoc]; exact h1)
  let v := (w.drop a₀).take (b₁ - a₀)
  have hv_len : v.length = b₁ - a₀ := by simp only [v, List.length_take, List.length_drop]; omega
  refine ⟨v, drop_take_infix w a₀ (b₁ - a₀), ?_, by rw [hv_len, Nat.mul_comm, Nat.sub_mul]; omega⟩
  rw [List.hasBoundedPeriod_iff_getElem]; refine ⟨hc, by omega, fun j hj ↦ ?_⟩
  have hij_b1 : a₀ + j + c < b₁ := by omega
  have hget0 : v[j]'(by omega) = w[a₀ + j]'(by omega) := by
    simp [v, List.getElem_take, List.getElem_drop]
  have hgetc : v[j + c]'hj = w[a₀ + j + c]'(by omega) := by
    simp [v, List.getElem_take, List.getElem_drop, Nat.add_assoc]
  rw [hget0, hgetc]
  by_cases hj0 : j = 0
  · subst hj0
    have hm1 : (a₀ + c) * k + k ≤ b₁ * k - k := by
      have := Nat.mul_le_mul_right k (show a₀ + c + 1 ≤ b₁ - 1 by omega)
      rw [Nat.add_mul, Nat.sub_mul, Nat.one_mul] at this; exact this
    exact E.eq_of_last_eq (block_getElem_eq_of_period E.hunif hfull hp (by omega : a₀ < w.length)
      (by omega : k - 1 < k) (by omega : a₀ + c < w.length) (by omega : k - 1 < k)
      (by omega) (by omega) (by ring))
  · have hm1 : a₀ * k + k ≤ (a₀ + j) * k := by
      have := Nat.mul_le_mul_right k (show a₀ + 1 ≤ a₀ + j by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    have hm2 : (a₀ + j + c) * k ≤ b₁ * k - k := by
      have := Nat.mul_le_mul_right k (show a₀ + j + c ≤ b₁ - 1 by omega)
      rwa [Nat.sub_mul, Nat.one_mul] at this
    exact E.eq_of_head_eq (block_getElem_eq_of_period E.hunif hfull hp
      (by omega : a₀ + j < w.length) hk (by omega : a₀ + j + c < w.length) hk
      (by omega) (by omega) (by ring))

private lemma two_le_ceil_of_two_lt {α : ExtReal} (hα : ExtReal.ofReal 2 < α) :
    (2 : ℤ) ≤ ExtReal.ceil α := by
  cases α with
  | ofReal r =>
    simp only [ExtReal.ofReal_lt_ofReal] at hα
    simp only [ExtReal.ceil_ofReal, Int.le_ceil_iff]; norm_num; linarith
  | plus r =>
    simp only [ExtReal.ofReal_lt_plus_iff] at hα
    simp only [ExtReal.ceil_plus, Int.le_ceil_iff]; norm_num; linarith

private lemma extPowerFree_of_sync_core {β : Type*} {α : ExtReal} (hα : ExtReal.ofReal 2 < α)
    {k : ℕ} (h : WordMorphism β) (E : SyncEnds k h)
    (hndvd : ∀ {w pref U suff : List β} {p : ℕ}, pref ++ U ++ suff = h.expand w →
      List.HasBoundedPeriod U p → ¬ k ∣ p → 2 * p < U.length →
      4 * k ≤ ((pref.length + U.length + k - 1) / k - pref.length / k) * k → False)
    (hc : ∀ x : List β, (x.length : ℤ) ≤ ExtReal.ceil α + 1 →
      IsExtPowerFreeWord α x → IsExtPowerFreeWord α (h.expand x)) :
    IsExtPowerFreeMorphism α h := by
  have hk := E.hk; intro w hw; by_contra hnot
  obtain ⟨U, p, hU_inf, hp, hv⟩ := exists_violates_of_not_isExtPowerFreeWord hnot
  have h2p : 2 * p < U.length := hv.two_mul_lt hα hp.pos
  rcases hU_inf with ⟨pref, suff, hfull⟩
  have hlen := length_append_expand_of_isUniform E.hunif hfull
  set x₀ := pref.length; set x₁ := pref.length + U.length
  set a₀ := x₀ / k; set b₁ := (x₁ + k - 1) / k
  have hx0_lo : a₀ * k ≤ x₀ := Nat.div_mul_le_self x₀ k
  have hx1_hi : x₁ ≤ b₁ * k := le_ceilDiv_mul hk
  have hb1_le_w : b₁ ≤ w.length := by
    have hle : x₁ + k - 1 < (w.length + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr hle)
  have ha0_le_b1 : a₀ ≤ b₁ := Nat.div_le_div_right (by omega)
  let x := (w.drop a₀).take (b₁ - a₀)
  have hx_len : x.length = b₁ - a₀ := by simp only [x, List.length_take, List.length_drop]; omega
  have hx_free : IsExtPowerFreeWord α x := hw.of_infix (drop_take_infix w a₀ (b₁ - a₀))
  have hU_in_hx : U <:+: h.expand x := by
    have hw_split : w = w.take a₀ ++ x ++ w.drop b₁ := by
      have h1 : w.drop a₀ = x ++ w.drop b₁ := by
        have hdd : (w.drop a₀).drop (b₁ - a₀) = w.drop b₁ := by
          rw [List.drop_drop]; congr 1; omega
        conv_rhs => rw [← hdd, List.take_append_drop]
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hhex := congrArg h.expand hw_split
    rw [WordMorphism.expand_append, WordMorphism.expand_append] at hhex
    have hpref_len : (h.expand (w.take a₀)).length = a₀ * k := by
      rw [E.hunif.length_expand, List.length_take_of_le (by omega), Nat.mul_comm]
    have hfull' := hfull.trans hhex
    have hx_expand_len : (h.expand x).length = (b₁ - a₀) * k := by
      rw [E.hunif.length_expand, hx_len, Nat.mul_comm]
    have hsub_le : x₀ - a₀ * k + U.length ≤ (b₁ - a₀) * k := by rw [Nat.sub_mul]; omega
    have htake_u : U = ((h.expand x).drop (x₀ - a₀ * k)).take U.length := by
      have hd1 : (pref ++ U ++ suff).drop (a₀ * k) = h.expand x ++ h.expand (w.drop b₁) := by
        rw [hfull', List.append_assoc, ← hpref_len, List.drop_left]
      have hd2 : (pref ++ U ++ suff).drop (a₀ * k) = pref.drop (a₀ * k) ++ U ++ suff := by
        rw [List.append_assoc, List.drop_append_of_le_length hx0_lo, List.append_assoc]
      have hd_len : (pref.drop (a₀ * k)).length = x₀ - a₀ * k := List.length_drop
      have hd3 : (h.expand x ++ h.expand (w.drop b₁)).drop (x₀ - a₀ * k) = U ++ suff := by
        rw [← hd1, hd2, List.append_assoc, ← hd_len, List.drop_left]
      rw [List.drop_append_of_le_length (by omega)] at hd3
      have htake := congrArg (List.take U.length) hd3
      rw [List.take_left,
        List.take_append_of_le_length (by rw [List.length_drop]; omega)] at htake
      exact htake.symm
    rw [htake_u]; exact drop_take_infix (h.expand x) (x₀ - a₀ * k) U.length
  have hx_big : ExtReal.ceil α + 1 < (x.length : ℤ) := by
    by_contra hle; push Not at hle
    exact not_violates_of_isExtPowerFreeWord (hc x hle hx_free) hU_in_hx hp hv
  have hceil2 : (2 : ℤ) ≤ ExtReal.ceil α := two_le_ceil_of_two_lt hα
  have h4blocks : 4 * k ≤ (b₁ - a₀) * k := Nat.mul_le_mul_right k (by omega)
  by_cases hdvd : k ∣ p
  · rcases hdvd with ⟨c, hc_eq⟩
    have hp_eq : p = c * k := by rw [hc_eq, Nat.mul_comm]
    subst hp_eq
    have hc1 : 1 ≤ c := by
      have := hp.pos; by_contra hc0; simp [show c = 0 by omega] at this
    obtain ⟨v, hv_inf, hv_per, hlen_le⟩ := kobayashi_dvd_reduction E hfull hc1 hp h2p
    have hv_viol : Violates α v.length c := hv.mono_ratio hp.pos hc1 (by
      have := Nat.mul_le_mul_right c hlen_le
      simpa only [Nat.mul_assoc, Nat.mul_comm k (v.length * c), Nat.mul_comm c k] using this)
    exact not_violates_of_isExtPowerFreeWord hw hv_inf hv_per hv_viol
  · exact hndvd hfull hp hdvd h2p h4blocks

/-- Uniform-morphism power-freeness criterion when no block image overlaps a boundary shift. -/
lemma extPowerFree_of_hasNoShiftedBlock {β : Type*} {α : ExtReal}
    (hα : ExtReal.ofReal 2 < α) {k : ℕ} (hk : 1 ≤ k) (h : WordMorphism β)
    (hunif : IsUniformMorphism k h)
    (hb1 : ∀ a b : β, a ≠ b → (h.mapLetter a).head? ≠ (h.mapLetter b).head?)
    (hb2 : ∀ a b : β, a ≠ b → (h.mapLetter a).getLast? ≠ (h.mapLetter b).getLast?)
    (hnoshift : HasNoShiftedBlock k h)
    (hc : ∀ x : List β, (x.length : ℤ) ≤ ExtReal.ceil α + 1 →
      IsExtPowerFreeWord α x → IsExtPowerFreeWord α (h.expand x)) :
    IsExtPowerFreeMorphism α h := by
  let E : SyncEnds k h := ⟨hk, hunif, hb1, hb2⟩
  refine extPowerFree_of_sync_core hα h E
    (@fun w pref U suff p hfull hp hdvd h2p h4blocks ↦ ?_) hc
  have hr0 : 0 < p % k := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
  have hrk : p % k < k := Nat.mod_lt p hk
  have hp_eq : p = (p / k) * k + p % k := by rw [Nat.mul_comm]; exact (Nat.div_add_mod p k).symm
  rcases kobayashi_not_dvd_find hk hunif hfull hdvd h2p h4blocks with
    ⟨hq0, j, hj0, hj1⟩ | ⟨_, ⟨j0, hj0, hj1, _⟩ | ⟨j0, hj0, hj1, _⟩⟩
  · obtain ⟨_, _, _, hm⟩ := kobayashi_shifted_match hk hunif hfull hp hp_eq hr0 hrk hj0
      (by simpa [hq0] using hj1)
    exact hnoshift _ _ _ (p % k) hr0 hrk hm
  · obtain ⟨_, _, _, hm⟩ := kobayashi_shifted_match hk hunif hfull hp hp_eq hr0 hrk hj0 hj1
    exact hnoshift _ _ _ (p % k) hr0 hrk hm
  · have hfull_rev : suff.reverse ++ U.reverse ++ pref.reverse = h.reverse.expand w.reverse := by
      rw [WordMorphism.expand_reverse, ← hfull]; simp [List.append_assoc]
    obtain ⟨_, _, _, hm⟩ := kobayashi_shifted_match hk E.reverse.hunif hfull_rev hp.reverse hp_eq
      hr0 hrk hj0 hj1
    exact (hnoshift.reverse hunif) _ _ _ (p % k) hr0 hrk hm

/-- Theorem `t:kobayashi` (Kobayashi's criterion): a `k`-uniform morphism (`k ≥ 1`) satisfying
word-exponent `< 2`, distinct first and last letters, overlap-synchronization `(b3)`, and
$\alpha$-freeness on $\alpha$-free words of length `≤ ⌈α⌉ + 1` is $\alpha$-free for any
$\alpha > 2$. -/
theorem kobayashi_theorem {β : Type*} {α : ExtReal} (hα : ExtReal.ofReal 2 < α)
    {k : ℕ} (hk : 1 ≤ k) (h : WordMorphism β) (hunif : IsUniformMorphism k h)
    (hexp : ∀ a : β, ∀ p : ℕ, List.HasBoundedPeriod (h.mapLetter a) p → k < 2 * p)
    (hb1 : ∀ a b : β, a ≠ b → (h.mapLetter a).head? ≠ (h.mapLetter b).head?)
    (hb2 : ∀ a b : β, a ≠ b → (h.mapLetter a).getLast? ≠ (h.mapLetter b).getLast?)
    (hb3 : ∀ a b : β, ∀ u v v' : List β, a ≠ b → h.mapLetter a = u ++ v →
      h.mapLetter b = v' ++ u → k ≤ 2 * u.length → v = v')
    (hc : ∀ x : List β, (x.length : ℤ) ≤ ExtReal.ceil α + 1 →
      IsExtPowerFreeWord α x → IsExtPowerFreeWord α (h.expand x)) :
    IsExtPowerFreeMorphism α h := by
  let H : KobayashiHyp k h := ⟨⟨hk, hunif, hb1, hb2⟩, hexp, hb3⟩
  refine extPowerFree_of_sync_core hα h H.ends
    (@fun w pref U suff p hfull hp hdvd h2p h4blocks ↦ ?_) hc
  have hr0 : 0 < p % k := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
  have hrk : p % k < k := Nat.mod_lt p hk
  have hp_eq : p = (p / k) * k + p % k := by rw [Nat.mul_comm]; exact (Nat.div_add_mod p k).symm
  rcases kobayashi_not_dvd_find hk hunif hfull hdvd h2p h4blocks with
    ⟨hq0, j, hj0, hj1⟩ | ⟨hq1, ⟨j0, hj0, hj1, hr_edge⟩ | ⟨j0, hj0, hj1, hr_edge⟩⟩
  · have hst := kobayashi_block_step H hfull hp hp_eq hr0 hrk hj0 (by simpa [hq0] using hj1)
    exact hst.2.2.2.1 (by simp [hq0])
  · exact kobayashi_fullShiftBlock_contra H hfull hp hp_eq hr0 hrk h2p hq1 hj0 hj1 hr_edge
  · have hfull_rev : suff.reverse ++ U.reverse ++ pref.reverse = h.reverse.expand w.reverse := by
      rw [WordMorphism.expand_reverse, ← hfull]; simp [List.append_assoc]
    exact kobayashi_fullShiftBlock_contra H.reverse hfull_rev hp.reverse hp_eq hr0 hrk
      (by rw [List.length_reverse]; exact h2p) hq1 hj0 hj1 hr_edge

/-- Boolean specialization of `kobayashi_theorem` separating the two cases `(false, true)` and
`(true, false)` for binary morphisms. -/
theorem kobayashi_bool {α : ExtReal} (hα : ExtReal.ofReal 2 < α) {k : ℕ} (hk : 1 ≤ k)
    (h : WordMorphism Bool) (hunif : IsUniformMorphism k h)
    (hexp : ∀ b : Bool, ∀ p : ℕ, List.HasBoundedPeriod (h.mapLetter b) p → k < 2 * p)
    (hb1 : (h.mapLetter false).head? ≠ (h.mapLetter true).head?)
    (hb2 : (h.mapLetter false).getLast? ≠ (h.mapLetter true).getLast?)
    (hb3_ft : ∀ u v v' : List Bool,
      h.mapLetter false = u ++ v → h.mapLetter true = v' ++ u → k ≤ 2 * u.length → v = v')
    (hb3_tf : ∀ u v v' : List Bool,
      h.mapLetter true = u ++ v → h.mapLetter false = v' ++ u → k ≤ 2 * u.length → v = v')
    (hc : ∀ x : List Bool, (x.length : ℤ) ≤ ExtReal.ceil α + 1 →
      IsExtPowerFreeWord α x → IsExtPowerFreeWord α (h.expand x)) :
    IsExtPowerFreeMorphism α h := by
  refine kobayashi_theorem hα hk h hunif hexp ?_ ?_ ?_ hc
  · intro a b hab
    cases a <;> cases b <;> first | exact absurd rfl hab | exact hb1 | exact hb1.symm
  · intro a b hab
    cases a <;> cases b <;> first | exact absurd rfl hab | exact hb2 | exact hb2.symm
  · intro a b u v v' hab ha hb hlen
    cases a <;> cases b <;> first
      | exact absurd rfl hab | exact hb3_ft u v v' ha hb hlen | exact hb3_tf u v v' ha hb hlen

end Kobayashi

/-! ### 4. Rational Strict-Exponent Minimality (`l:minkobayashi`) -/

section MinimalKobayashi

/-- Kobayashi's condition `(c)` at exponent `γ`: `h(x)` is `γ`-free for every `γ`-free word
`x` of length at most `⌈γ⌉ + 1`. -/
def KobayashiCondC {β : Type*} (h : WordMorphism β) (γ : ExtReal) : Prop :=
  ∀ x : List β, (x.length : ℤ) ≤ ExtReal.ceil γ + 1 →
    IsExtPowerFreeWord γ x → IsExtPowerFreeWord γ (h.expand x)

/-- Definitional unfolding of `KobayashiCondC`. -/
lemma kobayashiCondC_def {β : Type*} (h : WordMorphism β) (γ : ExtReal) :
    KobayashiCondC h γ =
      (∀ x : List β, (x.length : ℤ) ≤ ExtReal.ceil γ + 1 →
        IsExtPowerFreeWord γ x → IsExtPowerFreeWord γ (h.expand x)) := by
  unfold KobayashiCondC; rfl

/-- Full hypotheses of Theorem `t:kobayashi` (`kobayashi_theorem`) for `(k, h, γ)`. -/
def KobayashiConds {β : Type*} (k : ℕ) (h : WordMorphism β) (γ : ExtReal) : Prop :=
  ExtReal.ofReal 2 < γ ∧ 1 ≤ k ∧ IsUniformMorphism k h ∧
    (∀ a : β, ∀ p : ℕ, List.HasBoundedPeriod (h.mapLetter a) p → k < 2 * p) ∧
    (∀ a b : β, a ≠ b → (h.mapLetter a).head? ≠ (h.mapLetter b).head?) ∧
    (∀ a b : β, a ≠ b → (h.mapLetter a).getLast? ≠ (h.mapLetter b).getLast?) ∧
    (∀ a b : β, ∀ u v v' : List β, a ≠ b → h.mapLetter a = u ++ v →
      h.mapLetter b = v' ++ u → k ≤ 2 * u.length → v = v') ∧
    KobayashiCondC h γ

/-- Definitional unfolding of `KobayashiConds`. -/
lemma kobayashiConds_def {β : Type*} (k : ℕ) (h : WordMorphism β) (γ : ExtReal) :
    KobayashiConds k h γ =
      (ExtReal.ofReal 2 < γ ∧ 1 ≤ k ∧ IsUniformMorphism k h ∧
        (∀ a : β, ∀ p : ℕ, List.HasBoundedPeriod (h.mapLetter a) p → k < 2 * p) ∧
        (∀ a b : β, a ≠ b → (h.mapLetter a).head? ≠ (h.mapLetter b).head?) ∧
        (∀ a b : β, a ≠ b → (h.mapLetter a).getLast? ≠ (h.mapLetter b).getLast?) ∧
        (∀ a b : β, ∀ u v v' : List β, a ≠ b → h.mapLetter a = u ++ v →
          h.mapLetter b = v' ++ u → k ≤ 2 * u.length → v = v') ∧
        KobayashiCondC h γ) := by
  unfold KobayashiConds; rfl

private lemma extReal_ceil_mono {α₁ α₂ : ExtReal} (h : α₁ ≤ α₂) :
    ExtReal.ceil α₁ ≤ ExtReal.ceil α₂ := by
  cases α₁ <;> cases α₂ <;> simp_all only [ExtReal.ceil_ofReal, ExtReal.ceil_plus,
    ExtReal.ofReal_le_ofReal, ExtReal.ofReal_le_plus_iff, ExtReal.plus_le_ofReal,
    ExtReal.plus_le_plus] <;> exact Int.ceil_mono (by linarith)

private lemma plus_le_of_ofReal_lt {r : ℝ} {α : ExtReal} (h : ExtReal.ofReal r < α) :
    ExtReal.plus r ≤ α := by
  cases α with
  | ofReal s => exact ExtReal.plus_le_ofReal.mpr (ExtReal.ofReal_lt_ofReal.mp h)
  | plus s => exact ExtReal.plus_le_plus.mpr (ExtReal.ofReal_lt_plus_iff.mp h)

private lemma finite_list_length_le {β : Type*} [Finite β] (N : ℕ) :
    Finite { x : List β // x.length ≤ N } := by
  refine Finite.of_injective
    (fun x : { x : List β // x.length ≤ N } ↦ fun i : Fin N ↦ x.1[i.1]?) ?_
  intro x y hxy
  refine Subtype.ext (List.ext_getElem? fun i ↦ ?_)
  by_cases hi : i < N
  · exact congrFun hxy ⟨i, hi⟩
  · simp [List.getElem?_eq_none (by omega : x.1.length ≤ i),
      List.getElem?_eq_none (by omega : y.1.length ≤ i)]

/-- Minimal-exponent theorem for Kobayashi's condition `(c)`: over a finite alphabet, if
`KobayashiCondC h α` holds for some `α > 2`, then `{γ : ExtReal | 2 < γ ∧ KobayashiCondC h γ}`
attains a minimum of the form `q⁺` for some rational `q ≥ 2` with `q⁺ ≤ α`. -/
theorem exists_isLeast_kobayashiCondC {β : Type*} [Finite β] {α : ExtReal}
    (hα : ExtReal.ofReal 2 < α) (h : WordMorphism β) (hc : KobayashiCondC h α) :
    ∃ q : ℚ,
      IsLeast { γ : ExtReal | ExtReal.ofReal 2 < γ ∧ KobayashiCondC h γ }
        (ExtReal.plus (q : ℝ)) ∧
      ExtReal.plus (q : ℝ) ≤ α := by
  classical
  have hceil2 : (2 : ℤ) ≤ ExtReal.ceil α := two_le_ceil_of_two_lt hα
  set N : ℕ := (ExtReal.ceil α + 1).toNat
  have hN_coe : (N : ℤ) = ExtReal.ceil α + 1 := Int.toNat_of_nonneg (by omega)
  have hfin : Finite { x : List β // x.length ≤ N } := finite_list_length_le N
  let _ := hfin
  let U : Finset { x : List β // x.length ≤ N } := Set.finite_univ.toFinset
  let C : Finset ℝ := insert 2 (U.image fun x ↦ critExp (h.expand x.1))
  have hwit : ∀ {γ : ExtReal}, ExtReal.ofReal 2 < γ → γ ≤ α → KobayashiCondC h γ →
      ∃ m ∈ C, ExtReal.ofReal 2 < ExtReal.plus m ∧ ExtReal.plus m ≤ γ ∧
        KobayashiCondC h (ExtReal.plus m) := by
    intro γ hγ2 hγα hγc
    let Fγ : Finset { x : List β // x.length ≤ N } :=
      U.filter fun x ↦ (x.1.length : ℤ) ≤ ExtReal.ceil γ + 1 ∧ IsExtPowerFreeWord γ x.1
    let Rγ : Finset ℝ := insert 2 (Fγ.image fun x ↦ critExp (h.expand x.1))
    have hRγ_ne : Rγ.Nonempty := ⟨2, Finset.mem_insert_self 2 _⟩
    let M : ℝ := Rγ.max' hRγ_ne
    have hM_mem : M ∈ Rγ := Finset.max'_mem Rγ hRγ_ne
    have hM_in_C : M ∈ C := by
      rcases Finset.mem_insert.mp hM_mem with hM2 | hMim
      · rw [hM2]; exact Finset.mem_insert_self (2 : ℝ) _
      · rcases Finset.mem_image.mp hMim with ⟨x, _, hxM⟩
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, ?_, hxM⟩)
        simp [U]
    have h2M : ExtReal.ofReal 2 < ExtReal.plus M :=
      ExtReal.ofReal_lt_plus_iff.mpr (Finset.le_max' Rγ 2 (Finset.mem_insert_self 2 _))
    have hM_lt : ExtReal.ofReal M < γ := by
      rcases Finset.mem_insert.mp hM_mem with hM2 | hMim
      · simpa [hM2] using hγ2
      · rcases Finset.mem_image.mp hMim with ⟨x, hxF, hxM⟩
        have hxP := (Finset.mem_filter.mp hxF).2
        have h1γ : ExtReal.ofReal 1 < γ := lt_trans (by simp) hγ2
        have he := (isExtPowerFreeWord_iff_critExp_lt h1γ).mp (hγc x.1 hxP.1 hxP.2)
        rwa [hxM] at he
    have hM_le : ExtReal.plus M ≤ γ := plus_le_of_ofReal_lt hM_lt
    refine ⟨M, hM_in_C, h2M, hM_le, fun x hx_len hx_free ↦ ?_⟩
    have hx_len_γ : (x.length : ℤ) ≤ ExtReal.ceil γ + 1 :=
      le_trans hx_len (Int.add_le_add_right (extReal_ceil_mono hM_le) 1)
    have hx_len_N : x.length ≤ N := by
      have h1 : (x.length : ℤ) ≤ ExtReal.ceil α + 1 :=
        le_trans hx_len_γ (Int.add_le_add_right (extReal_ceil_mono hγα) 1)
      rw [← hN_coe] at h1; exact_mod_cast h1
    have hxF : ⟨x, hx_len_N⟩ ∈ Fγ :=
      Finset.mem_filter.mpr ⟨by simp [U], hx_len_γ, hx_free.mono hM_le⟩
    have hce_le : critExp (h.expand x) ≤ M :=
      Finset.le_max' Rγ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxF))
    have h1M : ExtReal.ofReal 1 < ExtReal.plus M := lt_trans (by simp) h2M
    exact (isExtPowerFreeWord_iff_critExp_lt h1M).mpr (ExtReal.ofReal_lt_plus_iff.mpr hce_le)
  let Cok : Finset ℝ :=
    C.filter fun m ↦ ExtReal.ofReal 2 < ExtReal.plus m ∧ KobayashiCondC h (ExtReal.plus m)
  obtain ⟨mα, hmα_C, hmα2, hmα_le, hmα_c⟩ := hwit hα le_rfl hc
  have hCok_ne : Cok.Nonempty := ⟨mα, Finset.mem_filter.mpr ⟨hmα_C, hmα2, hmα_c⟩⟩
  set m₀ : ℝ := Cok.min' hCok_ne
  have hm₀_mem : m₀ ∈ Cok := Finset.min'_mem Cok hCok_ne
  have hm₀_C : m₀ ∈ C := (Finset.mem_filter.mp hm₀_mem).1
  have hm₀_P : ExtReal.ofReal 2 < ExtReal.plus m₀ ∧ KobayashiCondC h (ExtReal.plus m₀) :=
    (Finset.mem_filter.mp hm₀_mem).2
  obtain ⟨q, hq_eq⟩ : ∃ q : ℚ, (q : ℝ) = m₀ := by
    rcases Finset.mem_insert.mp hm₀_C with hm2 | hmim
    · exact ⟨2, by simpa using hm2.symm⟩
    · rcases Finset.mem_image.mp hmim with ⟨x, _, hxM⟩
      by_cases hnil : h.expand x.1 = []
      · refine ⟨0, ?_⟩; rw [← hxM, hnil, critExp_nil]; simp
      · obtain ⟨u, p, _, _, hce⟩ := exists_factor_critExp hnil
        exact ⟨(u.length : ℚ) / (p : ℚ), by push_cast; exact hce.symm.trans hxM⟩
  have hm₀_le_α : ExtReal.plus m₀ ≤ α := by
    have hle : m₀ ≤ mα := Finset.min'_le Cok mα (Finset.mem_filter.mpr ⟨hmα_C, hmα2, hmα_c⟩)
    exact (ExtReal.plus_le_plus.mpr hle).trans hmα_le
  refine ⟨q, ⟨?_, fun γ hγ ↦ ?_⟩, ?_⟩
  · rw [hq_eq]; exact hm₀_P
  · rcases le_total γ α with hγα | hαγ
    · obtain ⟨mγ, hmγ_C, hmγ2, hmγ_le, hmγ_c⟩ := hwit hγ.1 hγα hγ.2
      have hle : m₀ ≤ mγ := Finset.min'_le Cok mγ (Finset.mem_filter.mpr ⟨hmγ_C, hmγ2, hmγ_c⟩)
      rw [hq_eq]; exact (ExtReal.plus_le_plus.mpr hle).trans hmγ_le
    · rw [hq_eq]; exact hm₀_le_α.trans hαγ
  · rw [hq_eq]; exact hm₀_le_α

/-- Lemma `l:minkobayashi` (full Kobayashi-set form): if `h` over a finite alphabet satisfies
`KobayashiConds k h α` for some `α`, then the minimum `γ` satisfying `KobayashiConds k h γ` has
the form `q⁺` for some rational `q ≥ 2` (with `q⁺ ≤ α` and `IsExtPowerFreeMorphism q⁺ h`). -/
theorem exists_isLeast_kobayashi {β : Type*} [Finite β] {α : ExtReal} {k : ℕ}
    {h : WordMorphism β} (hα : KobayashiConds k h α) :
    ∃ q : ℚ,
      IsLeast { γ : ExtReal | KobayashiConds k h γ } (ExtReal.plus (q : ℝ)) ∧
      ExtReal.plus (q : ℝ) ≤ α ∧ IsExtPowerFreeMorphism (ExtReal.plus (q : ℝ)) h := by
  rcases hα with ⟨h2α, hk, hunif, hexp, hb1, hb2, hb3, hc⟩
  obtain ⟨q, hleast, hqα⟩ := exists_isLeast_kobayashiCondC h2α h hc
  refine ⟨q, ⟨?_, fun γ hγ ↦ hleast.2 ⟨hγ.1, hγ.2.2.2.2.2.2.2⟩⟩, hqα, ?_⟩
  · exact ⟨hleast.1.1, hk, hunif, hexp, hb1, hb2, hb3, hleast.1.2⟩
  · exact kobayashi_theorem hleast.1.1 hk h hunif hexp hb1 hb2 hb3 hleast.1.2

/-- Lemma `l:minkobayashi` (explicit Theorem-4 binders): if a uniform morphism over a finite
alphabet satisfies all conditions of Theorem `t:kobayashi` for some `α > 2`, then the minimum
such exponent has the form `q⁺` for a rational `q ≥ 2` (with `q⁺ ≤ α` and
`IsExtPowerFreeMorphism q⁺ h`). -/
theorem exists_plus_rat_le_of_kobayashi {β : Type*} [Finite β] {α : ExtReal}
    (hα : ExtReal.ofReal 2 < α) {k : ℕ} (hk : 1 ≤ k) (h : WordMorphism β)
    (hunif : IsUniformMorphism k h)
    (hexp : ∀ a : β, ∀ p : ℕ, List.HasBoundedPeriod (h.mapLetter a) p → k < 2 * p)
    (hb1 : ∀ a b : β, a ≠ b → (h.mapLetter a).head? ≠ (h.mapLetter b).head?)
    (hb2 : ∀ a b : β, a ≠ b → (h.mapLetter a).getLast? ≠ (h.mapLetter b).getLast?)
    (hb3 : ∀ a b : β, ∀ u v v' : List β, a ≠ b → h.mapLetter a = u ++ v →
      h.mapLetter b = v' ++ u → k ≤ 2 * u.length → v = v')
    (hc : ∀ x : List β, (x.length : ℤ) ≤ ExtReal.ceil α + 1 →
      IsExtPowerFreeWord α x → IsExtPowerFreeWord α (h.expand x)) :
    ∃ q : ℚ,
      IsLeast { γ : ExtReal | KobayashiConds k h γ } (ExtReal.plus (q : ℝ)) ∧
      ExtReal.plus (q : ℝ) ≤ α ∧ IsExtPowerFreeMorphism (ExtReal.plus (q : ℝ)) h :=
  exists_isLeast_kobayashi ⟨hα, hk, hunif, hexp, hb1, hb2, hb3, hc⟩

/-- Lemma `l:minkobayashi` at `α = 3`: if a uniform morphism over a finite alphabet satisfies
Kobayashi's conditions for `α = 3`, then the minimum Kobayashi-admissible exponent is `q⁺` for
some rational `2 ≤ q < 3`, and `h` is `q⁺`-free. -/
theorem exists_lt_three_of_kobayashi_three {β : Type*} [Finite β]
    {k : ℕ} (hk : 1 ≤ k) (h : WordMorphism β) (hunif : IsUniformMorphism k h)
    (hexp : ∀ a : β, ∀ p : ℕ, List.HasBoundedPeriod (h.mapLetter a) p → k < 2 * p)
    (hb1 : ∀ a b : β, a ≠ b → (h.mapLetter a).head? ≠ (h.mapLetter b).head?)
    (hb2 : ∀ a b : β, a ≠ b → (h.mapLetter a).getLast? ≠ (h.mapLetter b).getLast?)
    (hb3 : ∀ a b : β, ∀ u v v' : List β, a ≠ b → h.mapLetter a = u ++ v →
      h.mapLetter b = v' ++ u → k ≤ 2 * u.length → v = v')
    (hc : ∀ x : List β, x.length ≤ 4 →
      IsExtPowerFreeWord (ExtReal.ofReal 3) x →
      IsExtPowerFreeWord (ExtReal.ofReal 3) (h.expand x)) :
    ∃ q : ℚ,
      IsLeast { γ : ExtReal | KobayashiConds k h γ } (ExtReal.plus (q : ℝ)) ∧
      ExtReal.plus (q : ℝ) < ExtReal.ofReal 3 ∧
      IsExtPowerFreeMorphism (ExtReal.plus (q : ℝ)) h := by
  have hc' : KobayashiCondC h (ExtReal.ofReal 3) := by
    intro x hx; refine hc x ?_
    simp only [ExtReal.ceil_ofReal] at hx
    have hceil3 : (⌈(3 : ℝ)⌉ : ℤ) = 3 := by norm_num
    rw [hceil3] at hx; exact_mod_cast hx
  obtain ⟨q, hleast, hq3, hm⟩ := exists_plus_rat_le_of_kobayashi
    (by simp only [ExtReal.ofReal_lt_ofReal]; norm_num) hk h hunif hexp hb1 hb2 hb3 hc'
  exact ⟨q, hleast, ExtReal.plus_lt_ofReal.mpr (ExtReal.plus_le_ofReal.mp hq3), hm⟩

end MinimalKobayashi

end Papers.arxiv_2310_15064
