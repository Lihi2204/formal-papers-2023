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

public import Papers.arxiv_2310_15064.ClippedBase
public import Papers.arxiv_2310_15064.WalnutThreePlusWords

/-!
# Section 3.2 `Walnut` Predicates and Independent Proof of Theorem `t:3plusfree` (`α = 3⁺`)

Formalizes the Section 3.2 `Walnut` proof of Theorem `t:3plusfree` for `α = 3⁺` inside
`namespace Papers.arxiv_2310_15064` under standard Lean axioms, without importing `TruncatedTM`
(i.e., independent of Section 2.1's `t:exponents`):

1. Complementation and corrected reversal identities (`truncTM_expand_bitCompl`,
   `truncTM_reverse_identity`), `ndmodkPred`, and the seven `3⁺`-free test predicates
   `h0001Pred..h0110Pred`, `h0100Pred`, and `h1000Pred` (including `0100` and `1000`, since
   `(truncTM k).reverse ≠ truncTM k` for `k ≥ 3`).
2. `tpsa_empty` (Kobayashi condition `(a)`) and `tpsb_iff` (Kobayashi condition `(b3)`).
3. Direct combinatorial proof of `check_walnut_five_three_plus` and `check_walnut_0100_1000`
   via `TruncatedTMLemmas` and `MuAndKobayashi`, wired directly through `kobayashi_bool` to
   prove `isExtPowerFreeMorphism_three_plus_truncTM_walnut`.
-/

public section

namespace Papers.arxiv_2310_15064

open PaperLib

/-! ### 1. Symmetries and `Walnut` Division/Word Predicates -/

section WalnutPreds

/-- Complementation identity for `truncTM`: `h_k(w̄) = (h_k(w))̄`. -/
theorem truncTM_expand_bitCompl (k : ℕ) (w : List Bool) :
    (truncTM k).expand w.bitCompl = ((truncTM k).expand w).bitCompl := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.bitCompl_cons, WordMorphism.expand_cons, WordMorphism.expand_cons, ih]
    have hmap : (truncTM k).mapLetter (!b) = ((truncTM k).mapLetter b).bitCompl := by
      cases b <;> simp [truncTM_mapLetter_false, truncTM_mapLetter_true, List.bitCompl_bitCompl]
    simp [hmap, List.bitCompl_def]

/-- Reversal identity (`arxiv3.tex:898`, corrected): `h(w) = (h^R(w^R))^R` for any morphism `h`.
-/
theorem truncTM_reverse_identity {β : Type*} (h : WordMorphism β) (w : List β) :
    h.expand w = ((h.reverse).expand w.reverse).reverse := by
  rw [WordMorphism.expand_reverse, List.reverse_reverse]

/-- Walnut division-remainder predicate `ndmodk(k, n, r, z)` (`arxiv3.tex:918-923`). -/
def ndmodkPred (k n r z : ℕ) : Prop :=
  (n < k ∧ z = n ∧ r = 0) ∨ (k ≤ n ∧ n < 2 * k ∧ z + k = n ∧ r = 1) ∨
    (2 * k ≤ n ∧ n < 3 * k ∧ z + 2 * k = n ∧ r = 2) ∨
    (3 * k ≤ n ∧ n < 4 * k ∧ z + 3 * k = n ∧ r = 3)

/-- Definitional unfolding of `ndmodkPred`. -/
lemma ndmodkPred_def (k n r z : ℕ) : ndmodkPred k n r z =
    ((n < k ∧ z = n ∧ r = 0) ∨ (k ≤ n ∧ n < 2 * k ∧ z + k = n ∧ r = 1) ∨
      (2 * k ≤ n ∧ n < 3 * k ∧ z + 2 * k = n ∧ r = 2) ∨
      (3 * k ≤ n ∧ n < 4 * k ∧ z + 3 * k = n ∧ r = 3)) := by unfold ndmodkPred; rfl

/-- Exact characterization: `ndmodkPred k n r z ↔ n < 4 * k ∧ r = n / k ∧ z = n % k`. -/
theorem ndmodk_iff (k n r z : ℕ) : ndmodkPred k n r z ↔ n < 4 * k ∧ r = n / k ∧ z = n % k := by
  rw [ndmodkPred_def]; rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun h ↦ by rcases h with h | h | h | h <;> omega, fun ⟨h, _⟩ ↦ by omega⟩
  · have hdiv (q : ℕ) (h1 : z + q * k = n) (h2 : z < k) : q = n / k ∧ z = n % k := by
      have : n = k * q + z := by rw [mul_comm k q]; omega
      exact ⟨by rw [this, Nat.mul_add_div hk, Nat.div_eq_of_lt h2, Nat.add_zero],
        by rw [show n = z + q * k from h1.symm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]⟩
    constructor
    · rintro (⟨h1, rfl, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩)
      · exact ⟨by omega, (Nat.div_eq_of_lt h1).symm, (Nat.mod_eq_of_lt h1).symm⟩
      · exact ⟨by omega, hdiv 1 (by omega) (by omega)⟩
      · exact ⟨by omega, hdiv 2 h3 (by omega)⟩
      · exact ⟨by omega, hdiv 3 h3 (by omega)⟩
    · rintro ⟨hlt, rfl, rfl⟩
      have hdiv_lt : n / k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
      have hdm := Nat.div_add_mod n k; have hmod := Nat.mod_lt n hk
      interval_cases hr : n / k
      · exact Or.inl ⟨by omega, by omega, rfl⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, rfl⟩))

/-- Walnut formula `h0001(k, n)` asserting `(h_k(0001))[n] = 1`. -/
def h0001Pred (k n : ℕ) : Prop :=
  (∃ r z : ℕ, r ≤ 2 ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨
    (∃ r z : ℕ, r = 3 ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)

/-- Definitional unfolding of `h0001Pred`. -/
lemma h0001Pred_def (k n : ℕ) : h0001Pred k n = ((∃ r z : ℕ, r ≤ 2 ∧ ndmodkPred k n r z ∧
    TauCeti.thueMorse z = true) ∨ (∃ r z : ℕ, r = 3 ∧ ndmodkPred k n r z ∧
    TauCeti.thueMorse z = false)) := by unfold h0001Pred; rfl

/-- Walnut formula `h0010(k, n)` asserting `(h_k(0010))[n] = 1`. -/
def h0010Pred (k n : ℕ) : Prop :=
  (∃ r z : ℕ, (r ≤ 1 ∨ r = 3) ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨
    (∃ r z : ℕ, r = 2 ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)

/-- Definitional unfolding of `h0010Pred`. -/
lemma h0010Pred_def (k n : ℕ) : h0010Pred k n = ((∃ r z : ℕ, (r ≤ 1 ∨ r = 3) ∧
    ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨ (∃ r z : ℕ, r = 2 ∧
    ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)) := by unfold h0010Pred; rfl

/-- Walnut formula `h0011(k, n)` asserting `(h_k(0011))[n] = 1`. -/
def h0011Pred (k n : ℕ) : Prop :=
  (∃ r z : ℕ, r ≤ 1 ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨
    (∃ r z : ℕ, (r = 2 ∨ r = 3) ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)

/-- Definitional unfolding of `h0011Pred`. -/
lemma h0011Pred_def (k n : ℕ) : h0011Pred k n = ((∃ r z : ℕ, r ≤ 1 ∧ ndmodkPred k n r z ∧
    TauCeti.thueMorse z = true) ∨ (∃ r z : ℕ, (r = 2 ∨ r = 3) ∧ ndmodkPred k n r z ∧
    TauCeti.thueMorse z = false)) := by unfold h0011Pred; rfl

/-- Walnut formula `h0101(k, n)` asserting `(h_k(0101))[n] = 1`. -/
def h0101Pred (k n : ℕ) : Prop :=
  (∃ r z : ℕ, (r = 0 ∨ r = 2) ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨
    (∃ r z : ℕ, (r = 1 ∨ r = 3) ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)

/-- Definitional unfolding of `h0101Pred`. -/
lemma h0101Pred_def (k n : ℕ) : h0101Pred k n = ((∃ r z : ℕ, (r = 0 ∨ r = 2) ∧
    ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨ (∃ r z : ℕ, (r = 1 ∨ r = 3) ∧
    ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)) := by unfold h0101Pred; rfl

/-- Walnut formula `h0110(k, n)` asserting `(h_k(0110))[n] = 1`. -/
def h0110Pred (k n : ℕ) : Prop :=
  (∃ r z : ℕ, (r = 0 ∨ r = 3) ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨
    (∃ r z : ℕ, (r = 1 ∨ r = 2) ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)

/-- Definitional unfolding of `h0110Pred`. -/
lemma h0110Pred_def (k n : ℕ) : h0110Pred k n = ((∃ r z : ℕ, (r = 0 ∨ r = 3) ∧
    ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨ (∃ r z : ℕ, (r = 1 ∨ r = 2) ∧
    ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)) := by unfold h0110Pred; rfl

private lemma expand_eq_subst {β : Type*} (h : WordMorphism β) (w : List β) :
    h.expand w = List.subst h.mapLetter w := by rw [WordMorphism.expand_def, List.subst_def]

private lemma getElem_truncTM_mapLetter {k : ℕ} (b : Bool) {r : ℕ}
    (hr : r < ((truncTM k).mapLetter b).length) :
    ((truncTM k).mapLetter b)[r] = xor b (TauCeti.thueMorse r) := by
  cases b <;> simp [truncTM_mapLetter_false, truncTM_mapLetter_true, List.bitCompl_def,
    List.getElem_infPrefix]

private lemma length_truncTM_expand_four (k : ℕ) {w : List Bool} (hw : w.length = 4) :
    ((truncTM k).expand w).length = 4 * k := by
  rw [(isUniformMorphism_truncTM k).length_expand, hw, mul_comm]

private lemma hPred_iff_expand_four {k n : ℕ} (hk : 0 < k) (hn : n < 4 * k)
    (w : List Bool) (hw : w.length = 4) (P Q : ℕ → Prop)
    (hP : ∀ r (hr : r < 4), P r ↔ w[r]'(by rw [hw]; exact hr) = false)
    (hQ : ∀ r < 4, Q r ↔ ¬ P r) :
    ((∃ r z : ℕ, P r ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨
      (∃ r z : ℕ, Q r ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)) ↔
      ((truncTM k).expand w)[n]'(by rw [length_truncTM_expand_four k hw]; exact hn) = true := by
  have hget := List.getElem_subst_div_mod_of_isUniformSubst (isUniformMorphism_truncTM k) w
    (i := n) (by rw [← expand_eq_subst, length_truncTM_expand_four k hw]; exact hn)
  simp only [← expand_eq_subst] at hget; rw [hget, getElem_truncTM_mapLetter]
  have hdiv : n / k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr hn
  constructor
  · rintro (⟨r, z, hPr, hnd, htm⟩ | ⟨r, z, hQr, hnd, htm⟩) <;>
      obtain ⟨_, rfl, rfl⟩ := (ndmodk_iff k n r z).mp hnd
    · rw [(hP (n / k) hdiv).mp hPr, htm]; rfl
    · have hwb : w[n / k]'(by rw [hw]; exact hdiv) = true := Bool.eq_true_of_not_eq_false
        fun hc ↦ (hQ (n / k) hdiv).mp hQr ((hP (n / k) hdiv).mpr hc)
      rw [hwb, htm]; rfl
  · intro hxor; by_cases hPr : P (n / k)
    · refine Or.inl ⟨n / k, n % k, hPr, (ndmodk_iff k n (n / k) (n % k)).mpr ⟨hn, rfl, rfl⟩, ?_⟩
      rwa [(hP (n / k) hdiv).mp hPr, Bool.false_xor] at hxor
    · refine Or.inr ⟨n / k, n % k, (hQ (n / k) hdiv).mpr hPr,
        (ndmodk_iff k n (n / k) (n % k)).mpr ⟨hn, rfl, rfl⟩, ?_⟩
      have hwb : w[n / k]'(by rw [hw]; exact hdiv) = true :=
        Bool.eq_true_of_not_eq_false fun hc ↦ hPr ((hP (n / k) hdiv).mpr hc)
      rwa [hwb, Bool.true_xor, Bool.not_eq_true'] at hxor

/-- Equivalence of `h0001Pred k n` with `((truncTM k).expand [0,0,0,1])[n] = true`. -/
theorem h0001_eq_true_iff {k n : ℕ} (hk : 0 < k) (hn : n < 4 * k) :
    h0001Pred k n ↔ ((truncTM k).expand [false, false, false, true])[n]'(by
      rw [length_truncTM_expand_four k rfl]; exact hn) = true :=
  h0001Pred_def k n ▸ hPred_iff_expand_four hk hn _ rfl (· ≤ 2) (· = 3)
    (fun r hr ↦ by interval_cases r <;> simp) (fun r _ ↦ by omega)

/-- Equivalence of `h0010Pred k n` with `((truncTM k).expand [0,0,1,0])[n] = true`. -/
theorem h0010_eq_true_iff {k n : ℕ} (hk : 0 < k) (hn : n < 4 * k) :
    h0010Pred k n ↔ ((truncTM k).expand [false, false, true, false])[n]'(by
      rw [length_truncTM_expand_four k rfl]; exact hn) = true :=
  h0010Pred_def k n ▸ hPred_iff_expand_four hk hn _ rfl (fun r ↦ r ≤ 1 ∨ r = 3) (· = 2)
    (fun r hr ↦ by interval_cases r <;> simp) (fun r _ ↦ by omega)

/-- Equivalence of `h0011Pred k n` with `((truncTM k).expand [0,0,1,1])[n] = true`. -/
theorem h0011_eq_true_iff {k n : ℕ} (hk : 0 < k) (hn : n < 4 * k) :
    h0011Pred k n ↔ ((truncTM k).expand [false, false, true, true])[n]'(by
      rw [length_truncTM_expand_four k rfl]; exact hn) = true :=
  h0011Pred_def k n ▸ hPred_iff_expand_four hk hn _ rfl (· ≤ 1) (fun r ↦ r = 2 ∨ r = 3)
    (fun r hr ↦ by interval_cases r <;> simp) (fun r _ ↦ by omega)

/-- Equivalence of `h0101Pred k n` with `((truncTM k).expand [0,1,0,1])[n] = true`. -/
theorem h0101_eq_true_iff {k n : ℕ} (hk : 0 < k) (hn : n < 4 * k) :
    h0101Pred k n ↔ ((truncTM k).expand [false, true, false, true])[n]'(by
      rw [length_truncTM_expand_four k rfl]; exact hn) = true :=
  h0101Pred_def k n ▸ hPred_iff_expand_four hk hn _ rfl (fun r ↦ r = 0 ∨ r = 2)
    (fun r ↦ r = 1 ∨ r = 3) (fun r hr ↦ by interval_cases r <;> simp) (fun r _ ↦ by omega)

/-- Equivalence of `h0110Pred k n` with `((truncTM k).expand [0,1,1,0])[n] = true`. -/
theorem h0110_eq_true_iff {k n : ℕ} (hk : 0 < k) (hn : n < 4 * k) :
    h0110Pred k n ↔ ((truncTM k).expand [false, true, true, false])[n]'(by
      rw [length_truncTM_expand_four k rfl]; exact hn) = true :=
  h0110Pred_def k n ▸ hPred_iff_expand_four hk hn _ rfl (fun r ↦ r = 0 ∨ r = 3)
    (fun r ↦ r = 1 ∨ r = 2) (fun r hr ↦ by interval_cases r <;> simp) (fun r _ ↦ by omega)

/-- Walnut formula `h0100(k, n)` asserting `(h_k(0100))[n] = 1`. -/
def h0100Pred (k n : ℕ) : Prop :=
  (∃ r z : ℕ, (r = 0 ∨ r = 2 ∨ r = 3) ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨
    (∃ r z : ℕ, r = 1 ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)

/-- Definitional unfolding of `h0100Pred`. -/
lemma h0100Pred_def (k n : ℕ) : h0100Pred k n = ((∃ r z : ℕ, (r = 0 ∨ r = 2 ∨ r = 3) ∧
    ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨ (∃ r z : ℕ, r = 1 ∧
    ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)) := by unfold h0100Pred; rfl

/-- Walnut formula `h1000(k, n)` asserting `(h_k(1000))[n] = 1`. -/
def h1000Pred (k n : ℕ) : Prop :=
  (∃ r z : ℕ, (r = 1 ∨ r = 2 ∨ r = 3) ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨
    (∃ r z : ℕ, r = 0 ∧ ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)

/-- Definitional unfolding of `h1000Pred`. -/
lemma h1000Pred_def (k n : ℕ) : h1000Pred k n = ((∃ r z : ℕ, (r = 1 ∨ r = 2 ∨ r = 3) ∧
    ndmodkPred k n r z ∧ TauCeti.thueMorse z = true) ∨ (∃ r z : ℕ, r = 0 ∧
    ndmodkPred k n r z ∧ TauCeti.thueMorse z = false)) := by unfold h1000Pred; rfl

/-- Equivalence of `h0100Pred k n` with `((truncTM k).expand [0,1,0,0])[n] = true`. -/
theorem h0100_eq_true_iff {k n : ℕ} (hk : 0 < k) (hn : n < 4 * k) :
    h0100Pred k n ↔ ((truncTM k).expand [false, true, false, false])[n]'(by
      rw [length_truncTM_expand_four k rfl]; exact hn) = true :=
  h0100Pred_def k n ▸ hPred_iff_expand_four hk hn _ rfl (fun r ↦ r = 0 ∨ r = 2 ∨ r = 3)
    (· = 1) (fun r hr ↦ by interval_cases r <;> simp) (fun r _ ↦ by omega)

/-- Equivalence of `h1000Pred k n` with `((truncTM k).expand [1,0,0,0])[n] = true`. -/
theorem h1000_eq_true_iff {k n : ℕ} (hk : 0 < k) (hn : n < 4 * k) :
    h1000Pred k n ↔ ((truncTM k).expand [true, false, false, false])[n]'(by
      rw [length_truncTM_expand_four k rfl]; exact hn) = true :=
  h1000Pred_def k n ▸ hPred_iff_expand_four hk hn _ rfl (fun r ↦ r = 1 ∨ r = 2 ∨ r = 3)
    (· = 0) (fun r hr ↦ by interval_cases r <;> simp) (fun r _ ↦ by omega)

private lemma infPrefix_hasBoundedPeriod {k p : ℕ} (hp0 : 0 < p) (hpk : p ≤ k)
    (hper : ∀ j : ℕ, j + p < k → TauCeti.thueMorse j = TauCeti.thueMorse (j + p)) :
    List.HasBoundedPeriod (List.infPrefix TauCeti.thueMorse k) p := by
  rw [List.hasBoundedPeriod_iff_getElem]
  refine ⟨hp0, by rw [List.length_infPrefix]; exact hpk, fun j hj ↦ ?_⟩
  simp only [List.length_infPrefix] at hj; simp only [List.getElem_infPrefix]; exact hper j hj


private lemma exists_odd_mul_two_pow_pos {p : ℕ} (hp : 0 < p) :
    ∃ m n : ℕ, Odd m ∧ p = m * 2 ^ n := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rcases Nat.even_or_odd p with ⟨k, rfl⟩ | hp_odd
    · obtain ⟨m, n, hm, heq⟩ := ih k (by omega) (by omega)
      exact ⟨m, n + 1, hm, by rw [heq, pow_succ]; ring⟩
    · exact ⟨p, 0, hp_odd, by simp⟩

/-- Walnut automaton `tpsa` (`arxiv3.tex:994`) accepts nothing. -/
theorem tpsa_empty (k i : ℕ) :
    ¬ (0 < k ∧ k ≤ 2 * i ∧ i < k ∧
      ∀ j < i, TauCeti.thueMorse j = TauCeti.thueMorse (k - i + j)) := by
  rintro ⟨hk, h2i, hik, hmatch⟩; set p := k - i; have hp_pos : 0 < p := by omega
  obtain ⟨m, n, hm, hp_eq⟩ := exists_odd_mul_two_pow_pos hp_pos
  have hs_kp : IsKPrefix (2 * p) (List.infPrefix TauCeti.thueMorse (2 * p)) :=
    isKPrefix_iff_infPrefix.mpr (Or.inl rfl)
  have hs_per := infPrefix_hasBoundedPeriod (k := 2 * p) hp_pos (by omega) fun j hj ↦ by
    rw [show j + p = k - i + j by omega]; exact hmatch j (by omega)
  have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm
  rcases (by omega : m = 1 ∨ m = 3 ∨ 5 ≤ m) with rfl | rfl | _
  · exact (kPrefix_proper_period_bound hp_eq hm (by omega : p < 2 * p) hs_kp hs_per).1 rfl
  · have hle := (kPrefix_proper_period_bound hp_eq hm (by omega : p < 2 * p) hs_kp hs_per).2.1 rfl
    rw [hp_eq] at hle; have := Nat.two_pow_pos n; omega
  · have hle := tm_factor_period_length_le hp_eq hm
      (List.isFactorOfInf_infPrefix TauCeti.thueMorse (2 * p)) hs_per
    rw [List.length_infPrefix, hp_eq] at hle; have := Nat.two_pow_pos n; nlinarith

/-- Walnut automaton `tpsb` (`arxiv3.tex:995`) accepts exactly pairs `(2 ^ n, 2 ^ (n + 1))`. -/
theorem tpsb_iff (k i : ℕ) :
    (0 < k ∧ k ≤ 2 * i ∧ i < k ∧
      ∀ j < i, TauCeti.thueMorse j = !(TauCeti.thueMorse (k - i + j))) ↔
      ∃ n : ℕ, i = 2 ^ n ∧ k = 2 ^ (n + 1) := by
  constructor
  · rintro ⟨hk, h2i, hik, hmatch⟩; set p := k - i; have hp_pos : 0 < p := by omega
    obtain ⟨m, n, hm, hp_eq⟩ := exists_odd_mul_two_pow_pos hp_pos
    have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm
    rcases (by omega : m = 1 ∨ 3 ≤ m) with rfl | hm3
    · rw [one_mul] at hp_eq
      have hi_le : i ≤ 2 ^ n := by
        by_contra hgt; have h := hmatch (2 ^ n) (by omega)
        rw [show k - i + 2 ^ n = 2 ^ (n + 1) by rw [pow_succ']; omega,
          TauCeti.thueMorse_two_pow, TauCeti.thueMorse_two_pow] at h; exact Bool.noConfusion h
      exact ⟨n, by omega, by rw [pow_succ']; omega⟩
    · exfalso; obtain ⟨q, hq_mem, hq_eq⟩ := ThueMorse.exists_one_or_two_thueMorse_eq_add hm
      have hq_lt : q < m := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_mem; omega
      have h := hmatch (q * 2 ^ n)
        (lt_of_lt_of_le ((Nat.mul_lt_mul_right (Nat.two_pow_pos n)).mpr hq_lt) (by omega))
      rw [show k - i + q * 2 ^ n = (m + q) * 2 ^ n by change p + q * 2 ^ n = _; rw [hp_eq]; ring,
        mul_comm q (2 ^ n), mul_comm (m + q) (2 ^ n),
        TauCeti.thueMorse_two_pow_mul, TauCeti.thueMorse_two_pow_mul, hq_eq] at h
      cases hq : TauCeti.thueMorse q <;> rw [hq] at h <;> simp at h
  · rintro ⟨n, rfl, rfl⟩; have h2n : 0 < 2 ^ n := Nat.two_pow_pos n
    refine ⟨by positivity, by rw [pow_succ'], by rw [pow_succ']; omega, fun j hj ↦ ?_⟩
    rw [show 2 ^ (n + 1) - 2 ^ n + j = 2 ^ n + j by rw [pow_succ']; omega,
      TauCeti.thueMorse_two_pow_add hj, Bool.not_not]

end WalnutPreds

/-! ### 2. `Walnut` Checks and Alternative Proof of Theorem `t:3plusfree` (`α = 3⁺`) -/

section WalnutAlternativeProof

private lemma check_walnut_of_word {k : ℕ} (hk : 1 ≤ k) {w : List Bool} (hw : w.length = 4)
    (h0 : w ≠ [false, false, false, false]) (h1 : w ≠ [true, true, true, true])
    (P : ℕ → ℕ → Prop)
    (hP : ∀ {n : ℕ} (hn : n < 4 * k), P k n ↔
      ((truncTM k).expand w)[n]'(by rw [length_truncTM_expand_four k hw]; exact hn) = true) :
    ¬ ∃ i n : ℕ, 1 ≤ n ∧ i + 3 * n < 4 * k ∧
      ∀ u v : ℕ, i ≤ u → u ≤ i + 2 * n → v = u + n → (P k u ↔ P k v) := by
  rintro ⟨i, n, hn1, hbound, hper⟩
  have hfree := isThreePlusFree_truncTM_expand_of_four hk hw h0 h1
  rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at hfree
  let U := (((truncTM k).expand w).drop i).take (3 * n + 1)
  have hlenW := length_truncTM_expand_four k hw
  have hlenU : U.length = 3 * n + 1 := by simp [U, List.length_take, List.length_drop, hlenW]; omega
  have hU_per : List.HasBoundedPeriod U n := by
    rw [List.hasBoundedPeriod_iff_getElem]; refine ⟨hn1, by omega, fun t ht ↦ ?_⟩
    rw [hlenU] at ht; have hiff := hper (i + t) (i + t + n) (by omega) (by omega) rfl
    rw [hP (by omega), hP (by omega)] at hiff; simp only [U, List.getElem_take, List.getElem_drop]
    have heq : ((truncTM k).expand w)[i + t]'(by omega) =
        ((truncTM k).expand w)[i + t + n]'(by omega) := Bool.eq_iff_iff.mpr hiff
    convert heq using 2; omega
  apply hfree U (((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix) n hU_per
  rw [lt_div_iff₀ (by exact_mod_cast hn1 : (0 : ℝ) < n)]
  exact_mod_cast (by omega : 3 * n < U.length)

/-- Walnut verification of `check0001..check0110` (`arxiv3.tex:980-983`) for `truncTM k`. -/
theorem check_walnut_five_three_plus {k : ℕ} (hk : 1 ≤ k) :
    (¬ ∃ i n : ℕ, 1 ≤ n ∧ i + 3 * n < 4 * k ∧
      ∀ u v : ℕ, i ≤ u → u ≤ i + 2 * n → v = u + n → (h0001Pred k u ↔ h0001Pred k v)) ∧
    (¬ ∃ i n : ℕ, 1 ≤ n ∧ i + 3 * n < 4 * k ∧
      ∀ u v : ℕ, i ≤ u → u ≤ i + 2 * n → v = u + n → (h0010Pred k u ↔ h0010Pred k v)) ∧
    (¬ ∃ i n : ℕ, 1 ≤ n ∧ i + 3 * n < 4 * k ∧
      ∀ u v : ℕ, i ≤ u → u ≤ i + 2 * n → v = u + n → (h0011Pred k u ↔ h0011Pred k v)) ∧
    (¬ ∃ i n : ℕ, 1 ≤ n ∧ i + 3 * n < 4 * k ∧
      ∀ u v : ℕ, i ≤ u → u ≤ i + 2 * n → v = u + n → (h0101Pred k u ↔ h0101Pred k v)) ∧
    (¬ ∃ i n : ℕ, 1 ≤ n ∧ i + 3 * n < 4 * k ∧
      ∀ u v : ℕ, i ≤ u → u ≤ i + 2 * n → v = u + n → (h0110Pred k u ↔ h0110Pred k v)) :=
  ⟨check_walnut_of_word hk rfl (by decide) (by decide) h0001Pred (h0001_eq_true_iff hk),
   check_walnut_of_word hk rfl (by decide) (by decide) h0010Pred (h0010_eq_true_iff hk),
   check_walnut_of_word hk rfl (by decide) (by decide) h0011Pred (h0011_eq_true_iff hk),
   check_walnut_of_word hk rfl (by decide) (by decide) h0101Pred (h0101_eq_true_iff hk),
   check_walnut_of_word hk rfl (by decide) (by decide) h0110Pred (h0110_eq_true_iff hk)⟩

/-- Direct `Walnut`-style `3⁺`-freeness checks for `0100` and `1000`, supplementing
`check_walnut_five_three_plus` because `(truncTM k).reverse ≠ truncTM k` for `k ≥ 3`. -/
theorem check_walnut_0100_1000 {k : ℕ} (hk : 1 ≤ k) :
    (¬ ∃ i n : ℕ, 1 ≤ n ∧ i + 3 * n < 4 * k ∧
      ∀ u v : ℕ, i ≤ u → u ≤ i + 2 * n → v = u + n → (h0100Pred k u ↔ h0100Pred k v)) ∧
    (¬ ∃ i n : ℕ, 1 ≤ n ∧ i + 3 * n < 4 * k ∧
      ∀ u v : ℕ, i ≤ u → u ≤ i + 2 * n → v = u + n → (h1000Pred k u ↔ h1000Pred k v)) :=
  ⟨check_walnut_of_word hk rfl (by decide) (by decide) h0100Pred (h0100_eq_true_iff hk),
   check_walnut_of_word hk rfl (by decide) (by decide) h1000Pred (h1000_eq_true_iff hk)⟩

private lemma getElem_infix_eq_local {β : Type*} {pref U suff W : List β}
    (hfull : pref ++ U ++ suff = W) {j i : ℕ} (hj : j < U.length) (hi : i < W.length)
    (hij : i = pref.length + j) : U[j]'hj = W[i]'hi := by
  simp only [← hfull, hij, List.append_assoc, List.getElem_append_right
    (by omega : pref.length ≤ pref.length + j), Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hj]

private lemma isThreePlusFree_of_walnut_check {k : ℕ} {w : List Bool}
    (hw : w.length = 4) (P : ℕ → ℕ → Prop)
    (hP : ∀ {n : ℕ} (hn : n < 4 * k), P k n ↔
      ((truncTM k).expand w)[n]'(by rw [length_truncTM_expand_four k hw]; exact hn) = true)
    (hcheck : ¬ ∃ i n : ℕ, 1 ≤ n ∧ i + 3 * n < 4 * k ∧
      ∀ u v : ℕ, i ≤ u → u ≤ i + 2 * n → v = u + n → (P k u ↔ P k v)) :
    IsExtPowerFreeWord (ExtReal.plus 3) ((truncTM k).expand w) := by
  rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod]
  intro U ⟨pref, suff, hfull⟩ n hp hlt
  rw [lt_div_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < n)] at hlt
  have h3n : 3 * n < U.length := by exact_mod_cast hlt
  have hlenW : pref.length + U.length + suff.length = 4 * k := by
    have := congrArg List.length hfull
    simpa only [List.length_append, length_truncTM_expand_four k hw] using this
  refine hcheck ⟨pref.length, n, hp.pos, by omega, fun u v hu1 hu2 hv ↦ ?_⟩
  have hu_lt : u < 4 * k := by omega
  have hv_lt : v < 4 * k := by omega
  rw [hP hu_lt, hP hv_lt]
  have hU1 : u - pref.length < U.length := by omega
  have hU2 : u - pref.length + n < U.length := by omega
  have hW1 : u < ((truncTM k).expand w).length := by
    rw [length_truncTM_expand_four k hw]; exact hu_lt
  have hW2 : v < ((truncTM k).expand w).length := by
    rw [length_truncTM_expand_four k hw]; exact hv_lt
  have heq := hp.getElem_eq_add hU2
  rw [getElem_infix_eq_local hfull hU1 hW1 (by omega),
    getElem_infix_eq_local hfull hU2 hW2 (by omega)] at heq
  exact Bool.eq_iff_iff.mp heq

private lemma isThreePlusFree_truncTM_expand_four_all {k : ℕ} (hk : 1 ≤ k) {w : List Bool}
    (hw4 : w.length = 4) (h0 : w ≠ [false, false, false, false])
    (h1 : w ≠ [true, true, true, true]) :
    IsExtPowerFreeWord (ExtReal.plus 3) ((truncTM k).expand w) := by
  obtain ⟨c0001, c0010, c0011, c0101, c0110⟩ := check_walnut_five_three_plus hk
  obtain ⟨c0100, c1000⟩ := check_walnut_0100_1000 hk
  have f0001 := isThreePlusFree_of_walnut_check rfl h0001Pred (h0001_eq_true_iff hk) c0001
  have f0010 := isThreePlusFree_of_walnut_check rfl h0010Pred (h0010_eq_true_iff hk) c0010
  have f0011 := isThreePlusFree_of_walnut_check rfl h0011Pred (h0011_eq_true_iff hk) c0011
  have f0101 := isThreePlusFree_of_walnut_check rfl h0101Pred (h0101_eq_true_iff hk) c0101
  have f0110 := isThreePlusFree_of_walnut_check rfl h0110Pred (h0110_eq_true_iff hk) c0110
  have f0100 := isThreePlusFree_of_walnut_check rfl h0100Pred (h0100_eq_true_iff hk) c0100
  have f1000 := isThreePlusFree_of_walnut_check rfl h1000Pred (h1000_eq_true_iff hk) c1000
  have lift : ∀ u : List Bool,
      IsExtPowerFreeWord (ExtReal.plus 3) ((truncTM k).expand u) →
      IsExtPowerFreeWord (ExtReal.plus 3) ((truncTM k).expand u.bitCompl) := fun u hu ↦ by
    rwa [truncTM_expand_bitCompl, isExtPowerFreeWord_bitCompl_iff]
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | l⟩⟩⟩⟩ <;> try (simp at hw4; done)
  cases a <;> cases b <;> cases c <;> cases d
  · exact absurd rfl h0
  · exact f0001
  · exact f0010
  · exact f0011
  · exact f0100
  · exact f0101
  · exact f0110
  · exact lift [true, false, false, false] f1000
  · exact f1000
  · exact lift [false, true, true, false] f0110
  · exact lift [false, true, false, true] f0101
  · exact lift [false, true, false, false] f0100
  · exact lift [false, false, true, true] f0011
  · exact lift [false, false, true, false] f0010
  · exact lift [false, false, false, true] f0001
  · exact absurd rfl h1

private lemma isThreePlusFree_truncTM_expand_le_four {k : ℕ} (hk : 1 ≤ k) (x : List Bool)
    (hxlen : (x.length : ℤ) ≤ ExtReal.ceil (ExtReal.plus 3) + 1)
    (hx : IsExtPowerFreeWord (ExtReal.plus 3) x) :
    IsExtPowerFreeWord (ExtReal.plus 3) ((truncTM k).expand x) := by
  have hx4 : x.length ≤ 4 := by
    simp only [ExtReal.ceil_plus] at hxlen
    have hceil3 : (⌈(3 : ℝ)⌉ : ℤ) = 3 := by norm_num
    rw [hceil3] at hxlen; exact_mod_cast hxlen
  have hpad (p : List Bool) (hp : p.length = 4) (hp0 : p ≠ [false, false, false, false])
      (hp1 : p ≠ [true, true, true, true]) (hpre : x <+: p) :
      IsExtPowerFreeWord (ExtReal.plus 3) ((truncTM k).expand x) :=
    (isThreePlusFree_truncTM_expand_four_all hk hp hp0 hp1).of_infix
      ((truncTM k).expand_prefix_of_prefix hpre).isInfix
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | l⟩⟩⟩⟩
  · exact hpad [false, false, false, true] rfl (by decide) (by decide) ⟨_, rfl⟩
  · exact hpad [a, a, a, !a] rfl (by cases a <;> decide) (by cases a <;> decide)
      ⟨[a, a, !a], rfl⟩
  · exact hpad [a, b, !b, !b] rfl (by cases a <;> cases b <;> decide)
      (by cases a <;> cases b <;> decide) ⟨[!b, !b], rfl⟩
  · exact hpad [a, b, c, !c] rfl (by cases a <;> cases b <;> cases c <;> decide)
      (by cases a <;> cases b <;> cases c <;> decide) ⟨[!c], rfl⟩
  · have h0 : [a, b, c, d] ≠ [false, false, false, false] := fun heq ↦ by
      have hx' := hx
      rw [heq, isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at hx'
      apply hx' _ (List.infix_refl _) 1 (hasBoundedPeriod_of_bool (by decide))
      simp; norm_num
    have h1 : [a, b, c, d] ≠ [true, true, true, true] := fun heq ↦ by
      have hx' := hx
      rw [heq, isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at hx'
      apply hx' _ (List.infix_refl _) 1 (hasBoundedPeriod_of_bool (by decide))
      simp; norm_num
    exact isThreePlusFree_truncTM_expand_four_all hk rfl h0 h1
  · simp only [List.length_cons] at hx4; omega

/-- Alternative Section 3.2 proof of `3⁺`-freeness of `truncTM k` (`k ≥ 1`) via
`MuAndKobayashi.kobayashi_bool`, `check_walnut_five_three_plus`, `check_walnut_0100_1000`,
`truncTM_expand_bitCompl`, `tpsa_empty`, and `tpsb_iff`. -/
theorem isExtPowerFreeMorphism_three_plus_truncTM_walnut {k : ℕ} (hk : 1 ≤ k) :
    IsExtPowerFreeMorphism (ExtReal.plus 3) (truncTM k) := by
  have hα : ExtReal.ofReal 2 < ExtReal.plus 3 := by rw [ExtReal.ofReal_lt_plus_iff]; norm_num
  have hunif := isUniformMorphism_truncTM k
  have hb3 (a : Bool) (u v v' : List Bool) (hu : (truncTM k).mapLetter a = u ++ v)
      (hv' : (truncTM k).mapLetter (!a) = v' ++ u) (h2u : k ≤ 2 * u.length) : v = v' := by
    have huk : u.length ≤ k := by
      have := congrArg List.length hu; rw [hunif a, List.length_append] at this; omega
    rcases eq_or_lt_of_le huk with hu_eq | hu_lt
    · have hv0 : v = [] := List.length_eq_zero_iff.mp (by
        have := congrArg List.length hu; rw [hunif a, List.length_append, hu_eq] at this; omega)
      have hv0' : v' = [] := List.length_eq_zero_iff.mp (by
        have := congrArg List.length hv'; rw [hunif (!a), List.length_append, hu_eq] at this; omega)
      exact hv0.trans hv0'.symm
    · have hmatch (j : ℕ) (hj : j < u.length) :
          TauCeti.thueMorse j = !(TauCeti.thueMorse (k - u.length + j)) := by
        have hlen_v' : v'.length = k - u.length := by
          have := congrArg List.length hv'; rw [hunif (!a), List.length_append] at this; omega
        have h1 := congrArg (·[j]?) hu; have h2 := congrArg (·[k - u.length + j]?) hv'
        rw [List.getElem?_eq_getElem (by rw [hunif]; omega), List.getElem?_append_left hj,
          List.getElem?_eq_getElem hj, Option.some.injEq] at h1
        rw [List.getElem?_eq_getElem (by rw [hunif]; omega),
          List.getElem?_append_right (by rw [hlen_v']; exact Nat.le_add_right _ _),
          hlen_v', Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, Option.some.injEq] at h2
        have hg := h1.trans h2.symm
        rw [getElem_truncTM_mapLetter a, getElem_truncTM_mapLetter (!a)] at hg
        cases a <;> cases htm1 : TauCeti.thueMorse j <;>
          cases htm2 : TauCeti.thueMorse (k - u.length + j) <;> simp_all
      obtain ⟨n, hu_pow, hk_pow⟩ := (tpsb_iff k u.length).mp ⟨hk, h2u, hu_lt, hmatch⟩
      have htk : truncTM k = tmMorph.pow (n + 1) := by rw [hk_pow, truncTM_two_pow_eq_tmMorph_pow]
      have hfa : (truncTM k).mapLetter a =
          (tmMorph.pow n).mapLetter a ++ (tmMorph.pow n).mapLetter (!a) := by
        rw [htk, tmMorph_pow_succ_mapLetter]
      have hfb : (truncTM k).mapLetter (!a) =
          (tmMorph.pow n).mapLetter (!a) ++ (tmMorph.pow n).mapLetter a := by
        rw [htk, tmMorph_pow_succ_mapLetter, Bool.not_not]
      have hu_map : u = (tmMorph.pow n).mapLetter a := by
        have htake := congrArg (List.take (2 ^ n)) (hu.symm.trans hfa)
        rwa [List.take_left' (by rw [hu_pow]),
          List.take_left' (by rw [length_tmMorph_pow_mapLetter])] at htake
      rw [hu_map] at hu hv'
      exact (List.append_cancel_left (hu.symm.trans hfa)).trans
        (List.append_cancel_right (hv'.symm.trans hfb)).symm
  refine kobayashi_bool hα hk (truncTM k) hunif ?_ ?_ ?_ (hb3 false)
    (by simpa only [Bool.not_true] using hb3 true)
    (isThreePlusFree_truncTM_expand_le_four hk)
  · intro b p hp; by_contra hle; push Not at hle; have hpp := hp.pos
    refine tpsa_empty k (k - p) ⟨hk, by omega, by omega, fun j hj ↦ ?_⟩
    have hget := hp.getElem_eq_add
      (by rw [hunif b]; omega : j + p < ((truncTM k).mapLetter b).length)
    rw [getElem_truncTM_mapLetter b, getElem_truncTM_mapLetter b] at hget
    cases b <;> simpa [show k - (k - p) + j = j + p by omega] using hget
  · intro heq; have hhead (b : Bool) :
        ((truncTM k).mapLetter b).head? = some (xor b (TauCeti.thueMorse 0)) := by
      have hl : 0 < ((truncTM k).mapLetter b).length := by rw [hunif]; exact hk
      have hh : ∀ l : List Bool, (h : 0 < l.length) → l.head? = some (l[0]'h) :=
        fun l h ↦ by cases l with | nil => simp at h | cons _ _ => rfl
      rw [hh _ hl, getElem_truncTM_mapLetter b]
    rw [hhead false, hhead true] at heq; cases TauCeti.thueMorse 0 <;> simp at heq
  · intro heq; have hlast (b : Bool) :
        ((truncTM k).mapLetter b).getLast? = some (xor b (TauCeti.thueMorse (k - 1))) := by
      have hl : 0 < ((truncTM k).mapLetter b).length := by rw [hunif]; exact hk
      rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hl),
        List.getLast_eq_getElem, getElem_truncTM_mapLetter, hunif b]
    rw [hlast false, hlast true] at heq; cases TauCeti.thueMorse (k - 1) <;> simp at heq

end WalnutAlternativeProof

end Papers.arxiv_2310_15064
