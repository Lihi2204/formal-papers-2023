module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac M. Sonin, "Symmetric Case of Locks,
   Bombs and Testing Model", arXiv:2307.01810 (v1), https://arxiv.org/abs/2307.01810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01810.SymPrelims

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Symmetric LBT Model: Lemma 1(a–c) and Single-Site Marginals

This module formalizes parts (a)–(c) of Lemma 1 and the single-box marginal
signal formulas `(\ref{P})` for the symmetric Locks, Bombs, and Testing (`S-LBT`) model of
Isaac M. Sonin (`arXiv:2307.01810v1`, Sections 3.1–3.2):

- **Lemma 1(a) (`\ref{ptx}`)**: constant conditional signal law on each cell `cellG n k t x`
  (`lem1_signalGivenLock_mem_cellG`).
- **Lemma 1(b) (`\ref{btx}`)**: dual binomial identity
  $\binom{n}{k}\binom{k}{t}\binom{n-k}{x-t} = \binom{n}{x}\binom{x}{t}\binom{n-x}{k-t}$
  (`nat_choose_cellG_identity`), exact cardinality of $G(t, x)$ (`lem1_card_cellG`), and the
  relation $\binom{n}{k} s(t, x) = p(t, x) |G(t, x)|$ (`lem1_cellG_rel`).
- **Lemma 1(c) (`\ref{ttx}`)**: column sum $m(x)$ (`symMVal`, `lem1_symMVal_eq`), link to
  $g_{n,k}(x)$ (`lem1_symMVal_div_choose_eq_poissonBinom`), and posterior lock probability
  $\theta(\gamma \mid s, \pi_*) = p(t, x) / m(x)$ (`lem1_posteriorLock`,
  `lem1_cond_posteriorLock`).
- **Single-site signal marginals (`\ref{P}`)**:
  $P(S_i = 0) = \frac{k}{n}(1 - a) + \frac{n - k}{n} b$ (`symMarginalSignal_false`) and
  $P(S_i = 1) = \frac{k}{n} a + \frac{n - k}{n}(1 - b)$ (`symMarginalSignal_true`).

## Main declarations

- `Papers.arxiv_2307_01810.lem1_signalGivenLock_mem_cellG`.
- `Papers.arxiv_2307_01810.nat_choose_cellG_identity`,
  `Papers.arxiv_2307_01810.lem1_card_cellG`, `Papers.arxiv_2307_01810.lem1_cellG_rel`.
- `Papers.arxiv_2307_01810.symMVal`, `Papers.arxiv_2307_01810.lem1_symMVal_eq`,
  `Papers.arxiv_2307_01810.lem1_priorSignalProb_uniform`,
  `Papers.arxiv_2307_01810.lem1_symMVal_div_choose_eq_poissonBinom`,
  `Papers.arxiv_2307_01810.lem1_posteriorLock`,
  `Papers.arxiv_2307_01810.lem1_cond_posteriorLock`.
- `Papers.arxiv_2307_01810.symMarginalSignal_false`,
  `Papers.arxiv_2307_01810.symMarginalSignal_true`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.01810v1`):

- Lemma 1(a–c):
  `lem1_signalGivenLock_mem_cellG`, `nat_choose_cellG_identity`, `lem1_card_cellG`,
  `lem1_cellG_rel`, `symMVal`, `lem1_symMVal_eq`, `lem1_posteriorLock`,
  `lem1_cond_posteriorLock`.
- Section 3.2: `symMarginalSignal_false`, `symMarginalSignal_true`.

## Formalization Notes

Clerical index typo in `main.tex:708` (`p(\sigma \mid s, \pi_*)` written inside $m(x)$ in place of
$p(s \mid \sigma)$ as used in the proof at `main.tex:743`); `symMVal` uses the intended
$\sum_{\sigma} p(s \mid \sigma) = \sum_i p(i, x) \binom{x}{i} \binom{n - x}{k - i}$.
-/

public section

open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2307_01810

section Lemma1ABC

/-- **Lemma 1(a)** (`\label{Lem1}`, `\ref{ptx}`): on any pair $(\gamma, s) \in G(t, x)$,
the conditional signal probability $P(S = s \mid \gamma)$ equals `symSignalWeight n k a b t x`. -/
theorem lem1_signalGivenLock_mem_cellG {n k t x : ℕ} (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    {γ : LockConfig n k} {s : Signal n} (hω : (γ, s) ∈ cellG n k t x) :
    (signalGivenLock (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb) γ s).toReal =
      symSignalWeight n k a b t x := by
  rw [signalGivenLock_apply,
    ENNReal.toReal_ofReal (signalProbReal_nonneg (fun _ ↦ ha) (fun _ ↦ hb) γ s),
    signalProbReal_mem_cellG a b hω]

/-- Combinatorial identity in Lemma 1(b) (`\ref{btx}`):
$\binom{n}{k}\binom{k}{t}\binom{n-k}{x-t} = \binom{n}{x}\binom{x}{t}\binom{n-x}{k-t}$
for $k \le n$, $x \le n$, $t \le k$, and $t \le x$. -/
theorem nat_choose_cellG_identity {n k t x : ℕ} (_hk : k ≤ n) (_hx : x ≤ n)
    (htk : t ≤ k) (htx : t ≤ x) :
    n.choose k * (k.choose t * (n - k).choose (x - t)) =
      n.choose x * (x.choose t * (n - x).choose (k - t)) := by
  have hL1 : n.choose k * k.choose t = n.choose t * (n - t).choose (k - t) :=
    Nat.choose_mul htk
  have hR1 : n.choose x * x.choose t = n.choose t * (n - t).choose (x - t) :=
    Nat.choose_mul htx
  have hL2 : (n - t).choose ((k - t) + (x - t)) * ((k - t) + (x - t)).choose (k - t) =
      (n - t).choose (k - t) * (n - k).choose (x - t) := by
    have h := Nat.choose_mul (n := n - t) (k := (k - t) + (x - t)) (s := k - t)
      (Nat.le_add_right _ _)
    rwa [Nat.add_sub_cancel_left, show n - t - (k - t) = n - k by omega] at h
  have hR2 : (n - t).choose ((x - t) + (k - t)) * ((x - t) + (k - t)).choose (x - t) =
      (n - t).choose (x - t) * (n - x).choose (k - t) := by
    have h := Nat.choose_mul (n := n - t) (k := (x - t) + (k - t)) (s := x - t)
      (Nat.le_add_right _ _)
    rwa [Nat.add_sub_cancel_left, show n - t - (x - t) = n - x by omega] at h
  have hmid : (n - t).choose (k - t) * (n - k).choose (x - t) =
      (n - t).choose (x - t) * (n - x).choose (k - t) := by
    rw [← hL2, ← hR2, Nat.choose_symm_add, Nat.add_comm (k - t) (x - t)]
  calc n.choose k * (k.choose t * (n - k).choose (x - t))
      = (n.choose k * k.choose t) * (n - k).choose (x - t) := by ring
    _ = n.choose t * ((n - t).choose (k - t) * (n - k).choose (x - t)) := by rw [hL1]; ring
    _ = n.choose t * ((n - t).choose (x - t) * (n - x).choose (k - t)) := by rw [hmid]
    _ = (n.choose t * (n - t).choose (x - t)) * (n - x).choose (k - t) := by ring
    _ = n.choose x * (x.choose t * (n - x).choose (k - t)) := by rw [← hR1]; ring

/-- Exact cardinality $|G(t, x)| = \binom{n}{k}\binom{k}{t}\binom{n-k}{x-t}$ when $t \le x$
(`\ref{btx}`). -/
theorem lem1_card_cellG {n k t x : ℕ} (htx : t ≤ x) :
    (Finset.univ.filter fun ω : LockConfig n k × Signal n ↦
        falseMinuses ω.1 ω.2 = t ∧ minusCount ω.2 = x).card =
      n.choose k * (k.choose t * (n - k).choose (x - t)) := by
  have hfilter : (Finset.univ.filter fun ω : LockConfig n k × Signal n ↦
        falseMinuses ω.1 ω.2 = t ∧ minusCount ω.2 = x) =
      (Finset.univ.sigma (fun γ : LockConfig n k ↦
        Finset.univ.filter fun s : Signal n ↦ falseMinuses γ s = t ∧ minusCount s = x)).map
        ⟨fun p ↦ (p.1, p.2), fun p q h ↦ by
          cases p; cases q; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩ := by
    ext ⟨γ, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Sigma.exists]
    exact ⟨fun h ↦ ⟨γ, s, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ by cases heq; exact h⟩
  rw [hfilter, Finset.card_map, Finset.card_sigma]
  simp_rw [card_fiber_cellG htx, Finset.sum_const, Finset.card_univ, card_lockConfig,
    smul_eq_mul]

/-- **Lemma 1(b)** (`\label{Lem1}`, `\ref{btx}`): $\binom{n}{k} s(t, x) = p(t, x) |G(t, x)|$. -/
theorem lem1_cellG_rel (n k : ℕ) (a b : ℝ) (t x : ℕ) :
    (n.choose k : ℝ) * jointN1NProb n k a b t x =
      symSignalWeight n k a b t x *
        ((Finset.univ.filter fun ω : LockConfig n k × Signal n ↦
          falseMinuses ω.1 ω.2 = t ∧ minusCount ω.2 = x).card : ℝ) := by
  by_cases htx : t ≤ x
  · rw [jointN1NProb_of_le a b htx, lem1_card_cellG htx]
    simp only [Nat.cast_mul, binomProb_def, symSignalWeight_def]
    ring
  · have hF_empty : (Finset.univ.filter fun ω : LockConfig n k × Signal n ↦
        falseMinuses ω.1 ω.2 = t ∧ minusCount ω.2 = x) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨γ, s⟩ hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hle : falseMinuses γ s ≤ minusCount s :=
        Nat.le.intro (falseMinuses_add_correctMinuses γ s)
      omega
    rw [jointN1NProb_of_lt a b (Nat.lt_of_not_ge htx), hF_empty, Finset.card_empty, Nat.cast_zero,
      mul_zero, mul_zero]

/-- Column sum $m(x) = \sum_{i=0}^{\min(k,x)} p(i, x) \binom{x}{i} \binom{n - x}{k - i}$
appearing in Lemma 1(c) (`\ref{ttx}`). -/
def symMVal (n k : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (min k x + 1),
    symSignalWeight n k a b i x * (x.choose i * (n - x).choose (k - i) : ℝ)

lemma symMVal_def (n k : ℕ) (a b : ℝ) (x : ℕ) :
    symMVal n k a b x =
      ∑ i ∈ Finset.range (min k x + 1),
        symSignalWeight n k a b i x * (x.choose i * (n - x).choose (k - i) : ℝ) := by
  rw [symMVal]

private def lockSignalFiberEquiv {n k : ℕ} (s : Signal n) (i : ℕ) (hik : i ≤ k) :
    {γ : LockConfig n k // falseMinuses γ s = i} ≃
      (Finset.univ.filter fun j : Fin n ↦ s j = false).powersetCard i ×
      (Finset.univ.filter fun j : Fin n ↦ s j = true).powersetCard (k - i) where
  toFun γ :=
    (⟨Finset.univ.filter fun j ↦ γ.1.1 j = true ∧ s j = false, Finset.mem_powersetCard.mpr
        ⟨fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2,
          by rw [← falseMinuses_def]; exact γ.2⟩⟩,
      ⟨Finset.univ.filter fun j ↦ γ.1.1 j = true ∧ s j = true, Finset.mem_powersetCard.mpr
        ⟨fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2,
          by
            rw [← correctPluses_def]
            have h := falseMinuses_add_correctPluses γ.1 s
            have hm : falseMinuses γ.1 s = i := γ.2
            omega⟩⟩)
  invFun p :=
    have hp1 := Finset.mem_powersetCard.mp p.1.2
    have hp2 := Finset.mem_powersetCard.mp p.2.2
    have hdisj : Disjoint p.1.1 p.2.1 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp (hp1.1 hj1)).2
      have h2 := (Finset.mem_filter.mp (hp2.1 hj2)).2
      simp [h1] at h2
    ⟨⟨fun j ↦ decide (j ∈ p.1.1 ∪ p.2.1), by
      have heq : (Finset.univ.filter fun j ↦ decide (j ∈ p.1.1 ∪ p.2.1) = true) =
          p.1.1 ∪ p.2.1 := by
        ext j; simp
      rw [heq, Finset.card_union_of_disjoint hdisj, hp1.2, hp2.2]
      omega⟩, by
      rw [falseMinuses_def]
      have heq : (Finset.univ.filter fun j ↦
            decide (j ∈ p.1.1 ∪ p.2.1) = true ∧ s j = false) = p.1.1 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_union]
        constructor
        · rintro ⟨hj | hj, hsj⟩
          · exact hj
          · exact absurd hsj (by have h := (Finset.mem_filter.mp (hp2.1 hj)).2; simp [h])
        · intro hj
          exact ⟨Or.inl hj, (Finset.mem_filter.mp (hp1.1 hj)).2⟩
      rw [heq, hp1.2]⟩
  left_inv γ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases γ.1.1 j <;> cases s j <;> simp
  right_inv p := by
    have hp1 := Finset.mem_powersetCard.mp p.1.2
    have hp2 := Finset.mem_powersetCard.mp p.2.2
    ext j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_union]
      constructor
      · rintro ⟨hj | hj, hsj⟩
        · exact hj
        · exact absurd hsj (by have h := (Finset.mem_filter.mp (hp2.1 hj)).2; simp [h])
      · intro hj
        exact ⟨Or.inl hj, (Finset.mem_filter.mp (hp1.1 hj)).2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_union]
      constructor
      · rintro ⟨hj | hj, hsj⟩
        · exact absurd hsj (by have h := (Finset.mem_filter.mp (hp1.1 hj)).2; simp [h])
        · exact hj
      · intro hj
        exact ⟨Or.inr hj, (Finset.mem_filter.mp (hp2.1 hj)).2⟩

private lemma card_filter_lock_falseMinuses {n k : ℕ} (s : Signal n) {i : ℕ} (hik : i ≤ k) :
    (Finset.univ.filter fun γ : LockConfig n k ↦ falseMinuses γ s = i).card =
      (minusCount s).choose i * (n - minusCount s).choose (k - i) := by
  have hplus : (Finset.univ.filter fun j : Fin n ↦ s j = true).card = n - minusCount s := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ s j = false)
        (Finset.univ.filter fun j : Fin n ↦ s j = true) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; simp [h1] at h2
    have hunion : (Finset.univ.filter fun j : Fin n ↦ s j = false) ∪
        (Finset.univ.filter fun j : Fin n ↦ s j = true) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases s j <;> simp
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, ← minusCount_def] at hsum
    omega
  rw [← Fintype.card_coe]
  have hc := Fintype.card_congr (lockSignalFiberEquiv s i hik)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_powersetCard, ← minusCount_def, hplus] at hc
  simpa using hc

/-- Column sum identity in Lemma 1(c) (`\ref{ttx}`): for any signal $s$,
$\sum_{\sigma \in \Gamma} p(s \mid \sigma) = m(N(s))$. -/
theorem lem1_symMVal_eq {n k : ℕ} (a b : ℝ) (s : Signal n) :
    ∑ σ : LockConfig n k, signalProbReal (fun _ ↦ a) (fun _ ↦ b) σ s =
      symMVal n k a b (minusCount s) := by
  have hpart : ∑ σ : LockConfig n k, signalProbReal (fun _ ↦ a) (fun _ ↦ b) σ s =
      ∑ i ∈ Finset.range (min k (minusCount s) + 1),
        ∑ σ ∈ (Finset.univ.filter fun σ : LockConfig n k ↦ falseMinuses σ s = i),
          signalProbReal (fun _ ↦ a) (fun _ ↦ b) σ s := by
    symm
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun σ _ ↦ rfl
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ⟨falseMinuses σ s, Nat.lt_succ_of_le
        ((falseMinuses_le_min σ s).trans_eq (min_comm _ _)), rfl⟩
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      exact hij (h1.symm.trans h2)
  rw [hpart, symMVal_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (min_le_left _ _)
  have hconst : ∀ σ ∈ (Finset.univ.filter fun σ : LockConfig n k ↦ falseMinuses σ s = i),
      signalProbReal (fun _ ↦ a) (fun _ ↦ b) σ s = symSignalWeight n k a b i (minusCount s) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact signalProbReal_mem_cellG a b (mem_cellG_iff.mpr ⟨hσ, rfl⟩)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_lock_falseMinuses s hik,
    nsmul_eq_mul, mul_comm]
  congr 1
  simp only [Nat.cast_mul]

/-- Prior signal probability under $\pi_*$ in terms of `symMVal`:
$p(s \mid \pi_*) = m(N(s)) / \binom{n}{k}$. -/
theorem lem1_priorSignalProb_uniform {n k : ℕ} (hk : k ≤ n) (a b : ℝ) (s : Signal n) :
    priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s =
      symMVal n k a b (minusCount s) / (n.choose k : ℝ) := by
  rw [priorSignalProb_def]
  simp_rw [uniformPrior_toReal, ← Finset.mul_sum, lem1_symMVal_eq, inv_mul_eq_div]

/-- Link between `symMVal` and `poissonBinomProb`:
$m(x) / \binom{n}{k} = g_{n,k}(x) / \binom{n}{x}$ whenever $0 \le x \le n$ and $k \le n$. -/
theorem lem1_symMVal_div_choose_eq_poissonBinom {n k x : ℕ} (hk : k ≤ n) (hx : x ≤ n)
    (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    symMVal n k a b x / (n.choose k : ℝ) =
      poissonBinomProb n k a b x / (n.choose x : ℝ) := by
  let A : Finset (Fin n) := (Finset.range x).attach.map
    ⟨fun j ↦ ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩,
      fun j₁ j₂ h ↦ by cases j₁; cases j₂; simp only [Fin.mk.injEq] at h; subst h; rfl⟩
  let s : Signal n := fun j ↦ decide (j ∉ A)
  have hs_count : minusCount s = x := by
    rw [minusCount_def]
    have hf : (Finset.univ.filter fun j : Fin n ↦ s j = false) = A := by
      ext j; simp [s]
    rw [hf, Finset.card_map, Finset.card_attach, Finset.card_range]
  have h1 := lem1_priorSignalProb_uniform hk a b s
  have h2 := prop4_signal_inter_minusCount hk a b ha hb s
  have h3 := prop1_priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b)
    (fun _ ↦ ha) (fun _ ↦ hb) s
  rw [priorSignalProb_def] at h1
  rw [symJointPMF_def] at h2
  rw [h3, h1, hs_count] at h2
  exact h2

/-- **Lemma 1(c)** (`\label{Lem1}`, `\ref{ttx}`): for any $(\gamma, s) \in G(t, x)$,
the posterior lock probability $\theta(\gamma \mid s, \pi_*)$ equals $p(t, x) / m(x)$. -/
theorem lem1_posteriorLock {n k t x : ℕ} (hk : k ≤ n) (a b : ℝ)
    {γ : LockConfig n k} {s : Signal n} (hω : (γ, s) ∈ cellG n k t x) :
    posteriorLock (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) γ s =
      symSignalWeight n k a b t x / symMVal n k a b x := by
  have hx : minusCount s = x := (mem_cellG_iff.mp hω).2
  have hch_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [posteriorLock_def, uniformPrior_toReal, signalProbReal_mem_cellG a b hω,
    lem1_priorSignalProb_uniform hk, hx, div_div_eq_mul_div, inv_mul_eq_div, div_mul_eq_mul_div,
    mul_div_cancel_right₀ _ hch_ne]

/-- Conditional probability form of Lemma 1(c) (`\ref{ttx}`). -/
theorem lem1_cond_posteriorLock {n k t x : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    {γ : LockConfig n k} {s : Signal n} (hω : (γ, s) ∈ cellG n k t x) :
    ((symJointPMF hk a b ha hb).toMeasure)[|{ω | ω.2 = s}].real {ω | ω.1 = γ} =
      symSignalWeight n k a b t x / symMVal n k a b x := by
  rw [symJointPMF_def, prop1_posteriorLock]
  exact lem1_posteriorLock hk a b hω

end Lemma1ABC

section SingleSiteSignalMarginals

/-- Single-box marginal probability $P(S_i = 0) = \frac{k}{n}(1 - a) + \frac{n - k}{n} b$
(`(\ref{P})`). -/
theorem symMarginalSignal_false {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) :
    (symJointPMF hk a b ha hb).toMeasure.real {ω | signalInd i ω = false} =
      (k : ℝ) / n * (1 - a) + ((n - k : ℕ) : ℝ) / n * b := by
  let F : Finset (LockConfig n k × Signal n) :=
    Finset.univ.filter fun ω ↦ signalInd i ω = false
  have hset : ({ω : LockConfig n k × Signal n | signalInd i ω = false}) = (F : Set _) := by
    ext ω; simp [F]
  rw [MeasureTheory.Measure.real_def, hset, symJointPMF_def, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun ω _ ↦ (jointPMF _ _ _ _ _).apply_ne_top ω)]
  have hF_split : ∑ ω ∈ F, (jointPMF (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b)
        (fun _ ↦ ha) (fun _ ↦ hb) ω).toReal =
      ∑ γ : LockConfig n k, (uniformPrior hk γ).toReal *
        ∑ s : Signal n with s i = false,
          signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s := by
    dsimp only [F]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [signalInd_apply]
    split_ifs
    · rw [jointPMF_apply, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (signalProbReal_nonneg (fun _ ↦ ha) (fun _ ↦ hb) γ s)]
    · simp
  have hinner : ∀ γ : LockConfig n k,
      (∑ s : Signal n with s i = false, signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s) =
        if γ.1 i then 1 - a else b := by
    intro γ
    let f : Fin n → Bool → ℝ := fun j sig ↦
      if j = i then (if sig = false then siteSignalWeight a b (γ.1 j) sig else 0)
      else siteSignalWeight a b (γ.1 j) sig
    have hprod : ∑ s : Signal n, (if s i = false then signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s
        else 0) = ∑ s : Signal n, ∏ j : Fin n, f j (s j) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [signalProbReal_def]
      split_ifs with hsi
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [f]
        split_ifs with hji hsi2
        · rfl
        · subst hji; exact absurd hsi hsi2
        · rfl
      · symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [f, hsi]
    rw [Finset.sum_filter, hprod, ← Fintype.prod_sum f]
    have hfac : ∀ j : Fin n,
        (∑ sig : Bool, f j sig) = if j = i then (if γ.1 i then 1 - a else b) else 1 := by
      intro j
      rw [Fintype.sum_bool]
      dsimp only [f]
      by_cases hji : j = i
      · subst hji; cases γ.1 j <;> simp
      · simp only [hji, ↓reduceIte]
        rw [add_comm]
        exact siteSignalWeight_sum_bool a b (γ.1 j)
    simp_rw [hfac, Finset.prod_ite_eq', Finset.mem_univ]
    simp
  rw [hF_split]
  simp_rw [hinner]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun γ : LockConfig n k ↦ γ.1 i)
    (fun γ ↦ (uniformPrior hk γ).toReal * if γ.1 i then 1 - a else b)
  have hs1 : (∑ γ ∈ Finset.univ.filter fun γ : LockConfig n k ↦ γ.1 i,
        (uniformPrior hk γ).toReal * if γ.1 i then 1 - a else b) =
      (∑ γ ∈ Finset.univ.filter fun γ : LockConfig n k ↦ γ.1 i,
        (uniformPrior hk γ).toReal) * (1 - a) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    simp [hγ]
  have hs2 : (∑ γ ∈ Finset.univ.filter fun γ : LockConfig n k ↦ ¬ γ.1 i,
        (uniformPrior hk γ).toReal * if γ.1 i then 1 - a else b) =
      (∑ γ ∈ Finset.univ.filter fun γ : LockConfig n k ↦ γ.1 i = false,
        (uniformPrior hk γ).toReal) * b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr (by ext γ; simp [Bool.not_eq_true]) fun γ hγ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    simp [hγ]
  have hpfalse : (∑ γ ∈ Finset.univ.filter fun γ : LockConfig n k ↦ γ.1 i = false,
      (uniformPrior hk γ).toReal) = ((n - k : ℕ) : ℝ) / n := by
    have hp := prop4_lockMarginal_false hk a b ha hb i
    rw [symJointPMF_def] at hp
    have heq : (jointPMF (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b)
          (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure.real {ω | lockInd i ω = false} =
        priorUnlocked (uniformPrior hk) i := by
      let G : Finset (LockConfig n k × Signal n) :=
        Finset.univ.filter fun ω ↦ lockInd i ω = false
      have hG : ({ω : LockConfig n k × Signal n | lockInd i ω = false}) = (G : Set _) := by
        ext ω; simp [G]
      rw [MeasureTheory.Measure.real_def, hG, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum (fun ω _ ↦ (jointPMF _ _ _ _ _).apply_ne_top ω)]
      dsimp only [G]
      rw [Finset.sum_filter, Fintype.sum_prod_type, priorUnlocked_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      by_cases hgi : γ.1 i = false
      · simp only [lockInd_apply, hgi, ↓reduceIte]
        have heq_s : ∑ s : Signal n, (jointPMF (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b)
              (fun _ ↦ ha) (fun _ ↦ hb) (γ, s)).toReal =
            ∑ s : Signal n, (uniformPrior hk γ).toReal *
              signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [jointPMF_apply, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (signalProbReal_nonneg (fun _ ↦ ha) (fun _ ↦ hb) γ s)]
        rw [heq_s, ← Finset.mul_sum, sum_signalProbReal, mul_one]
      · simp [lockInd_apply, hgi]
    rw [heq, priorUnlocked_def] at hp
    exact hp
  have hptrue : (∑ γ ∈ Finset.univ.filter fun γ : LockConfig n k ↦ γ.1 i,
      (uniformPrior hk γ).toReal) = (k : ℝ) / n := by
    have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (fun γ : LockConfig n k ↦ γ.1 i)
      (fun γ ↦ (uniformPrior hk γ).toReal)
    have hpi : ∑ γ : LockConfig n k, (uniformPrior hk γ).toReal = 1 := by
      have htsum : ∑' γ : LockConfig n k, uniformPrior hk γ = 1 := (uniformPrior hk).tsum_coe
      rw [tsum_fintype] at htsum
      rw [← ENNReal.toReal_sum (fun γ _ ↦ (uniformPrior hk).apply_ne_top γ), htsum,
        ENNReal.toReal_one]
    have hnot : (∑ γ ∈ Finset.univ.filter fun γ : LockConfig n k ↦ ¬ γ.1 i,
        (uniformPrior hk γ).toReal) = ((n - k : ℕ) : ℝ) / n := by
      convert hpfalse using 2
      ext γ; simp [Bool.not_eq_true]
    rw [hpi, hnot] at htot
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
    rw [hcast] at htot
    have hsub : (∑ γ ∈ Finset.univ.filter fun γ : LockConfig n k ↦ γ.1 i,
        (uniformPrior hk γ).toReal) = 1 - ((n : ℝ) - k) / n := by linarith
    rw [hsub]
    field_simp
    ring
  rw [← hsplit, hs1, hs2, hptrue, hpfalse]

/-- Single-box marginal probability $P(S_i = 1) = \frac{k}{n} a + \frac{n - k}{n} (1 - b)$
(`(\ref{P})`). -/
theorem symMarginalSignal_true {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) :
    (symJointPMF hk a b ha hb).toMeasure.real {ω | signalInd i ω = true} =
      (k : ℝ) / n * a + ((n - k : ℕ) : ℝ) / n * (1 - b) := by
  let μ := (symJointPMF hk a b ha hb).toMeasure
  have hcompl : ({ω : LockConfig n k × Signal n | signalInd i ω = true}ᶜ) =
      {ω | signalInd i ω = false} := by ext ω; simp [Bool.not_eq_true]
  have hc := MeasureTheory.measureReal_compl (μ := μ)
    (MeasurableSet.of_discrete :
      MeasurableSet {ω : LockConfig n k × Signal n | signalInd i ω = true})
  rw [hcompl] at hc
  have huniv : μ.real Set.univ = 1 := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
  have hfalse := symMarginalSignal_false hk a b ha hb i
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hsub : μ.real {ω | signalInd i ω = true} =
      1 - ((k : ℝ) / n * (1 - a) + ((n - k : ℕ) : ℝ) / n * b) := by linarith
  rw [hsub, hcast]
  field_simp
  ring

end SingleSiteSignalMarginals

end Papers.arxiv_2307_01810
