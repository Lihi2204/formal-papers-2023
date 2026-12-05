module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03708.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Automaton Trimming, SCC Decomposition, and `{0, 1}`-Matrix Semigroup Machinery

Reusable finite-automaton structural lemmas supporting both Theorem 2 (`AmbiguityPNFA`) and
Theorem 3 (`AmbiguityFNFA`):

- Trimming an NFA to useful (reachable and co-reachable) states while preserving accepted
  language, accepting run counts, PNFA/FNFA status, and state count bound.
- Ambiguity obstructions on trimmed NFAs: PNFA no-double-loop lemma (`pathCount M q q w ≤ 1`)
  and FNFA no-IDA lemma.
- Full-alphabet SCC decomposition, topological ordering, unambiguity inside every SCC, and
  `{0, 1}`-matrix homomorphism `sccMatrix`.
- Finite-monoid idempotent power lemma, `{0, 1}`-idempotent rank factorization `E = A * B`
  with `E.rank = Fintype.card R` and `B * A = 1`, and the permutation-matrix theorem for
  invertible `{0, 1}`-matrices whose positive powers remain `{0, 1}`-valued.
-/

public section

namespace Papers.arxiv_2301_03708

/-! ## 1. NFA Trimming -/

/-- A state `s` of an NFA `M` is *useful* if it is reachable from `M.start` and co-reachable
to `M.accept`. -/
def IsUsefulState {α σ : Type*} (M : NFA α σ) (s : σ) : Prop :=
  (∃ u : List α, s ∈ M.evalFrom M.start u) ∧
    (∃ v : List α, ∃ t ∈ M.accept, t ∈ M.evalFrom {s} v)

theorem isUsefulState_iff {α σ : Type*} {M : NFA α σ} {s : σ} :
    IsUsefulState M s ↔
      (∃ u : List α, s ∈ M.evalFrom M.start u) ∧
        (∃ v : List α, ∃ t ∈ M.accept, t ∈ M.evalFrom {s} v) :=
  Iff.rfl

/-- An NFA is *trimmed* if every state is useful. -/
def IsTrimmed {α σ : Type*} (M : NFA α σ) : Prop :=
  ∀ s : σ, IsUsefulState M s

theorem isTrimmed_iff {α σ : Type*} {M : NFA α σ} :
    IsTrimmed M ↔ ∀ s : σ, IsUsefulState M s :=
  Iff.rfl

/-- Restrict an NFA `M` to its useful states. -/
def trimNFA {α σ : Type*} (M : NFA α σ) : NFA α {s : σ // IsUsefulState M s} where
  step s a := {t | t.1 ∈ M.step s.1 a}
  start := {s | s.1 ∈ M.start}
  accept := {s | s.1 ∈ M.accept}

/-- Project a path in `trimNFA M` down to a path in `M`. -/
private def trimPathToPath {α σ : Type*} {M : NFA α σ}
    {s t : {s : σ // IsUsefulState M s}} {w : List α} :
    (trimNFA M).Path s t w → M.Path s.1 t.1 w
  | NFA.Path.nil _ => NFA.Path.nil s.1
  | NFA.Path.cons _ _ _ a x h p => NFA.Path.cons _ s.1 t.1 a x h (trimPathToPath p)

/-- Lift a path in `M` between useful endpoints to `trimNFA M`. -/
private def pathToTrimPath {α σ : Type*} {M : NFA α σ} :
    ∀ {s t : σ} {w : List α}, M.Path s t w →
      (hs : IsUsefulState M s) → (ht : IsUsefulState M t) →
      (trimNFA M).Path ⟨s, hs⟩ ⟨t, ht⟩ w
  | _, _, _, NFA.Path.nil s, hs, _ => NFA.Path.nil (Subtype.mk s hs)
  | _, _, _, NFA.Path.cons s' s t a x h p', hs, ht =>
    have hs' : IsUsefulState M s' := by
      refine ⟨?_, ?_⟩
      · obtain ⟨u, hu⟩ := hs.1
        refine ⟨u ++ [a], ?_⟩
        rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
        exact ⟨s, hu, h⟩
      · obtain ⟨v, f, hf, hfv⟩ := ht.2
        refine ⟨x ++ v, f, hf, ?_⟩
        rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
        exact ⟨t, NFA.mem_evalFrom_iff_nonempty_path.mpr ⟨p'⟩, hfv⟩
    NFA.Path.cons (Subtype.mk s' hs') (Subtype.mk s hs) (Subtype.mk t ht) a x h
      (pathToTrimPath p' hs' ht)

private theorem trimPathToPath_pathToTrimPath {α σ : Type*} {M : NFA α σ}
    {s t : σ} {w : List α} (p : M.Path s t w)
    (hs : IsUsefulState M s) (ht : IsUsefulState M t) :
    trimPathToPath (pathToTrimPath p hs ht) = p := by
  induction p with
  | nil _ => rfl
  | cons s' s t a x h p' ih =>
    simp only [pathToTrimPath, trimPathToPath]
    exact congrArg (NFA.Path.cons s' s t a x h) (ih _ ht)

private theorem trimPathToPath_injective {α σ : Type*} {M : NFA α σ}
    {s t : {s : σ // IsUsefulState M s}} {w : List α} :
    Function.Injective (trimPathToPath (M := M) (s := s) (t := t) (w := w)) := by
  intro p₁ p₂
  induction p₁ with
  | nil _ =>
    cases p₂ with
    | nil _ => intro _; rfl
  | cons s₁ s t a x h₁ p₁' ih =>
    cases p₂ with
    | cons s₂ _ _ _ _ h₂ p₂' =>
      intro heq
      simp only [trimPathToPath] at heq
      injection heq with hs _ _ _ _ hp
      have hs' : s₁ = s₂ := Subtype.ext hs
      subst hs'
      have hp' : trimPathToPath p₁' = trimPathToPath p₂' := eq_of_heq hp
      rw [ih hp']

theorem trimNFA_isTrimmed {α σ : Type*} (M : NFA α σ) : IsTrimmed (trimNFA M) := by
  rw [isTrimmed_iff]
  intro s
  obtain ⟨⟨u, hu⟩, ⟨v, f, hf, hfv⟩⟩ := s.2
  rw [NFA.mem_evalFrom_iff_exists] at hu
  obtain ⟨i, hi, his⟩ := hu
  obtain ⟨p₁⟩ := NFA.mem_evalFrom_iff_nonempty_path.mp his
  obtain ⟨p₂⟩ := NFA.mem_evalFrom_iff_nonempty_path.mp hfv
  have hi_use : IsUsefulState M i :=
    ⟨⟨[], by simpa using hi⟩, ⟨u ++ v, f, hf, by
      rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
      exact ⟨s.1, his, hfv⟩⟩⟩
  have hf_use : IsUsefulState M f :=
    ⟨⟨u ++ v, by
      rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
      exact ⟨s.1, by rw [NFA.mem_evalFrom_iff_exists]; exact ⟨i, hi, his⟩, hfv⟩⟩,
     ⟨[], f, hf, by simp⟩⟩
  have h1 := pathToTrimPath p₁ hi_use s.2
  have h2 := pathToTrimPath p₂ s.2 hf_use
  rw [isUsefulState_iff]
  refine ⟨⟨u, ?_⟩, ⟨v, ⟨f, hf_use⟩, hf, ?_⟩⟩
  · rw [NFA.mem_evalFrom_iff_exists]
    exact ⟨⟨i, hi_use⟩, hi, NFA.mem_evalFrom_iff_nonempty_path.mpr ⟨h1⟩⟩
  · exact NFA.mem_evalFrom_iff_nonempty_path.mpr ⟨h2⟩

theorem trimNFA_acceptingRunCount {α σ : Type*} (M : NFA α σ) (w : List α) :
    acceptingRunCount (trimNFA M) w = acceptingRunCount M w := by
  refine acceptingRunCount_congr_of_equiv ?_
  refine
    { toFun := fun ⟨⟨s, hs⟩, ⟨t, ht⟩, p⟩ => ⟨⟨s.1, hs⟩, ⟨t.1, ht⟩, trimPathToPath p⟩
      invFun := fun ⟨⟨s, hs⟩, ⟨t, ht⟩, p⟩ =>
        let hs_use : IsUsefulState M s :=
          ⟨⟨[], by simpa using hs⟩, ⟨w, t, ht, NFA.mem_evalFrom_iff_nonempty_path.mpr ⟨p⟩⟩⟩
        let ht_use : IsUsefulState M t :=
          ⟨⟨w, by
            rw [NFA.mem_evalFrom_iff_exists]
            exact ⟨s, hs, NFA.mem_evalFrom_iff_nonempty_path.mpr ⟨p⟩⟩⟩,
           ⟨[], t, ht, by simp⟩⟩
        ⟨⟨⟨s, hs_use⟩, hs⟩, ⟨⟨t, ht_use⟩, ht⟩, pathToTrimPath p hs_use ht_use⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨⟨s, _⟩, hs⟩, ⟨⟨t, _⟩, ht⟩, p⟩
    refine Sigma.ext (Subtype.ext (Subtype.ext rfl)) (heq_of_eq ?_)
    refine Sigma.ext (Subtype.ext (Subtype.ext rfl)) (heq_of_eq ?_)
    apply trimPathToPath_injective
    exact trimPathToPath_pathToTrimPath (trimPathToPath p) _ _
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩, p⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact trimPathToPath_pathToTrimPath p _ _

theorem trimNFA_accepts {α σ : Type*} (M : NFA α σ) : (trimNFA M).accepts = M.accepts := by
  ext w
  rw [NFA.accepts_iff_exists_path, NFA.accepts_iff_exists_path]
  constructor
  · rintro ⟨s, hs, t, ht, ⟨p⟩⟩
    exact ⟨s.1, hs, t.1, ht, ⟨trimPathToPath p⟩⟩
  · rintro ⟨s, hs, t, ht, ⟨p⟩⟩
    have hs_use : IsUsefulState M s :=
      ⟨⟨[], by simpa using hs⟩, ⟨w, t, ht, NFA.mem_evalFrom_iff_nonempty_path.mpr ⟨p⟩⟩⟩
    have ht_use : IsUsefulState M t :=
      ⟨⟨w, by
        rw [NFA.mem_evalFrom_iff_exists]
        exact ⟨s, hs, NFA.mem_evalFrom_iff_nonempty_path.mpr ⟨p⟩⟩⟩,
       ⟨[], t, ht, by simp⟩⟩
    exact ⟨⟨s, hs_use⟩, hs, ⟨t, ht_use⟩, ht, ⟨pathToTrimPath p hs_use ht_use⟩⟩

theorem trimNFA_isPNFA {α σ : Type*} {M : NFA α σ} (h : IsPNFA M) : IsPNFA (trimNFA M) := by
  rw [isPNFA_iff] at h ⊢
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun w => by rw [trimNFA_acceptingRunCount]; exact hp w⟩

theorem trimNFA_isFNFA {α σ : Type*} {M : NFA α σ} (h : IsFNFA M) : IsFNFA (trimNFA M) := by
  rw [isFNFA_iff] at h ⊢
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun w => by rw [trimNFA_acceptingRunCount]; exact hd w⟩

theorem trimNFA_card_le {α σ : Type*} [Fintype σ] (M : NFA α σ)
    [Fintype {s : σ // IsUsefulState M s}] :
    Fintype.card {s : σ // IsUsefulState M s} ≤ Fintype.card σ :=
  Fintype.card_subtype_le _

/-! ## 2. Ambiguity Obstructions on Trimmed NFAs -/

/-- Elementary bound: `r * r + 1 ≤ 2 ^ r` for all `r ≥ 5`. -/
private theorem sq_add_one_le_two_pow {r : ℕ} (hr : 5 ≤ r) : r * r + 1 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 2 * n + 1 ≤ n * n + 1 := by nlinarith
    calc (n + 1) * (n + 1) + 1 = (n * n + 1) + (2 * n + 1) := by ring
      _ ≤ (n * n + 1) + (n * n + 1) := Nat.add_le_add_left h1 _
      _ = 2 * (n * n + 1) := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]

/-- For any `A, d : ℕ`, there exists `k : ℕ` with `A * (k + 1) ^ d < 2 ^ k`. -/
private theorem exists_mul_pow_lt_two_pow (A d : ℕ) : ∃ k : ℕ, A * (k + 1) ^ d < 2 ^ k := by
  let r := max (max (A + 1) (d + 1)) 5
  have hrA : A + 1 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hrd : d + 1 ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have hr5 : 5 ≤ r := le_max_right _ _
  refine ⟨(d + 1) * r, ?_⟩
  have h1 : A < 2 ^ r := lt_of_lt_of_le (by omega) (le_of_lt Nat.lt_two_pow_self)
  have h2 : (d + 1) * r + 1 ≤ 2 ^ r :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right r hrd) 1) (sq_add_one_le_two_pow hr5)
  calc A * ((d + 1) * r + 1) ^ d
      < 2 ^ r * ((d + 1) * r + 1) ^ d := by
        exact Nat.mul_lt_mul_of_pos_right h1 (Nat.pos_of_ne_zero (by positivity))
    _ ≤ 2 ^ r * (2 ^ r) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 d)
    _ = 2 ^ ((d + 1) * r) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring

/-- Repeating a word `k` times (`w ^ k`). -/
def repeatWord {α : Type*} (k : ℕ) (w : List α) : List α :=
  (List.replicate k w).flatten

@[simp]
theorem repeatWord_zero {α : Type*} (w : List α) : repeatWord 0 w = [] := by
  rfl

@[simp]
theorem repeatWord_one {α : Type*} (w : List α) : repeatWord 1 w = w := by
  simp [repeatWord]

theorem repeatWord_succ {α : Type*} (k : ℕ) (w : List α) :
    repeatWord (k + 1) w = w ++ repeatWord k w := by
  simp [repeatWord, List.replicate_succ]

theorem repeatWord_succ' {α : Type*} (k : ℕ) (w : List α) :
    repeatWord (k + 1) w = repeatWord k w ++ w := by
  simp [repeatWord, List.replicate_succ']

theorem repeatWord_add {α : Type*} (m n : ℕ) (w : List α) :
    repeatWord (m + n) w = repeatWord m w ++ repeatWord n w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, repeatWord_succ, repeatWord_succ, ih, List.append_assoc]

theorem repeatWord_length {α : Type*} (k : ℕ) (w : List α) :
    (repeatWord k w).length = k * w.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih =>
    rw [repeatWord_succ, List.length_append, ih]
    ring

private theorem pow_le_pathCount_repeatWord {α σ : Type*} [Finite σ]
    (M : NFA α σ) (q : σ) (w : List α) (k : ℕ) :
    (pathCount M q q w) ^ k ≤ pathCount M q q (repeatWord k w) := by
  classical
  induction k with
  | zero =>
    simp [repeatWord_zero, pathCount_nil]
  | succ k ih =>
    rw [repeatWord_succ, pow_succ']
    exact le_trans (Nat.mul_le_mul_left _ ih) (pathCount_mul_le_append M q q q w (repeatWord k w))

private theorem eval_poly_le_mul_pow (p : Polynomial ℕ) (a b : ℕ) :
    ∃ A d : ℕ, ∀ k : ℕ, p.eval (a + k * b) ≤ A * (k + 1) ^ d := by
  let c := max (a + 1) (b + 1)
  let d := p.natDegree
  let S := (Finset.range (d + 1)).sum fun i => p.coeff i * c ^ i
  refine ⟨S, d, fun k => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have hle : ∀ i ∈ Finset.range (d + 1),
      p.coeff i * (a + k * b) ^ i ≤ (p.coeff i * c ^ i) * (k + 1) ^ d := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlin : a + k * b ≤ c * (k + 1) := by
      have ha : a ≤ c := le_trans (Nat.le_succ a) (le_max_left _ _)
      have hb : b ≤ c := le_trans (Nat.le_succ b) (le_max_right _ _)
      calc a + k * b ≤ c + k * c := Nat.add_le_add ha (Nat.mul_le_mul_left k hb)
        _ = c * (k + 1) := by ring
    calc p.coeff i * (a + k * b) ^ i
        ≤ p.coeff i * (c * (k + 1)) ^ i :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin i)
      _ = (p.coeff i * c ^ i) * (k + 1) ^ i := by rw [mul_pow]; ring
      _ ≤ (p.coeff i * c ^ i) * (k + 1) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos k) hid)
  calc ∑ i ∈ Finset.range (d + 1), p.coeff i * (a + k * b) ^ i
      ≤ ∑ i ∈ Finset.range (d + 1), (p.coeff i * c ^ i) * (k + 1) ^ d :=
        Finset.sum_le_sum hle
    _ = S * (k + 1) ^ d := by rw [← Finset.sum_mul]

/-- **PNFA No-Double-Loop Lemma**: in a trimmed PNFA, no state `q` has two distinct loops on the
same word `w`. -/
theorem pathCount_self_le_one_of_isPNFA {α σ : Type*} [Finite σ]
    {M : NFA α σ} (htrim : IsTrimmed M) (hpnfa : IsPNFA M) (q : σ) (w : List α) :
    pathCount M q q w ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ pathCount M q q w := by omega
  obtain ⟨⟨u, hu⟩, ⟨v, t, ht, htv⟩⟩ := isUsefulState_iff.mp ((isTrimmed_iff.mp htrim) q)
  rw [NFA.mem_evalFrom_iff_exists] at hu
  obtain ⟨s, hs, hsq⟩ := hu
  have hsu : 1 ≤ pathCount M s q u := (pathCount_pos_iff_mem_evalFrom M s q u).mpr hsq
  have hqt : 1 ≤ pathCount M q t v := (pathCount_pos_iff_mem_evalFrom M q t v).mpr htv
  obtain ⟨p, hp⟩ := isPNFA_iff.mp hpnfa
  obtain ⟨A, d, hAd⟩ := eval_poly_le_mul_pow p (u.length + v.length) w.length
  obtain ⟨k, hk⟩ := exists_mul_pow_lt_two_pow A d
  let z := u ++ repeatWord k w ++ v
  have hrun : 2 ^ k ≤ acceptingRunCount M z := by
    have hpow : 2 ^ k ≤ pathCount M q q (repeatWord k w) :=
      le_trans (Nat.pow_le_pow_left h2 k) (pow_le_pathCount_repeatWord M q w k)
    calc 2 ^ k ≤ pathCount M q q (repeatWord k w) := hpow
      _ = 1 * pathCount M q q (repeatWord k w) * 1 := by ring
      _ ≤ pathCount M s q u * pathCount M q q (repeatWord k w) * pathCount M q t v :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hsu) hqt
      _ ≤ pathCount M s q (u ++ repeatWord k w) * pathCount M q t v :=
          Nat.mul_le_mul_right _ (pathCount_mul_le_append M s q q u (repeatWord k w))
      _ ≤ pathCount M s t z := pathCount_mul_le_append M s q t (u ++ repeatWord k w) v
      _ ≤ acceptingRunCount M z := pathCount_le_acceptingRunCount M hs ht z
  have hlen : z.length = (u.length + v.length) + k * w.length := by
    simp only [z, List.length_append, repeatWord_length]
    ring
  have hupper : acceptingRunCount M z ≤ A * (k + 1) ^ d := by
    calc acceptingRunCount M z ≤ p.eval z.length := hp z
      _ = p.eval ((u.length + v.length) + k * w.length) := by rw [hlen]
      _ ≤ A * (k + 1) ^ d := hAd k
  omega

/-- **FNFA No-IDA Lemma**: in a trimmed FNFA, there do not exist distinct states `p ≠ q` and a
word `w` with `p →^w p`, `p →^w q`, and `q →^w q`. -/
theorem not_ida_of_isFNFA {α σ : Type*} [Finite σ]
    {M : NFA α σ} (htrim : IsTrimmed M) (hfnfa : IsFNFA M)
    {p q : σ} (hne : p ≠ q) {w : List α}
    (hpp : 1 ≤ pathCount M p p w) (hpq : 1 ≤ pathCount M p q w)
    (hqq : 1 ≤ pathCount M q q w) : False := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨⟨u, hu⟩, _⟩ := isUsefulState_iff.mp ((isTrimmed_iff.mp htrim) p)
  obtain ⟨_, ⟨v, t, ht, htv⟩⟩ := isUsefulState_iff.mp ((isTrimmed_iff.mp htrim) q)
  rw [NFA.mem_evalFrom_iff_exists] at hu
  obtain ⟨s, hs, hsp⟩ := hu
  have hsu : 1 ≤ pathCount M s p u := (pathCount_pos_iff_mem_evalFrom M s p u).mpr hsp
  have hqt : 1 ≤ pathCount M q t v := (pathCount_pos_iff_mem_evalFrom M q t v).mpr htv
  obtain ⟨d, hd⟩ := isFNFA_iff.mp hfnfa
  have hpp_rep : ∀ k : ℕ, 1 ≤ pathCount M p p (repeatWord k w) := fun k => by
    calc 1 = 1 ^ k := (one_pow k).symm
      _ ≤ (pathCount M p p w) ^ k := Nat.pow_le_pow_left hpp k
      _ ≤ pathCount M p p (repeatWord k w) := pow_le_pathCount_repeatWord M p w k
  have hpq_rep : ∀ k : ℕ, k ≤ pathCount M p q (repeatWord k w) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [repeatWord_succ', pathCount_append]
      have hpair :
          pathCount M p p (repeatWord k w) * pathCount M p q w +
            pathCount M p q (repeatWord k w) * pathCount M q q w ≤
          ∑ r : σ, pathCount M p r (repeatWord k w) * pathCount M r q w := by
        have hsub : ({p, q} : Finset σ) ⊆ Finset.univ := Finset.subset_univ _
        calc pathCount M p p (repeatWord k w) * pathCount M p q w +
              pathCount M p q (repeatWord k w) * pathCount M q q w
            = ∑ r ∈ ({p, q} : Finset σ),
                pathCount M p r (repeatWord k w) * pathCount M r q w := by
              rw [Finset.sum_pair hne]
          _ ≤ ∑ r : σ, pathCount M p r (repeatWord k w) * pathCount M r q w :=
              Finset.sum_le_sum_of_subset hsub
      have h1 : 1 ≤ pathCount M p p (repeatWord k w) * pathCount M p q w :=
        Nat.mul_pos (hpp_rep k) hpq
      have h2 : k ≤ pathCount M p q (repeatWord k w) * pathCount M q q w := by
        simpa using Nat.mul_le_mul ih hqq
      omega
  let z := u ++ repeatWord (d + 1) w ++ v
  have hrun : d + 1 ≤ acceptingRunCount M z := by
    calc d + 1 ≤ pathCount M p q (repeatWord (d + 1) w) := hpq_rep (d + 1)
      _ = 1 * pathCount M p q (repeatWord (d + 1) w) * 1 := by ring
      _ ≤ pathCount M s p u * pathCount M p q (repeatWord (d + 1) w) * pathCount M q t v :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hsu) hqt
      _ ≤ pathCount M s q (u ++ repeatWord (d + 1) w) * pathCount M q t v :=
          Nat.mul_le_mul_right _ (pathCount_mul_le_append M s p q u (repeatWord (d + 1) w))
      _ ≤ pathCount M s t z := pathCount_mul_le_append M s q t (u ++ repeatWord (d + 1) w) v
      _ ≤ acceptingRunCount M z := pathCount_le_acceptingRunCount M hs ht z
  have hle := hd z
  omega

/-! ## 3. Full-Alphabet SCC Decomposition and `{0, 1}`-Matrix Homomorphism -/

/-- State `q` is reachable from `p` in `M` via some finite word. -/
def CanReach {α σ : Type*} (M : NFA α σ) (p q : σ) : Prop :=
  ∃ w : List α, 1 ≤ pathCount M p q w

theorem canReach_iff {α σ : Type*} {M : NFA α σ} {p q : σ} :
    CanReach M p q ↔ ∃ w : List α, 1 ≤ pathCount M p q w :=
  Iff.rfl

theorem canReach_refl {α σ : Type*} (M : NFA α σ) (p : σ) : CanReach M p p := by
  classical
  exact ⟨[], by simp [pathCount_nil]⟩

theorem canReach_trans {α σ : Type*} [Finite σ] {M : NFA α σ} {p q r : σ}
    (h1 : CanReach M p q) (h2 : CanReach M q r) : CanReach M p r := by
  obtain ⟨w₁, hw₁⟩ := h1
  obtain ⟨w₂, hw₂⟩ := h2
  exact ⟨w₁ ++ w₂, le_trans (Nat.mul_pos hw₁ hw₂) (pathCount_mul_le_append M p q r w₁ w₂)⟩

/-- Two states belong to the same strongly connected component (SCC) of `M`. -/
def SameSCC {α σ : Type*} (M : NFA α σ) (p q : σ) : Prop :=
  CanReach M p q ∧ CanReach M q p

theorem sameSCC_iff {α σ : Type*} {M : NFA α σ} {p q : σ} :
    SameSCC M p q ↔ CanReach M p q ∧ CanReach M q p :=
  Iff.rfl

/-- Setoid partitioning states of `M` into strongly connected components. -/
def sccSetoid {α σ : Type*} [Finite σ] (M : NFA α σ) : Setoid σ where
  r := SameSCC M
  iseqv :=
    { refl := fun p => ⟨canReach_refl M p, canReach_refl M p⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h1 h2 => ⟨canReach_trans h1.1 h2.1, canReach_trans h2.2 h1.2⟩ }

/-- The type of strongly connected components of `M`. -/
def SCC {α σ : Type*} [Finite σ] (M : NFA α σ) : Type _ :=
  Quotient (sccSetoid M)

instance instFiniteSCC {α σ : Type*} [Finite σ] (M : NFA α σ) : Finite (SCC M) :=
  Quotient.finite (sccSetoid M)

/-- The canonical projection from states to their SCC. -/
def sccOf {α σ : Type*} [Finite σ] (M : NFA α σ) (s : σ) : SCC M :=
  Quotient.mk (sccSetoid M) s

theorem sccOf_eq_iff {α σ : Type*} [Finite σ] {M : NFA α σ} {p q : σ} :
    sccOf M p = sccOf M q ↔ SameSCC M p q :=
  Quotient.eq (r := sccSetoid M)

/-- The states lying in a given SCC `C`. -/
abbrev sccStates {α σ : Type*} [Finite σ] (M : NFA α σ) (C : SCC M) : Type _ :=
  {s : σ // sccOf M s = C}

/-- **SCC Unambiguity Lemma**: if every state has at most one loop on any word, then any two
states in the same SCC have at most one path between them on any word. -/
theorem scc_pathCount_le_one {α σ : Type*} [Finite σ] {M : NFA α σ}
    (hloop : ∀ s w, pathCount M s s w ≤ 1)
    {p q : σ} (hscc : SameSCC M p q) (w : List α) :
    pathCount M p q w ≤ 1 := by
  obtain ⟨v, hv⟩ := hscc.2
  have hmul : pathCount M p q w * pathCount M q p v ≤ pathCount M p p (w ++ v) :=
    pathCount_mul_le_append M p q p w v
  have h1 := hloop p (w ++ v)
  have hge : pathCount M p q w ≤ pathCount M p q w * pathCount M q p v :=
    Nat.le_mul_of_pos_right _ hv
  omega

/-- **SCC Convexity Lemma**: any path between two states in the same SCC visits only states in
that SCC. -/
theorem scc_convex {α σ : Type*} [Finite σ] {M : NFA α σ}
    {p r q : σ} {w₁ w₂ : List α}
    (hscc : SameSCC M p q) (h1 : 1 ≤ pathCount M p r w₁) (h2 : 1 ≤ pathCount M r q w₂) :
    SameSCC M p r :=
  ⟨⟨w₁, h1⟩, canReach_trans ⟨w₂, h2⟩ hscc.2⟩

/-- The `ℚ`-valued transition count matrix restricted to an SCC `C`. -/
noncomputable def sccMatrix {α σ : Type*} [Finite σ] (M : NFA α σ) (C : SCC M)
    (w : List α) : Matrix (sccStates M C) (sccStates M C) ℚ :=
  Matrix.of fun p q => (pathCount M p.1 q.1 w : ℚ)

theorem sccMatrix_apply {α σ : Type*} [Finite σ] (M : NFA α σ) (C : SCC M)
    (w : List α) (p q : sccStates M C) :
    sccMatrix M C w p q = (pathCount M p.1 q.1 w : ℚ) := by
  rfl

theorem sccMatrix_zero_or_one {α σ : Type*} [Finite σ] {M : NFA α σ}
    (hloop : ∀ s w, pathCount M s s w ≤ 1) (C : SCC M) (w : List α)
    (p q : sccStates M C) :
    sccMatrix M C w p q = 0 ∨ sccMatrix M C w p q = 1 := by
  have hscc : SameSCC M p.1 q.1 := sccOf_eq_iff.mp (p.2.trans q.2.symm)
  have hle := scc_pathCount_le_one hloop hscc w
  rw [sccMatrix_apply]
  have hcases : pathCount M p.1 q.1 w = 0 ∨ pathCount M p.1 q.1 w = 1 := by omega
  rcases hcases with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

theorem sccMatrix_append {α σ : Type*} [Finite σ] (M : NFA α σ) (C : SCC M)
    [Fintype (sccStates M C)] (x y : List α) :
    sccMatrix M C (x ++ y) = sccMatrix M C x * sccMatrix M C y := by
  classical
  have := Fintype.ofFinite σ
  ext p q
  rw [sccMatrix_apply, pathCount_append, Matrix.mul_apply]
  simp only [sccMatrix_apply, Nat.cast_sum, Nat.cast_mul]
  rw [← Finset.sum_subtype (Finset.univ.filter fun r : σ => sccOf M r = C)
    (fun _ => by simp)
    (fun r => (pathCount M p.1 r x : ℚ) * (pathCount M r q.1 y : ℚ))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : sccOf M r = C
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    by_cases h1 : pathCount M p.1 r x = 0
    · simp [h1]
    · by_cases h2 : pathCount M r q.1 y = 0
      · simp [h2]
      · exfalso
        have hscc : SameSCC M p.1 q.1 := sccOf_eq_iff.mp (p.2.trans q.2.symm)
        have hpr : SameSCC M p.1 r :=
          scc_convex hscc (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h2)
        exact hr ((sccOf_eq_iff.mpr hpr).symm.trans p.2)

theorem sccMatrix_eq_zero_iff {α σ : Type*} [Finite σ] {M : NFA α σ} {C : SCC M} {w : List α} :
    sccMatrix M C w = 0 ↔ ∀ p q : sccStates M C, pathCount M p.1 q.1 w = 0 := by
  constructor
  · intro h p q
    have h0 : sccMatrix M C w p q = 0 := by rw [h]; rfl
    rw [sccMatrix_apply] at h0
    exact Nat.cast_eq_zero.mp h0
  · intro h
    ext p q
    simp [sccMatrix_apply, h p q]

/-- Strict reachability order on SCCs: `C₁ ≺ C₂` iff some state in `C₁` reaches some state in
`C₂` and `C₁ ≠ C₂`. -/
def SCCLt {α σ : Type*} [Finite σ] (M : NFA α σ) (C₁ C₂ : SCC M) : Prop :=
  C₁ ≠ C₂ ∧ ∃ p : sccStates M C₁, ∃ q : sccStates M C₂, CanReach M p.1 q.1

theorem sccLt_of_path {α σ : Type*} [Finite σ] {M : NFA α σ} {p q : σ} {w : List α}
    (hpq : 1 ≤ pathCount M p q w) (hne : sccOf M p ≠ sccOf M q) :
    SCCLt M (sccOf M p) (sccOf M q) :=
  ⟨hne, ⟨p, rfl⟩, ⟨q, rfl⟩, ⟨w, hpq⟩⟩

theorem sccLt_irrefl {α σ : Type*} [Finite σ] (M : NFA α σ) (C : SCC M) :
    ¬ SCCLt M C C :=
  fun h => h.1 rfl

theorem sccLt_trans {α σ : Type*} [Finite σ] {M : NFA α σ} {C₁ C₂ C₃ : SCC M}
    (h12 : SCCLt M C₁ C₂) (h23 : SCCLt M C₂ C₃) : SCCLt M C₁ C₃ := by
  obtain ⟨hne12, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, hr12⟩ := h12
  obtain ⟨_, ⟨q₂, hq₂⟩, ⟨q₃, hq₃⟩, hr23⟩ := h23
  have hs2 : CanReach M p₂ q₂ := (sccOf_eq_iff.mp (hp₂.trans hq₂.symm)).1
  have hr13 : CanReach M p₁ q₃ := canReach_trans hr12 (canReach_trans hs2 hr23)
  refine ⟨?_, ⟨p₁, hp₁⟩, ⟨q₃, hq₃⟩, hr13⟩
  intro heq
  subst heq
  have hs31 : CanReach M q₃ p₁ := (sccOf_eq_iff.mp (hq₃.trans hp₁.symm)).1
  have hr21 : CanReach M p₂ p₁ := canReach_trans hs2 (canReach_trans hr23 hs31)
  have hsame : SameSCC M p₁ p₂ := ⟨hr12, hr21⟩
  exact hne12 (hp₁.symm.trans ((sccOf_eq_iff.mpr hsame).trans hp₂))

/-- Any finite strict partial order on a `Finset` admits a topological list ordering. -/
private theorem exists_topo_list {ι : Type*}
    (lt : ι → ι → Prop) (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z) :
    ∀ S : Finset ι, ∃ L : List ι, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
      ∀ i j (hi : i < L.length) (hj : j < L.length), lt L[i] L[j] → i < j := by
  classical
  intro S
  induction hn : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hn
    subst hS
    exact ⟨[], List.nodup_nil, by simp, fun i j hi => by simp at hi⟩
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hmin : ∃ m ∈ S, ∀ y ∈ S, ¬ lt y m := by
      by_contra hno
      push Not at hno
      have hstep : ∀ x ∈ S, ∃ y ∈ S, lt y x := hno
      obtain ⟨x₀, hx₀⟩ := hne
      let f : ℕ → {x : ι // x ∈ S} := fun k =>
        Nat.rec ⟨x₀, hx₀⟩ (fun _ cur =>
          let h := hstep cur.1 cur.2
          ⟨Classical.choose h, (Classical.choose_spec h).1⟩) k
      have hf_lt : ∀ k : ℕ, lt (f (k + 1)).1 (f k).1 := fun k =>
        (Classical.choose_spec (hstep (f k).1 (f k).2)).2
      have hf_lt_of : ∀ a b : ℕ, a < b → lt (f b).1 (f a).1 := by
        intro a b hab
        induction b with
        | zero => omega
        | succ b ihb =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
          · exact htrans _ _ _ (hf_lt b) (ihb hlt)
          · exact hf_lt a
      obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact hirr _ (congrArg Subtype.val heq ▸ hf_lt_of a b hlt)
      · exact hirr _ (congrArg Subtype.val heq.symm ▸ hf_lt_of b a hlt)
    obtain ⟨m, hmS, hmMin⟩ := hmin
    have hcard : (S.erase m).card = n := by
      rw [Finset.card_erase_of_mem hmS, hn]
      omega
    obtain ⟨L, hnodup, hmem, hord⟩ := ih (S.erase m) hcard
    have hmNotL : m ∉ L := by
      rw [hmem]
      exact Finset.notMem_erase m S
    refine ⟨m :: L, List.nodup_cons.mpr ⟨hmNotL, hnodup⟩, ?_, ?_⟩
    · intro x
      rw [List.mem_cons, hmem, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hx⟩)
        · exact hmS
        · exact hx
      · intro hx
        by_cases hxm : x = m
        · exact Or.inl hxm
        · exact Or.inr ⟨hxm, hx⟩
    · intro i j hi hj hlt
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd hlt (hirr _)
        | succ j' => exact Nat.zero_lt_succ j'
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < L.length := Nat.lt_of_succ_lt_succ hi
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlt
          have hiL : L[i']'hi' ∈ S := by
            have := (hmem (L[i']'hi')).mp (List.getElem_mem hi')
            exact (Finset.mem_erase.mp this).2
          exact absurd hlt (hmMin _ hiL)
        | succ j' =>
          simp only [List.getElem_cons_succ] at hlt
          exact Nat.succ_lt_succ (hord i' j' (Nat.lt_of_succ_lt_succ hi)
            (Nat.lt_of_succ_lt_succ hj) hlt)

/-- Every finite NFA admits a topological ordering of its SCCs. -/
theorem exists_scc_topo_order {α σ : Type*} [Finite σ] (M : NFA α σ) :
    ∃ L : List (SCC M), L.Nodup ∧ (∀ C : SCC M, C ∈ L) ∧
      ∀ i j (hi : i < L.length) (hj : j < L.length), SCCLt M L[i] L[j] → i < j := by
  classical
  have := Fintype.ofFinite (SCC M)
  obtain ⟨L, hnd, hmem, hord⟩ :=
    exists_topo_list (SCCLt M) (sccLt_irrefl M) (fun _ _ _ => sccLt_trans) Finset.univ
  exact ⟨L, hnd, fun C => (hmem C).mpr (Finset.mem_univ C), hord⟩

/-- **Topological Killer-Chain Lemma**: given a topological ordering `L` of SCCs and a word
`z_i` killed by `L[i]` (i.e. `sccMatrix M L[i] (z i) = 0`) for each `i < L.length`, any path
reading `u₀ ++ z₀ ++ u₁ ++ ... ++ z_{k-1} ++ u_k` must end in an SCC at index `≥ k` in `L`. -/
theorem killer_chain_index_ge {α σ : Type*} [Finite σ] {M : NFA α σ}
    (L : List (SCC M)) (hnd : L.Nodup) (hmem : ∀ C : SCC M, C ∈ L)
    (hord : ∀ i j (hi : i < L.length) (hj : j < L.length), SCCLt M L[i] L[j] → i < j)
    (z : ℕ → List α) (u : ℕ → List α)
    (hkill : ∀ (i : ℕ) (hi : i < L.length), sccMatrix M L[i] (z i) = 0) :
    ∀ k ≤ L.length, ∀ p q : σ,
      1 ≤ pathCount M p q (Nat.rec (u 0) (fun i acc => acc ++ z i ++ u (i + 1)) k) →
      ∃ j : ℕ, ∃ hj : j < L.length, k ≤ j ∧ L[j] = sccOf M q := by
  have := Fintype.ofFinite σ
  intro k hk
  induction k with
  | zero =>
    intro p q _
    obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem (hmem (sccOf M q))
    exact ⟨j, hj, Nat.zero_le j, hEq⟩
  | succ k ih =>
    intro p q hpq
    change 1 ≤ pathCount M p q
      ((Nat.rec (u 0) (fun i acc => acc ++ z i ++ u (i + 1)) k ++ z k) ++ u (k + 1)) at hpq
    rw [pathCount_append] at hpq
    have hex1 : ∃ r₂ : σ, 1 ≤ pathCount M p r₂
        (Nat.rec (u 0) (fun i acc => acc ++ z i ++ u (i + 1)) k ++ z k) ∧
        1 ≤ pathCount M r₂ q (u (k + 1)) := by
      by_contra hno
      push Not at hno
      have h0 : ∑ r₂ : σ,
          pathCount M p r₂ (Nat.rec (u 0) (fun i acc => acc ++ z i ++ u (i + 1)) k ++ z k) *
          pathCount M r₂ q (u (k + 1)) = 0 := by
        refine Finset.sum_eq_zero fun r₂ _ => ?_
        by_cases h1 : pathCount M p r₂
            (Nat.rec (u 0) (fun i acc => acc ++ z i ++ u (i + 1)) k ++ z k) = 0
        · rw [h1, zero_mul]
        · have h2 := hno r₂ (Nat.pos_of_ne_zero h1)
          have h20 : pathCount M r₂ q (u (k + 1)) = 0 := by omega
          rw [h20, mul_zero]
      omega
    obtain ⟨r₂, hr₂, hr₂q⟩ := hex1
    rw [pathCount_append] at hr₂
    have hex2 : ∃ r₁ : σ, 1 ≤ pathCount M p r₁
        (Nat.rec (u 0) (fun i acc => acc ++ z i ++ u (i + 1)) k) ∧
        1 ≤ pathCount M r₁ r₂ (z k) := by
      by_contra hno
      push Not at hno
      have h0 : ∑ r₁ : σ,
          pathCount M p r₁ (Nat.rec (u 0) (fun i acc => acc ++ z i ++ u (i + 1)) k) *
          pathCount M r₁ r₂ (z k) = 0 := by
        refine Finset.sum_eq_zero fun r₁ _ => ?_
        by_cases h1 : pathCount M p r₁
            (Nat.rec (u 0) (fun i acc => acc ++ z i ++ u (i + 1)) k) = 0
        · rw [h1, zero_mul]
        · have h2 := hno r₁ (Nat.pos_of_ne_zero h1)
          have h20 : pathCount M r₁ r₂ (z k) = 0 := by omega
          rw [h20, mul_zero]
      omega
    obtain ⟨r₁, hr₁, hr₁r₂⟩ := hex2
    obtain ⟨j₁, hj₁, hkj₁, hLj₁⟩ := ih (Nat.le_of_succ_le hk) p r₁ hr₁
    obtain ⟨j₂, hj₂, hLj₂⟩ := List.getElem_of_mem (hmem (sccOf M r₂))
    obtain ⟨j₃, hj₃, hLj₃⟩ := List.getElem_of_mem (hmem (sccOf M q))
    have hidx_le : ∀ {a b : σ} {w : List α} {ia ib : ℕ} (hia : ia < L.length) (hib : ib < L.length),
        1 ≤ pathCount M a b w → L[ia] = sccOf M a → L[ib] = sccOf M b → ia ≤ ib := by
      intro a b w ia ib hia hib hab hLa hLb
      by_cases heq : sccOf M a = sccOf M b
      · rw [← hLa, ← hLb] at heq
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      · have hlt := sccLt_of_path hab heq
        rw [← hLa, ← hLb] at hlt
        exact Nat.le_of_lt (hord ia ib hia hib hlt)
    have hj₁_le_j₂ : j₁ ≤ j₂ := hidx_le hj₁ hj₂ hr₁r₂ hLj₁ hLj₂
    have hj₂_le_j₃ : j₂ ≤ j₃ := hidx_le hj₂ hj₃ hr₂q hLj₂ hLj₃
    have hk_lt_j₂ : k < j₂ := by
      by_cases hkj : k = j₁
      · by_contra hnot
        have hj2k : j₂ = k := by omega
        have hj1k : j₁ = k := hkj.symm
        have hkillk : pathCount M r₁ r₂ (z k) = 0 :=
          sccMatrix_eq_zero_iff.mp (hkill k (by omega))
            ⟨r₁, by simpa [hj1k] using hLj₁.symm⟩ ⟨r₂, by simpa [hj2k] using hLj₂.symm⟩
        omega
      · omega
    exact ⟨j₃, hj₃, by omega, hLj₃⟩

theorem not_path_of_killer_chain {α σ : Type*} [Finite σ] {M : NFA α σ}
    (L : List (SCC M)) (hnd : L.Nodup) (hmem : ∀ C : SCC M, C ∈ L)
    (hord : ∀ i j (hi : i < L.length) (hj : j < L.length), SCCLt M L[i] L[j] → i < j)
    (z : ℕ → List α) (u : ℕ → List α)
    (hkill : ∀ (i : ℕ) (hi : i < L.length), sccMatrix M L[i] (z i) = 0)
    (p q : σ) :
    pathCount M p q (Nat.rec (u 0) (fun i acc => acc ++ z i ++ u (i + 1)) L.length) = 0 := by
  by_contra hne
  obtain ⟨j, hj, hge, _⟩ := killer_chain_index_ge L hnd hmem hord z u hkill L.length le_rfl
    p q (Nat.pos_of_ne_zero hne)
  omega

/-! ## 4. Finite-Monoid Idempotents and `{0, 1}`-Matrix Structure -/

/-- In any finite monoid, every element has a positive idempotent power `a ^ k * a ^ k = a ^ k`. -/
theorem exists_idempotent_pow {S : Type*} [Monoid S] [Finite S] (a : S) :
    ∃ k : ℕ, 1 ≤ k ∧ a ^ k * a ^ k = a ^ k := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ (n + 1))
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
  let d := j - i
  have hd : 1 ≤ d := by omega
  have hstep : ∀ m : ℕ, i + 1 ≤ m → a ^ (m + d) = a ^ m := by
    intro m hm
    have hsplit : m = (i + 1) + (m - (i + 1)) := by omega
    have hjd : j + 1 = (i + 1) + d := by omega
    calc a ^ (m + d) = a ^ ((i + 1) + d + (m - (i + 1))) := by congr 1; omega
      _ = a ^ (j + 1) * a ^ (m - (i + 1)) := by rw [← hjd, pow_add]
      _ = a ^ (i + 1) * a ^ (m - (i + 1)) := by rw [hij]
      _ = a ^ m := by rw [← pow_add, ← hsplit]
  have hmult : ∀ t m : ℕ, i + 1 ≤ m → a ^ (m + t * d) = a ^ m := by
    intro t
    induction t with
    | zero => intro m _; simp
    | succ t iht =>
      intro m hm
      calc a ^ (m + (t + 1) * d) = a ^ ((m + t * d) + d) := by congr 1; ring
        _ = a ^ (m + t * d) := hstep _ (by omega)
        _ = a ^ m := iht m hm
  let k := (i + 1) * d
  have hk1 : 1 ≤ k := Nat.mul_pos (Nat.succ_pos i) hd
  have hki : i + 1 ≤ k := Nat.le_mul_of_pos_right (i + 1) hd
  refine ⟨k, hk1, ?_⟩
  rw [← pow_add]
  exact hmult (i + 1) k hki

/-- If all positive powers of a square `ℚ`-matrix `M` are `{0, 1}`-valued, then some positive
power of `M` is idempotent. -/
theorem exists_idempotent_pow_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℚ} (hpow : ∀ k : ℕ, 1 ≤ k → ∀ i j : ι, (M ^ k) i j = 0 ∨ (M ^ k) i j = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ M ^ k * M ^ k = M ^ k := by
  let toBoolMat : ℕ → (ι → ι → Bool) := fun n i j => decide ((M ^ (n + 1)) i j = 1)
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite toBoolMat
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
  have hMeq : M ^ (i + 1) = M ^ (j + 1) := by
    ext p q
    have hb := congrFun (congrFun hij p) q
    simp only [toBoolMat, decide_eq_decide] at hb
    rcases hpow (i + 1) (Nat.succ_pos _) p q with h1 | h1 <;>
      rcases hpow (j + 1) (Nat.succ_pos _) p q with h2 | h2
    · rw [h1, h2]
    · exfalso; exact absurd h2 (by rw [← hb, h1]; norm_num)
    · exfalso; exact absurd h1 (by rw [hb, h2]; norm_num)
    · rw [h1, h2]
  let d := j - i
  have hd : 1 ≤ d := by omega
  have hstep : ∀ m : ℕ, i + 1 ≤ m → M ^ (m + d) = M ^ m := by
    intro m hm
    have hsplit : m = (i + 1) + (m - (i + 1)) := by omega
    have hjd : j + 1 = (i + 1) + d := by omega
    calc M ^ (m + d) = M ^ ((i + 1) + d + (m - (i + 1))) := by congr 1; omega
      _ = M ^ (j + 1) * M ^ (m - (i + 1)) := by rw [← hjd, pow_add]
      _ = M ^ (i + 1) * M ^ (m - (i + 1)) := by rw [hMeq]
      _ = M ^ m := by rw [← pow_add, ← hsplit]
  have hmult : ∀ t m : ℕ, i + 1 ≤ m → M ^ (m + t * d) = M ^ m := by
    intro t
    induction t with
    | zero => intro m _; simp
    | succ t iht =>
      intro m hm
      calc M ^ (m + (t + 1) * d) = M ^ ((m + t * d) + d) := by congr 1; ring
        _ = M ^ (m + t * d) := hstep _ (by omega)
        _ = M ^ m := iht m hm
  let k := (i + 1) * d
  have hk1 : 1 ≤ k := Nat.mul_pos (Nat.succ_pos i) hd
  have hki : i + 1 ≤ k := Nat.le_mul_of_pos_right (i + 1) hd
  refine ⟨k, hk1, ?_⟩
  rw [← pow_add]
  exact hmult (i + 1) k hki

/-- Over `ℚ`, an idempotent square matrix has trace equal to its rank. -/
theorem trace_eq_rank_of_idempotent {ι : Type*} [Fintype ι]
    {E : Matrix ι ι ℚ} (hE : E * E = E) :
    E.trace = (E.rank : ℚ) := by
  classical
  let f : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) := E.mulVecLin
  have hproj : LinearMap.IsProj (LinearMap.range f) f := by
    refine ⟨fun x => LinearMap.mem_range_self f x, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := hx
    change E.mulVec (E.mulVec y) = E.mulVec y
    rw [Matrix.mulVec_mulVec, hE]
  have htr : LinearMap.trace ℚ (ι → ℚ) f = (Module.finrank ℚ (LinearMap.range f) : ℚ) :=
    hproj.trace
  have htr2 : LinearMap.trace ℚ (ι → ℚ) f = E.trace := Matrix.trace_toLin'_eq E
  rw [← htr2, htr]
  rfl

/-- An idempotent matrix over `ℚ` with zero trace is zero. -/
theorem eq_zero_of_idempotent_trace_zero {ι : Type*} [Fintype ι]
    {D : Matrix ι ι ℚ} (hD : D * D = D) (htr : D.trace = 0) : D = 0 := by
  classical
  have hrank : D.rank = 0 := by
    have h := trace_eq_rank_of_idempotent hD
    rw [htr] at h
    exact Nat.cast_eq_zero.mp h.symm
  ext i j
  have hrange : LinearMap.range D.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hrank
  have hmem : D.mulVec (Pi.single j 1) ∈ (⊥ : Submodule ℚ (ι → ℚ)) := by
    rw [← hrange]
    exact LinearMap.mem_range_self _ _
  have hzero : D.mulVec (Pi.single j 1) = 0 := by simpa using hmem
  have hij := congrFun hzero i
  simpa [Matrix.mulVec_single] using hij

/-- **`{0, 1}`-Idempotent Factorization Lemma**: for any `{0, 1}`-valued idempotent matrix
`E : Matrix ι ι ℚ` (`E * E = E`), let `R := {i : ι // E i i = 1}`, `A := E|_{ι × R}`, and
`B := E|_{R × ι}`. Then:
1. `E.rank = Fintype.card R`,
2. `B * A = 1` (so `E|_{R × R} = 1`),
3. `A * B = E`. -/
theorem zero_one_idempotent_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℚ} (h01 : ∀ i j, E i j = 0 ∨ E i j = 1) (hE : E * E = E) :
    let R := {i : ι // E i i = 1}
    let A : Matrix ι R ℚ := Matrix.of fun i p => E i p.1
    let B : Matrix R ι ℚ := Matrix.of fun p j => E p.1 j
    E.rank = Fintype.card R ∧ B * A = 1 ∧ A * B = E := by
  intro R A B
  have hnonneg : ∀ i j, (0 : ℚ) ≤ E i j := fun i j => by
    rcases h01 i j with h | h <;> simp [h]
  have htr : E.trace = (Fintype.card R : ℚ) := by
    change ∑ i : ι, E i i = (Fintype.card R : ℚ)
    calc ∑ i : ι, E i i
        = ∑ i : ι, (if E i i = 1 then (1 : ℚ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases h01 i i with h | h <;> simp [h]
      _ = ((Finset.univ.filter fun i : ι => E i i = 1).card : ℚ) := by
          rw [Finset.sum_boole]
      _ = (Fintype.card R : ℚ) := by
          rw [Fintype.card_subtype]
  have hrank : E.rank = Fintype.card R := by
    have h := trace_eq_rank_of_idempotent hE
    rw [htr] at h
    exact Nat.cast_injective h.symm
  have hBA : B * A = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    have heq : (∑ k : ι, B p k * A k q) = E p.1 q.1 := by
      have := congrFun (congrFun hE p.1) q.1
      simpa [Matrix.mul_apply, A, B] using this
    rw [heq]
    by_cases hpq : p = q
    · subst hpq
      simp [p.2]
    · simp only [hpq, ↓reduceIte]
      rcases h01 p.1 q.1 with h0 | h1
      · exact h0
      · exfalso
        have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
        have hsum : E p.1 p.1 * E p.1 q.1 + E p.1 q.1 * E q.1 q.1 ≤ (E * E) p.1 q.1 := by
          rw [Matrix.mul_apply]
          have hsub : ({p.1, q.1} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
          calc E p.1 p.1 * E p.1 q.1 + E p.1 q.1 * E q.1 q.1
              = ∑ k ∈ ({p.1, q.1} : Finset ι), E p.1 k * E k q.1 := by
                rw [Finset.sum_pair hne]
            _ ≤ ∑ k : ι, E p.1 k * E k q.1 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun k _ _ => mul_nonneg (hnonneg _ _) (hnonneg _ _))
        rw [hE, p.2, q.2, h1] at hsum
        linarith
  have hEA : E * A = A := by
    ext i p
    have := congrFun (congrFun hE i) p.1
    simpa [Matrix.mul_apply, A] using this
  have hBE : B * E = B := by
    ext p j
    have := congrFun (congrFun hE p.1) j
    simpa [Matrix.mul_apply, B] using this
  have hEAB : E * (A * B) = A * B := by
    rw [← Matrix.mul_assoc, hEA]
  have hABE : (A * B) * E = A * B := by
    rw [Matrix.mul_assoc, hBE]
  have hABAB : (A * B) * (A * B) = A * B := by
    calc (A * B) * (A * B) = A * (B * A) * B := by simp only [Matrix.mul_assoc]
      _ = A * (1 : Matrix R R ℚ) * B := by rw [hBA]
      _ = A * B := by rw [Matrix.mul_one]
  have hD_idem : (E - A * B) * (E - A * B) = E - A * B := by
    rw [sub_mul, mul_sub, mul_sub, hE, hEAB, hABE, hABAB, sub_self, sub_zero]
  have hD_tr : (E - A * B).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, hBA, Matrix.trace_one, htr, sub_self]
  have hD_zero : E - A * B = 0 := eq_zero_of_idempotent_trace_zero hD_idem hD_tr
  exact ⟨hrank, hBA, (sub_eq_zero.mp hD_zero).symm⟩

/-- **Permutation Matrix Lemma**: if `P : Matrix R R ℚ` has full rank (`P.rank = Fintype.card R`)
and every positive power `P ^ k` (`k ≥ 1`) is `{0, 1}`-valued, then `P` is a permutation matrix. -/
theorem isPermMatrix_of_fullRank_zero_one_powers {R : Type*} [Fintype R] [DecidableEq R]
    {P : Matrix R R ℚ} (hrank : P.rank = Fintype.card R)
    (hpow : ∀ k : ℕ, 1 ≤ k → ∀ p q : R, (P ^ k) p q = 0 ∨ (P ^ k) p q = 1) :
    ∃ σ : Equiv.Perm R, ∀ p q : R, P p q = if σ p = q then 1 else 0 := by
  have hinj : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    have h := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    rw [Module.finrank_pi] at h
    have hr : Module.finrank ℚ (LinearMap.range P.mulVecLin) = Fintype.card R := hrank
    have hk : Module.finrank ℚ (LinearMap.ker P.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hk
  have hunitP : IsUnit P := by
    let e : (R → ℚ) ≃ₗ[ℚ] (R → ℚ) :=
      LinearEquiv.ofBijective P.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let Q₀ : Matrix R R ℚ := LinearMap.toMatrix' e.symm.toLinearMap
    have hPQ₀ : P * Q₀ = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun v => e.apply_symm_apply v
    have hQ₀P : Q₀ * P = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun v => e.symm_apply_apply v
    exact ⟨⟨P, Q₀, hPQ₀, hQ₀P⟩, rfl⟩
  let toBoolMat : ℕ → (R → R → Bool) := fun n p q => decide ((P ^ (n + 1)) p q = 1)
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite toBoolMat
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
  have hPeq : P ^ (i + 1) = P ^ (j + 1) := by
    ext p q
    have hb := congrFun (congrFun hij p) q
    simp only [toBoolMat, decide_eq_decide] at hb
    rcases hpow (i + 1) (Nat.succ_pos _) p q with h1 | h1 <;>
      rcases hpow (j + 1) (Nat.succ_pos _) p q with h2 | h2
    · rw [h1, h2]
    · exfalso; exact absurd h2 (by rw [← hb, h1]; norm_num)
    · exfalso; exact absurd h1 (by rw [hb, h2]; norm_num)
    · rw [h1, h2]
  let d := j - i
  have hd : 1 ≤ d := by omega
  have hsplit : j + 1 = (i + 1) + d := by omega
  have hPd : P ^ d = 1 := by
    have hmul : P ^ (i + 1) * P ^ d = P ^ (i + 1) * 1 := by
      rw [← pow_add, ← hsplit, ← hPeq, mul_one]
    have hunitPow : IsUnit (P ^ (i + 1)) := hunitP.pow (i + 1)
    exact hunitPow.mul_left_cancel hmul
  let Q : Matrix R R ℚ := if d = 1 then 1 else P ^ (d - 1)
  have hPQ : P * Q = 1 := by
    by_cases hd1 : d = 1
    · simp only [Q, hd1, ↓reduceIte, mul_one]
      simpa [hd1] using hPd
    · simp only [Q, hd1, ↓reduceIte]
      rw [← pow_succ', Nat.sub_add_cancel hd, hPd]
  have hQP : Q * P = 1 := by
    by_cases hd1 : d = 1
    · simp only [Q, hd1, ↓reduceIte, one_mul]
      simpa [hd1] using hPd
    · simp only [Q, hd1, ↓reduceIte]
      rw [← pow_succ, Nat.sub_add_cancel hd, hPd]
  have hP01 : ∀ p q, P p q = 0 ∨ P p q = 1 := fun p q => by
    simpa using hpow 1 le_rfl p q
  have hQ01 : ∀ p q, Q p q = 0 ∨ Q p q = 1 := by
    intro p q
    by_cases hd1 : d = 1
    · simp only [Q, hd1, ↓reduceIte, Matrix.one_apply]
      split_ifs <;> simp
    · simp only [Q, hd1, ↓reduceIte]
      exact hpow (d - 1) (by omega) p q
  have hPnonneg : ∀ p q, (0 : ℚ) ≤ P p q := fun p q => by
    rcases hP01 p q with h | h <;> simp [h]
  have hQnonneg : ∀ p q, (0 : ℚ) ≤ Q p q := fun p q => by
    rcases hQ01 p q with h | h <;> simp [h]
  have hQrow_ge1 : ∀ q : R, (1 : ℚ) ≤ ∑ r : R, Q q r := by
    intro q
    have hdiag : (Q * P) q q = 1 := by rw [hQP]; simp
    rw [Matrix.mul_apply] at hdiag
    rw [← hdiag]
    refine Finset.sum_le_sum fun r _ => ?_
    rcases hP01 r q with h | h
    · rw [h, mul_zero]; exact hQnonneg q r
    · rw [h, mul_one]
  have hProw_eq1 : ∀ p : R, ∑ q : R, P p q = 1 := by
    intro p
    have hsum : ∑ r : R, (P * Q) p r = 1 := by
      rw [hPQ]
      simp [Matrix.one_apply]
    have hswap : ∑ r : R, (P * Q) p r = ∑ q : R, P p q * ∑ r : R, Q q r := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have hle1 : ∑ q : R, P p q ≤ 1 := by
      rw [← hsum, hswap]
      refine Finset.sum_le_sum fun q _ => ?_
      calc P p q = P p q * 1 := (mul_one _).symm
        _ ≤ P p q * ∑ r : R, Q q r := mul_le_mul_of_nonneg_left (hQrow_ge1 q) (hPnonneg p q)
    have hge1 : (1 : ℚ) ≤ ∑ q : R, P p q := by
      have hdiag : (P * Q) p p = 1 := by rw [hPQ]; simp
      rw [Matrix.mul_apply] at hdiag
      rw [← hdiag]
      refine Finset.sum_le_sum fun q _ => ?_
      rcases hQ01 q p with h | h
      · rw [h, mul_zero]; exact hPnonneg p q
      · rw [h, mul_one]
    linarith
  have hQcol_ge1 : ∀ p : R, (1 : ℚ) ≤ ∑ r : R, Q r p := by
    intro p
    have hdiag : (P * Q) p p = 1 := by rw [hPQ]; simp
    rw [Matrix.mul_apply] at hdiag
    rw [← hdiag]
    refine Finset.sum_le_sum fun r _ => ?_
    rcases hP01 p r with h | h
    · rw [h, zero_mul]; exact hQnonneg r p
    · rw [h, one_mul]
  have hPcol_eq1 : ∀ q : R, ∑ p : R, P p q = 1 := by
    intro q
    have hsum : ∑ r : R, (Q * P) r q = 1 := by
      rw [hQP]
      simp [Matrix.one_apply]
    have hswap : ∑ r : R, (Q * P) r q = ∑ p : R, (∑ r : R, Q r p) * P p q := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hle1 : ∑ p : R, P p q ≤ 1 := by
      rw [← hsum, hswap]
      refine Finset.sum_le_sum fun p _ => ?_
      calc P p q = 1 * P p q := (one_mul _).symm
        _ ≤ (∑ r : R, Q r p) * P p q := mul_le_mul_of_nonneg_right (hQcol_ge1 p) (hPnonneg p q)
    have hge1 : (1 : ℚ) ≤ ∑ p : R, P p q := by
      have hdiag : (Q * P) q q = 1 := by rw [hQP]; simp
      rw [Matrix.mul_apply] at hdiag
      rw [← hdiag]
      refine Finset.sum_le_sum fun p _ => ?_
      rcases hQ01 q p with h | h
      · rw [h, zero_mul]; exact hPnonneg p q
      · rw [h, one_mul]
    linarith
  have hexUnique : ∀ p : R, ∃! q : R, P p q = 1 := by
    intro p
    have hex : ∃ q : R, P p q = 1 := by
      by_contra hno
      push Not at hno
      have h0 : ∑ q : R, P p q = 0 := Finset.sum_eq_zero fun q _ =>
        (hP01 p q).resolve_right (hno q)
      linarith [hProw_eq1 p]
    obtain ⟨q, hq⟩ := hex
    refine ⟨q, hq, fun q' hq' => ?_⟩
    by_contra hne'
    have hge2 : (2 : ℚ) ≤ ∑ r : R, P p r := by
      have hsub : ({q', q} : Finset R) ⊆ Finset.univ := Finset.subset_univ _
      calc (2 : ℚ) = P p q' + P p q := by rw [hq', hq]; norm_num
        _ = ∑ r ∈ ({q', q} : Finset R), P p r := (Finset.sum_pair (f := fun r => P p r) hne').symm
        _ ≤ ∑ r : R, P p r := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun r _ _ => hPnonneg p r)
    linarith [hProw_eq1 p]
  let f : R → R := fun p => Classical.choose (hexUnique p)
  have hf_one : ∀ p : R, P p (f p) = 1 := fun p => (Classical.choose_spec (hexUnique p)).1
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hfeq
    by_contra hne'
    have hge2 : (2 : ℚ) ≤ ∑ r : R, P r (f p₁) := by
      have hsub : ({p₁, p₂} : Finset R) ⊆ Finset.univ := Finset.subset_univ _
      calc (2 : ℚ) = P p₁ (f p₁) + P p₂ (f p₁) := by rw [hf_one p₁, hfeq, hf_one p₂]; norm_num
        _ = ∑ r ∈ ({p₁, p₂} : Finset R), P r (f p₁) :=
            (Finset.sum_pair (f := fun r => P r (f p₁)) hne').symm
        _ ≤ ∑ r : R, P r (f p₁) := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun r _ _ => hPnonneg r (f p₁))
    linarith [hPcol_eq1 (f p₁)]
  refine ⟨Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩, fun p q => ?_⟩
  change P p q = if f p = q then 1 else 0
  by_cases hq : f p = q
  · subst hq
    simp [hf_one p]
  · simp only [hq, ↓reduceIte]
    rcases hP01 p q with h0 | h1
    · exact h0
    · exfalso
      exact hq ((Classical.choose_spec (hexUnique p)).2 q h1).symm

end Papers.arxiv_2301_03708
