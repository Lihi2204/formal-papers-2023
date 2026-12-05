module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandra Shekhara Kaushik Valmeekam, Krishna
   Narayanan, Dileep Kalathil, Jean-Francois Chamberland, Srinivas Shakkottai, "LLMZip: Lossless
   Text Compression using Large Language Models", arXiv:2306.04050 (v1),
   https://arxiv.org/abs/2306.04050. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Find

import Mathlib.Tactic.FinCases

/-!
# Sequential Variable-Length Tokenizers

Formalization of the sequential variable-length tokenization framework from Section 3.1 of
Valmeekam, Narayanan, Kalathil, Chamberland, and Shakkottai, *"LLMZip: Lossless Text Compression
using Large Language Models"* (`arXiv:2306.04050v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.04050».charPrefix`: length-$n$ prefix of an infinite character stream.
- `Papers.«arxiv-2306.04050».SequentialTokenizer`: causal variable-length sequential tokenizer
  with bounded token character lengths $1 \le B_i < \overline{B} = \mathrm{bound}$.
- `Papers.«arxiv-2306.04050».SequentialTokenizer.hittingTime`: token emission hitting time
  $m_i(\mathbf{s}) = \min \{n \mid \mathrm{length}(T(\mathbf{s}_n)) \ge i\}$.
- `Papers.«arxiv-2306.04050».SequentialTokenizer.tokenLength`: character span
  $b_i(\mathbf{s}) = m_{i+1}(\mathbf{s}) - m_i(\mathbf{s})$ with $\sum_{j < n} b_j = m_n$.
- `Papers.«arxiv-2306.04050».SequentialTokenizer.infTokenize`: induced map
  $T : \mathcal{S}^{\mathbb{N}} \to \mathcal{X}^{\mathbb{N}}$ on infinite symbol streams.
- `Papers.«arxiv-2306.04050».SequentialTokenizer.RestrictedInjective` and
  `cylinder_infTokenize_eq_cylinder_charPrefix`: restricted injectivity at hitting-time prefixes
  and equivalence between token-prefix cylinders and hitting-time character-prefix cylinders.
- `Papers.«arxiv-2306.04050».SequentialTokenizer.ofPrefixFreeDict` and
  `Papers.«arxiv-2306.04050».boolThreeTokenizer`: prefix-free dictionary construction and a
  non-trivial `Bool → Fin 3` tokenizer exhibiting non-injectivity on arbitrary prefixes alongside
  restricted injectivity at hitting times.
-/

public section

namespace Papers.arxiv_2306_04050

section CharPrefix

variable {S : Type*}

/-- Finite prefix of length `n` extracted from an infinite character stream `s : ℕ → S`. -/
def charPrefix (s : ℕ → S) (n : ℕ) : List S :=
  List.ofFn (fun j : Fin n ↦ s j.1)

/-- Definitional unfolding of `charPrefix`. -/
lemma charPrefix_def (s : ℕ → S) (n : ℕ) :
    charPrefix s n = List.ofFn (fun j : Fin n ↦ s j.1) := by rfl

/-- The length-zero prefix of any stream is the empty list. -/
@[simp] lemma charPrefix_zero (s : ℕ → S) : charPrefix s 0 = [] := by
  rw [charPrefix_def, List.ofFn_zero]

/-- The prefix `charPrefix s n` has length `n`. -/
@[simp] lemma charPrefix_length (s : ℕ → S) (n : ℕ) : (charPrefix s n).length = n := by
  rw [charPrefix_def, List.length_ofFn]

/-- Appending the `n`-th character extends `charPrefix s n` to `charPrefix s (n + 1)`. -/
lemma charPrefix_succ (s : ℕ → S) (n : ℕ) :
    charPrefix s (n + 1) = charPrefix s n ++ [s n] := by
  rw [charPrefix_def, charPrefix_def, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- Indexing into `charPrefix s n` recovers `s i`. -/
@[simp] lemma charPrefix_getElem (s : ℕ → S) (n i : ℕ) (hi : i < (charPrefix s n).length) :
    (charPrefix s n)[i] = s i := by
  simp [charPrefix_def]

/-- Truncating `charPrefix s n` to `m ≤ n` yields `charPrefix s m`. -/
lemma charPrefix_take_of_le (s : ℕ → S) {m n : ℕ} (h : m ≤ n) :
    (charPrefix s n).take m = charPrefix s m := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi₁ hi₂
    have hi_m : i < m := by simpa using hi₂
    rw [List.getElem_take]
    simp [charPrefix_def]

/-- Monotonicity of stream prefixes: `m ≤ n` implies `charPrefix s m <+: charPrefix s n`. -/
lemma charPrefix_isPrefix_of_le (s : ℕ → S) {m n : ℕ} (h : m ≤ n) :
    charPrefix s m <+: charPrefix s n := by
  rw [← charPrefix_take_of_le s h]
  exact List.take_prefix m (charPrefix s n)

/-- Two streams agree on their `n`-character prefixes iff they agree on all indices in `Fin n`. -/
lemma charPrefix_eq_iff (s s' : ℕ → S) (n : ℕ) :
    charPrefix s' n = charPrefix s n ↔ ∀ k : Fin n, s' k.1 = s k.1 := by
  simp [charPrefix_def, funext_iff]

/-- Two streams agree on `charPrefix s n` iff they agree for all `k < n`. -/
lemma charPrefix_eq_iff_lt (s s' : ℕ → S) (n : ℕ) :
    charPrefix s' n = charPrefix s n ↔ ∀ k < n, s' k = s k := by
  rw [charPrefix_eq_iff]
  exact Fin.forall_iff

/-- Splitting `charPrefix s (n + k)` into `charPrefix s n` and the next `k` characters. -/
lemma charPrefix_add (s : ℕ → S) (n k : ℕ) :
    charPrefix s (n + k) = charPrefix s n ++ List.ofFn (fun j : Fin k ↦ s (n + j.1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, charPrefix_succ, ih, List.append_assoc, List.ofFn_succ',
      List.concat_eq_append]
    rfl

end CharPrefix

/-- A sequential variable-length tokenizer emitting tokens in `X` from finite character prefixes
in `List S`, with causal prefix monotonicity, at-most-one-token emission per input character, and
uniformly bounded character span `≤ maxTokenLen < maxTokenLen + 1` per emitted token. -/
structure SequentialTokenizer (S X : Type*) where
  /-- Token stream emitted from a finite character prefix. -/
  emit : List S → List X
  /-- Maximum number of input characters consumed by a single token. -/
  maxTokenLen : ℕ
  /-- Every token consumes at least one character. -/
  one_le_maxTokenLen : 1 ≤ maxTokenLen
  /-- Empty input emits the empty token list. -/
  emit_nil : emit [] = []
  /-- Causal prefix monotonicity: extending an input prefix only appends to the token stream. -/
  emit_prefix_mono : ∀ {u v : List S}, u <+: v → emit u <+: emit v
  /-- Each input character triggers at most one new token. -/
  emit_step_le : ∀ (u : List S) (s : S), (emit (u ++ [s])).length ≤ (emit u).length + 1
  /-- At least one new token is emitted within `maxTokenLen` additional characters. -/
  emit_unbounded : ∀ (s : ℕ → S) (n : ℕ), ∃ k ≤ maxTokenLen,
    (emit (charPrefix s n)).length + 1 ≤ (emit (charPrefix s (n + k))).length

namespace SequentialTokenizer

section Basic

variable {S X : Type*} (tok : SequentialTokenizer S X)

/-- Strict upper bound `maxTokenLen + 1` on token character lengths (`1 ≤ B_i < bound`). -/
def bound : ℕ := tok.maxTokenLen + 1

/-- Definitional unfolding of `SequentialTokenizer.bound`. -/
lemma bound_def : tok.bound = tok.maxTokenLen + 1 := by rfl

/-- The strict token-length upper bound satisfies `2 ≤ tok.bound`. -/
lemma two_le_bound : 2 ≤ tok.bound :=
  Nat.succ_le_succ tok.one_le_maxTokenLen

/-- The strict token-length upper bound satisfies `1 < tok.bound`. -/
lemma one_lt_bound : 1 < tok.bound :=
  tok.two_le_bound

/-- The strict token-length upper bound is positive. -/
lemma bound_pos : 0 < tok.bound :=
  lt_trans Nat.zero_lt_one tok.one_lt_bound

/-- Emitted token list length is monotone under prefix ordering. -/
lemma length_emit_mono {u v : List S} (h : u <+: v) :
    (tok.emit u).length ≤ (tok.emit v).length :=
  (tok.emit_prefix_mono h).length_le

/-- Emitted token prefix monotonicity along stream prefixes. -/
lemma emit_charPrefix_isPrefix (s : ℕ → S) {m n : ℕ} (h : m ≤ n) :
    tok.emit (charPrefix s m) <+: tok.emit (charPrefix s n) :=
  tok.emit_prefix_mono (charPrefix_isPrefix_of_le s h)

/-- Emitted token length is monotone in the character prefix length. -/
lemma length_emit_charPrefix_mono (s : ℕ → S) {m n : ℕ} (h : m ≤ n) :
    (tok.emit (charPrefix s m)).length ≤ (tok.emit (charPrefix s n)).length :=
  (tok.emit_charPrefix_isPrefix s h).length_le

end Basic

section HittingPrefixes

variable {S X : Type*} (tok : SequentialTokenizer S X)

/-- A finite character string `u` is a hitting-time prefix if it is empty or its final character
strictly increases the number of emitted tokens. -/
def IsHittingPrefix (u : List S) : Prop :=
  u = [] ∨ (tok.emit u.dropLast).length < (tok.emit u).length

/-- Definitional unfolding of `IsHittingPrefix`. -/
lemma isHittingPrefix_def (u : List S) :
    tok.IsHittingPrefix u = (u = [] ∨ (tok.emit u.dropLast).length < (tok.emit u).length) := by
  rfl

/-- Equivalence characterization of `IsHittingPrefix`. -/
lemma isHittingPrefix_iff (u : List S) :
    tok.IsHittingPrefix u ↔ u = [] ∨ (tok.emit u.dropLast).length < (tok.emit u).length := by
  rw [isHittingPrefix_def]

/-- The empty string is a hitting-time prefix. -/
@[simp] lemma isHittingPrefix_nil : tok.IsHittingPrefix [] := by
  rw [isHittingPrefix_iff]
  exact Or.inl rfl

/-- A string `u` is a hitting-time prefix iff no proper prefix emits the same token list. -/
theorem isHittingPrefix_iff_forall_prefix (u : List S) :
    tok.IsHittingPrefix u ↔ ∀ w : List S, w <+: u → tok.emit w = tok.emit u → w = u := by
  rw [isHittingPrefix_iff]
  constructor
  · intro hu w hwu heq
    rcases hu with rfl | hlt
    · exact List.eq_nil_of_prefix_nil hwu
    · by_contra hne
      have hdrop : w <+: u.dropLast := by
        rcases hwu with ⟨t, rfl⟩
        have ht_ne : t ≠ [] := by
          intro ht
          subst ht
          exact hne (by simp)
        rw [List.dropLast_append_of_ne_nil ht_ne]
        exact List.prefix_append w t.dropLast
      have hlen := tok.length_emit_mono hdrop
      rw [heq] at hlen
      omega
  · intro hmin
    by_cases hu : u = []
    · exact Or.inl hu
    · right
      have hpref : u.dropLast <+: u := List.dropLast_prefix u
      have hle : (tok.emit u.dropLast).length ≤ (tok.emit u).length :=
        tok.length_emit_mono hpref
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hemit : tok.emit u.dropLast = tok.emit u :=
        (tok.emit_prefix_mono hpref).eq_of_length heq
      have hdrop_eq : u.dropLast = u := hmin u.dropLast hpref hemit
      have hlen_drop : u.dropLast.length = u.length - 1 := List.length_dropLast
      have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
      rw [hdrop_eq] at hlen_drop
      omega

/-- Restricted injectivity: `tok.emit` is injective when restricted to hitting-time prefixes. -/
def RestrictedInjective : Prop :=
  ∀ ⦃u v : List S⦄, tok.IsHittingPrefix u → tok.IsHittingPrefix v →
    tok.emit u = tok.emit v → u = v

/-- Definitional unfolding of `RestrictedInjective`. -/
lemma restrictedInjective_def :
    tok.RestrictedInjective =
      (∀ ⦃u v : List S⦄, tok.IsHittingPrefix u → tok.IsHittingPrefix v →
        tok.emit u = tok.emit v → u = v) := by
  rfl

end HittingPrefixes

section HittingTimeAndStream

variable {S X : Type*} (tok : SequentialTokenizer S X)

/-- Unboundedness of token emission along any infinite character stream: for every `i`, some
finite prefix emits at least `i` tokens. -/
theorem exists_length_ge (s : ℕ → S) (i : ℕ) :
    ∃ n : ℕ, i ≤ (tok.emit (charPrefix s n)).length := by
  induction i with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨k, _, hk⟩ := tok.emit_unbounded s n
    exact ⟨n + k, le_trans (Nat.succ_le_succ hn) hk⟩

/-- Hitting time `m_i(s)`: the minimal prefix length `n` at which `tok.emit (charPrefix s n)`
has emitted at least `i` tokens. -/
noncomputable def hittingTime (s : ℕ → S) (i : ℕ) : ℕ :=
  Nat.find (tok.exists_length_ge s i)

/-- Definitional unfolding of `hittingTime`. -/
lemma hittingTime_def (s : ℕ → S) (i : ℕ) :
    tok.hittingTime s i = Nat.find (tok.exists_length_ge s i) := by rfl

/-- At `hittingTime s i`, at least `i` tokens have been emitted. -/
lemma le_length_emit_hittingTime (s : ℕ → S) (i : ℕ) :
    i ≤ (tok.emit (charPrefix s (tok.hittingTime s i))).length := by
  rw [hittingTime_def]
  exact Nat.find_spec (tok.exists_length_ge s i)

/-- Minimality of `hittingTime s i`: any strictly shorter prefix emits fewer than `i` tokens. -/
lemma lt_length_emit_of_lt_hittingTime (s : ℕ → S) {i m : ℕ}
    (hm : m < tok.hittingTime s i) :
    (tok.emit (charPrefix s m)).length < i := by
  rw [hittingTime_def] at hm
  exact lt_of_not_ge (Nat.find_min (tok.exists_length_ge s i) hm)

/-- Upper-bound characterization of `hittingTime s i`. -/
lemma hittingTime_le_of_le_length_emit (s : ℕ → S) {i n : ℕ}
    (hn : i ≤ (tok.emit (charPrefix s n)).length) :
    tok.hittingTime s i ≤ n := by
  rw [hittingTime_def]
  exact Nat.find_min' (tok.exists_length_ge s i) hn

/-- Initial hitting-time condition `m_0(s) = 0`. -/
@[simp] theorem hittingTime_zero (s : ℕ → S) : tok.hittingTime s 0 = 0 :=
  Nat.eq_zero_of_le_zero (tok.hittingTime_le_of_le_length_emit s (Nat.zero_le _))

/-- Exact token count at hitting time `m_i(s)`: `(tok.emit (charPrefix s (m_i s))).length = i`. -/
@[simp] theorem length_emit_hittingTime (s : ℕ → S) (i : ℕ) :
    (tok.emit (charPrefix s (tok.hittingTime s i))).length = i := by
  cases i with
  | zero => simp [tok.emit_nil]
  | succ j =>
    have hge : j + 1 ≤ (tok.emit (charPrefix s (tok.hittingTime s (j + 1)))).length :=
      tok.le_length_emit_hittingTime s (j + 1)
    have hpos : 0 < tok.hittingTime s (j + 1) := by
      by_contra h0
      have hz : tok.hittingTime s (j + 1) = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, charPrefix_zero, tok.emit_nil] at hge
      simp at hge
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [Nat.succ_eq_add_one] at hm
    have hlt : (tok.emit (charPrefix s m)).length < j + 1 :=
      tok.lt_length_emit_of_lt_hittingTime s (hm ▸ Nat.lt_succ_self m)
    have hstep := tok.emit_step_le (charPrefix s m) (s m)
    rw [← charPrefix_succ, ← hm] at hstep
    omega

/-- Strict monotonicity of hitting times `i ↦ m_i(s)`. -/
theorem hittingTime_strictMono (s : ℕ → S) : StrictMono (tok.hittingTime s) := by
  intro i j hij
  by_contra hle
  have hle' : tok.hittingTime s j ≤ tok.hittingTime s i := not_lt.mp hle
  have hlen := tok.length_emit_charPrefix_mono s hle'
  rw [tok.length_emit_hittingTime s j, tok.length_emit_hittingTime s i] at hlen
  omega

/-- Monotonicity of hitting times `i ↦ m_i(s)`. -/
theorem hittingTime_mono (s : ℕ → S) : Monotone (tok.hittingTime s) :=
  (tok.hittingTime_strictMono s).monotone

/-- Linear lower bound `i ≤ m_i(s)`. -/
theorem i_le_hittingTime (s : ℕ → S) (i : ℕ) : i ≤ tok.hittingTime s i :=
  (tok.hittingTime_strictMono s).id_le i

/-- Every token consumes at least one character: `1 ≤ m_{i+1}(s) - m_i(s)`. -/
theorem one_le_hittingTime_sub (s : ℕ → S) (i : ℕ) :
    1 ≤ tok.hittingTime s (i + 1) - tok.hittingTime s i :=
  Nat.sub_pos_of_lt (tok.hittingTime_strictMono s (Nat.lt_succ_self i))

/-- Uniform upper bound on character increments: `m_{i+1}(s) - m_i(s) ≤ maxTokenLen`. -/
theorem hittingTime_sub_le_maxTokenLen (s : ℕ → S) (i : ℕ) :
    tok.hittingTime s (i + 1) - tok.hittingTime s i ≤ tok.maxTokenLen := by
  obtain ⟨k, hk_le, hk_emit⟩ := tok.emit_unbounded s (tok.hittingTime s i)
  rw [tok.length_emit_hittingTime s i] at hk_emit
  have hle := tok.hittingTime_le_of_le_length_emit s hk_emit
  omega

/-- Strict upper bound `m_{i+1}(s) - m_i(s) < bound`. -/
theorem hittingTime_sub_lt_bound (s : ℕ → S) (i : ℕ) :
    tok.hittingTime s (i + 1) - tok.hittingTime s i < tok.bound := by
  rw [bound_def]
  exact Nat.lt_succ_of_le (tok.hittingTime_sub_le_maxTokenLen s i)

/-- Linear upper bound `m_i(s) ≤ i * maxTokenLen`. -/
theorem hittingTime_le_mul_maxTokenLen (s : ℕ → S) (i : ℕ) :
    tok.hittingTime s i ≤ i * tok.maxTokenLen := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep := tok.hittingTime_sub_le_maxTokenLen s i
    have hmono := (tok.hittingTime_strictMono s (Nat.lt_succ_self i)).le
    rw [Nat.succ_mul]
    omega

/-- Linear upper bound `m_i(s) ≤ i * tok.bound`. -/
theorem hittingTime_le_mul (s : ℕ → S) (i : ℕ) :
    tok.hittingTime s i ≤ i * tok.bound := by
  rw [bound_def]
  exact le_trans (tok.hittingTime_le_mul_maxTokenLen s i)
    (Nat.mul_le_mul_left i (Nat.le_succ tok.maxTokenLen))

/-- Every hitting-time prefix `charPrefix s (tok.hittingTime s i)` satisfies `IsHittingPrefix`. -/
theorem hittingTime_isHittingPrefix (s : ℕ → S) (i : ℕ) :
    tok.IsHittingPrefix (charPrefix s (tok.hittingTime s i)) := by
  cases i with
  | zero => simp
  | succ j =>
    rw [isHittingPrefix_iff]
    right
    have hpos : 0 < tok.hittingTime s (j + 1) :=
      lt_of_le_of_lt (Nat.zero_le _) (tok.hittingTime_strictMono s (Nat.succ_pos j))
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [Nat.succ_eq_add_one] at hm
    have hdrop : (charPrefix s (tok.hittingTime s (j + 1))).dropLast = charPrefix s m := by
      rw [hm, charPrefix_succ, List.dropLast_concat]
    rw [hdrop, tok.length_emit_hittingTime s (j + 1)]
    exact tok.lt_length_emit_of_lt_hittingTime s (hm ▸ Nat.lt_succ_self m)

/-- Hitting time `m_i(s)` depends only on any prefix `charPrefix s n` long enough to emit `i`
tokens. -/
theorem hittingTime_depends_on_prefix {s s' : ℕ → S} {n i : ℕ}
    (hpref : charPrefix s' n = charPrefix s n)
    (hlen : i ≤ (tok.emit (charPrefix s n)).length) :
    tok.hittingTime s' i = tok.hittingTime s i := by
  have hle_s : tok.hittingTime s i ≤ n := tok.hittingTime_le_of_le_length_emit s hlen
  have hlen' : i ≤ (tok.emit (charPrefix s' n)).length := by simpa [hpref] using hlen
  have hle_s' : tok.hittingTime s' i ≤ n := tok.hittingTime_le_of_le_length_emit s' hlen'
  have htake : ∀ m ≤ n, charPrefix s' m = charPrefix s m := fun m hm ↦ by
    rw [← charPrefix_take_of_le s' hm, ← charPrefix_take_of_le s hm, hpref]
  apply le_antisymm
  · apply tok.hittingTime_le_of_le_length_emit s'
    rw [htake (tok.hittingTime s i) hle_s]
    exact tok.le_length_emit_hittingTime s i
  · apply tok.hittingTime_le_of_le_length_emit s
    rw [← htake (tok.hittingTime s' i) hle_s']
    exact tok.le_length_emit_hittingTime s' i

/-- Agreement on a prefix emitting at least `i` tokens implies agreement of hitting-time
character prefixes. -/
theorem charPrefix_hittingTime_eq_of_depends {s s' : ℕ → S} {n i : ℕ}
    (hpref : charPrefix s' n = charPrefix s n)
    (hlen : i ≤ (tok.emit (charPrefix s n)).length) :
    charPrefix s' (tok.hittingTime s' i) = charPrefix s (tok.hittingTime s i) := by
  have hhit : tok.hittingTime s' i = tok.hittingTime s i :=
    tok.hittingTime_depends_on_prefix hpref hlen
  have hle : tok.hittingTime s i ≤ n := tok.hittingTime_le_of_le_length_emit s hlen
  rw [hhit, ← charPrefix_take_of_le s' hle, ← charPrefix_take_of_le s hle, hpref]

/-- Equivalence between `RestrictedInjective` and injectivity of `emit` on hitting-time prefixes
along all infinite streams. -/
theorem restrictedInjective_iff_hittingPrefix :
    tok.RestrictedInjective ↔
      ∀ (s s' : ℕ → S) (i : ℕ),
        tok.emit (charPrefix s (tok.hittingTime s i)) =
          tok.emit (charPrefix s' (tok.hittingTime s' i)) →
        charPrefix s (tok.hittingTime s i) = charPrefix s' (tok.hittingTime s' i) := by
  rw [restrictedInjective_def]
  constructor
  · intro hinj s s' i heq
    exact hinj (tok.hittingTime_isHittingPrefix s i) (tok.hittingTime_isHittingPrefix s' i) heq
  · intro hstream u v hu hv heq
    rw [isHittingPrefix_iff] at hu hv
    rcases hu with rfl | hu_lt
    · have hnil : tok.emit v = [] := by rw [← heq, tok.emit_nil]
      rcases hv with rfl | hv_lt
      · rfl
      · simp [hnil] at hv_lt
    · have hu_ne : u ≠ [] := by
        rintro rfl
        simp at hu_lt
      have hv_ne : v ≠ [] := by
        rintro rfl
        rw [tok.emit_nil] at heq
        simp [heq] at hu_lt
      have hv_lt : (tok.emit v.dropLast).length < (tok.emit v).length := by
        rcases hv with rfl | h
        · exact False.elim (hv_ne rfl)
        · exact h
      obtain ⟨s₀, -⟩ := List.exists_mem_of_ne_nil u hu_ne
      let extend : List S → ℕ → S := fun w k ↦ if hk : k < w.length then w[k]'hk else s₀
      have hex_pref : ∀ w : List S, charPrefix (extend w) w.length = w := fun w ↦ by
        apply List.ext_getElem (by simp)
        intro k _ hk₂
        have hk : k < w.length := by simpa using hk₂
        simp [extend, hk]
      have hhit_eq : ∀ w : List S, w ≠ [] →
          (tok.emit w.dropLast).length < (tok.emit w).length →
          tok.hittingTime (extend w) (tok.emit w).length = w.length := by
        intro w hw_ne hw_lt
        apply le_antisymm
        · apply tok.hittingTime_le_of_le_length_emit (extend w)
          rw [hex_pref w]
        · by_contra hlt_not
          have hm_le : tok.hittingTime (extend w) (tok.emit w).length ≤ w.length - 1 :=
            Nat.le_pred_of_lt (lt_of_not_ge hlt_not)
          have hdrop_eq : w.dropLast = charPrefix (extend w) (w.length - 1) := by
            rw [List.dropLast_eq_take]
            nth_rw 2 [← hex_pref w]
            exact charPrefix_take_of_le (extend w) (Nat.sub_le w.length 1)
          have hpref_drop : charPrefix (extend w) (tok.hittingTime (extend w) (tok.emit w).length)
              <+: w.dropLast := by
            rw [hdrop_eq]
            exact charPrefix_isPrefix_of_le (extend w) hm_le
          have hlen_le := tok.length_emit_mono hpref_drop
          rw [tok.length_emit_hittingTime] at hlen_le
          omega
      have hhit_u : tok.hittingTime (extend u) (tok.emit u).length = u.length :=
        hhit_eq u hu_ne hu_lt
      have hhit_v : tok.hittingTime (extend v) (tok.emit v).length = v.length :=
        hhit_eq v hv_ne hv_lt
      have hlen_eq : (tok.emit u).length = (tok.emit v).length := congrArg List.length heq
      have hu_char :
          charPrefix (extend u) (tok.hittingTime (extend u) (tok.emit u).length) = u := by
        rw [hhit_u, hex_pref u]
      have hv_char :
          charPrefix (extend v) (tok.hittingTime (extend v) (tok.emit u).length) = v := by
        rw [hlen_eq, hhit_v, hex_pref v]
      have hemit_eq :
          tok.emit (charPrefix (extend u) (tok.hittingTime (extend u) (tok.emit u).length)) =
            tok.emit
              (charPrefix (extend v) (tok.hittingTime (extend v) (tok.emit u).length)) := by
        rw [hu_char, hv_char, heq]
      have hres := hstream (extend u) (extend v) (tok.emit u).length hemit_eq
      rwa [hu_char, hv_char] at hres

/-- Character span `b_i(s) = m_{i+1}(s) - m_i(s)` of the `i`-th emitted token. -/
noncomputable def tokenLength (s : ℕ → S) (i : ℕ) : ℕ :=
  tok.hittingTime s (i + 1) - tok.hittingTime s i

/-- Definitional unfolding of `tokenLength`. -/
lemma tokenLength_def (s : ℕ → S) (i : ℕ) :
    tok.tokenLength s i = tok.hittingTime s (i + 1) - tok.hittingTime s i := by rfl

/-- Every token consumes at least one character: `1 ≤ tokenLength s i`. -/
theorem one_le_tokenLength (s : ℕ → S) (i : ℕ) : 1 ≤ tok.tokenLength s i := by
  rw [tokenLength_def]
  exact tok.one_le_hittingTime_sub s i

/-- Every token consumes at most `maxTokenLen` characters. -/
theorem tokenLength_le_maxTokenLen (s : ℕ → S) (i : ℕ) :
    tok.tokenLength s i ≤ tok.maxTokenLen := by
  rw [tokenLength_def]
  exact tok.hittingTime_sub_le_maxTokenLen s i

/-- Every token satisfies the strict upper bound `tokenLength s i < tok.bound`. -/
theorem tokenLength_lt_bound (s : ℕ → S) (i : ℕ) : tok.tokenLength s i < tok.bound := by
  rw [tokenLength_def]
  exact tok.hittingTime_sub_lt_bound s i

/-- Telescoping step `m_i(s) + b_i(s) = m_{i+1}(s)`. -/
lemma hittingTime_add_tokenLength (s : ℕ → S) (i : ℕ) :
    tok.hittingTime s i + tok.tokenLength s i = tok.hittingTime s (i + 1) := by
  rw [tokenLength_def]
  exact Nat.add_sub_of_le (tok.hittingTime_mono s (Nat.le_succ i))

/-- Total character count in the first `n` tokens equals the `n`-th hitting time:
`∑ j ∈ Finset.range n, tok.tokenLength s j = tok.hittingTime s n`. -/
theorem sum_tokenLength_eq_hittingTime (s : ℕ → S) (n : ℕ) :
    ∑ j ∈ Finset.range n, tok.tokenLength s j = tok.hittingTime s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, tok.hittingTime_add_tokenLength]

/-- `tok.tokenLength s i` depends only on `charPrefix s ((i + 1) * tok.bound)`. -/
theorem tokenLength_depends_on_prefix {s s' : ℕ → S} (i : ℕ)
    (hpref : charPrefix s' ((i + 1) * tok.bound) = charPrefix s ((i + 1) * tok.bound)) :
    tok.tokenLength s' i = tok.tokenLength s i := by
  have hle : tok.hittingTime s (i + 1) ≤ (i + 1) * tok.bound := tok.hittingTime_le_mul s (i + 1)
  have hlen1 : i + 1 ≤ (tok.emit (charPrefix s ((i + 1) * tok.bound))).length := by
    have h := tok.length_emit_charPrefix_mono s hle
    rwa [tok.length_emit_hittingTime] at h
  have hlen0 : i ≤ (tok.emit (charPrefix s ((i + 1) * tok.bound))).length :=
    le_trans (Nat.le_succ i) hlen1
  rw [tokenLength_def, tokenLength_def,
    tok.hittingTime_depends_on_prefix hpref hlen1,
    tok.hittingTime_depends_on_prefix hpref hlen0]

/-- Infinite token stream `T(s) : ℕ → X` induced by the sequential tokenizer. -/
noncomputable def infTokenize (s : ℕ → S) (i : ℕ) : X :=
  (tok.emit (charPrefix s (tok.hittingTime s (i + 1))))[i]'(by
    rw [tok.length_emit_hittingTime]
    exact Nat.lt_succ_self i)

/-- The `i`-th token of `infTokenize s` coincides with the `i`-th entry of any emitted prefix
of length strictly greater than `i`. -/
theorem infTokenize_eq_getElem_of_lt_length (s : ℕ → S) {i n : ℕ}
    (hn : i < (tok.emit (charPrefix s n)).length) :
    tok.infTokenize s i = (tok.emit (charPrefix s n))[i]'hn := by
  have hle : tok.hittingTime s (i + 1) ≤ n := tok.hittingTime_le_of_le_length_emit s hn
  have hpref : tok.emit (charPrefix s (tok.hittingTime s (i + 1))) <+:
      tok.emit (charPrefix s n) :=
    tok.emit_charPrefix_isPrefix s hle
  have hlt : i < (tok.emit (charPrefix s (tok.hittingTime s (i + 1)))).length := by
    rw [tok.length_emit_hittingTime]
    exact Nat.lt_succ_self i
  change (tok.emit (charPrefix s (tok.hittingTime s (i + 1))))[i]'hlt =
    (tok.emit (charPrefix s n))[i]'hn
  exact List.IsPrefix.getElem hpref hlt

/-- First `i` tokens of `infTokenize s` equal the token list emitted at hitting time `m_i(s)`. -/
theorem list_ofFn_infTokenize_eq_emit_hittingTime (s : ℕ → S) (i : ℕ) :
    List.ofFn (fun j : Fin i ↦ tok.infTokenize s j.1) =
      tok.emit (charPrefix s (tok.hittingTime s i)) := by
  apply List.ext_getElem
  · simp [tok.length_emit_hittingTime]
  · intro k hk₁ hk₂
    have hk_lt : k < i := by simpa using hk₁
    rw [List.getElem_ofFn]
    exact tok.infTokenize_eq_getElem_of_lt_length s hk₂

/-- Taking the first `i` entries from `tok.emit (charPrefix s n)` (when at least `i` tokens have
been emitted) yields the first `i` tokens of `infTokenize s`. -/
theorem take_emit_eq_list_ofFn_infTokenize (s : ℕ → S) {i n : ℕ}
    (hn : i ≤ (tok.emit (charPrefix s n)).length) :
    (tok.emit (charPrefix s n)).take i = List.ofFn (fun j : Fin i ↦ tok.infTokenize s j.1) := by
  have hle : tok.hittingTime s i ≤ n := tok.hittingTime_le_of_le_length_emit s hn
  have hpref : tok.emit (charPrefix s (tok.hittingTime s i)) <+: tok.emit (charPrefix s n) :=
    tok.emit_charPrefix_isPrefix s hle
  have hlen : (tok.emit (charPrefix s (tok.hittingTime s i))).length = i :=
    tok.length_emit_hittingTime s i
  have htake : tok.emit (charPrefix s (tok.hittingTime s i)) =
      (tok.emit (charPrefix s n)).take i := by
    simpa [hlen] using List.prefix_iff_eq_take.mp hpref
  rw [tok.list_ofFn_infTokenize_eq_emit_hittingTime s i]
  exact htake.symm

/-- `tok.infTokenize s i` depends only on any prefix emitting at least `i + 1` tokens. -/
theorem infTokenize_eq_of_prefix_eq {s s' : ℕ → S} {n i : ℕ}
    (hpref : charPrefix s' n = charPrefix s n)
    (hlen : i + 1 ≤ (tok.emit (charPrefix s n)).length) :
    tok.infTokenize s' i = tok.infTokenize s i := by
  have hlt : i < (tok.emit (charPrefix s n)).length := hlen
  have hlt' : i < (tok.emit (charPrefix s' n)).length := by simpa [hpref] using hlt
  rw [tok.infTokenize_eq_getElem_of_lt_length s' hlt',
    tok.infTokenize_eq_getElem_of_lt_length s hlt]
  congr 2

/-- `tok.infTokenize s i` depends only on `charPrefix s (i.succ * tok.maxTokenLen)`. -/
theorem infTokenize_depends_on_prefix_maxTokenLen {s s' : ℕ → S} (i : ℕ)
    (hpref : charPrefix s' (i.succ * tok.maxTokenLen) = charPrefix s (i.succ * tok.maxTokenLen)) :
    tok.infTokenize s' i = tok.infTokenize s i := by
  have hle : tok.hittingTime s (i + 1) ≤ (i + 1) * tok.maxTokenLen :=
    tok.hittingTime_le_mul_maxTokenLen s (i + 1)
  have hlen : i + 1 ≤ (tok.emit (charPrefix s ((i + 1) * tok.maxTokenLen))).length := by
    have h := tok.length_emit_charPrefix_mono s hle
    rwa [tok.length_emit_hittingTime] at h
  exact tok.infTokenize_eq_of_prefix_eq hpref hlen

/-- `tok.infTokenize s i` depends only on `charPrefix s (i.succ * tok.bound)`. -/
theorem infTokenize_depends_on_prefix {s s' : ℕ → S} (i : ℕ)
    (hpref : charPrefix s' (i.succ * tok.bound) = charPrefix s (i.succ * tok.bound)) :
    tok.infTokenize s' i = tok.infTokenize s i := by
  have hle : tok.hittingTime s (i + 1) ≤ (i + 1) * tok.bound := tok.hittingTime_le_mul s (i + 1)
  have hlen : i + 1 ≤ (tok.emit (charPrefix s ((i + 1) * tok.bound))).length := by
    have h := tok.length_emit_charPrefix_mono s hle
    rwa [tok.length_emit_hittingTime] at h
  exact tok.infTokenize_eq_of_prefix_eq hpref hlen

end HittingTimeAndStream

section CylinderEquivalence

variable {S X : Type*}

/-- Restricted injectivity on hitting-time prefixes of two streams. -/
theorem RestrictedInjective.hittingPrefix_eq {tok : SequentialTokenizer S X}
    (hinj : tok.RestrictedInjective) {s s' : ℕ → S} {i j : ℕ}
    (heq : tok.emit (charPrefix s (tok.hittingTime s i)) =
      tok.emit (charPrefix s' (tok.hittingTime s' j))) :
    charPrefix s (tok.hittingTime s i) = charPrefix s' (tok.hittingTime s' j) :=
  hinj (tok.hittingTime_isHittingPrefix s i) (tok.hittingTime_isHittingPrefix s' j) heq

/-- Under `RestrictedInjective`, agreement on the first `i` output tokens is equivalent to
agreement on the first `tok.hittingTime s i` input characters. -/
theorem RestrictedInjective.forall_infTokenize_iff_forall_charPrefix
    {tok : SequentialTokenizer S X} (hinj : tok.RestrictedInjective) (s s' : ℕ → S) (i : ℕ) :
    (∀ j : Fin i, tok.infTokenize s' j = tok.infTokenize s j) ↔
      ∀ k : Fin (tok.hittingTime s i), s' k = s k := by
  constructor
  · intro htok
    have hof : List.ofFn (fun j : Fin i ↦ tok.infTokenize s' j.1) =
        List.ofFn (fun j : Fin i ↦ tok.infTokenize s j.1) := by
      congr 1
      funext j
      exact htok j
    rw [tok.list_ofFn_infTokenize_eq_emit_hittingTime s' i,
      tok.list_ofFn_infTokenize_eq_emit_hittingTime s i] at hof
    have hchar := hinj.hittingPrefix_eq hof
    have hlen : tok.hittingTime s' i = tok.hittingTime s i := by
      have := congrArg List.length hchar
      simpa using this
    rw [hlen, charPrefix_eq_iff] at hchar
    exact hchar
  · intro hchar j
    have hpref : charPrefix s' (tok.hittingTime s i) = charPrefix s (tok.hittingTime s i) :=
      (charPrefix_eq_iff s s' (tok.hittingTime s i)).mpr hchar
    have hlen : j.1 + 1 ≤ (tok.emit (charPrefix s (tok.hittingTime s i))).length := by
      rw [tok.length_emit_hittingTime]
      exact j.isLt
    exact tok.infTokenize_eq_of_prefix_eq hpref hlen

/-- Cylinder event equivalence: under `RestrictedInjective`, the token-prefix cylinder event
`{s' | ∀ j : Fin i, tok.infTokenize s' j = tok.infTokenize s j}` equals the character-prefix
cylinder event `{s' | ∀ k : Fin (tok.hittingTime s i), s' k = s k}`. -/
theorem cylinder_infTokenize_eq_cylinder_charPrefix (tok : SequentialTokenizer S X)
    (hinj : tok.RestrictedInjective) (s : ℕ → S) (i : ℕ) :
    {s' : ℕ → S | ∀ j : Fin i, tok.infTokenize s' j = tok.infTokenize s j} =
      {s' : ℕ → S | ∀ k : Fin (tok.hittingTime s i), s' k = s k} := by
  ext s'
  exact hinj.forall_infTokenize_iff_forall_charPrefix s s' i

end CylinderEquivalence

section OfPrefixFreeDict

section GreedyParse

private noncomputable def greedyParse {S X : Type*} (D : X → List S)
    (hlen_pos : ∀ x : X, 1 ≤ (D x).length) (u : List S) : List X × List S :=
  @dite _ (∃ x : X, D x <+: u) (Classical.propDecidable _)
    (fun h ↦
      let x := Classical.choose h
      let r := u.drop (D x).length
      have hrx : D x ++ r = u := (List.prefix_append_drop (Classical.choose_spec h)).symm
      have hdec : r.length < u.length := by
        have hlen := congrArg List.length hrx
        rw [List.length_append] at hlen
        have hxpos := hlen_pos x
        omega
      let res := greedyParse D hlen_pos r
      (x :: res.1, res.2))
    (fun _ ↦ ([], u))
termination_by u.length
decreasing_by exact hdec

private lemma greedyParse_pos {S X : Type*} (D : X → List S)
    (hlen_pos : ∀ x : X, 1 ≤ (D x).length) {u : List S} (h : ∃ x : X, D x <+: u) :
    greedyParse D hlen_pos u =
      (Classical.choose h :: (greedyParse D hlen_pos (u.drop (D (Classical.choose h)).length)).1,
        (greedyParse D hlen_pos (u.drop (D (Classical.choose h)).length)).2) := by
  rw [greedyParse.eq_1]
  split_ifs
  rfl

private lemma greedyParse_neg {S X : Type*} (D : X → List S)
    (hlen_pos : ∀ x : X, 1 ≤ (D x).length) {u : List S} (h : ¬ ∃ x : X, D x <+: u) :
    greedyParse D hlen_pos u = ([], u) := by
  rw [greedyParse.eq_1]
  split_ifs
  rfl

private lemma greedyParse_spec {S X : Type*} (D : X → List S)
    (hlen_pos : ∀ x : X, 1 ≤ (D x).length) :
    ∀ (n : ℕ) (u : List S), u.length = n →
      ((greedyParse D hlen_pos u).1.map D).flatten ++
        (greedyParse D hlen_pos u).2 = u ∧
        ∀ x : X, ¬ D x <+: (greedyParse D hlen_pos u).2 := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu
    by_cases h : ∃ x : X, D x <+: u
    · rw [greedyParse_pos D hlen_pos h]
      set x := Classical.choose h
      set r := u.drop (D x).length
      have hrx : D x ++ r = u := (List.prefix_append_drop (Classical.choose_spec h)).symm
      have hdec : r.length < n := by
        have hlen := congrArg List.length hrx
        rw [List.length_append, hu] at hlen
        have hxpos := hlen_pos x
        omega
      obtain ⟨hrec, hno⟩ := ih r.length hdec r rfl
      refine ⟨?_, hno⟩
      dsimp only
      rw [List.map_cons, List.flatten_cons, List.append_assoc, hrec, hrx]
    · rw [greedyParse_neg D hlen_pos h]
      refine ⟨by simp, fun x hx ↦ h ⟨x, hx⟩⟩

private lemma greedyParse_unique {S X : Type*} (D : X → List S)
    (hpf : InformationTheory.IsPrefixFreeCode D) (hlen_pos : ∀ x : X, 1 ≤ (D x).length) :
    ∀ (ts : List X) (rem u : List S),
      (ts.map D).flatten ++ rem = u → (∀ x : X, ¬ D x <+: rem) →
      greedyParse D hlen_pos u = (ts, rem) := by
  intro ts
  induction ts with
  | nil =>
    intro rem u hu hrem
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hu
    subst hu
    exact greedyParse_neg D hlen_pos fun ⟨x, hx⟩ ↦ hrem x hx
  | cons x ts ih =>
    intro rem u hu hrem
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hu
    have hex : ∃ y : X, D y <+: u := ⟨x, ⟨(ts.map D).flatten ++ rem, hu⟩⟩
    rw [greedyParse_pos D hlen_pos hex]
    set x₀ := Classical.choose hex
    set r := u.drop (D x₀).length
    have hrx₀ : D x₀ ++ r = u := (List.prefix_append_drop (Classical.choose_spec hex)).symm
    have hsame : D x₀ ++ r = D x ++ ((ts.map D).flatten ++ rem) := hrx₀.trans hu.symm
    have hx_eq : x₀ = x := by
      have hpf' := InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hpf
      rcases List.append_eq_append_iff.mp hsame with ⟨t, ht, -⟩ | ⟨t, ht, -⟩
      · exact hpf' x₀ x ⟨t, ht.symm⟩
      · exact (hpf' x x₀ ⟨t, ht.symm⟩).symm
    subst hx_eq
    rw [ih rem r (List.append_cancel_left hsame).symm hrem]

private lemma greedyParse_append {S X : Type*} (D : X → List S)
    (hpf : InformationTheory.IsPrefixFreeCode D) (hlen_pos : ∀ x : X, 1 ≤ (D x).length)
    (u v : List S) :
    greedyParse D hlen_pos (u ++ v) =
      ((greedyParse D hlen_pos u).1 ++
          (greedyParse D hlen_pos ((greedyParse D hlen_pos u).2 ++ v)).1,
        (greedyParse D hlen_pos ((greedyParse D hlen_pos u).2 ++ v)).2) := by
  obtain ⟨hu_rec, -⟩ := greedyParse_spec D hlen_pos u.length u rfl
  obtain ⟨hv_rec, hv_no⟩ :=
    greedyParse_spec D hlen_pos ((greedyParse D hlen_pos u).2 ++ v).length _ rfl
  apply greedyParse_unique D hpf hlen_pos _ _ (u ++ v) _ hv_no
  rw [List.map_append, List.flatten_append, List.append_assoc, hv_rec, ← List.append_assoc,
    hu_rec]

private lemma no_prefix_nil {S X : Type*} (D : X → List S)
    (hlen_pos : ∀ x : X, 1 ≤ (D x).length) : ∀ x : X, ¬ D x <+: ([] : List S) := fun x hx ↦ by
  have hlen := hx.length_le
  simp only [List.length_nil] at hlen
  have hxpos := hlen_pos x
  omega

private lemma greedyParse_step_len_le {S X : Type*} (D : X → List S)
    (hlen_pos : ∀ x : X, 1 ≤ (D x).length) {rem : List S} (hrem : ∀ x : X, ¬ D x <+: rem)
    (s : S) :
    (greedyParse D hlen_pos (rem ++ [s])).1.length ≤ 1 ∧
      ((greedyParse D hlen_pos (rem ++ [s])).1 ≠ [] →
        (greedyParse D hlen_pos (rem ++ [s])).2 = []) := by
  obtain ⟨hrec, -⟩ := greedyParse_spec D hlen_pos (rem ++ [s]).length (rem ++ [s]) rfl
  rcases hparse : (greedyParse D hlen_pos (rem ++ [s])).1 with _ | ⟨x₁, ts'⟩
  · simp
  · rw [hparse] at hrec
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hrec
    have hlen_eq := congrArg List.length hrec
    simp only [List.length_append, List.length_singleton] at hlen_eq
    have htail_zero : ((ts'.map D).flatten ++
        (greedyParse D hlen_pos (rem ++ [s])).2).length = 0 := by
      by_contra hpos
      rw [List.length_append] at hpos
      have hx₁_le : (D x₁).length ≤ rem.length := by omega
      have hx₁_pref : D x₁ <+: rem ++ [s] :=
        ⟨(ts'.map D).flatten ++ (greedyParse D hlen_pos (rem ++ [s])).2, hrec⟩
      exact hrem x₁ ((List.isPrefix_append_of_length hx₁_le).mp hx₁_pref)
    rw [List.length_append, Nat.add_eq_zero_iff] at htail_zero
    have hrem_nil : (greedyParse D hlen_pos (rem ++ [s])).2 = [] :=
      List.eq_nil_of_length_eq_zero htail_zero.2
    have hts_nil : ts' = [] := by
      rcases ts' with _ | ⟨x₂, _⟩
      · rfl
      · simp only [List.map_cons, List.flatten_cons, List.length_append] at htail_zero
        have hx₂ := hlen_pos x₂
        omega
    subst hts_nil
    exact ⟨by simp, fun _ ↦ hrem_nil⟩

end GreedyParse

/-- Every codeword of a prefix-free dictionary covering all length-`maxLen` strings has length
`≤ maxLen`. -/
theorem ofPrefixFreeDict_codeword_length_le {S X : Type*} (D : X → List S)
    (hpf : InformationTheory.IsPrefixFreeCode D) (maxLen : ℕ)
    (hcover : ∀ w : List S, w.length = maxLen → ∃ x : X, D x <+: w) (x : X) :
    (D x).length ≤ maxLen := by
  by_contra hlt
  have hle : maxLen ≤ (D x).length := Nat.le_of_not_ge hlt
  obtain ⟨y, hy⟩ := hcover ((D x).take maxLen) (by simp [hle])
  have hyx : D y <+: D x := hy.trans (List.take_prefix maxLen (D x))
  have hy_eq : y = x := InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hpf y x hyx
  subst hy_eq
  have hlen := hy.length_le
  simp [hle] at hlen
  omega

/-- Construct a `SequentialTokenizer S X` by greedy left-to-right parsing over a prefix-free
dictionary `D : X → List S` whose codewords have length `≥ 1` and cover every string of
length `maxLen`. -/
noncomputable def ofPrefixFreeDict {S X : Type*} (D : X → List S)
    (hpf : InformationTheory.IsPrefixFreeCode D) (hlen_pos : ∀ x : X, 1 ≤ (D x).length)
    (maxLen : ℕ) (hmax_pos : 1 ≤ maxLen)
    (hcover : ∀ w : List S, w.length = maxLen → ∃ x : X, D x <+: w) :
    SequentialTokenizer S X where
  emit u := (greedyParse D hlen_pos u).1
  maxTokenLen := maxLen
  one_le_maxTokenLen := hmax_pos
  emit_nil := by
    rw [greedyParse_unique D hpf hlen_pos [] [] [] (by simp) (no_prefix_nil D hlen_pos)]
  emit_prefix_mono := by
    rintro u v ⟨t, rfl⟩
    rw [greedyParse_append D hpf hlen_pos]
    exact List.prefix_append _ _
  emit_step_le := fun u s ↦ by
    rw [greedyParse_append D hpf hlen_pos, List.length_append]
    obtain ⟨_, hrem_no⟩ := greedyParse_spec D hlen_pos u.length u rfl
    have hle := (greedyParse_step_len_le D hlen_pos hrem_no s).1
    omega
  emit_unbounded := fun s n ↦ by
    set u := charPrefix s n
    set rem := (greedyParse D hlen_pos u).2
    obtain ⟨-, hrem_no⟩ := greedyParse_spec D hlen_pos u.length u rfl
    have hrem_lt : rem.length < maxLen := by
      by_contra hge
      have hle : maxLen ≤ rem.length := not_lt.mp hge
      obtain ⟨x, hx⟩ := hcover (rem.take maxLen) (by simp [hle])
      exact hrem_no x (hx.trans (List.take_prefix maxLen rem))
    refine ⟨maxLen - rem.length, Nat.sub_le maxLen rem.length, ?_⟩
    let v : List S := List.ofFn (fun j : Fin (maxLen - rem.length) ↦ s (n + j.1))
    rw [charPrefix_add s n _, greedyParse_append D hpf hlen_pos, List.length_append]
    suffices hne : (greedyParse D hlen_pos (rem ++ v)).1 ≠ [] by
      have hpos := List.length_pos_of_ne_nil hne
      change (greedyParse D hlen_pos u).1.length + 1 ≤
        (greedyParse D hlen_pos u).1.length + (greedyParse D hlen_pos (rem ++ v)).1.length
      omega
    intro hnil
    obtain ⟨hrec, hno⟩ := greedyParse_spec D hlen_pos (rem ++ v).length (rem ++ v) rfl
    rw [hnil, List.map_nil, List.flatten_nil, List.nil_append] at hrec
    rw [hrec] at hno
    have hlen_rv : (rem ++ v).length = maxLen := by
      have hv_len : v.length = maxLen - rem.length := List.length_ofFn
      rw [List.length_append, hv_len]
      omega
    obtain ⟨x, hx⟩ := hcover (rem ++ v) hlen_rv
    exact hno x hx

section OfPrefixFreeDictAPI

variable {S X : Type*} {D : X → List S}
  {hpf : InformationTheory.IsPrefixFreeCode D} {hlen_pos : ∀ x : X, 1 ≤ (D x).length}
  {maxLen : ℕ} {hmax_pos : 1 ≤ maxLen}
  {hcover : ∀ w : List S, w.length = maxLen → ∃ x : X, D x <+: w}

/-- The `maxTokenLen` field of `ofPrefixFreeDict` equals `maxLen`. -/
@[simp] theorem ofPrefixFreeDict_maxTokenLen :
    (ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).maxTokenLen = maxLen := by
  rfl

/-- The `bound` of `ofPrefixFreeDict` equals `maxLen + 1`. -/
@[simp] theorem ofPrefixFreeDict_bound :
    (ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).bound = maxLen + 1 := by
  rw [bound_def, ofPrefixFreeDict_maxTokenLen]

/-- Unique characterization of `emit` for `ofPrefixFreeDict` from any valid decomposition
`u = (ts.map D).flatten ++ rem` with no codeword prefix in `rem`. -/
theorem ofPrefixFreeDict_emit_eq {ts : List X} {rem u : List S}
    (hu : (ts.map D).flatten ++ rem = u) (hrem : ∀ x : X, ¬ D x <+: rem) :
    (ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).emit u = ts := by
  change (greedyParse D hlen_pos u).1 = ts
  rw [greedyParse_unique D hpf hlen_pos ts rem u hu hrem]

/-- If no codeword of `D` is a prefix of `u`, then `ofPrefixFreeDict` emits `[]` on `u`. -/
theorem ofPrefixFreeDict_emit_eq_nil_of_no_prefix {u : List S} (hu : ∀ x : X, ¬ D x <+: u) :
    (ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).emit u = [] :=
  ofPrefixFreeDict_emit_eq (by simp) hu

/-- Emitting on `D x ++ v` prepends `x` to the emission on `v`. -/
theorem ofPrefixFreeDict_emit_append_codeword (x : X) (v : List S) :
    (ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).emit (D x ++ v) =
      x :: (ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).emit v := by
  change (greedyParse D hlen_pos (D x ++ v)).1 = x :: (greedyParse D hlen_pos v).1
  obtain ⟨hv_rec, hv_no⟩ := greedyParse_spec D hlen_pos v.length v rfl
  have hrec : ((x :: (greedyParse D hlen_pos v).1).map D).flatten ++
      (greedyParse D hlen_pos v).2 = D x ++ v := by
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, hv_rec]
  rw [greedyParse_unique D hpf hlen_pos _ _ (D x ++ v) hrec hv_no]

/-- Hitting-time prefixes of `ofPrefixFreeDict` are precisely exact concatenations of codewords
`(ts.map D).flatten`. -/
theorem ofPrefixFreeDict_isHittingPrefix_iff (u : List S) :
    (ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).IsHittingPrefix u ↔
      ∃ ts : List X, u = (ts.map D).flatten := by
  let tok := ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover
  change tok.IsHittingPrefix u ↔ _
  rw [tok.isHittingPrefix_iff]
  constructor
  · intro hu
    rcases hu with rfl | hlt
    · exact ⟨[], by simp⟩
    · refine ⟨tok.emit u, ?_⟩
      have hu_ne : u ≠ [] := by
        rintro rfl
        simp at hlt
      let u₀ := u.dropLast
      let s := u.getLast hu_ne
      have hu_eq : u = u₀ ++ [s] := (List.dropLast_append_getLast hu_ne).symm
      set rem₀ := (greedyParse D hlen_pos u₀).2
      obtain ⟨_, hu₀_no⟩ := greedyParse_spec D hlen_pos u₀.length u₀ rfl
      have hparse : greedyParse D hlen_pos u =
          ((greedyParse D hlen_pos u₀).1 ++ (greedyParse D hlen_pos (rem₀ ++ [s])).1,
            (greedyParse D hlen_pos (rem₀ ++ [s])).2) := by
        rw [hu_eq]
        exact greedyParse_append D hpf hlen_pos u₀ [s]
      have hstep_ne : (greedyParse D hlen_pos (rem₀ ++ [s])).1 ≠ [] := by
        intro hnil
        change (greedyParse D hlen_pos u₀).1.length < (greedyParse D hlen_pos u).1.length at hlt
        rw [hparse, hnil, List.append_nil] at hlt
        dsimp only at hlt
        omega
      have hrem_nil : (greedyParse D hlen_pos (rem₀ ++ [s])).2 = [] :=
        (greedyParse_step_len_le D hlen_pos hu₀_no s).2 hstep_ne
      obtain ⟨hu_rec, -⟩ := greedyParse_spec D hlen_pos u.length u rfl
      have hrem_u : (greedyParse D hlen_pos u).2 = [] := by
        rw [hparse]
        exact hrem_nil
      rw [hrem_u, List.append_nil] at hu_rec
      exact hu_rec.symm
  · rintro ⟨ts, rfl⟩
    induction ts using List.reverseRecOn with
    | nil => simp
    | append_singleton ts x _ =>
      rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
      set p := (ts.map D).flatten
      right
      have hdrop_eq : (p ++ D x).dropLast = p ++ (D x).dropLast :=
        List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos (hlen_pos x))
      have hrem_drop : ∀ y : X, ¬ D y <+: (D x).dropLast := fun y hy ↦ by
        have hy_eq : y = x := InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hpf y x
          (hy.trans (List.dropLast_prefix (D x)))
        subst hy_eq
        have hlen := hy.length_le
        rw [List.length_dropLast] at hlen
        have hx := hlen_pos y
        omega
      have hemit_drop : tok.emit (p ++ D x).dropLast = ts := by
        rw [hdrop_eq]
        exact ofPrefixFreeDict_emit_eq rfl hrem_drop
      have hemit_full : tok.emit (p ++ D x) = ts ++ [x] :=
        ofPrefixFreeDict_emit_eq (rem := []) (by simp [p]) (no_prefix_nil D hlen_pos)
      rw [hemit_drop, hemit_full, List.length_append, List.length_singleton]
      exact Nat.lt_succ_self ts.length

/-- Every prefix-free dictionary tokenizer satisfies `RestrictedInjective`. -/
theorem ofPrefixFreeDict_restrictedInjective :
    (ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).RestrictedInjective := by
  let tok := ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover
  change tok.RestrictedInjective
  rw [tok.restrictedInjective_def]
  intro u v hu hv heq
  obtain ⟨tsu, rfl⟩ := (ofPrefixFreeDict_isHittingPrefix_iff u).mp hu
  obtain ⟨tsv, rfl⟩ := (ofPrefixFreeDict_isHittingPrefix_iff v).mp hv
  have hemit_u : tok.emit (tsu.map D).flatten = tsu :=
    ofPrefixFreeDict_emit_eq (rem := []) (by simp) (no_prefix_nil D hlen_pos)
  have hemit_v : tok.emit (tsv.map D).flatten = tsv :=
    ofPrefixFreeDict_emit_eq (rem := []) (by simp) (no_prefix_nil D hlen_pos)
  rw [hemit_u, hemit_v] at heq
  rw [heq]

end OfPrefixFreeDictAPI

end OfPrefixFreeDict

end SequentialTokenizer

section BoolThreeExample

/-- Prefix-free 3-token Boolean code: `0 ↦ [false]`, `1 ↦ [true, false]`, `2 ↦ [true, true]`. -/
def boolThreeCode : Fin 3 → List Bool
  | 0 => [false]
  | 1 => [true, false]
  | 2 => [true, true]

/-- `boolThreeCode` is an injective prefix-free source code. -/
theorem boolThreeCode_isPrefixFreeCode : InformationTheory.IsPrefixFreeCode boolThreeCode := by
  rw [InformationTheory.isPrefixFreeCode_iff_forall_prefix]
  intro x₁ x₂ hpref
  fin_cases x₁ <;> fin_cases x₂ <;> simp_all [boolThreeCode]

private lemma boolThreeCode_length_pos (x : Fin 3) : 1 ≤ (boolThreeCode x).length := by
  fin_cases x <;> simp [boolThreeCode]

private lemma boolThreeCode_cover (w : List Bool) (hw : w.length = 2) :
    ∃ x : Fin 3, boolThreeCode x <+: w := by
  rcases w with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩ <;> simp at hw
  cases b₀
  · exact ⟨0, [b₁], rfl⟩
  · cases b₁
    · exact ⟨1, [], rfl⟩
    · exact ⟨2, [], rfl⟩

/-- Non-trivial variable-length tokenizer `Bool → Fin 3` (`maxTokenLen = 2`, `bound = 3`). -/
noncomputable def boolThreeTokenizer : SequentialTokenizer Bool (Fin 3) :=
  SequentialTokenizer.ofPrefixFreeDict boolThreeCode boolThreeCode_isPrefixFreeCode
    boolThreeCode_length_pos 2 (by omega) boolThreeCode_cover

/-- The maximum token character length of `boolThreeTokenizer` is `2`. -/
@[simp] theorem boolThreeTokenizer_maxTokenLen : boolThreeTokenizer.maxTokenLen = 2 := by
  rw [boolThreeTokenizer, SequentialTokenizer.ofPrefixFreeDict_maxTokenLen]

/-- The strict token-length upper bound of `boolThreeTokenizer` is `3`. -/
@[simp] theorem boolThreeTokenizer_bound : boolThreeTokenizer.bound = 3 := by
  rw [SequentialTokenizer.bound_def, boolThreeTokenizer_maxTokenLen]

/-- `boolThreeTokenizer` is injective when restricted to hitting-time prefixes. -/
theorem boolThreeTokenizer_restrictedInjective : boolThreeTokenizer.RestrictedInjective :=
  SequentialTokenizer.ofPrefixFreeDict_restrictedInjective

/-- Prepending `false` emits token `0`. -/
@[simp] theorem boolThreeTokenizer_emit_false_cons (v : List Bool) :
    boolThreeTokenizer.emit (false :: v) = 0 :: boolThreeTokenizer.emit v := by
  simpa [boolThreeTokenizer, boolThreeCode] using
    SequentialTokenizer.ofPrefixFreeDict_emit_append_codeword (D := boolThreeCode)
      (hpf := boolThreeCode_isPrefixFreeCode) (hlen_pos := boolThreeCode_length_pos)
      (maxLen := 2) (hmax_pos := by omega) (hcover := boolThreeCode_cover) 0 v

/-- Prepending `true, false` emits token `1`. -/
@[simp] theorem boolThreeTokenizer_emit_true_false_cons (v : List Bool) :
    boolThreeTokenizer.emit (true :: false :: v) = 1 :: boolThreeTokenizer.emit v := by
  simpa [boolThreeTokenizer, boolThreeCode] using
    SequentialTokenizer.ofPrefixFreeDict_emit_append_codeword (D := boolThreeCode)
      (hpf := boolThreeCode_isPrefixFreeCode) (hlen_pos := boolThreeCode_length_pos)
      (maxLen := 2) (hmax_pos := by omega) (hcover := boolThreeCode_cover) 1 v

/-- Prepending `true, true` emits token `2`. -/
@[simp] theorem boolThreeTokenizer_emit_true_true_cons (v : List Bool) :
    boolThreeTokenizer.emit (true :: true :: v) = 2 :: boolThreeTokenizer.emit v := by
  simpa [boolThreeTokenizer, boolThreeCode] using
    SequentialTokenizer.ofPrefixFreeDict_emit_append_codeword (D := boolThreeCode)
      (hpf := boolThreeCode_isPrefixFreeCode) (hlen_pos := boolThreeCode_length_pos)
      (maxLen := 2) (hmax_pos := by omega) (hcover := boolThreeCode_cover) 2 v

/-- On the incomplete prefix `[true]`, `boolThreeTokenizer` emits no tokens (`[]`). -/
@[simp] theorem boolThreeTokenizer_emit_singleton_true :
    boolThreeTokenizer.emit [true] = [] := by
  apply SequentialTokenizer.ofPrefixFreeDict_emit_eq_nil_of_no_prefix
  intro x hx
  fin_cases x <;> simp_all [boolThreeCode]

/-- `boolThreeTokenizer.emit [true] = boolThreeTokenizer.emit []`: a truncated sequence waiting
for an additional symbol emits the same output as the preceding prefix. -/
theorem boolThreeTokenizer_emit_singleton_true_eq_emit_nil :
    boolThreeTokenizer.emit [true] = boolThreeTokenizer.emit [] := by
  simp [boolThreeTokenizer.emit_nil]

/-- `boolThreeTokenizer.emit [false, true] = boolThreeTokenizer.emit [false]`: example of
`T(s_n) = T(s_{n+1})` on arbitrary truncated prefixes. -/
theorem boolThreeTokenizer_emit_false_true :
    boolThreeTokenizer.emit [false, true] = boolThreeTokenizer.emit [false] := by
  simp [boolThreeTokenizer.emit_nil]

/-- `boolThreeTokenizer.emit` is not injective on arbitrary finite character prefixes. -/
theorem boolThreeTokenizer_emit_not_injective : ¬ Function.Injective boolThreeTokenizer.emit := by
  intro hinj
  have h := hinj boolThreeTokenizer_emit_singleton_true_eq_emit_nil
  simp at h

end BoolThreeExample

end Papers.arxiv_2306_04050
