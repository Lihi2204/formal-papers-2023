module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Jana Lepšová,
   "Dumont-Thomas complement numeration systems for $\mathbb{Z}$", arXiv:2302.14481,
   https://arxiv.org/abs/2302.14481, DOI: https://doi.org/10.5281/zenodo.14340125. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14481.Defs
public import Mathlib.Data.List.Shortlex

/-!
# Extensions of Dumont–Thomas Automaton and Tail Results

Formalization of Section 3.1 ("Some extensions of Dumont--Thomas results") of Labbé–Lepšová
(`arXiv:2302.14481`):

* Digit words `admissibleDigits` extracted from `x`-admissible sequences, feeding into
  `letterAutomaton η x` (`admissibleSeq_eval_take`, Lemma 3.6).
* Converse path-to-admissible-sequence extraction from `letterAutomaton η x`
  (`exists_isLetterAdmissibleSeq_of_mem_accepts`, Lemma 3.8).
* Existence and uniqueness of `x`-admissible decompositions for proper prefixes of `η^p(x)`
  (`existsUnique_admissibleSeq_prefix_iterWord`, Lemma 3.9), defining `tail` (`tailSeq`, `tail`).
* Automaton evaluation of `tail` (`letterAutomaton_eval_tail`, Lemma 3.11) and lexicographic
  order preservation on `tail` (`tail_eq_iff`, `tail_lex_iff_lt`, Lemma 3.12).

## Source correspondence

Corresponds to `main.tex` Section 3.1:
* Lemma 3.6 (`lemma:admissible-feed-into-automaton`, L660–690): `admissibleSeq_eval_take`.
* Remark 3.7 (L671–677): concatenation notation `\odot` in digit words.
* Lemma 3.8 (`lem:automaton-language-is-admissible`, L693–735):
  `exists_isLetterAdmissibleSeq_of_mem_accepts`.
* Lemma 3.9 (`lem:when-m-prefix-of-eta-p-a`, L743–799) & Equation (3.1):
  `existsUnique_admissibleSeq_prefix_iterWord`, `admissibleWord_eq_of_sum_eq_prefix_iterWord`.
* Definition of `\tail` (L801–815): `tailSeq`, `tail`, `tail_zero`.
* Lemma 3.11 (`lem:automaton_q_r`, L883–909): `letterAutomaton_eval_tail`.
* Lemma 3.12 (`lem:lexico-order-on-admissible-seq`, L921–1004): `tail_eq_iff`, `tail_lex_iff_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14481

open AutomaticSequence WordMorphism

section AutomatonAndAdmissible

variable {A : Type*} [Fintype A]

/-- Every word component `(seq i).1` of an `x`-admissible sequence has length strictly less than
`η.maxImageLen`. -/
theorem length_fst_lt_of_isLetterAdmissibleSeq {η : WordMorphism A} {x : A} {k : ℕ}
    {seq : Fin k → List A × A} (hseq : η.IsLetterAdmissibleSeq x seq) (i : Fin k) :
    (seq i).1.length < η.maxImageLen := by
  rcases isLetterAdmissibleSeq_iff.mp hseq with ⟨hadm, htop⟩
  have hadm' := isAdmissibleSeq_iff.mp hadm
  have hi_lt := i.isLt
  by_cases hi : i.1 + 1 < k
  · have hpref := hadm' i hi
    have hle := hpref.length_le
    have hmax := η.length_mapLetter_le_maxImageLen (seq ⟨i.1 + 1, hi⟩).2
    simp only [List.length_append, List.length_singleton] at hle
    omega
  · have hik : i = ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
      ext; simp; omega
    have hpref := htop (by omega : 0 < k)
    rw [← hik] at hpref
    have hle := hpref.length_le
    have hmax := η.length_mapLetter_le_maxImageLen x
    simp only [List.length_append, List.length_singleton] at hle
    omega

/-- The MSD-first word `|m_{k-1}| ⊙ ⋯ ⊙ |m_0|` over `Fin η.maxImageLen` associated with an
`x`-admissible sequence `seq : Fin k → List A × A`. -/
def admissibleDigits {η : WordMorphism A} {x : A} {k : ℕ}
    (seq : Fin k → List A × A) (hseq : η.IsLetterAdmissibleSeq x seq) :
    List (Fin η.maxImageLen) :=
  List.ofFn fun j : Fin k ↦
    ⟨(seq ⟨k - 1 - j.1, by omega⟩).1.length,
      length_fst_lt_of_isLetterAdmissibleSeq hseq ⟨k - 1 - j.1, by omega⟩⟩

theorem admissibleDigits_def {η : WordMorphism A} {x : A} {k : ℕ}
    (seq : Fin k → List A × A) (hseq : η.IsLetterAdmissibleSeq x seq) :
    admissibleDigits seq hseq =
      List.ofFn fun j : Fin k ↦
        ⟨(seq ⟨k - 1 - j.1, by omega⟩).1.length,
          length_fst_lt_of_isLetterAdmissibleSeq hseq ⟨k - 1 - j.1, by omega⟩⟩ := by
  rw [admissibleDigits]

@[simp]
theorem length_admissibleDigits {η : WordMorphism A} {x : A} {k : ℕ}
    (seq : Fin k → List A × A) (hseq : η.IsLetterAdmissibleSeq x seq) :
    (admissibleDigits seq hseq).length = k := by
  simp [admissibleDigits_def]

@[simp]
theorem getElem_admissibleDigits {η : WordMorphism A} {x : A} {k : ℕ}
    (seq : Fin k → List A × A) (hseq : η.IsLetterAdmissibleSeq x seq)
    {j : ℕ} (hj : j < (admissibleDigits seq hseq).length) :
    ((admissibleDigits seq hseq)[j]).1 =
      (seq ⟨k - 1 - j, by rw [length_admissibleDigits] at hj; omega⟩).1.length := by
  rw [length_admissibleDigits] at hj
  simp [admissibleDigits_def]

/-- Concatenation decomposition of `admissibleDigits` for split `k₁ + k₂` sequences (top `k₂`
indices concatenated before bottom `k₁` indices). -/
theorem admissibleDigits_add {η : WordMorphism A} {x : A} {k₁ k₂ : ℕ} (hk₂ : 0 < k₂)
    {seq : Fin (k₁ + k₂) → List A × A} (hseq : η.IsLetterAdmissibleSeq x seq) :
    admissibleDigits seq hseq =
      admissibleDigits (fun j : Fin k₂ ↦ seq ⟨k₁ + j.1, by omega⟩) (hseq.top_shift) ++
        admissibleDigits (fun j : Fin k₁ ↦ seq ⟨j.1, by omega⟩) (hseq.bot_take hk₂) := by
  refine List.ext_getElem (by simp [Nat.add_comm]) fun j hj₁ hj₂ ↦ ?_
  have hj : j < k₁ + k₂ := by simpa using hj₁
  have htop_len : (admissibleDigits (fun j : Fin k₂ ↦ seq ⟨k₁ + j.1, by omega⟩)
      hseq.top_shift).length = k₂ := length_admissibleDigits _ _
  have hbot_len : (admissibleDigits (fun j : Fin k₁ ↦ seq ⟨j.1, by omega⟩)
      (hseq.bot_take hk₂)).length = k₁ := length_admissibleDigits _ _
  have hopt : (admissibleDigits seq hseq)[j]? =
      (admissibleDigits (fun j : Fin k₂ ↦ seq ⟨k₁ + j.1, by omega⟩) (hseq.top_shift) ++
        admissibleDigits (fun j : Fin k₁ ↦ seq ⟨j.1, by omega⟩) (hseq.bot_take hk₂))[j]? := by
    rw [List.getElem?_eq_getElem hj₁]
    by_cases hj2 : j < k₂
    · rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
        Option.some.injEq]
      apply Fin.ext
      simp only [getElem_admissibleDigits]
      exact congrArg (fun idx ↦ (seq idx).1.length) (Fin.ext (by simp; omega))
    · rw [List.getElem?_append_right (by omega), htop_len, List.getElem?_eq_getElem (by omega),
        Option.some.injEq]
      apply Fin.ext
      simp only [getElem_admissibleDigits]
      exact congrArg (fun idx ↦ (seq idx).1.length) (Fin.ext (by simp; omega))
  rw [List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂, Option.some.injEq] at hopt
  exact hopt

/-- Feeding the digit prefix `|m_{k-1}| ⊙ ⋯ ⊙ |m_i|` of an `x`-admissible sequence into
`letterAutomaton η x` lands in state `a_i`. -/
theorem admissibleSeq_eval_take {η : WordMorphism A} {x : A} {k : ℕ}
    (seq : Fin k → List A × A) (hseq : η.IsLetterAdmissibleSeq x seq) (i : Fin k) :
    (letterAutomaton η x).eval ((admissibleDigits seq hseq).take (k - i.1)) =
      some (seq i).2 := by
  suffices h : ∀ m : ℕ, (hm : m < k) →
      (letterAutomaton η x).eval ((admissibleDigits seq hseq).take (m + 1)) =
        some (seq ⟨k - 1 - m, by omega⟩).2 by
    have hi := i.isLt
    have hsub := h (k - 1 - i.1) (by omega)
    have hid1 : k - 1 - i.1 + 1 = k - i.1 := by omega
    have hid2 : (⟨k - 1 - (k - 1 - i.1), by omega⟩ : Fin k) = i := by
      ext; simp; omega
    rw [hid1, hid2] at hsub
    exact hsub
  intro m hm
  have hk_pos : 0 < k := Nat.zero_lt_of_lt hm
  rcases isLetterAdmissibleSeq_iff.mp hseq with ⟨hadm, htop_adm⟩
  have hadm' := isAdmissibleSeq_iff.mp hadm
  induction m with
  | zero =>
    have htake : (admissibleDigits seq hseq).take 1 =
        [(admissibleDigits seq hseq)[0]'(by simp [hk_pos])] := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero, List.nil_append,
        List.getElem?_eq_getElem (by simp [hk_pos]), Option.toList_some]
    rw [htake, PartialDFA.eval_def, letterAutomaton_start, PartialDFA.evalFrom_some_cons,
      PartialDFA.evalFrom_nil, letterAutomaton_step, getElem_admissibleDigits]
    rcases htop_adm hk_pos with ⟨t, ht⟩
    let len0 := (seq ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩).1.length
    have hget := congrArg (·[len0]?) ht
    rw [List.getElem?_append_left (by simp [len0]), List.getElem?_append_right (by simp [len0]),
      Nat.sub_self, List.getElem?_cons_zero] at hget
    simpa [len0, Nat.sub_zero] using hget.symm
  | succ m ih =>
    have hlt_len : m + 1 < (admissibleDigits seq hseq).length := by simp; omega
    have htake : (admissibleDigits seq hseq).take (m + 1 + 1) =
        (admissibleDigits seq hseq).take (m + 1) ++
          [(admissibleDigits seq hseq)[m + 1]'hlt_len] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt_len, Option.toList_some]
    rw [htake, PartialDFA.eval_def, PartialDFA.evalFrom_append, ← PartialDFA.eval_def,
      ih (by omega), PartialDFA.evalFrom_some_cons, PartialDFA.evalFrom_nil,
      letterAutomaton_step, getElem_admissibleDigits]
    have hstep := hadm' ⟨k - 1 - (m + 1), by omega⟩ (by simp only; omega)
    have hidx : (⟨(k - 1 - (m + 1)) + 1, by omega⟩ : Fin k) =
        ⟨k - 1 - m, by omega⟩ := by
      ext; simp; omega
    rw [hidx] at hstep
    rcases hstep with ⟨t, ht⟩
    let lenm := (seq ⟨k - 1 - (m + 1), by omega⟩).1.length
    have hget := congrArg (·[lenm]?) ht
    rw [List.getElem?_append_left (by simp [lenm]), List.getElem?_append_right (by simp [lenm]),
      Nat.sub_self, List.getElem?_cons_zero] at hget
    simpa [lenm] using hget.symm

/-- Evaluating `letterAutomaton η x` on the full digit word of an `x`-admissible sequence yields
`some a_0`. -/
theorem admissibleSeq_eval {η : WordMorphism A} {x : A} {k : ℕ} (hk : 0 < k)
    (seq : Fin k → List A × A) (hseq : η.IsLetterAdmissibleSeq x seq) :
    (letterAutomaton η x).eval (admissibleDigits seq hseq) = some (seq ⟨0, hk⟩).2 := by
  have h := admissibleSeq_eval_take seq hseq ⟨0, hk⟩
  have hlen : k - (⟨0, hk⟩ : Fin k).1 = (admissibleDigits seq hseq).length := by simp
  rw [hlen, List.take_length] at h
  exact h

/-- Every `x`-admissible digit word is accepted by `letterAutomaton η x`. -/
theorem admissibleDigits_mem_accepts {η : WordMorphism A} {x : A} {k : ℕ} (hk : 0 < k)
    (seq : Fin k → List A × A) (hseq : η.IsLetterAdmissibleSeq x seq) :
    admissibleDigits seq hseq ∈ (letterAutomaton η x).accepts :=
  (PartialDFA.mem_accepts_iff _ _).mpr ⟨(seq ⟨0, hk⟩).2, by simp, admissibleSeq_eval hk seq hseq⟩

/-- Every nonempty word accepted by `letterAutomaton η x` is the digit word of an
`x`-admissible sequence. -/
theorem exists_isLetterAdmissibleSeq_of_mem_accepts {η : WordMorphism A} {x : A}
    {v : List (Fin η.maxImageLen)} (hv_len : 0 < v.length)
    (hv : v ∈ (letterAutomaton η x).accepts) :
    ∃ (seq : Fin v.length → List A × A) (hseq : η.IsLetterAdmissibleSeq x seq),
      admissibleDigits seq hseq = v := by
  suffices h : ∀ k : ℕ, 0 < k → ∀ v : List (Fin η.maxImageLen), v.length = k →
      v ∈ (letterAutomaton η x).accepts →
      ∃ (seq : Fin k → List A × A) (hseq : η.IsLetterAdmissibleSeq x seq),
        admissibleDigits seq hseq = v by
    exact h v.length hv_len v rfl hv
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro v hv_len hv
    rcases List.length_eq_one_iff.mp hv_len with ⟨d, rfl⟩
    rcases (PartialDFA.mem_accepts_iff _ _).mp hv with ⟨a₀, _, heval⟩
    rw [PartialDFA.eval_def, letterAutomaton_start, PartialDFA.evalFrom_some_cons,
      PartialDFA.evalFrom_nil, letterAutomaton_step] at heval
    have hd_lt : d.1 < (η.mapLetter x).length := by
      by_contra! hge
      rw [List.getElem?_eq_none hge] at heval
      cases heval
    rw [List.getElem?_eq_getElem hd_lt, Option.some.injEq] at heval
    let m₀ := (η.mapLetter x).take d.1
    have hpref : m₀ ++ [a₀] <+: η.mapLetter x := by
      rw [← heval]
      have htake : (η.mapLetter x).take (d.1 + 1) = m₀ ++ [(η.mapLetter x)[d.1]'hd_lt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hd_lt, Option.toList_some]
      rw [← htake]
      exact List.take_prefix _ _
    let seq : Fin 1 → List A × A := fun _ ↦ (m₀, a₀)
    have hseq : η.IsLetterAdmissibleSeq x seq :=
      isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i hi ↦ by omega, fun _ ↦ hpref⟩
    refine ⟨seq, hseq, List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    apply Fin.ext
    simp [seq, m₀, Nat.min_eq_left hd_lt.le]
  | succ k hk ih =>
    intro v hv_len hv
    have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by rw [hv_len]; omega)
    let u := v.dropLast
    let d := v.getLast hv_ne
    have huv : u ++ [d] = v := List.dropLast_append_getLast hv_ne
    have hu_len : u.length = k := by simp [u, hv_len]
    rcases (PartialDFA.mem_accepts_iff _ _).mp hv with ⟨a₀, _, heval⟩
    rw [← huv, PartialDFA.eval_def, PartialDFA.evalFrom_append, ← PartialDFA.eval_def] at heval
    have hu_some : ∃ a₁ : A, (letterAutomaton η x).eval u = some a₁ := by
      cases h : (letterAutomaton η x).eval u with
      | none => rw [h, PartialDFA.evalFrom_none] at heval; cases heval
      | some a₁ => exact ⟨a₁, rfl⟩
    obtain ⟨a₁, ha₁⟩ := hu_some
    have hu_acc : u ∈ (letterAutomaton η x).accepts :=
      (PartialDFA.mem_accepts_iff _ _).mpr ⟨a₁, by simp, ha₁⟩
    obtain ⟨seq_u, hseq_u, hdig_u⟩ := ih u hu_len hu_acc
    have ha₁_eq : a₁ = (seq_u ⟨0, hk⟩).2 := by
      have hev := admissibleSeq_eval hk seq_u hseq_u
      rw [hdig_u, ha₁, Option.some.injEq] at hev
      exact hev
    subst ha₁_eq
    rw [ha₁, PartialDFA.evalFrom_some_cons, PartialDFA.evalFrom_nil,
      letterAutomaton_step] at heval
    have hd_lt : d.1 < (η.mapLetter (seq_u ⟨0, hk⟩).2).length := by
      by_contra! hge
      rw [List.getElem?_eq_none hge] at heval
      cases heval
    rw [List.getElem?_eq_getElem hd_lt, Option.some.injEq] at heval
    let m₀ := (η.mapLetter (seq_u ⟨0, hk⟩).2).take d.1
    have hpref : m₀ ++ [a₀] <+: η.mapLetter (seq_u ⟨0, hk⟩).2 := by
      rw [← heval]
      have htake : (η.mapLetter (seq_u ⟨0, hk⟩).2).take (d.1 + 1) =
          m₀ ++ [(η.mapLetter (seq_u ⟨0, hk⟩).2)[d.1]'hd_lt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hd_lt, Option.toList_some]
      rw [← htake]
      exact List.take_prefix _ _
    let seq : Fin (k + 1) → List A × A := Fin.cons (m₀, a₀) seq_u
    rcases isLetterAdmissibleSeq_iff.mp hseq_u with ⟨hadm_u, htop_u⟩
    have hadm_u' := isAdmissibleSeq_iff.mp hadm_u
    have hseq : η.IsLetterAdmissibleSeq x seq := by
      refine isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i hi ↦ ?_, fun _ ↦ ?_⟩
      · cases i using Fin.cases with
        | zero =>
          have h0 : seq 0 = (m₀, a₀) := Fin.cons_zero _ _
          have h1 : seq ⟨(0 : Fin (k + 1)).1 + 1, hi⟩ = seq_u ⟨0, hk⟩ := by
            have hmk : (⟨(0 : Fin (k + 1)).1 + 1, hi⟩ : Fin (k + 1)) =
                (⟨0, hk⟩ : Fin k).succ := by ext; simp
            rw [hmk]; exact Fin.cons_succ _ _ _
          rw [h0, h1]
          exact hpref
        | succ j =>
          have hj : j.1 + 1 < k := by simp at hi; omega
          have hstep := hadm_u' j hj
          have h1 : seq j.succ = seq_u j := Fin.cons_succ _ _ _
          have h2 : seq ⟨j.succ.1 + 1, hi⟩ = seq_u ⟨j.1 + 1, hj⟩ := by
            have hmk : (⟨j.succ.1 + 1, hi⟩ : Fin (k + 1)) = (⟨j.1 + 1, hj⟩ : Fin k).succ := by
              ext; simp
            rw [hmk]; exact Fin.cons_succ _ _ _
          rwa [h1, h2]
      · have hlast : (⟨k + 1 - 1, Nat.sub_lt (Nat.succ_pos k) Nat.zero_lt_one⟩ : Fin (k + 1)) =
            (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).succ := by
          ext; simp; omega
        rw [hlast]
        change (seq (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).succ).1 ++
          [(seq (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).succ).2] <+: η.mapLetter x
        rw [show seq (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).succ =
          seq_u ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ from Fin.cons_succ _ _ _]
        exact htop_u hk
    refine ⟨seq, hseq, List.ext_getElem (by simp [hv_len]) fun j hj₁ hj₂ ↦ ?_⟩
    have hj : j < k + 1 := by simpa [hv_len] using hj₂
    have hdig_len : (admissibleDigits seq hseq).length = k + 1 := length_admissibleDigits _ _
    have hopt : (admissibleDigits seq hseq)[j]? = v[j]? := by
      rw [← huv]
      by_cases hjk : j < k
      · have hlen_u : (admissibleDigits seq_u hseq_u).length = k := length_admissibleDigits _ _
        rw [List.getElem?_append_left (by omega), ← hdig_u,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          Option.some.injEq]
        apply Fin.ext
        simp only [getElem_admissibleDigits]
        have hidx : (⟨k + 1 - 1 - j, by omega⟩ : Fin (k + 1)) =
            (⟨k - 1 - j, by omega⟩ : Fin k).succ := by
          ext; simp; omega
        rw [hidx]
        change (seq (⟨k - 1 - j, by omega⟩ : Fin k).succ).1.length =
          (seq_u ⟨k - 1 - j, by omega⟩).1.length
        rw [show seq (⟨k - 1 - j, by omega⟩ : Fin k).succ =
          seq_u ⟨k - 1 - j, by omega⟩ from Fin.cons_succ _ _ _]
      · have hjk_eq : j = k := by omega
        subst hjk_eq
        rw [List.getElem?_append_right (by omega), hu_len, Nat.sub_self,
          List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega), Option.some.injEq]
        apply Fin.ext
        simp only [getElem_admissibleDigits]
        rw [show (⟨_, _⟩ : Fin (_ + 1)) = 0 from by ext; simp]
        rw [show seq 0 = (m₀, a₀) from Fin.cons_zero _ _]
        simp [m₀, Nat.min_eq_left hd_lt.le]
    rw [List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂, Option.some.injEq] at hopt
    exact hopt

end AutomatonAndAdmissible

section PrefixDecompAndTail

variable {A : Type*}

/-- Existence of an `x`-admissible decomposition of length `p ≥ 1` for a proper prefix `m` of
`η^p(x)`. -/
theorem exists_isLetterAdmissibleSeq_prefix_iterWord (η : WordMorphism A) {p : ℕ} (hp : 0 < p)
    (x : A) {m : List A} (hm : m <+: η.iterWord x p) (hmlt : m.length < (η.iterWord x p).length) :
    ∃ seq : Fin p → List A × A,
      η.IsLetterAdmissibleSeq x seq ∧ η.admissibleWord seq = m := by
  induction p, hp using Nat.le_induction generalizing x m with
  | base =>
    rw [iterWord_one] at hm hmlt
    let a₀ := (η.mapLetter x)[m.length]'hmlt
    have htake : (η.mapLetter x).take m.length = m := by
      rcases hm with ⟨t, ht⟩
      have := congrArg (List.take m.length) ht
      simpa using this.symm
    have hpref : m ++ [a₀] <+: η.mapLetter x := by
      have h1 : (η.mapLetter x).take (m.length + 1) = m ++ [a₀] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hmlt, Option.toList_some, htake]
      rw [← h1]
      exact List.take_prefix _ _
    refine ⟨fun _ ↦ (m, a₀),
      isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i hi ↦ by omega, fun _ ↦ hpref⟩,
      ?_⟩
    simp [admissibleWord_one]
  | succ p hp ih =>
    obtain ⟨m', a', m'', hma, hm'', hm''lt, hmeq⟩ :=
      η.exists_prefix_decomp_pow (by omega : 1 ≤ p + 1) hm hmlt
    rw [Nat.add_sub_cancel] at hm'' hm''lt hmeq
    obtain ⟨tail, htail_adm, htail_eq⟩ := ih a' hm'' hm''lt
    let seq : Fin (p + 1) → List A × A := Fin.snoc tail (m', a')
    rcases isLetterAdmissibleSeq_iff.mp htail_adm with ⟨htail_a, htail_top⟩
    have htail_a' := isAdmissibleSeq_iff.mp htail_a
    have hseq : η.IsLetterAdmissibleSeq x seq := by
      refine isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i hi ↦ ?_, fun _ ↦ ?_⟩
      · cases i using Fin.lastCases with
        | last => simp at hi
        | cast j =>
          have hj_lt := j.isLt
          by_cases hj : j.1 + 1 < p
          · have h1 := htail_a' j hj
            have hcast1 : seq j.castSucc = tail j := by
              dsimp only [seq]; exact Fin.snoc_castSucc _ _ j
            have hcast2 : seq ⟨j.castSucc.1 + 1, hi⟩ = tail ⟨j.1 + 1, hj⟩ := by
              have hmk : (⟨j.castSucc.1 + 1, hi⟩ : Fin (p + 1)) =
                  (⟨j.1 + 1, hj⟩ : Fin p).castSucc := rfl
              rw [hmk]; dsimp only [seq]; exact Fin.snoc_castSucc _ _ _
            rwa [hcast1, hcast2]
          · have hjlast : j = ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ := by
              ext; simp; omega
            have htop := htail_top hp
            have hidx1 : (⟨j.castSucc.1 + 1, hi⟩ : Fin (p + 1)) = Fin.last p := by
              ext; simp; omega
            have hcast0 : seq j.castSucc = tail ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ := by
              dsimp only [seq]; rw [Fin.snoc_castSucc, hjlast]
            have hlast' : seq ⟨j.castSucc.1 + 1, hi⟩ = (m', a') := by
              rw [hidx1]; dsimp only [seq]; exact Fin.snoc_last _ _
            rw [hcast0, hlast']
            exact htop
      · have hlast' : (⟨p + 1 - 1, Nat.sub_lt (Nat.succ_pos p) Nat.zero_lt_one⟩ : Fin (p + 1)) =
            Fin.last p := by
          ext; simp
        rw [hlast']
        simpa [seq] using hma
    refine ⟨seq, hseq, ?_⟩
    have hlast : seq ⟨p, Nat.lt_succ_self p⟩ = (m', a') := by
      dsimp only [seq]; exact Fin.snoc_last _ _
    have hcast : (fun i : Fin p ↦ seq i.castSucc) = tail :=
      funext fun i ↦ by dsimp only [seq]; exact Fin.snoc_castSucc _ _ i
    rw [admissibleWord_succ, hlast, hcast, htail_eq, ← hmeq]

/-- Every proper prefix `m` of `η^p(x)` (`p ≥ 1`) admits a unique `x`-admissible sequence
`(m_i, a_i)_{i=0,...,p-1}` satisfying `|m| = ∑_{j=0}^{p-1} |η^j(m_j)|`, and moreover
`m = η^{p-1}(m_{p-1}) ⋯ η^0(m_0)`. -/
theorem existsUnique_admissibleSeq_prefix_iterWord (η : WordMorphism A) {p : ℕ} (hp : 0 < p)
    (x : A) {m : List A} (hm : m <+: η.iterWord x p) (hmlt : m.length < (η.iterWord x p).length) :
    ∃! seq : Fin p → List A × A,
      η.IsLetterAdmissibleSeq x seq ∧ η.admissibleLengthSum seq = m.length := by
  obtain ⟨seq, hseq, hword⟩ := exists_isLetterAdmissibleSeq_prefix_iterWord η hp x hm hmlt
  have hsum : η.admissibleLengthSum seq = m.length := by
    rw [← length_admissibleWord, hword]
  refine ⟨seq, ⟨hseq, hsum⟩, fun seq' ⟨hseq', hsum'⟩ ↦ ?_⟩
  exact η.eq_of_isLetterAdmissibleSeq_sum_eq hseq' hseq (hsum'.trans hsum.symm)

/-- The unique `x`-admissible sequence from `existsUnique_admissibleSeq_prefix_iterWord` also
reconstructs `m = η.admissibleWord seq`. -/
theorem admissibleWord_eq_of_sum_eq_prefix_iterWord (η : WordMorphism A) {p : ℕ} (hp : 0 < p)
    (x : A) {m : List A} (hm : m <+: η.iterWord x p) (hmlt : m.length < (η.iterWord x p).length)
    {seq : Fin p → List A × A} (hseq : η.IsLetterAdmissibleSeq x seq)
    (hsum : η.admissibleLengthSum seq = m.length) :
    η.admissibleWord seq = m := by
  obtain ⟨seq₀, hseq₀, hword₀⟩ := exists_isLetterAdmissibleSeq_prefix_iterWord η hp x hm hmlt
  have hsum₀ : η.admissibleLengthSum seq₀ = m.length := by
    rw [← length_admissibleWord, hword₀]
  have heq : seq = seq₀ := η.eq_of_isLetterAdmissibleSeq_sum_eq hseq hseq₀ (hsum.trans hsum₀.symm)
  rw [heq, hword₀]

/-- The unique `x`-admissible sequence corresponding to the length-`n` prefix of `η^p(x)`. -/
noncomputable def tailSeq (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A) (n : ℕ)
    (hn : n < (η.iterWord x p).length) : Fin p → List A × A := by
  classical
  exact (existsUnique_admissibleSeq_prefix_iterWord η hp x
    (List.take_prefix n (η.iterWord x p)) (by simpa using hn)).choose

private lemma tailSeq_spec (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A) (n : ℕ)
    (hn : n < (η.iterWord x p).length) :
    η.IsLetterAdmissibleSeq x (tailSeq η p hp x n hn) ∧
      η.admissibleLengthSum (tailSeq η p hp x n hn) = n := by
  classical
  rw [tailSeq]
  have h := (existsUnique_admissibleSeq_prefix_iterWord η hp x
    (List.take_prefix n (η.iterWord x p)) (by simpa using hn)).choose_spec.1
  refine ⟨h.1, ?_⟩
  simpa [Nat.min_eq_left hn.le] using h.2

theorem tailSeq_isLetterAdmissibleSeq (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A) (n : ℕ)
    (hn : n < (η.iterWord x p).length) :
    η.IsLetterAdmissibleSeq x (tailSeq η p hp x n hn) :=
  (tailSeq_spec η p hp x n hn).1

theorem admissibleLengthSum_tailSeq (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A) (n : ℕ)
    (hn : n < (η.iterWord x p).length) :
    η.admissibleLengthSum (tailSeq η p hp x n hn) = n :=
  (tailSeq_spec η p hp x n hn).2

theorem admissibleWord_tailSeq (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A) (n : ℕ)
    (hn : n < (η.iterWord x p).length) :
    η.admissibleWord (tailSeq η p hp x n hn) = (η.iterWord x p).take n :=
  admissibleWord_eq_of_sum_eq_prefix_iterWord η hp x (List.take_prefix n (η.iterWord x p))
    (by simpa using hn) (tailSeq_isLetterAdmissibleSeq η p hp x n hn)
    (by simpa [Nat.min_eq_left hn.le] using admissibleLengthSum_tailSeq η p hp x n hn)

theorem eq_tailSeq_of_sum_eq (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A) (n : ℕ)
    (hn : n < (η.iterWord x p).length) {seq : Fin p → List A × A}
    (hseq : η.IsLetterAdmissibleSeq x seq) (hsum : η.admissibleLengthSum seq = n) :
    seq = tailSeq η p hp x n hn :=
  η.eq_of_isLetterAdmissibleSeq_sum_eq hseq (tailSeq_isLetterAdmissibleSeq η p hp x n hn)
    (hsum.trans (admissibleLengthSum_tailSeq η p hp x n hn).symm)

/-- The map `\tail_{\eta, p, x} : \{0, \dots, |\eta^p(x)| - 1\} \to \mathcal{D}^p`. -/
noncomputable def tail [Fintype A] (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A) (n : ℕ)
    (hn : n < (η.iterWord x p).length) : List (Fin η.maxImageLen) :=
  admissibleDigits (tailSeq η p hp x n hn) (tailSeq_isLetterAdmissibleSeq η p hp x n hn)

theorem tail_def [Fintype A] (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A) (n : ℕ)
    (hn : n < (η.iterWord x p).length) :
    tail η p hp x n hn =
      admissibleDigits (tailSeq η p hp x n hn) (tailSeq_isLetterAdmissibleSeq η p hp x n hn) := by
  rw [tail]

@[simp]
theorem length_tail [Fintype A] (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A) (n : ℕ)
    (hn : n < (η.iterWord x p).length) :
    (tail η p hp x n hn).length = p := by
  rw [tail_def, length_admissibleDigits]

theorem tail_eq_admissibleDigits_of_sum_eq [Fintype A] (η : WordMorphism A) (p : ℕ) (hp : 0 < p)
    (x : A) (n : ℕ) (hn : n < (η.iterWord x p).length) {seq : Fin p → List A × A}
    (hseq : η.IsLetterAdmissibleSeq x seq) (hsum : η.admissibleLengthSum seq = n) :
    tail η p hp x n hn = admissibleDigits seq hseq := by
  have heq := eq_tailSeq_of_sum_eq η p hp x n hn hseq hsum
  subst heq
  rfl

/-- For a non-erasing morphism `η`, `\tail_{\eta, p, x}(0) = \mathtt{0}^p`. -/
theorem tail_zero [Fintype A] {η : WordMorphism A} (hη : η.IsNonErasing) (p : ℕ) (hp : 0 < p)
    (x : A) :
    tail η p hp x 0 (hη.length_iterWord_pos x p) =
      List.replicate p ⟨0, (hη.length_mapLetter_pos x).trans_le
        (η.length_mapLetter_le_maxImageLen x)⟩ := by
  let firstLetter : ℕ → A := fun d ↦
    Nat.rec x (fun _ c ↦ (η.mapLetter c)[0]'(hη.length_mapLetter_pos c)) d
  let seq : Fin p → List A × A := fun i ↦ ([], firstLetter (p - i.1))
  have hfirst_succ : ∀ d : ℕ, firstLetter (d + 1) =
      (η.mapLetter (firstLetter d))[0]'(hη.length_mapLetter_pos _) := fun _ ↦ rfl
  have hpref_first : ∀ d : ℕ, [] ++ [firstLetter (d + 1)] <+: η.mapLetter (firstLetter d) := by
    intro d
    rw [List.nil_append, hfirst_succ d]
    have h1 : (η.mapLetter (firstLetter d)).take 1 =
        [(η.mapLetter (firstLetter d))[0]'(hη.length_mapLetter_pos _)] := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero, List.nil_append,
        List.getElem?_eq_getElem (hη.length_mapLetter_pos _), Option.toList_some]
    rw [← h1]
    exact List.take_prefix _ _
  have hseq : η.IsLetterAdmissibleSeq x seq := by
    refine isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i hi ↦ ?_, fun _ ↦ ?_⟩
    · have hid : p - i.1 = (p - (i.1 + 1)) + 1 := by omega
      dsimp only [seq]
      rw [hid]
      exact hpref_first _
    · have hid : p - (p - 1) = 0 + 1 := by omega
      dsimp only [seq]
      rw [hid]
      exact hpref_first 0
  have hsum : η.admissibleLengthSum seq = 0 := by
    simp [admissibleLengthSum_def, seq]
  rw [tail_eq_admissibleDigits_of_sum_eq η p hp x 0 (hη.length_iterWord_pos x p) hseq hsum]
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [length_admissibleDigits] at hj
  apply Fin.ext
  simp [getElem_admissibleDigits, seq]

/-- Reading `\tail_{\eta, p, x}(\ell)` in `\mathcal{A}_{\eta, x}` outputs `η^p(x)[\ell]`. -/
theorem letterAutomaton_eval_tail [Fintype A] (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A)
    {ℓ : ℕ} (hℓ : ℓ < (η.iterWord x p).length) :
    (letterAutomaton η x).eval (tail η p hp x ℓ hℓ) = some ((η.iterWord x p)[ℓ]'hℓ) := by
  have heval := admissibleSeq_eval hp (tailSeq η p hp x ℓ hℓ)
    (tailSeq_isLetterAdmissibleSeq η p hp x ℓ hℓ)
  rw [← tail_def] at heval
  have hpref := η.admissibleWord_prefix_iterWord hp (tailSeq_isLetterAdmissibleSeq η p hp x ℓ hℓ)
  rw [admissibleWord_tailSeq] at hpref
  rcases hpref with ⟨t, ht⟩
  have hget := congrArg (·[ℓ]?) ht.symm
  have hlen : ((η.iterWord x p).take ℓ).length = ℓ := by simp [hℓ.le]
  rw [List.getElem?_eq_getElem hℓ, List.getElem?_append_left (by simp [hlen]),
    List.getElem?_append_right (by simp [hlen]), hlen, Nat.sub_self,
    List.getElem?_cons_zero, Option.some.injEq] at hget
  rw [heval, hget]

/-- `tail η p hp x ℓ hℓ` is accepted by `letterAutomaton η x`. -/
theorem tail_mem_accepts_letterAutomaton [Fintype A] (η : WordMorphism A) (p : ℕ) (hp : 0 < p)
    (x : A) {ℓ : ℕ} (hℓ : ℓ < (η.iterWord x p).length) :
    tail η p hp x ℓ hℓ ∈ (letterAutomaton η x).accepts :=
  (PartialDFA.mem_accepts_iff _ _).mpr
    ⟨(η.iterWord x p)[ℓ]'hℓ, by simp, letterAutomaton_eval_tail η p hp x hℓ⟩

end PrefixDecompAndTail

section LexicographicOrderTail

variable {A : Type*}

private lemma eq_of_prefix_append_singleton_length_eq_aux {p₁ p₂ : List A × A} {w : List A}
    (hw₁ : p₁.1 ++ [p₁.2] <+: w) (hw₂ : p₂.1 ++ [p₂.2] <+: w) (hlen : p₁.1.length = p₂.1.length) :
    p₁ = p₂ := by
  rcases hw₁ with ⟨t₁, ht₁⟩
  rcases hw₂ with ⟨t₂, ht₂⟩
  have htake1 : p₁.1 ++ [p₁.2] = w.take (p₁.1.length + 1) := by
    have := congrArg (List.take (p₁.1.length + 1)) ht₁
    rwa [List.take_left' (by simp)] at this
  have htake2 : p₂.1 ++ [p₂.2] = w.take (p₁.1.length + 1) := by
    have := congrArg (List.take (p₂.1.length + 1)) ht₂
    rw [List.take_left' (by simp)] at this
    simpa [hlen] using this
  have hcomb := List.append_inj (htake1.trans htake2.symm) (by simp [hlen])
  exact Prod.ext hcomb.1 (List.cons.inj hcomb.2).1

private lemma eq_of_isLetterAdmissibleSeq_length_eq {η : WordMorphism A} {x : A} {k : ℕ}
    {seq₁ seq₂ : Fin k → List A × A}
    (h₁ : η.IsLetterAdmissibleSeq x seq₁) (h₂ : η.IsLetterAdmissibleSeq x seq₂)
    (hlen : ∀ i : Fin k, (seq₁ i).1.length = (seq₂ i).1.length) :
    seq₁ = seq₂ := by
  rcases isLetterAdmissibleSeq_iff.mp h₁ with ⟨hadm₁, htop₁⟩
  rcases isLetterAdmissibleSeq_iff.mp h₂ with ⟨hadm₂, htop₂⟩
  have hadm₁' := isAdmissibleSeq_iff.mp hadm₁
  have hadm₂' := isAdmissibleSeq_iff.mp hadm₂
  suffices h : ∀ d : ℕ, (hd : d < k) →
      seq₁ ⟨k - 1 - d, by omega⟩ = seq₂ ⟨k - 1 - d, by omega⟩ by
    funext i
    have hi := i.isLt
    have hid := h (k - 1 - i.1) (by omega)
    have hidx : (⟨k - 1 - (k - 1 - i.1), by omega⟩ : Fin k) = i := by
      ext; simp; omega
    rwa [hidx] at hid
  intro d hd
  induction d with
  | zero =>
    exact eq_of_prefix_append_singleton_length_eq_aux
      (by simpa using htop₁ (by omega : 0 < k))
      (by simpa using htop₂ (by omega : 0 < k)) (hlen _)
  | succ d ih =>
    have ih' := ih (by omega)
    have hp₁ := hadm₁' ⟨k - 1 - (d + 1), by omega⟩ (by simp only; omega)
    have hp₂ := hadm₂' ⟨k - 1 - (d + 1), by omega⟩ (by simp only; omega)
    have hidx : (⟨(k - 1 - (d + 1)) + 1, by omega⟩ : Fin k) =
        ⟨k - 1 - d, by omega⟩ := by
      ext; simp; omega
    rw [hidx] at hp₁ hp₂
    rw [ih'] at hp₁
    exact eq_of_prefix_append_singleton_length_eq_aux hp₁ hp₂ (hlen _)

private lemma lex_exists_mismatch {α : Type*} [LT α] {u₁ u₂ : List α}
    (hlen : u₁.length = u₂.length) (hlex : List.Lex (· < ·) u₁ u₂) :
    ∃ j : ℕ, ∃ hj : j < u₁.length,
      (∀ t : ℕ, (ht : t < j) → u₁[t]'(by omega) = u₂[t]'(by omega)) ∧
        u₁[j]'hj < u₂[j]'(by omega) := by
  induction u₁ generalizing u₂ with
  | nil => cases hlex; simp at hlen
  | cons a u₁ ih =>
    rcases u₂ with _ | ⟨b, u₂⟩
    · cases hlex
    · cases hlex with
      | rel hab =>
        refine ⟨0, Nat.succ_pos _, fun _ ht ↦ by omega, hab⟩
      | @cons _ _ _ htail =>
        obtain ⟨j, hj, hprev, hlt⟩ := ih (by simpa using hlen) htail
        refine ⟨j + 1, by simp; omega, fun t ht ↦ ?_, hlt⟩
        cases t with
        | zero => rfl
        | succ t => exact hprev t (by omega)

private lemma prefix_of_lex_equal_length [Fintype A] {η : WordMorphism A} {x : A} {k : ℕ}
    {seq₁ seq₂ : Fin k → List A × A}
    (h₁ : η.IsLetterAdmissibleSeq x seq₁) (h₂ : η.IsLetterAdmissibleSeq x seq₂)
    (hlex : List.Lex (· < ·) (admissibleDigits seq₁ h₁) (admissibleDigits seq₂ h₂)) :
    η.admissibleLengthSum seq₁ < η.admissibleLengthSum seq₂ := by
  obtain ⟨j, hj, hprev, hlt⟩ :=
    lex_exists_mismatch (by simp : (admissibleDigits seq₁ h₁).length =
      (admissibleDigits seq₂ h₂).length) hlex
  rw [length_admissibleDigits] at hj
  let ℓ : ℕ := k - 1 - j
  have hℓ : ℓ < k := by omega
  rcases isLetterAdmissibleSeq_iff.mp h₁ with ⟨hadm₁, htop₁⟩
  rcases isLetterAdmissibleSeq_iff.mp h₂ with ⟨hadm₂, htop₂⟩
  have hadm₁' := isAdmissibleSeq_iff.mp hadm₁
  have hadm₂' := isAdmissibleSeq_iff.mp hadm₂
  have hagree : ∀ d : ℕ, (hd : d < j) →
      seq₁ ⟨k - 1 - d, by omega⟩ = seq₂ ⟨k - 1 - d, by omega⟩ := by
    intro d hd
    induction d with
    | zero =>
      have hp0 := congrArg Fin.val (hprev 0 hd)
      simp only [getElem_admissibleDigits] at hp0
      exact eq_of_prefix_append_singleton_length_eq_aux
        (by simpa using htop₁ (by omega : 0 < k))
        (by simpa using htop₂ (by omega : 0 < k)) (by simpa using hp0)
    | succ d ihd =>
      have ih' := ihd (by omega)
      have hp₁ := hadm₁' ⟨k - 1 - (d + 1), by omega⟩ (by simp only; omega)
      have hp₂ := hadm₂' ⟨k - 1 - (d + 1), by omega⟩ (by simp only; omega)
      have hidx : (⟨(k - 1 - (d + 1)) + 1, by omega⟩ : Fin k) =
          ⟨k - 1 - d, by omega⟩ := by
        ext; simp; omega
      rw [hidx] at hp₁ hp₂
      rw [ih'] at hp₁
      have hpd := congrArg Fin.val (hprev (d + 1) hd)
      simp only [getElem_admissibleDigits] at hpd
      exact eq_of_prefix_append_singleton_length_eq_aux hp₁ hp₂ hpd
  have hℓ_lt : (seq₁ ⟨ℓ, hℓ⟩).1.length < (seq₂ ⟨ℓ, hℓ⟩).1.length := by
    have hlt' : ((admissibleDigits seq₁ h₁)[j]'(by simp [hj])).1 <
        ((admissibleDigits seq₂ h₂)[j]'(by simp [hj])).1 := hlt
    simpa [getElem_admissibleDigits, ℓ] using hlt'
  have hℓ_pref : (seq₁ ⟨ℓ, hℓ⟩).1 ++ [(seq₁ ⟨ℓ, hℓ⟩).2] <+: (seq₂ ⟨ℓ, hℓ⟩).1 := by
    have hget_pair : ∀ (p₁ p₂ : List A × A) (w : List A),
        p₁.1 ++ [p₁.2] <+: w → p₂.1 ++ [p₂.2] <+: w → p₁.1.length < p₂.1.length →
        p₁.1 ++ [p₁.2] <+: p₂.1 := by
      intro p₁ p₂ w hw₁ hw₂ hltlen
      rcases hw₁ with ⟨t₁, ht₁⟩
      rcases hw₂ with ⟨t₂, ht₂⟩
      have htake1 : p₁.1 ++ [p₁.2] = w.take (p₁.1.length + 1) := by
        have := congrArg (List.take (p₁.1.length + 1)) ht₁
        rwa [List.take_left' (by simp)] at this
      have htake2 : p₂.1 = w.take p₂.1.length := by
        have := congrArg (List.take p₂.1.length) ht₂
        rwa [List.append_assoc, List.take_left' (by simp)] at this
      have hmin : (w.take p₂.1.length).take (p₁.1.length + 1) = w.take (p₁.1.length + 1) := by
        rw [List.take_take, Nat.min_eq_left hltlen]
      rw [htake1, htake2, ← hmin]
      exact List.take_prefix _ _
    by_cases hj0 : j = 0
    · have hℓk : ℓ = k - 1 := by simp [ℓ, hj0]
      have hp₁ := htop₁ (by omega : 0 < k)
      have hp₂ := htop₂ (by omega : 0 < k)
      have hℓeq : (⟨ℓ, hℓ⟩ : Fin k) = ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
        ext; exact hℓk
      rw [← hℓeq] at hp₁ hp₂
      exact hget_pair _ _ _ hp₁ hp₂ hℓ_lt
    · have hjpos : j - 1 < j := by omega
      have ha_eq := hagree (j - 1) hjpos
      have hp₁ := hadm₁' ⟨ℓ, hℓ⟩ (by simp [ℓ]; omega)
      have hp₂ := hadm₂' ⟨ℓ, hℓ⟩ (by simp [ℓ]; omega)
      have hidx : (⟨ℓ + 1, by simp [ℓ]; omega⟩ : Fin k) =
          ⟨k - 1 - (j - 1), by omega⟩ := by
        ext; simp [ℓ]; omega
      rw [hidx] at hp₁ hp₂
      rw [ha_eq] at hp₁
      exact hget_pair _ _ _ hp₁ hp₂ hℓ_lt
  have hsum_split : ∀ (seq : Fin k → List A × A),
      η.admissibleLengthSum seq =
        η.admissibleLengthSum (fun i : Fin (ℓ + 1) ↦ seq ⟨i.1, by omega⟩) +
          ∑ i : Fin j, ((η.pow (ℓ + 1 + i.1)).expand (seq ⟨ℓ + 1 + i.1, by omega⟩).1).length := by
    intro seq
    rw [admissibleLengthSum_def, admissibleLengthSum_def]
    have hdecomp : k = (ℓ + 1) + j := by simp [ℓ]; omega
    have hsplit : (∑ i : Fin k, ((η.pow i.1).expand (seq i).1).length) =
        ∑ i : Fin ((ℓ + 1) + j),
          ((η.pow i.1).expand (seq ⟨i.1, by omega⟩).1).length := by
      refine Fintype.sum_equiv (finCongr hdecomp) _ _ fun i ↦ ?_
      simp
    rw [hsplit, Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
  have hbot₁ : η.IsAdmissibleSeq (fun i : Fin (ℓ + 1) ↦ seq₁ ⟨i.1, by omega⟩) :=
    isAdmissibleSeq_iff.mpr fun i hi ↦ hadm₁' ⟨i.1, by omega⟩ (by simp; omega)
  have hlt_bot : η.admissibleLengthSum (fun i : Fin (ℓ + 1) ↦ seq₁ ⟨i.1, by omega⟩) <
      η.admissibleLengthSum (fun i : Fin (ℓ + 1) ↦ seq₂ ⟨i.1, by omega⟩) := by
    have h1 := η.admissibleLengthSum_lt_succ hbot₁
    have h2 : ((η.pow ℓ).expand ((seq₁ ⟨ℓ, hℓ⟩).1 ++ [(seq₁ ⟨ℓ, hℓ⟩).2])).length ≤
        ((η.pow ℓ).expand (seq₂ ⟨ℓ, hℓ⟩).1).length :=
      ((η.pow ℓ).expand_prefix_of_prefix hℓ_pref).length_le
    have h3 : ((η.pow ℓ).expand (seq₂ ⟨ℓ, hℓ⟩).1).length ≤
        η.admissibleLengthSum (fun i : Fin (ℓ + 1) ↦ seq₂ ⟨i.1, by omega⟩) := by
      rw [admissibleLengthSum_succ]
      exact Nat.le_add_right _ _
    exact h1.trans_le (h2.trans h3)
  have htop_eq :
      (∑ i : Fin j, ((η.pow (ℓ + 1 + i.1)).expand (seq₁ ⟨ℓ + 1 + i.1, by omega⟩).1).length) =
        ∑ i : Fin j, ((η.pow (ℓ + 1 + i.1)).expand (seq₂ ⟨ℓ + 1 + i.1, by omega⟩).1).length := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_agree := hagree (j - 1 - i.1) (by omega)
    have hidx : (⟨k - 1 - (j - 1 - i.1), by omega⟩ : Fin k) =
        ⟨ℓ + 1 + i.1, by omega⟩ := by
      ext; simp [ℓ]; omega
    rw [hidx] at hi_agree
    rw [hi_agree]
  rw [hsum_split seq₁, hsum_split seq₂, htop_eq]
  omega

/-- Injectivity of `tail`: `\tail_{\eta, p, x}(n) = \tail_{\eta, p, x}(n')` iff `n = n'`. -/
theorem tail_eq_iff [Fintype A] (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A) {n n' : ℕ}
    (hn : n < (η.iterWord x p).length) (hn' : n' < (η.iterWord x p).length) :
    tail η p hp x n hn = tail η p hp x n' hn' ↔ n = n' := by
  constructor
  · intro heq
    have hlen : ∀ i : Fin p, (tailSeq η p hp x n hn i).1.length =
        (tailSeq η p hp x n' hn' i).1.length := fun i ↦ by
      have hi := i.isLt
      have hget := congrArg (fun w ↦ w[p - 1 - i.1]?) heq
      rw [tail_def, tail_def,
        List.getElem?_eq_getElem (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at hget
      have hval := congrArg Fin.val hget
      simp only [getElem_admissibleDigits] at hval
      have hid : (⟨p - 1 - (p - 1 - i.1), by omega⟩ : Fin p) = i := by
        ext; simp; omega
      simpa [hid] using hval
    have hseq_eq := eq_of_isLetterAdmissibleSeq_length_eq
      (tailSeq_isLetterAdmissibleSeq η p hp x n hn)
      (tailSeq_isLetterAdmissibleSeq η p hp x n' hn') hlen
    have hsum1 := admissibleLengthSum_tailSeq η p hp x n hn
    have hsum2 := admissibleLengthSum_tailSeq η p hp x n' hn'
    rw [hseq_eq] at hsum1
    exact hsum1.symm.trans hsum2
  · rintro rfl
    rfl

/-- Order preservation on `tail`: `\tail_{\eta, p, x}(n)` is lexicographically smaller than
`\tail_{\eta, p, x}(n')` iff `n < n'`. -/
theorem tail_lex_iff_lt [Fintype A] (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A) {n n' : ℕ}
    (hn : n < (η.iterWord x p).length) (hn' : n' < (η.iterWord x p).length) :
    List.Lex (· < ·) (tail η p hp x n hn) (tail η p hp x n' hn') ↔ n < n' := by
  constructor
  · intro hlex
    rw [tail_def, tail_def] at hlex
    have hlt := prefix_of_lex_equal_length (tailSeq_isLetterAdmissibleSeq η p hp x n hn)
      (tailSeq_isLetterAdmissibleSeq η p hp x n' hn') hlex
    rwa [admissibleLengthSum_tailSeq, admissibleLengthSum_tailSeq] at hlt
  · intro hlt
    rcases trichotomous_of (List.Lex (· < ·)) (tail η p hp x n hn) (tail η p hp x n' hn') with
      h | h | h
    · exact h
    · have heq := (tail_eq_iff η p hp x hn hn').1 h
      omega
    · rw [tail_def, tail_def] at h
      have hgt := prefix_of_lex_equal_length (tailSeq_isLetterAdmissibleSeq η p hp x n' hn')
        (tailSeq_isLetterAdmissibleSeq η p hp x n hn) h
      rw [admissibleLengthSum_tailSeq, admissibleLengthSum_tailSeq] at hgt
      omega

/-- Since `tail η p hp x _` always has fixed length `p`, `List.Shortlex` also characterizes
`n < n'`. -/
theorem tail_shortlex_iff_lt [Fintype A] (η : WordMorphism A) (p : ℕ) (hp : 0 < p) (x : A)
    {n n' : ℕ} (hn : n < (η.iterWord x p).length) (hn' : n' < (η.iterWord x p).length) :
    List.Shortlex (· < ·) (tail η p hp x n hn) (tail η p hp x n' hn') ↔ n < n' := by
  rw [List.shortlex_iff_lex (by simp), tail_lex_iff_lt]

end LexicographicOrderTail

end Papers.arxiv_2302_14481
