module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Radical bound for Zaremba's
   conjecture", arXiv:2310.09801, https://arxiv.org/abs/2310.09801. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.Zaremba.Basic
public import Papers.arxiv_2310_09801.IterativeDecomposition

/-!
# Radical Bound for Zaremba's Conjecture

Complete, `sorry`-free, formalization (under standard Lean axioms) of the radical bound
$K(a / q) \le \mathrm{rad}(q) - 1$ for Zaremba's conjecture, its totient seed proposition,
prime-power sharpness, the $2^n 3^m$ bound $K(a / (2^n 3^m)) \le 5$, and its optimality from
Nikita Shulga, *Radical bound for Zaremba's conjecture*
(`main.tex`):

1. **Continuant lower bound and totient seed proposition**: for every integer list $l$ of length
   $\ge 2$ with positive entries and endpoints $\ge 2$, every $x \in l$ satisfies
   $2 x + 1 \le K(l)$ (`two_mul_add_one_le_continuant`). Consequently, every denominator $q$ with
   $\varphi(q) \ge 4$ admits a reduced fraction $a / q$ whose canonical regular continued-fraction
   tail is $\bigl(\lfloor(q - 1) / 2\rfloor, \lfloor(q - 1) / 2\rfloor\bigr)$-foldable and
   satisfies $K(a / q) \le (q - 1) / 2$
   (`exists_coprime_maxPartialQuotient_le_sub_one_div_two`,
   `exists_coprime_isFoldableTail_of_four_le_totient`), sharp at $q = 6$ where $\varphi(6) = 2$
   (`proposition_2_4_sharpness_six`).
2. **Backward folding induction along `iterSquareRoot`**: given an $(E, M)$-foldable reduced
   fraction at step $k$ (`iterSquareRoot q k`) with $E + 1 \le M$ and intermediate squarefree
   cores `iterSquarefreeFactor q i ≤ M + 1` for $i < k$, iterative van der Poorten–Shallit folding
   descends to a reduced fraction $a_0 / q$ with $(E, M)$-foldable tail and $K(a_0 / q) \le M$
   (`exists_coprime_isFoldableTail_of_iterSquareRoot`,
   `exists_coprime_maxPartialQuotient_le_of_iterSquareRoot`).
3. **Main radical bound and $2^n 3^m$ folding analysis**: for all $n, m \ge 1$, the fifteen
   explicit $(4, 5)$-foldable seed fractions at steps $N - 1$ and $N - 2$ yield a reduced fraction
   $a / (2^n 3^m)$ with $K(a / (2^n 3^m)) \le 5$
   (`exists_coprime_two_pow_mul_three_pow_pos_maxPartialQuotient_le_five`). Combining the
   squarefree base case, the $\varphi(q_{(N)}) \ge 4$ folding branch, the $\mathrm{rad}(q) \ge 10$
   singleton-folding branch on $q_{(N)} \in \{2, 3, 6\}$, and the $2^n 3^m$ branch proves
   $K(a / q) \le \mathrm{rad}(q) - 1$ for every $q \ge 2$ not of the form $2^n$ or $3^n$
   (`exists_coprime_maxPartialQuotient_le_radical_sub_one`).
4. **Prime-power bounds, sharpness, repaired $2^n 3^m$ corollary, optimality, and witnesses**:
   radical reformulations of Niederreiter's $2^n$ and $3^n$ bounds, counterexamples at $q \in
   \{2, 4, 9\}$ showing the prime-power exclusions in the radical bound are necessary, the sharp
   $n + m \ge 1$ repair of the $2^n 3^m$ corollary together with the $(n, m) = (0, 0)$
   counterexample, optimality of $k = 5$ at $q = 6$ and $q = 54$, and composite witnesses at
   $q \in \{25, 54, 20\}$.

## Main declarations (in `namespace Papers.arxiv_2310_09801`)

- `two_mul_add_one_le_continuant`
- `exists_coprime_isFoldableTail_of_four_le_totient`,
  `exists_coprime_maxPartialQuotient_le_sub_one_div_two`,
  `proposition_2_4_sharpness_six`
- `exists_coprime_isFoldableTail_of_iterSquareRoot`,
  `exists_coprime_maxPartialQuotient_le_of_iterSquareRoot`
- `exists_coprime_two_pow_mul_three_pow_pos_maxPartialQuotient_le_five`,
  `exists_coprime_maxPartialQuotient_le_radical_sub_one`
- `exists_coprime_two_pow_maxPartialQuotient_le_radical_add_one`,
  `exists_coprime_three_pow_maxPartialQuotient_le_radical`,
  `not_exists_coprime_maxPartialQuotient_le_radical_sub_one_two`,
  `not_exists_coprime_maxPartialQuotient_le_radical_sub_one_four`,
  `not_exists_coprime_maxPartialQuotient_le_radical_sub_one_nine`
- `exists_coprime_two_pow_mul_three_pow_maxPartialQuotient_le_five`,
  `corollary_1_4_zero_zero_counterexample`,
  `five_optimal_two_pow_mul_three_pow`,
  `radical_bound_composite_witnesses`

## Source correspondence

Corresponds to `main.tex`:
- Theorem 1.2 (`\label{thmradical}`, `main.tex`, lines 458--460, proof lines 530--684):
  `exists_coprime_isFoldableTail_of_iterSquareRoot`,
  `exists_coprime_maxPartialQuotient_le_of_iterSquareRoot`,
  `exists_coprime_two_pow_mul_three_pow_pos_maxPartialQuotient_le_five`,
  `exists_coprime_maxPartialQuotient_le_radical_sub_one`,
  `radical_bound_composite_witnesses`.
- Remark 1.3 (`main.tex`, lines 462--464):
  `exists_coprime_two_pow_maxPartialQuotient_le_radical_add_one`,
  `exists_coprime_three_pow_maxPartialQuotient_le_radical`,
  `not_exists_coprime_maxPartialQuotient_le_radical_sub_one_two`,
  `not_exists_coprime_maxPartialQuotient_le_radical_sub_one_four`,
  `not_exists_coprime_maxPartialQuotient_le_radical_sub_one_nine`.
- Corollary 1.4 (`\label{2n3m}`, `main.tex`, lines 467--469):
  `exists_coprime_two_pow_mul_three_pow_maxPartialQuotient_le_five`,
  `corollary_1_4_zero_zero_counterexample`.
- Proposition 2.4 (`\label{existcf}`, `main.tex`, lines 555--583):
  `two_mul_add_one_le_continuant`,
  `exists_coprime_isFoldableTail_of_four_le_totient`,
  `exists_coprime_maxPartialQuotient_le_sub_one_div_two`,
  `proposition_2_4_sharpness_six`.
- Remark 2.5 (`main.tex`, lines 686--688):
  `five_optimal_two_pow_mul_three_pow`.

See `README.md` (`## Formalization Notes`) for the discussion of Corollary 1.4 at
$(n, m) = (0, 0)$ and the counterexample `corollary_1_4_zero_zero_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2310_09801

open Nat

/-! ### 1. Continuant Lower Bound and Totient Seed Proposition -/

section ContinuantLowerBound

private lemma two_le_continuant_of_two_le_head {w : List ℤ} (hne : w ≠ [])
    (hpos : ∀ y ∈ w, 1 ≤ y) (hhead : 2 ≤ w.head hne) :
    2 ≤ GenContFract.continuant w := by
  cases w with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [List.head_cons] at hhead
    cases rest with
    | nil => simpa using hhead
    | cons b tl =>
      have hbtl : 1 ≤ GenContFract.continuant (b :: tl) :=
        GenContFract.one_le_continuant fun y hy ↦ hpos y (List.mem_cons_of_mem a hy)
      have htl : 1 ≤ GenContFract.continuant tl :=
        GenContFract.one_le_continuant fun y hy ↦
          hpos y (List.mem_cons_of_mem a (List.mem_cons_of_mem b hy))
      rw [GenContFract.continuant_cons_cons]
      nlinarith

private lemma two_le_continuant_of_two_le_getLast {w : List ℤ} (hne : w ≠ [])
    (hpos : ∀ y ∈ w, 1 ≤ y) (hlast : 2 ≤ w.getLast hne) :
    2 ≤ GenContFract.continuant w := by
  have hrev_ne : w.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  rw [← GenContFract.continuant_reverse]
  refine two_le_continuant_of_two_le_head hrev_ne (fun y hy ↦ hpos y (List.mem_reverse.mp hy)) ?_
  rwa [List.head_reverse]

private lemma two_mul_add_one_le_continuant_cons {x : ℤ} {s : List ℤ} (hx : 1 ≤ x)
    (hs : s ≠ []) (hpos : ∀ y ∈ s, 1 ≤ y) (hlast : 2 ≤ s.getLast hs) :
    2 * x + 1 ≤ GenContFract.continuant (x :: s) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons b tl =>
    have hs_ge : 2 ≤ GenContFract.continuant (b :: tl) :=
      two_le_continuant_of_two_le_getLast hs hpos hlast
    have htl_ge : 1 ≤ GenContFract.continuant tl :=
      GenContFract.one_le_continuant fun y hy ↦ hpos y (List.mem_cons_of_mem b hy)
    rw [GenContFract.continuant_cons_cons]
    nlinarith

private lemma two_mul_add_one_le_continuant_concat {p : List ℤ} {x : ℤ} (hp : p ≠ [])
    (hx : 1 ≤ x) (hpos : ∀ y ∈ p, 1 ≤ y) (hhead : 2 ≤ p.head hp) :
    2 * x + 1 ≤ GenContFract.continuant (p ++ [x]) := by
  have hrev_ne : p.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hp
  have hrev_eq : (p ++ [x]).reverse = x :: p.reverse := by simp
  rw [← GenContFract.continuant_reverse, hrev_eq]
  refine two_mul_add_one_le_continuant_cons hx hrev_ne
    (fun y hy ↦ hpos y (List.mem_reverse.mp hy)) ?_
  rwa [List.getLast_reverse]

/-- For every integer list `l : List ℤ` of length at least `2` whose entries are at least `1` and
whose first and last entries are at least `2`, every entry `x ∈ l` satisfies
`2 * x + 1 ≤ GenContFract.continuant l`. -/
theorem two_mul_add_one_le_continuant {l : List ℤ} (hl : 2 ≤ l.length)
    (hpos : ∀ y ∈ l, 1 ≤ y) (hends : ∀ h : l ≠ [], 2 ≤ l.head h ∧ 2 ≤ l.getLast h)
    {x : ℤ} (hx : x ∈ l) :
    2 * x + 1 ≤ GenContFract.continuant l := by
  obtain ⟨p, s, rfl⟩ := List.mem_iff_append.mp hx
  have hne : p ++ x :: s ≠ [] := by simp
  have hx1 : 1 ≤ x := hpos x (by simp)
  rcases eq_or_ne p [] with rfl | hp
  · simp only [List.nil_append] at hl hpos hends hne ⊢
    have hs : s ≠ [] := by
      cases s with
      | nil => simp at hl
      | cons b tl => exact List.cons_ne_nil b tl
    have hlast : 2 ≤ s.getLast hs := by
      have hgl := (hends hne).2
      rwa [List.getLast_cons hs] at hgl
    exact two_mul_add_one_le_continuant_cons hx1 hs
      (fun y hy ↦ hpos y (List.mem_cons_of_mem x hy)) hlast
  · have hp_pos : ∀ y ∈ p, 1 ≤ y := fun y hy ↦ hpos y (List.mem_append_left _ hy)
    have hp_head : 2 ≤ p.head hp := by
      have hh := (hends hne).1
      rwa [List.head_append_of_ne_nil hp] at hh
    have hpx : 2 * x + 1 ≤ GenContFract.continuant (p ++ [x]) :=
      two_mul_add_one_le_continuant_concat hp hx1 hp_pos hp_head
    cases s with
    | nil => simpa using hpx
    | cons b tl =>
      have hbs : 1 ≤ GenContFract.continuant (b :: tl) :=
        GenContFract.one_le_continuant fun y hy ↦
          hpos y (List.mem_append_right _ (List.mem_cons_of_mem x hy))
      have hp_c : 1 ≤ GenContFract.continuant p := GenContFract.one_le_continuant hp_pos
      have htl_c : 1 ≤ GenContFract.continuant tl :=
        GenContFract.one_le_continuant fun y hy ↦
          hpos y (List.mem_append_right _ (List.mem_cons_of_mem x (List.mem_cons_of_mem b hy)))
      rw [show p ++ x :: b :: tl = p ++ [x] ++ (b :: tl) by simp [List.append_assoc],
        GenContFract.continuant_append_singleton_cons]
      nlinarith

end ContinuantLowerBound

section TotientSeed

private lemma five_le_of_four_le_totient {q : ℕ} (htot : 4 ≤ q.totient) : 5 ≤ q := by
  by_contra hlt
  have hle : q < 5 := by omega
  interval_cases q <;> revert htot <;> decide

private lemma exists_coprime_between_two_and_sub_two {q : ℕ} (htot : 4 ≤ q.totient) :
    ∃ a₀ : ℕ, 2 ≤ a₀ ∧ a₀ ≤ q - 2 ∧ a₀.Coprime q := by
  have hq5 : 5 ≤ q := five_le_of_four_le_totient htot
  set S := (Finset.range q).filter q.Coprime
  have hcardS : 4 ≤ S.card := by rwa [← totient_eq_card_coprime]
  set S₁ := S.erase 1
  have hcardS₁ : 3 ≤ S₁.card := by
    have h1 : S.card - 1 ≤ S₁.card := Finset.pred_card_le_card_erase
    omega
  set S₂ := S₁.erase (q - 1)
  have hcardS₂ : 2 ≤ S₂.card := by
    have h2 : S₁.card - 1 ≤ S₂.card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hne_sub : a₀ ≠ q - 1 := (Finset.mem_erase.mp ha₀).1
  have ha₀₁ : a₀ ∈ S₁ := (Finset.mem_erase.mp ha₀).2
  have hne_one : a₀ ≠ 1 := (Finset.mem_erase.mp ha₀₁).1
  have ha₀S : a₀ ∈ S := (Finset.mem_erase.mp ha₀₁).2
  have halt : a₀ < q := Finset.mem_range.mp (Finset.mem_filter.mp ha₀S).1
  have hcop : a₀.Coprime q := (Finset.mem_filter.mp ha₀S).2.symm
  have hne_zero : a₀ ≠ 0 := by
    rintro rfl
    have hq1 : q = 1 := (coprime_zero_left q).mp hcop
    omega
  exact ⟨a₀, by omega, by omega, hcop⟩

/-- For every natural number `q` with `4 ≤ q.totient`, there exists `a : ℕ` with `1 ≤ a`,
`a < q`, and `a.Coprime q` whose canonical regular continued-fraction tail is
`((q - 1) / 2, (q - 1) / 2)`-foldable. -/
theorem exists_coprime_isFoldableTail_of_four_le_totient {q : ℕ} (htot : 4 ≤ q.totient) :
    ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧
      GenContFract.IsFoldableTail ((q - 1) / 2) ((q - 1) / 2)
        (GenContFract.regularCF ((a : ℚ) / q)).tail := by
  have hq5 : 5 ≤ q := five_le_of_four_le_totient htot
  obtain ⟨a₀, ha₀2, ha₀_le, hcop₀⟩ := exists_coprime_between_two_and_sub_two htot
  obtain ⟨ha2, h2a, hcop, _⟩ := Rat.isFoldableTail_min_sub_of_coprime ha₀2 ha₀_le hcop₀
  set a := min a₀ (q - a₀)
  have ha1 : 1 ≤ a := by omega
  have haq : a < q := by omega
  have hfoldM := Rat.isFoldableTail_of_two_mul_lt ha2 h2a hcop
  set l := (GenContFract.regularCF ((a : ℚ) / q)).tail
  have hdef := (GenContFract.isFoldableTail_def _ _ l).mp hfoldM
  have hcont : GenContFract.continuant l = (q : ℤ) :=
    GenContFract.continuant_regularCF_div_tail ha1 haq hcop
  have hM_le : Rat.maxPartialQuotient ((a : ℚ) / q) ≤ (q - 1) / 2 := by
    rw [Rat.maxPartialQuotient_le_iff]
    intro x hx
    have h2x : 2 * x + 1 ≤ (q : ℤ) := by
      rw [← hcont]
      exact two_mul_add_one_le_continuant hdef.1
        (fun y hy ↦ (hdef.2.1 y hy).1)
        (fun hne ↦ ⟨(hdef.2.2 hne).1, (hdef.2.2 hne).2.2.1⟩) hx
    omega
  exact ⟨a, ha1, haq, hcop, hfoldM.mono hM_le hM_le⟩

/-- For every natural number `q` with `4 ≤ q.totient`, there exists `a : ℕ` with `1 ≤ a`,
`a ≤ q - 1`, and `a.Coprime q` whose canonical regular continued-fraction tail `l` has length at
least `2`, endpoints at least `2`, and maximum partial quotient bounded by `(q - 1) / 2` in `ℚ`. -/
theorem exists_coprime_maxPartialQuotient_le_sub_one_div_two {q : ℕ} (htot : 4 ≤ q.totient) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ q - 1 ∧ a.Coprime q ∧
      2 ≤ (GenContFract.regularCF ((a : ℚ) / q)).tail.length ∧
      (∀ h : (GenContFract.regularCF ((a : ℚ) / q)).tail ≠ [],
        2 ≤ (GenContFract.regularCF ((a : ℚ) / q)).tail.head h ∧
          2 ≤ (GenContFract.regularCF ((a : ℚ) / q)).tail.getLast h) ∧
      (Rat.maxPartialQuotient ((a : ℚ) / q) : ℚ) ≤ ((q : ℚ) - 1) / 2 := by
  obtain ⟨a, ha1, haq, hcop, hfold⟩ := exists_coprime_isFoldableTail_of_four_le_totient htot
  have hdef := (GenContFract.isFoldableTail_def _ _ _).mp hfold
  have hM_nat : Rat.maxPartialQuotient ((a : ℚ) / q) ≤ (q - 1) / 2 :=
    Rat.maxPartialQuotient_le_of_isFoldableTail hfold
  have h2M_nat : 2 * Rat.maxPartialQuotient ((a : ℚ) / q) + 1 ≤ q := by omega
  have h2M_rat : 2 * (Rat.maxPartialQuotient ((a : ℚ) / q) : ℚ) + 1 ≤ (q : ℚ) := by
    exact_mod_cast h2M_nat
  refine ⟨a, ha1, by omega, hcop, hdef.1, fun hne ↦ ⟨(hdef.2.2 hne).1, (hdef.2.2 hne).2.2.1⟩, ?_⟩
  linarith

/-- Sharpness of the totient threshold `4 ≤ q.totient` at `q = 6`: `(6 : ℕ).totient = 2` and no
coprime numerator `1 ≤ a ≤ 5` satisfies `Rat.maxPartialQuotient (a / 6) ≤ (6 - 1) / 2` in `ℚ`. -/
theorem proposition_2_4_sharpness_six :
    (6 : ℕ).totient = 2 ∧
      ¬ ∃ a : ℕ, 1 ≤ a ∧ a ≤ 5 ∧ a.Coprime 6 ∧
        (Rat.maxPartialQuotient ((a : ℚ) / 6) : ℚ) ≤ ((6 : ℚ) - 1) / 2 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨a, ha1, ha5, hcop, hle⟩
  have h5 : 5 ≤ Rat.maxPartialQuotient ((a : ℚ) / 6) :=
    five_le_maxPartialQuotient_of_coprime_six ha1 (by omega) hcop
  have h5_rat : (5 : ℚ) ≤ (Rat.maxPartialQuotient ((a : ℚ) / 6) : ℚ) := by exact_mod_cast h5
  linarith

end TotientSeed

/-! ### 2. Backward Folding Induction Along `Nat.iterSquareRoot` -/

section IterSquareRootFolding

/-- Backward folding induction along `Nat.iterSquareRoot`: if `0 < q`, `E + 1 ≤ M`, every
squarefree factor `q.iterSquarefreeFactor i` for `i < k` is at most `M + 1`, and
`q.iterSquareRoot k` admits a coprime numerator `1 ≤ a < q.iterSquareRoot k` with `(E, M)`-foldable
continued-fraction tail, then `q` itself admits a coprime numerator `1 ≤ a₀ < q` with
`(E, M)`-foldable tail. -/
theorem exists_coprime_isFoldableTail_of_iterSquareRoot {q E M k a : ℕ}
    (hq : 0 < q) (hEM : E + 1 ≤ M) (ha : 1 ≤ a) (haq : a < iterSquareRoot q k)
    (hcop : a.Coprime (iterSquareRoot q k))
    (hfold : GenContFract.IsFoldableTail E M
      (GenContFract.regularCF ((a : ℚ) / (iterSquareRoot q k : ℚ))).tail)
    (hfac : ∀ i < k, iterSquarefreeFactor q i ≤ M + 1) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ a₀ < q ∧ a₀.Coprime q ∧
      GenContFract.IsFoldableTail E M (GenContFract.regularCF ((a₀ : ℚ) / q)).tail := by
  induction k generalizing a with
  | zero =>
    rw [iterSquareRoot_zero] at haq hcop hfold
    exact ⟨a, ha, haq, hcop, hfold⟩
  | succ j ih =>
    have hb1 : 1 ≤ iterSquarefreeFactor q j := iterSquarefreeFactor_pos hq j
    have hbM : iterSquarefreeFactor q j ≤ M + 1 := hfac j (lt_succ_self j)
    obtain ⟨a', ha'1, ha'lt, hcop', hfold'⟩ :=
      GenContFract.exists_coprime_isFoldableTail_mul_sq ha haq hcop hfold hEM hb1 hbM
    rw [← iterSquareRoot_eq_mul_sq q j] at ha'lt hcop' hfold'
    exact ih ha'1 ha'lt hcop' hfold' (fun i hi ↦ hfac i (Nat.lt_succ_of_lt hi))

/-- Backward folding bound along `iterSquareRoot`: under the hypotheses of
`exists_coprime_isFoldableTail_of_iterSquareRoot`, there exists `1 ≤ a₀ < q` coprime to `q`
with `Rat.maxPartialQuotient (a₀ / q) ≤ M`. -/
theorem exists_coprime_maxPartialQuotient_le_of_iterSquareRoot {q E M k a : ℕ}
    (hq : 0 < q) (hEM : E + 1 ≤ M) (ha : 1 ≤ a) (haq : a < iterSquareRoot q k)
    (hcop : a.Coprime (iterSquareRoot q k))
    (hfold : GenContFract.IsFoldableTail E M
      (GenContFract.regularCF ((a : ℚ) / (iterSquareRoot q k : ℚ))).tail)
    (hfac : ∀ i < k, iterSquarefreeFactor q i ≤ M + 1) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ a₀ < q ∧ a₀.Coprime q ∧ Rat.maxPartialQuotient ((a₀ : ℚ) / q) ≤ M := by
  obtain ⟨a₀, ha₀1, ha₀lt, hcop₀, hfold₀⟩ :=
    exists_coprime_isFoldableTail_of_iterSquareRoot hq hEM ha haq hcop hfold hfac
  exact ⟨a₀, ha₀1, ha₀lt, hcop₀, Rat.maxPartialQuotient_le_of_isFoldableTail hfold₀⟩

end IterSquareRootFolding

/-! ### 3. The Radical Bound and Positive-Exponent `2 ^ n * 3 ^ m` Bound -/

section RadicalBound

private def checkFoldableTail (E M : ℕ) (l : List ℤ) : Bool :=
  decide (2 ≤ l.length) && l.all (fun x ↦ decide (1 ≤ x ∧ x ≤ (M : ℤ))) &&
    match l.head?, l.getLast? with
    | some a, some z => decide (2 ≤ a ∧ a ≤ (E : ℤ) ∧ 2 ≤ z ∧ z ≤ (E : ℤ))
    | _, _ => false

private lemma isFoldableTail_of_checkFoldableTail {E M : ℕ} {l : List ℤ}
    (hc : checkFoldableTail E M l = true) : GenContFract.IsFoldableTail E M l := by
  simp only [checkFoldableTail, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  rw [GenContFract.isFoldableTail_def]
  refine ⟨hc.1.1, hc.1.2, fun hne ↦ ?_⟩
  have hh : l.head? = some (l.head hne) := List.head?_eq_some_head hne
  have hg : l.getLast? = some (l.getLast hne) := List.getLast?_eq_some_getLast hne
  simpa [hh, hg] using hc.2

private lemma fold_iterSquareRoot_four_five {q k a q₀ : ℕ} {l : List ℤ}
    (hq : 0 < q) (hfac : ∀ i < k, iterSquarefreeFactor q i ≤ 6)
    (hroot : iterSquareRoot q k = q₀) (ha : 1 ≤ a) (haq : a < q₀) (hcop : a.Coprime q₀)
    (hchk : checkFoldableTail 4 5 l = true)
    (hev : GenContFract.evalCF ((0 :: l).map (Int.cast : ℤ → ℚ)) = (a : ℚ) / q₀) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ a₀ < q ∧ a₀.Coprime q ∧ Rat.maxPartialQuotient ((a₀ : ℚ) / q) ≤ 5 := by
  have hfold : GenContFract.IsFoldableTail 4 5 l := isFoldableTail_of_checkFoldableTail hchk
  have hrc : GenContFract.regularCF ((a : ℚ) / q₀) = 0 :: l :=
    GenContFract.regularCF_eq_iff.mpr ⟨hfold.isRegularCF_zero_cons, hev⟩
  have hfold_tail :
      GenContFract.IsFoldableTail 4 5 (GenContFract.regularCF ((a : ℚ) / q₀)).tail := by
    simpa [hrc] using hfold
  rw [← hroot] at haq hcop hfold_tail
  exact exists_coprime_maxPartialQuotient_le_of_iterSquareRoot hq (by omega) ha haq hcop
    hfold_tail hfac

/-- For all positive exponents `1 ≤ n` and `1 ≤ m`, there exists `a : ℕ` with `1 ≤ a`,
`a < 2 ^ n * 3 ^ m`, and `a.Coprime (2 ^ n * 3 ^ m)` such that
`Rat.maxPartialQuotient (a / (2 ^ n * 3 ^ m)) ≤ 5`. -/
theorem exists_coprime_two_pow_mul_three_pow_pos_maxPartialQuotient_le_five {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 2 ^ n * 3 ^ m ∧ a.Coprime (2 ^ n * 3 ^ m) ∧
      Rat.maxPartialQuotient ((a : ℚ) / ((2 ^ n * 3 ^ m : ℕ) : ℚ)) ≤ 5 := by
  set q := 2 ^ n * 3 ^ m
  have hq6 : 6 ≤ q :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < 2) hn)
      (Nat.pow_le_pow_right (by omega : 0 < 3) hm)
  have hq_pos : 0 < q := by omega
  set N := iterSquarefreeSteps q
  have hd_mem : terminalSquarefree q ∈ ({2, 3, 6} : Finset ℕ) :=
    terminalSquarefree_two_pow_mul_three_pow_mem (by omega)
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · have hterm_eq : terminalSquarefree q = q := by
      change iterSquareRoot q N = q
      rw [hN0, iterSquareRoot_zero]
    rw [hterm_eq] at hd_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
    have hq_eq : q = 6 := by omega
    refine ⟨5, by omega, by omega, by rw [hq_eq]; decide, ?_⟩
    rw [hq_eq]
    simpa using (Rat.maxPartialQuotient_sub_one_div (q := 6) (by omega)).le
  · have hfac_mem : ∀ i, iterSquarefreeFactor q i ∈ ({1, 2, 3, 6} : Finset ℕ) :=
      iterSquarefreeFactor_two_pow_mul_three_pow_mem n m
    have hfac_all : ∀ i, iterSquarefreeFactor q i ≤ 6 := fun i ↦ by
      have hm_i := hfac_mem i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_i
      omega
    have hstep1 : iterSquareRoot q (N - 1) =
        iterSquarefreeFactor q (N - 1) * terminalSquarefree q ^ 2 := by
      have hsucc : N - 1 + 1 = N := by omega
      rw [iterSquareRoot_eq_mul_sq q (N - 1), hsucc, ← terminalSquarefree_def]
    have hp1_mem := hfac_mem (N - 1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem hp1_mem
    rcases hd_mem with hd2 | hd3 | hd6
    · rcases hp1_mem with hp1 | hp2 | hp3 | hp6
      · have hroot4 : iterSquareRoot q (N - 1) = 4 := by rw [hstep1, hd2]; omega
        have hN2 : 2 ≤ N := two_le_iterSquarefreeSteps_two_pow_mul_three_pow hm hroot4
        have hstep2 : iterSquareRoot q (N - 2) = iterSquarefreeFactor q (N - 2) * 16 := by
          have hsucc2 : N - 2 + 1 = N - 1 := by omega
          rw [iterSquareRoot_eq_mul_sq q (N - 2), hsucc2, hroot4]
          ring
        have hp2_mem := hfac_mem (N - 2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_mem
        rcases hp2_mem with hq1 | hq2 | hq3 | hq6
        · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
            (by rw [hstep2]; omega : iterSquareRoot q (N - 2) = 16)
            (a := 7) (l := [2, 3, 2]) (by omega) (by omega) (by decide) (by decide)
            (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
        · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
            (by rw [hstep2]; omega : iterSquareRoot q (N - 2) = 32)
            (a := 9) (l := [3, 1, 1, 4]) (by omega) (by omega) (by decide) (by decide)
            (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
        · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
            (by rw [hstep2]; omega : iterSquareRoot q (N - 2) = 48)
            (a := 13) (l := [3, 1, 2, 4]) (by omega) (by omega) (by decide) (by decide)
            (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
        · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
            (by rw [hstep2]; omega : iterSquareRoot q (N - 2) = 96)
            (a := 29) (l := [3, 3, 4, 2]) (by omega) (by omega) (by decide) (by decide)
            (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
          (by rw [hstep1, hd2]; omega : iterSquareRoot q (N - 1) = 8)
          (a := 3) (l := [2, 1, 2]) (by omega) (by omega) (by decide) (by decide)
          (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
          (by rw [hstep1, hd2]; omega : iterSquareRoot q (N - 1) = 12)
          (a := 5) (l := [2, 2, 2]) (by omega) (by omega) (by decide) (by decide)
          (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
          (by rw [hstep1, hd2]; omega : iterSquareRoot q (N - 1) = 24)
          (a := 7) (l := [3, 2, 3]) (by omega) (by omega) (by decide) (by decide)
          (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
    · rcases hp1_mem with hp1 | hp2 | hp3 | hp6
      · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
          (by rw [hstep1, hd3]; omega : iterSquareRoot q (N - 1) = 9)
          (a := 2) (l := [4, 2]) (by omega) (by omega) (by decide) (by decide)
          (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
          (by rw [hstep1, hd3]; omega : iterSquareRoot q (N - 1) = 18)
          (a := 5) (l := [3, 1, 1, 2]) (by omega) (by omega) (by decide) (by decide)
          (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
          (by rw [hstep1, hd3]; omega : iterSquareRoot q (N - 1) = 27)
          (a := 8) (l := [3, 2, 1, 2]) (by omega) (by omega) (by decide) (by decide)
          (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
          (by rw [hstep1, hd3]; omega : iterSquareRoot q (N - 1) = 54)
          (a := 17) (l := [3, 5, 1, 2]) (by omega) (by omega) (by decide) (by decide)
          (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
    · rcases hp1_mem with hp1 | hp2 | hp3 | hp6
      · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
          (by rw [hstep1, hd6]; omega : iterSquareRoot q (N - 1) = 36)
          (a := 11) (l := [3, 3, 1, 2]) (by omega) (by omega) (by decide) (by decide)
          (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
          (by rw [hstep1, hd6]; omega : iterSquareRoot q (N - 1) = 72)
          (a := 17) (l := [4, 4, 4]) (by omega) (by omega) (by decide) (by decide)
          (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
          (by rw [hstep1, hd6]; omega : iterSquareRoot q (N - 1) = 108)
          (a := 23) (l := [4, 1, 2, 3, 2]) (by omega) (by omega) (by decide) (by decide)
          (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      · exact fold_iterSquareRoot_four_five hq_pos (fun i _ ↦ hfac_all i)
          (by rw [hstep1, hd6]; omega : iterSquareRoot q (N - 1) = 216)
          (a := 49) (l := [4, 2, 2, 4, 2]) (by omega) (by omega) (by decide) (by decide)
          (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)

private lemma exists_coprime_isFoldableTail_seven_of_three_le {d₀ b R : ℕ}
    (hd3 : 3 ≤ d₀) (hd6 : d₀ ≤ 6) (hb1 : 1 ≤ b) (hbR : b ≤ R) (hR10 : 10 ≤ R) :
    ∃ a : ℕ, 1 ≤ a ∧ a < b * d₀ ^ 2 ∧ a.Coprime (b * d₀ ^ 2) ∧
      GenContFract.IsFoldableTail 7 (R - 1)
        (GenContFract.regularCF ((a : ℚ) / ((b * d₀ ^ 2 : ℕ) : ℚ))).tail := by
  rcases eq_or_lt_of_le hb1 with rfl | hb2
  · obtain ⟨hrc, hcop⟩ := GenContFract.regularCF_singleton_fold_one hd3
    have hd_sq : d₀ < 1 * d₀ ^ 2 := by nlinarith
    refine ⟨d₀ - 1, by omega, by omega, by simpa using hcop, ?_⟩
    have htail : (GenContFract.regularCF (((d₀ - 1 : ℕ) : ℚ) / ((1 * d₀ ^ 2 : ℕ) : ℚ))).tail =
        [(d₀ : ℤ) + 1, (d₀ : ℤ) - 1] := by
      rw [one_mul]
      simpa using congrArg List.tail hrc
    rw [htail, GenContFract.isFoldableTail_def]
    refine ⟨by simp, fun x hx ↦ ?_, fun _ ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨by omega, by omega⟩
    · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton]
      exact ⟨by omega, by omega, by omega, by omega⟩
  · obtain ⟨hrc, hcop⟩ := GenContFract.regularCF_singleton_fold_of_two_le hd3 hb2
    have hbd_ge : 6 ≤ b * d₀ := by nlinarith
    have hbd_lt : b * d₀ < b * d₀ ^ 2 := by nlinarith
    refine ⟨b * d₀ - 1, by omega, by omega, hcop, ?_⟩
    have htail : (GenContFract.regularCF (((b * d₀ - 1 : ℕ) : ℚ) / ((b * d₀ ^ 2 : ℕ) : ℚ))).tail =
        [(d₀ : ℤ), (b : ℤ) - 1, 1, (d₀ : ℤ) - 1] := by
      simpa using congrArg List.tail hrc
    rw [htail, GenContFract.isFoldableTail_def]
    refine ⟨by simp, fun x hx ↦ ?_, fun _ ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton]
      exact ⟨by omega, by omega, by omega, by omega⟩

private lemma exists_coprime_isFoldableTail_seven_two_of_two_le {b R : ℕ}
    (hb2 : 2 ≤ b) (hbR : b ≤ R) (hR10 : 10 ≤ R) :
    ∃ a : ℕ, 1 ≤ a ∧ a < b * 2 ^ 2 ∧ a.Coprime (b * 2 ^ 2) ∧
      GenContFract.IsFoldableTail 7 (R - 1)
        (GenContFract.regularCF ((a : ℚ) / ((b * 2 ^ 2 : ℕ) : ℚ))).tail := by
  obtain ⟨hrc, hcop⟩ := GenContFract.regularCF_two_fold_of_two_le hb2
  have hmul : 4 * b = b * 2 ^ 2 := by ring
  rw [hmul] at hrc hcop
  refine ⟨2 * b - 1, by omega, by omega, hcop, ?_⟩
  have htail : (GenContFract.regularCF (((2 * b - 1 : ℕ) : ℚ) / ((b * 2 ^ 2 : ℕ) : ℚ))).tail =
      [2, (b : ℤ) - 1, 2] := by
    simpa using congrArg List.tail hrc
  rw [htail, GenContFract.isFoldableTail_def]
  refine ⟨by simp, fun x hx ↦ ?_, fun _ ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
  · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton]
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Radical bound for Zaremba's conjecture**: for every integer `q ≥ 2` that is neither a power
of `2` nor a power of `3`, there exists `a : ℕ` with `1 ≤ a`, `a < q`, and `a.Coprime q` such that
`Rat.maxPartialQuotient (a / q) ≤ UniqueFactorizationMonoid.radical q - 1`. -/
theorem exists_coprime_maxPartialQuotient_le_radical_sub_one {q : ℕ} (hq : 2 ≤ q)
    (hpow2 : ∀ n : ℕ, q ≠ 2 ^ n) (hpow3 : ∀ n : ℕ, q ≠ 3 ^ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧
      Rat.maxPartialQuotient ((a : ℚ) / q) ≤ UniqueFactorizationMonoid.radical q - 1 := by
  have hq_pos : 0 < q := by omega
  set N := iterSquarefreeSteps q
  set R := UniqueFactorizationMonoid.radical q
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · have hsq : Squarefree q := (iterSquarefreeSteps_eq_zero_iff hq).mp hN0
    have hR_eq : R = q := radical_eq_self_of_squarefree hsq
    have hq5 : 5 ≤ q := five_le_of_squarefree_of_ne hq hsq
      (by simpa using hpow2 1) (by simpa using hpow3 1)
    have hcop_sub : (q - 1).Coprime q := isCoprime_iff_coprime.mp (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      exact ⟨-1, 1, by ring⟩)
    refine ⟨q - 1, by omega, by omega, hcop_sub, ?_⟩
    rw [Rat.maxPartialQuotient_sub_one_div (by omega), hR_eq]
  · by_cases hmem : terminalSquarefree q ∈ ({2, 3, 6} : Finset ℕ)
    · by_cases h23 : ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ q = 2 ^ n * 3 ^ m
      · obtain ⟨n, m, hn, hm, rfl⟩ := h23
        have hR6 : R = 6 := radical_two_pow_mul_three_pow hn hm
        rw [hR6]
        exact exists_coprime_two_pow_mul_three_pow_pos_maxPartialQuotient_le_five hn hm
      · have hmul : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → q ≠ 2 ^ n * 3 ^ m :=
          fun n m hn hm heq ↦ h23 ⟨n, m, hn, hm, heq⟩
        have hR10 : 10 ≤ R := ten_le_radical_of_terminalSquarefree_mem hq hpow2 hpow3 hmul hmem
        have hfac_le : ∀ i, iterSquarefreeFactor q i ≤ R - 1 + 1 := fun i ↦ by
          have hle := iterSquarefreeFactor_le_radical hq_pos i
          omega
        have hstep1 : iterSquareRoot q (N - 1) =
            iterSquarefreeFactor q (N - 1) * terminalSquarefree q ^ 2 := by
          have hsucc : N - 1 + 1 = N := by omega
          rw [iterSquareRoot_eq_mul_sq q (N - 1), hsucc, ← terminalSquarefree_def]
        set p₁ := iterSquarefreeFactor q (N - 1)
        have hp₁_pos : 1 ≤ p₁ := iterSquarefreeFactor_pos hq_pos (N - 1)
        have hp₁_le : p₁ ≤ R := iterSquarefreeFactor_le_radical hq_pos (N - 1)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hd2 | hd3 | hd6
        · rcases eq_or_lt_of_le hp₁_pos with hp₁_one | hp₁_two
          · have hp₁_eq : p₁ = 1 := hp₁_one.symm
            have hN2 : 2 ≤ N := two_le_iterSquarefreeSteps_of_terminalSquarefree_eq_two hpow2 hd2
              hp₁_eq
            have hroot4 : iterSquareRoot q (N - 1) = 4 := by
              rw [hstep1, hp₁_eq, hd2]; norm_num
            have hstep2 : iterSquareRoot q (N - 2) =
                iterSquarefreeFactor q (N - 2) * 4 ^ 2 := by
              have hsucc2 : N - 2 + 1 = N - 1 := by omega
              rw [iterSquareRoot_eq_mul_sq q (N - 2), hsucc2, hroot4]
            obtain ⟨a, ha1, halt, hcop, hfold⟩ :=
              exists_coprime_isFoldableTail_seven_of_three_le (d₀ := 4)
                (b := iterSquarefreeFactor q (N - 2)) (by omega) (by omega)
                (iterSquarefreeFactor_pos hq_pos (N - 2))
                (iterSquarefreeFactor_le_radical hq_pos (N - 2)) hR10
            rw [← hstep2] at halt hcop hfold
            exact exists_coprime_maxPartialQuotient_le_of_iterSquareRoot hq_pos (by omega)
              ha1 halt hcop hfold (fun i _ ↦ hfac_le i)
          · obtain ⟨a, ha1, halt, hcop, hfold⟩ :=
              exists_coprime_isFoldableTail_seven_two_of_two_le hp₁_two hp₁_le hR10
            have hstep_two : iterSquareRoot q (N - 1) = p₁ * 2 ^ 2 := by rw [hstep1, hd2]
            rw [← hstep_two] at halt hcop hfold
            exact exists_coprime_maxPartialQuotient_le_of_iterSquareRoot hq_pos (by omega)
              ha1 halt hcop hfold (fun i _ ↦ hfac_le i)
        · obtain ⟨a, ha1, halt, hcop, hfold⟩ :=
            exists_coprime_isFoldableTail_seven_of_three_le (d₀ := 3) (b := p₁)
              (by omega) (by omega) hp₁_pos hp₁_le hR10
          have hstep_three : iterSquareRoot q (N - 1) = p₁ * 3 ^ 2 := by rw [hstep1, hd3]
          rw [← hstep_three] at halt hcop hfold
          exact exists_coprime_maxPartialQuotient_le_of_iterSquareRoot hq_pos (by omega)
            ha1 halt hcop hfold (fun i _ ↦ hfac_le i)
        · obtain ⟨a, ha1, halt, hcop, hfold⟩ :=
            exists_coprime_isFoldableTail_seven_of_three_le (d₀ := 6) (b := p₁)
              (by omega) (by omega) hp₁_pos hp₁_le hR10
          have hstep_six : iterSquareRoot q (N - 1) = p₁ * 6 ^ 2 := by rw [hstep1, hd6]
          rw [← hstep_six] at halt hcop hfold
          exact exists_coprime_maxPartialQuotient_le_of_iterSquareRoot hq_pos (by omega)
            ha1 halt hcop hfold (fun i _ ↦ hfac_le i)
    · obtain ⟨hd5, htot4⟩ := five_le_and_four_le_totient_terminalSquarefree hq hmem
      have hd_le_R : terminalSquarefree q ≤ R := terminalSquarefree_le_radical hq
      obtain ⟨a, ha1, halt, hcop, hfold⟩ := exists_coprime_isFoldableTail_of_four_le_totient htot4
      have hfold_R : GenContFract.IsFoldableTail ((terminalSquarefree q - 1) / 2) (R - 1)
          (GenContFract.regularCF ((a : ℚ) / (iterSquareRoot q N : ℚ))).tail := by
        rw [← terminalSquarefree_def]
        exact hfold.mono le_rfl (by omega)
      rw [terminalSquarefree_def] at halt hcop
      exact exists_coprime_maxPartialQuotient_le_of_iterSquareRoot hq_pos (by omega)
        ha1 halt hcop hfold_R (fun i _ ↦ by
          have hle := iterSquarefreeFactor_le_radical hq_pos i
          omega)

end RadicalBound

/-! ### 4. Prime-Power Radical Bounds, Sharpness, `2 ^ n * 3 ^ m` Corollary, and Witnesses -/

section CorollariesAndSharpness

/-- For every `n ≥ 1`, there exists an odd integer `1 ≤ a < 2 ^ n` satisfying
`Rat.maxPartialQuotient (a / 2 ^ n) ≤ UniqueFactorizationMonoid.radical (2 ^ n) + 1`. -/
theorem exists_coprime_two_pow_maxPartialQuotient_le_radical_add_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 2 ^ n ∧ a.Coprime (2 ^ n) ∧
      Rat.maxPartialQuotient ((a : ℚ) / ((2 ^ n : ℕ) : ℚ)) ≤
        UniqueFactorizationMonoid.radical (2 ^ n) + 1 := by
  have hrad : UniqueFactorizationMonoid.radical (2 ^ n) = 2 := by
    rw [radical_eq_prod_primeFactors, primeFactors_prime_pow (by omega) prime_two,
      Finset.prod_singleton]
  rw [hrad]
  exact exists_coprime_two_pow_maxPartialQuotient_le_three hn

/-- For every `n ≥ 1`, there exists `1 ≤ a < 3 ^ n` coprime to `3 ^ n` satisfying
`Rat.maxPartialQuotient (a / 3 ^ n) ≤ UniqueFactorizationMonoid.radical (3 ^ n)`. -/
theorem exists_coprime_three_pow_maxPartialQuotient_le_radical {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 3 ^ n ∧ a.Coprime (3 ^ n) ∧
      Rat.maxPartialQuotient ((a : ℚ) / ((3 ^ n : ℕ) : ℚ)) ≤
        UniqueFactorizationMonoid.radical (3 ^ n) := by
  have hrad : UniqueFactorizationMonoid.radical (3 ^ n) = 3 := by
    rw [radical_eq_prod_primeFactors, primeFactors_prime_pow (by omega) prime_three,
      Finset.prod_singleton]
  rw [hrad]
  exact exists_coprime_three_pow_maxPartialQuotient_le_three hn

/-- Sharpness of the `q ≠ 2 ^ n` hypothesis in
`exists_coprime_maxPartialQuotient_le_radical_sub_one` at `q = 2`: `radical 2 - 1 = 1`, whereas
every proper fraction has maximum partial quotient at least `2`. -/
theorem not_exists_coprime_maxPartialQuotient_le_radical_sub_one_two :
    ¬ ∃ a : ℕ, 1 ≤ a ∧ a < 2 ∧ a.Coprime 2 ∧
      Rat.maxPartialQuotient ((a : ℚ) / (2 : ℕ)) ≤ UniqueFactorizationMonoid.radical 2 - 1 := by
  rintro ⟨a, ha1, ha2, _, hle⟩
  have hrad : UniqueFactorizationMonoid.radical 2 = 2 :=
    radical_eq_self_of_squarefree prime_two.squarefree
  have hge2 : 2 ≤ Rat.maxPartialQuotient ((a : ℚ) / (2 : ℕ)) :=
    Rat.two_le_maxPartialQuotient_div ha1 ha2
  omega

/-- Sharpness of the `q ≠ 2 ^ n` hypothesis in
`exists_coprime_maxPartialQuotient_le_radical_sub_one` at `q = 4`: `radical 4 - 1 = 1`, whereas
every odd numerator `1 ≤ a < 4` satisfies `3 ≤ Rat.maxPartialQuotient (a / 4)`. -/
theorem not_exists_coprime_maxPartialQuotient_le_radical_sub_one_four :
    ¬ ∃ a : ℕ, 1 ≤ a ∧ a < 4 ∧ a.Coprime 4 ∧
      Rat.maxPartialQuotient ((a : ℚ) / (4 : ℕ)) ≤ UniqueFactorizationMonoid.radical 4 - 1 := by
  rintro ⟨a, ha1, ha4, hcop, hle⟩
  have hrad : UniqueFactorizationMonoid.radical 4 = 2 := by
    change UniqueFactorizationMonoid.radical (2 ^ 2) = 2
    rw [radical_eq_prod_primeFactors, primeFactors_prime_pow (by decide) prime_two,
      Finset.prod_singleton]
  have hge3 : 3 ≤ Rat.maxPartialQuotient ((a : ℚ) / (4 : ℕ)) :=
    three_le_maxPartialQuotient_of_coprime_four ha1 ha4 hcop
  omega

/-- Sharpness of the `q ≠ 3 ^ n` hypothesis in
`exists_coprime_maxPartialQuotient_le_radical_sub_one` at `q = 9`: `radical 9 - 1 = 2`, whereas
every coprime numerator `1 ≤ a < 9` satisfies `3 ≤ Rat.maxPartialQuotient (a / 9)`. -/
theorem not_exists_coprime_maxPartialQuotient_le_radical_sub_one_nine :
    ¬ ∃ a : ℕ, 1 ≤ a ∧ a < 9 ∧ a.Coprime 9 ∧
      Rat.maxPartialQuotient ((a : ℚ) / (9 : ℕ)) ≤ UniqueFactorizationMonoid.radical 9 - 1 := by
  rintro ⟨a, ha1, ha9, hcop, hle⟩
  have hrad : UniqueFactorizationMonoid.radical 9 = 3 := by
    change UniqueFactorizationMonoid.radical (3 ^ 2) = 3
    rw [radical_eq_prod_primeFactors, primeFactors_prime_pow (by decide) prime_three,
      Finset.prod_singleton]
  have hge3 : 3 ≤ Rat.maxPartialQuotient ((a : ℚ) / (9 : ℕ)) :=
    three_le_maxPartialQuotient_of_coprime_nine ha1 ha9 hcop
  omega

/-- Repaired sharp `2 ^ n * 3 ^ m` Zaremba bound: for all `n, m : ℕ` with `1 ≤ n + m`, there exists
`a : ℕ` with `1 ≤ a`, `a < 2 ^ n * 3 ^ m`, and `a.Coprime (2 ^ n * 3 ^ m)` such that
`Rat.maxPartialQuotient (a / (2 ^ n * 3 ^ m)) ≤ 5`. -/
theorem exists_coprime_two_pow_mul_three_pow_maxPartialQuotient_le_five {n m : ℕ}
    (hnm : 1 ≤ n + m) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 2 ^ n * 3 ^ m ∧ a.Coprime (2 ^ n * 3 ^ m) ∧
      Rat.maxPartialQuotient ((a : ℚ) / ((2 ^ n * 3 ^ m : ℕ) : ℚ)) ≤ 5 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm : 1 ≤ m := by omega
    obtain ⟨a, ha1, halt, hcop, hle⟩ := exists_coprime_three_pow_maxPartialQuotient_le_three hm
    exact ⟨a, ha1, by simpa using halt, by simpa using hcop, by simpa using hle.trans (by omega)⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨a, ha1, halt, hcop, hle⟩ := exists_coprime_two_pow_maxPartialQuotient_le_three hn
      exact ⟨a, ha1, by simpa using halt, by simpa using hcop, by simpa using hle.trans (by omega)⟩
    · exact exists_coprime_two_pow_mul_three_pow_pos_maxPartialQuotient_le_five hn hm

/-- Errata counterexample at `(n, m) = (0, 0)` for the unguarded `2 ^ n * 3 ^ m` claim: since
`2 ^ 0 * 3 ^ 0 = 1`, there is no integer `a` satisfying `1 ≤ a < 2 ^ 0 * 3 ^ 0`. -/
theorem corollary_1_4_zero_zero_counterexample :
    ¬ ∃ a : ℕ, 1 ≤ a ∧ a < 2 ^ 0 * 3 ^ 0 ∧ a.Coprime (2 ^ 0 * 3 ^ 0) ∧
      Rat.maxPartialQuotient ((a : ℚ) / ((2 ^ 0 * 3 ^ 0 : ℕ) : ℚ)) ≤ 5 := by
  rintro ⟨a, ha1, halt, _, _⟩
  norm_num at halt
  omega

/-- Optimality of the partial-quotient bound `5` on the family `{2 ^ n * 3 ^ m | 1 ≤ n, 1 ≤ m}`:
at both `q = 2 ^ 1 * 3 ^ 1 = 6` and `q = 2 ^ 1 * 3 ^ 3 = 54`, the bound `5` is attained and every
coprime numerator `1 ≤ a < q` satisfies `5 ≤ Rat.maxPartialQuotient (a / q)`. -/
theorem five_optimal_two_pow_mul_three_pow :
    ((∃ a : ℕ, 1 ≤ a ∧ a < 2 ^ 1 * 3 ^ 1 ∧ a.Coprime (2 ^ 1 * 3 ^ 1) ∧
        Rat.maxPartialQuotient ((a : ℚ) / ((2 ^ 1 * 3 ^ 1 : ℕ) : ℚ)) ≤ 5) ∧
      ∀ a : ℕ, 1 ≤ a → a < 2 ^ 1 * 3 ^ 1 → a.Coprime (2 ^ 1 * 3 ^ 1) →
        5 ≤ Rat.maxPartialQuotient ((a : ℚ) / ((2 ^ 1 * 3 ^ 1 : ℕ) : ℚ))) ∧
    ((∃ a : ℕ, 1 ≤ a ∧ a < 2 ^ 1 * 3 ^ 3 ∧ a.Coprime (2 ^ 1 * 3 ^ 3) ∧
        Rat.maxPartialQuotient ((a : ℚ) / ((2 ^ 1 * 3 ^ 3 : ℕ) : ℚ)) ≤ 5) ∧
      ∀ a : ℕ, 1 ≤ a → a < 2 ^ 1 * 3 ^ 3 → a.Coprime (2 ^ 1 * 3 ^ 3) →
        5 ≤ Rat.maxPartialQuotient ((a : ℚ) / ((2 ^ 1 * 3 ^ 3 : ℕ) : ℚ))) := by
  refine ⟨⟨exists_coprime_two_pow_mul_three_pow_pos_maxPartialQuotient_le_five le_rfl le_rfl,
      fun a ha1 halt hcop ↦ ?_⟩,
    ⟨exists_coprime_two_pow_mul_three_pow_pos_maxPartialQuotient_le_five le_rfl (by omega),
      fun a ha1 halt hcop ↦ ?_⟩⟩
  · exact five_le_maxPartialQuotient_of_coprime_six ha1 (by simpa using halt) (by simpa using hcop)
  · exact five_le_maxPartialQuotient_of_coprime_fiftyFour ha1 (by simpa using halt)
      (by simpa using hcop)

private lemma ne_pow_of_prime_dvd {q p r : ℕ} (hp : p.Prime) (hdvd : p ∣ q) (hndvd : ¬ p ∣ r)
    (n : ℕ) : q ≠ r ^ n :=
  fun heq ↦ hndvd (hp.dvd_of_dvd_pow (heq ▸ hdvd))

/-- Joint-hypothesis composite witnesses for
`exists_coprime_maxPartialQuotient_le_radical_sub_one` at `q = 25` (`radical 25 - 1 = 4`),
`q = 54` (`radical 54 - 1 = 5`), and `q = 20` (`radical 20 - 1 = 9`), verifying both the
prime-power exclusion hypotheses and the resulting radical bounds. -/
theorem radical_bound_composite_witnesses :
    ((∀ n : ℕ, 25 ≠ 2 ^ n) ∧ (∀ n : ℕ, 25 ≠ 3 ^ n) ∧
      UniqueFactorizationMonoid.radical 25 = 5 ∧
      ∃ a : ℕ, 1 ≤ a ∧ a < 25 ∧ a.Coprime 25 ∧
        Rat.maxPartialQuotient ((a : ℚ) / (25 : ℕ)) ≤ 4) ∧
    ((∀ n : ℕ, 54 ≠ 2 ^ n) ∧ (∀ n : ℕ, 54 ≠ 3 ^ n) ∧
      UniqueFactorizationMonoid.radical 54 = 6 ∧
      ∃ a : ℕ, 1 ≤ a ∧ a < 54 ∧ a.Coprime 54 ∧
        Rat.maxPartialQuotient ((a : ℚ) / (54 : ℕ)) ≤ 5) ∧
    ((∀ n : ℕ, 20 ≠ 2 ^ n) ∧ (∀ n : ℕ, 20 ≠ 3 ^ n) ∧
      UniqueFactorizationMonoid.radical 20 = 10 ∧
      ∃ a : ℕ, 1 ≤ a ∧ a < 20 ∧ a.Coprime 20 ∧
        Rat.maxPartialQuotient ((a : ℚ) / (20 : ℕ)) ≤ 9) := by
  have h5 : Nat.Prime 5 := by decide
  have h25_2 : ∀ n : ℕ, 25 ≠ 2 ^ n := ne_pow_of_prime_dvd h5 (by decide) (by decide)
  have h25_3 : ∀ n : ℕ, 25 ≠ 3 ^ n := ne_pow_of_prime_dvd h5 (by decide) (by decide)
  have h25_rad : UniqueFactorizationMonoid.radical 25 = 5 := by
    change UniqueFactorizationMonoid.radical (5 ^ 2) = 5
    rw [radical_eq_prod_primeFactors, primeFactors_prime_pow (by decide) h5, Finset.prod_singleton]
  have h54_2 : ∀ n : ℕ, 54 ≠ 2 ^ n := ne_pow_of_prime_dvd prime_three (by decide) (by decide)
  have h54_3 : ∀ n : ℕ, 54 ≠ 3 ^ n := ne_pow_of_prime_dvd prime_two (by decide) (by decide)
  have h54_rad : UniqueFactorizationMonoid.radical 54 = 6 :=
    radical_two_pow_mul_three_pow (n := 1) (m := 3) le_rfl (by omega)
  have h20_2 : ∀ n : ℕ, 20 ≠ 2 ^ n := ne_pow_of_prime_dvd h5 (by decide) (by decide)
  have h20_3 : ∀ n : ℕ, 20 ≠ 3 ^ n := ne_pow_of_prime_dvd h5 (by decide) (by decide)
  have h20_rad : UniqueFactorizationMonoid.radical 20 = 10 := by
    have hpf : (20 : ℕ).primeFactors = ({2, 5} : Finset ℕ) := by
      change (2 ^ 2 * 5 : ℕ).primeFactors = {2, 5}
      rw [primeFactors_mul (by decide) (by decide), primeFactors_prime_pow (by decide) prime_two,
        h5.primeFactors]
      rfl
    rw [radical_eq_prod_primeFactors, hpf]
    decide
  refine ⟨⟨h25_2, h25_3, h25_rad, ?_⟩, ⟨h54_2, h54_3, h54_rad, ?_⟩, ⟨h20_2, h20_3, h20_rad, ?_⟩⟩
  · simpa [h25_rad] using exists_coprime_maxPartialQuotient_le_radical_sub_one (by omega)
      h25_2 h25_3
  · simpa [h54_rad] using exists_coprime_maxPartialQuotient_le_radical_sub_one (by omega)
      h54_2 h54_3
  · simpa [h20_rad] using exists_coprime_maxPartialQuotient_le_radical_sub_one (by omega)
      h20_2 h20_3

end CorollariesAndSharpness

end Papers.arxiv_2310_09801
