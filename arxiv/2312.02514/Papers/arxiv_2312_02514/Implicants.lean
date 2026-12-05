module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Lin, "Skipping Scheme for Gate-hiding
   Garbled Circuits", arXiv:2312.02514v1, https://arxiv.org/abs/2312.02514v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02514.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Implicants, Skippable Wires, and Prime-Implicant Selection

Formalizes Section 3.1 (`main.tex:329-355`) and Appendix A.1 (`main.tex:941-976`) of
`arXiv:2312.02514`:

## Main results

* `isKImplicative_mono`, `circuitIsKImplicative_of_lt`: Corollary (`main.tex:336-338`) that every
  `k`-implicative circuit is `m`-implicative for all `k < m < n`.
* `isSkippablePair_imp_two_implicative`: every circuit with a skippable wire pair is 2-implicative.
* `unique_primeImplicant_skippable`, `primeImplicant_card_one_skippable`,
  `primeImplicant_card_two_forcesConstant`: soundness of the prime-implicant skippable-wire
  search algorithm (`fig:skippable_wires_searching`, `main.tex:947-973`).
* `disjTwoPairCircuit_pair01_not_skippable`: formal witness for the `|P| = 2` remark
  (`main.tex:974-976`).
* Exact skippable-pair classifications for `and3Circuit`, `xor3Circuit`, `uniqueSkipLeftCircuit`,
  and `uniqueSkipRightCircuit`.
-/

public section

namespace Papers.arxiv_2312_02514

/-! ## Monotonicity of `k`-Implicativity (`main.tex:336-338`) -/

/-- A `k`-implicative function on `n` Boolean inputs is `m`-implicative for every `k ≤ m < n`
(Corollary, `main.tex:336-338`). -/
theorem isKImplicative_mono {n k m : ℕ} {β : Type*} {f : (Fin n → Bool) → β}
    (hkm : k ≤ m) (hmn : m < n) (hk : IsKImplicative f k) : IsKImplicative f m := by
  classical
  rcases hk with ⟨_, K, assign, c, hcard, hconst⟩
  have hcompl : m - k ≤ Kᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcompl
  have hdisj : Disjoint K T := disjoint_compl_right.mono_right hTsub
  refine ⟨hmn, K ∪ T, assign, c, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hcard, hTcard]
    omega
  · intro x hx
    exact hconst x fun i hi => hx i (Finset.mem_union_left T hi)

/-- Strict monotonicity of `k`-implicativity for Boolean circuits (`main.tex:336-338`): an
`r`-implicative circuit with `C.n` inputs is `m`-implicative for all `r < m < C.n`. -/
theorem circuitIsKImplicative_of_lt {C : BooleanCircuit} {r m : ℕ}
    (hrm : r < m) (hm : m < C.n) (hr : CircuitIsKImplicative C r) :
    CircuitIsKImplicative C m :=
  isKImplicative_mono (Nat.le_of_lt hrm) hm hr

/-- Same-output skippability implies skippability (`def:skippable`). -/
theorem isSameOutputSkippablePair_imp_skippable {n : ℕ} {β : Type*}
    {f : (Fin n → Bool) → β} {i j : Fin n}
    (h : IsSameOutputSkippablePair f i j) : IsSkippablePair f i j := by
  rcases h with ⟨hn, hij, v₀, v₁, c, hne, hv₀, hv₁⟩
  exact ⟨hn, hij, v₀, v₁, hne, ⟨c, hv₀⟩, ⟨c, hv₁⟩⟩

/-- Any function possessing a skippable wire pair is 2-implicative (`def:skippable`). -/
theorem isSkippablePair_imp_two_implicative {n : ℕ} {β : Type*}
    {f : (Fin n → Bool) → β} {i j : Fin n}
    (h : IsSkippablePair f i j) : IsKImplicative f 2 := by
  classical
  rcases h with ⟨hn, hij, v₀, _, _, ⟨c, hv₀⟩, _⟩
  refine ⟨hn, {i, j}, fun k => if k = i then v₀.1 else v₀.2, c,
    Finset.card_pair hij, ?_⟩
  intro x hx
  have hxi : x i = v₀.1 := by
    simpa using hx i (Finset.mem_insert_self i {j})
  have hxj : x j = v₀.2 := by
    have hji : j ≠ i := hij.symm
    simpa [hji] using hx j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  exact hv₀ x hxi hxj

/-! ## Appendix A.1: Prime-Implicant Skippable-Wire Search (`fig:skippable_wires_searching`,
`main.tex:947-976`) -/

/-- Rule 1 of `fig:skippable_wires_searching` (`main.tex:958`): if `P` is the unique
`target`-prime implicant (`|𝒫_b| = 1`), then any two distinct wires `i, j ∈ P.wires` form a
same-output skippable wire pair (both `(!P.val i, P.val j)` and `(P.val i, !P.val j)` force
`f x = !target`). -/
theorem unique_primeImplicant_skippable {n : ℕ} {f : (Fin n → Bool) → Bool} {target : Bool}
    {P : Cube n} (hn : 2 < n) (hP : IsUniquePrimeImplicant f target P)
    {i j : Fin n} (hi : i ∈ P.wires) (hj : j ∈ P.wires) (hij : i ≠ j) :
    IsSameOutputSkippablePair f i j := by
  refine ⟨hn, hij, (!P.val i, P.val j), (P.val i, !P.val j), !target, ?_, ?_, ?_⟩
  · intro heq
    have h1 : (!P.val i) = P.val i := congrArg Prod.fst heq
    cases hb : P.val i <;> simp [hb] at h1
  · intro x hxi _
    have hnot : ¬ P.Satisfies x := by
      intro hsat
      have := hsat i hi
      rw [hxi] at this
      cases hb : P.val i <;> simp [hb] at this
    have hne : f x ≠ target := fun hfx => hnot ((hP.2 x).mp hfx)
    cases hfx : f x <;> cases ht : target <;> simp [hfx, ht] at hne ⊢
  · intro x _ hxj
    have hnot : ¬ P.Satisfies x := by
      intro hsat
      have := hsat j hj
      rw [hxj] at this
      cases hb : P.val j <;> simp [hb] at this
    have hne : f x ≠ target := fun hfx => hnot ((hP.2 x).mp hfx)
    cases hfx : f x <;> cases ht : target <;> simp [hfx, ht] at hne ⊢

/-- Rule 2a of `fig:skippable_wires_searching` (`main.tex:961`): if `P` is a size-1 implicant
(`P.wires = {i}`), then `(i, j)` is a same-output skippable wire pair for every `j ≠ i`. -/
theorem primeImplicant_card_one_skippable {n : ℕ} {f : (Fin n → Bool) → Bool} {target : Bool}
    {P : Cube n} (hn : 2 < n) (hP : IsImplicant f target P)
    {i j : Fin n} (hwires : P.wires = {i}) (hij : i ≠ j) :
    IsSameOutputSkippablePair f i j := by
  refine ⟨hn, hij, (P.val i, false), (P.val i, true), target, by simp, ?_, ?_⟩
  · intro x hxi _
    apply hP x
    intro k hk
    rw [hwires, Finset.mem_singleton] at hk
    subst hk
    exact hxi
  · intro x hxi _
    apply hP x
    intro k hk
    rw [hwires, Finset.mem_singleton] at hk
    subst hk
    exact hxi

/-- Rule 2b of `fig:skippable_wires_searching` (`main.tex:962`): a size-2 implicant
`P.wires = {i, j}` forces `f` to `target` on the assignment pair `(P.val i, P.val j)`, making `f`
2-implicative when `2 < n`. -/
theorem primeImplicant_card_two_forcesConstant {n : ℕ} {f : (Fin n → Bool) → Bool} {target : Bool}
    {P : Cube n} (hP : IsImplicant f target P) {i j : Fin n} (hwires : P.wires = {i, j}) :
    ForcesConstantWith f i j (P.val i, P.val j) target := by
  intro x hxi hxj
  apply hP x
  intro k hk
  rw [hwires, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact hxi
  · exact hxj

private theorem evalCircuitVec_disjTwoPair (x : Fin 4 → Bool) :
    evalCircuitVec disjTwoPairRaw x = [(x 0 && x 1) || (x 2 && x 3)] := by
  change disjTwoPairCircuit.1.evalCirc (List.ofFn x) = _
  have hof : List.ofFn x = [x 0, x 1, x 2, x 3] := by
    simp [List.ofFn_succ]
  rw [hof]
  exact evalCirc_disjTwoPairCircuit (x 0) (x 1) (x 2) (x 3)

private theorem evalCircuitVec_and3 (x : Fin 3 → Bool) :
    evalCircuitVec and3Raw x = [x 2 && (x 0 && x 1)] := by
  change and3Circuit.1.evalCirc (List.ofFn x) = _
  have hof : List.ofFn x = [x 0, x 1, x 2] := by
    simp [List.ofFn_succ]
  rw [hof]
  exact evalCirc_and3Circuit (x 0) (x 1) (x 2)

private theorem evalCircuitVec_xor3 (x : Fin 3 → Bool) :
    evalCircuitVec xor3Raw x = [x 2 ^^ (x 0 ^^ x 1)] := by
  change xor3Circuit.1.evalCirc (List.ofFn x) = _
  have hof : List.ofFn x = [x 0, x 1, x 2] := by
    simp [List.ofFn_succ]
  rw [hof]
  exact evalCirc_xor3Circuit (x 0) (x 1) (x 2)

/-- Witness for Remark (`main.tex:974-976`): in `disjTwoPairCircuit`
(`(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)`), the cube `x₀ ∧ x₁` is a size-2 positive prime implicant, yet `(0, 1)`
has only one forcing pair `(true, true)` and is therefore not a skippable wire pair under
`def:skippable`. -/
theorem disjTwoPairCircuit_pair01_not_skippable :
    ¬ CircuitIsSkippablePair disjTwoPairRaw (0 : Fin 4) (1 : Fin 4) := by
  rintro ⟨_, _, v₀, v₁, hne, ⟨c₀, hv₀⟩, ⟨c₁, hv₁⟩⟩
  have honly : ∀ v : Bool × Bool,
      ForcesConstant (evalCircuitVec disjTwoPairRaw) (0 : Fin 4) (1 : Fin 4) v →
      v = (true, true) := by
    rintro ⟨b0, b1⟩ ⟨c, hv⟩
    have h00 : evalCircuitVec disjTwoPairRaw ![b0, b1, false, false] = c :=
      hv ![b0, b1, false, false] rfl rfl
    have h11 : evalCircuitVec disjTwoPairRaw ![b0, b1, true, true] = c :=
      hv ![b0, b1, true, true] rfl rfl
    have heq : evalCircuitVec disjTwoPairRaw ![b0, b1, false, false] =
        evalCircuitVec disjTwoPairRaw ![b0, b1, true, true] := h00.trans h11.symm
    rw [evalCircuitVec_disjTwoPair, evalCircuitVec_disjTwoPair] at heq
    cases b0 <;> cases b1 <;> simp at heq ⊢
  exact hne ((honly v₀ ⟨c₀, hv₀⟩).trans (honly v₁ ⟨c₁, hv₁⟩).symm)

/-! ## Concrete Circuit Classifications -/

/-- Wire pair `(0, 1)` is same-output skippable in `and3Circuit` (`v₀ = (false, false)` and
`v₁ = (false, true)` both force `[false]`). -/
theorem and3Circuit_sameOutputSkippable_01 :
    IsSameOutputSkippablePair (evalCircuitVec and3Raw) (0 : Fin 3) (1 : Fin 3) := by
  refine ⟨by decide, by intro h; exact absurd (congrArg Fin.val h) (by decide),
    (false, false), (false, true), [false], by decide, ?_, ?_⟩
  · intro x hx0 _
    have h := evalCircuitVec_and3 x
    rw [h, hx0]
    simp
  · intro x hx0 _
    have h := evalCircuitVec_and3 x
    rw [h, hx0]
    simp

/-- Wire pair `(0, 1)` is skippable in `and3Circuit`. -/
theorem and3Circuit_skippable_01 : CircuitIsSkippablePair and3Raw (0 : Fin 3) (1 : Fin 3) :=
  isSameOutputSkippablePair_imp_skippable and3Circuit_sameOutputSkippable_01

/-- `xor3Circuit` (`x₀ ⊕ x₁ ⊕ x₂`) is not 2-implicative: fixing any 2 wires leaves a free wire
whose flip toggles the parity output. -/
theorem xor3Circuit_not_two_implicative : ¬ CircuitIsKImplicative xor3Raw 2 := by
  classical
  rintro ⟨_, K, assign, c, hcard, hconst⟩
  let K' : Finset (Fin 3) := K
  let assign' : Fin 3 → Bool := assign
  have hcard' : K'.card = 2 := hcard
  have hcompl_pos : 0 < K'ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, hcard']
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hcompl_pos
  have hrnot : r ∉ K' := Finset.mem_compl.mp hr
  let x0 : Fin 3 → Bool := Function.update assign' r false
  let x1 : Fin 3 → Bool := Function.update assign' r true
  have hx0 : evalCircuitVec xor3Raw x0 = c := by
    apply hconst x0
    intro i hi
    have hir : (i : Fin 3) ≠ r := fun h => hrnot (h ▸ hi)
    exact Function.update_of_ne hir false assign'
  have hx1 : evalCircuitVec xor3Raw x1 = c := by
    apply hconst x1
    intro i hi
    have hir : (i : Fin 3) ≠ r := fun h => hrnot (h ▸ hi)
    exact Function.update_of_ne hir true assign'
  have heq : evalCircuitVec xor3Raw x0 = evalCircuitVec xor3Raw x1 := hx0.trans hx1.symm
  rw [evalCircuitVec_xor3 x0, evalCircuitVec_xor3 x1] at heq
  fin_cases r <;> simp [x0, x1] at heq

/-- `xor3Circuit` has zero skippable wire pairs. -/
theorem xor3Circuit_no_skippable_pair (i j : Fin 3) : ¬ CircuitIsSkippablePair xor3Raw i j :=
  fun h => xor3Circuit_not_two_implicative (isSkippablePair_imp_two_implicative h)

private theorem evalCircuitVec_uniqueSkipLeft (x : Fin 6 → Bool) :
    evalCircuitVec uniqueSkipLeftRaw x =
      [(x (0 : Fin 6) == x (1 : Fin 6)) ||
        (x (5 : Fin 6) ^^ (x (2 : Fin 6) ^^ x (3 : Fin 6)))] := by
  change uniqueSkipLeftCircuit.1.evalCirc (List.ofFn x) = _
  have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  rw [hof]
  exact evalCirc_uniqueSkipLeftCircuit (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

private theorem evalCircuitVec_uniqueSkipRight (x : Fin 6 → Bool) :
    evalCircuitVec uniqueSkipRightRaw x =
      [(x (4 : Fin 6) ^^ (x (0 : Fin 6) ^^ x (1 : Fin 6))) ||
        (x (2 : Fin 6) == x (3 : Fin 6))] := by
  change uniqueSkipRightCircuit.1.evalCirc (List.ofFn x) = _
  have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  rw [hof]
  exact evalCirc_uniqueSkipRightCircuit (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- In `uniqueSkipLeftCircuit` (`(x₀ ↔ x₁) ∨ (x₂ ⊕ x₃ ⊕ x₅)`), an unordered wire pair `{i, j}` is
skippable if and only if `{i, j} = {0, 1}`. -/
theorem uniqueSkipLeftCircuit_skippable_iff (i j : Fin 6) :
    CircuitIsSkippablePair uniqueSkipLeftRaw i j ↔
      (i = (0 : Fin 6) ∧ j = (1 : Fin 6)) ∨ (i = (1 : Fin 6) ∧ j = (0 : Fin 6)) := by
  constructor
  · rintro ⟨_, hij, v₀, _, _, ⟨c, hv₀⟩, _⟩
    have hij' : i ≠ j := hij
    by_contra hnot
    have hex01 : ∃ p : Fin 6, (p = 0 ∨ p = 1) ∧ p ≠ i ∧ p ≠ j := by
      fin_cases i <;> fin_cases j <;> simp at hnot hij' ⊢
    have hex235 : ∃ q : Fin 6, (q = 2 ∨ q = 3 ∨ q = 5) ∧ q ≠ i ∧ q ≠ j := by
      fin_cases i <;> fin_cases j <;>
        first | exact ⟨2, Or.inl rfl, by decide, by decide⟩
              | exact ⟨3, Or.inr (Or.inl rfl), by decide, by decide⟩
              | exact ⟨5, Or.inr (Or.inr rfl), by decide, by decide⟩
    obtain ⟨p, hp01, hpi, hpj⟩ := hex01
    obtain ⟨q, hq235, hqi, hqj⟩ := hex235
    have hpq : p ≠ q := by
      rcases hp01 with rfl | rfl <;> rcases hq235 with rfl | rfl | rfl <;> decide
    let base : Fin 6 → Bool := fun k =>
      if k = i then v₀.1 else if k = j then v₀.2 else false
    let other01 : Fin 6 := if p = 0 then 1 else 0
    let y0 : Fin 6 → Bool :=
      Function.update (Function.update base p (!base other01)) q false
    let y1 : Fin 6 → Bool :=
      Function.update (Function.update base p (!base other01)) q true
    have hy0i : y0 i = v₀.1 := by
      simp [y0, base, hqi.symm, hpi.symm]
    have hy0j : y0 j = v₀.2 := by
      simp [y0, base, hqj.symm, hpj.symm, hij'.symm]
    have hy1i : y1 i = v₀.1 := by
      simp [y1, base, hqi.symm, hpi.symm]
    have hy1j : y1 j = v₀.2 := by
      simp [y1, base, hqj.symm, hpj.symm, hij'.symm]
    have heq : evalCircuitVec uniqueSkipLeftRaw y0 = evalCircuitVec uniqueSkipLeftRaw y1 :=
      (hv₀ y0 hy0i hy0j).trans (hv₀ y1 hy1i hy1j).symm
    rw [evalCircuitVec_uniqueSkipLeft, evalCircuitVec_uniqueSkipLeft] at heq
    have hneq01_0 : (y0 0 == y0 1) = false := by
      rcases hp01 with rfl | rfl
      · have h0q : (0 : Fin 6) ≠ q := hpq
        have h1q : (1 : Fin 6) ≠ q := by
          rcases hq235 with rfl | rfl | rfl <;> decide
        simp [y0, other01, h0q, h1q]
      · have h1q : (1 : Fin 6) ≠ q := hpq
        have h0q : (0 : Fin 6) ≠ q := by
          rcases hq235 with rfl | rfl | rfl <;> decide
        simp [y0, other01, h0q, h1q]
    have hneq01_1 : (y1 0 == y1 1) = false := by
      rcases hp01 with rfl | rfl
      · have h0q : (0 : Fin 6) ≠ q := hpq
        have h1q : (1 : Fin 6) ≠ q := by
          rcases hq235 with rfl | rfl | rfl <;> decide
        simp [y1, other01, h0q, h1q]
      · have h1q : (1 : Fin 6) ≠ q := hpq
        have h0q : (0 : Fin 6) ≠ q := by
          rcases hq235 with rfl | rfl | rfl <;> decide
        simp [y1, other01, h0q, h1q]
    rw [hneq01_0, hneq01_1] at heq
    rcases hq235 with rfl | rfl | rfl <;> simp [y0, y1] at heq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by decide, by intro h; exact absurd (congrArg Fin.val h) (by decide),
        (false, false), (true, true), by decide,
        ⟨[true], fun x h0 h1 => by rw [evalCircuitVec_uniqueSkipLeft x, h0, h1]; rfl⟩,
        ⟨[true], fun x h0 h1 => by rw [evalCircuitVec_uniqueSkipLeft x, h0, h1]; rfl⟩⟩
    · refine ⟨by decide, by intro h; exact absurd (congrArg Fin.val h) (by decide),
        (false, false), (true, true), by decide,
        ⟨[true], fun x h1 h0 => by rw [evalCircuitVec_uniqueSkipLeft x, h0, h1]; rfl⟩,
        ⟨[true], fun x h1 h0 => by rw [evalCircuitVec_uniqueSkipLeft x, h0, h1]; rfl⟩⟩

/-- In `uniqueSkipRightCircuit` (`(x₀ ⊕ x₁ ⊕ x₄) ∨ (x₂ ↔ x₃)`), an unordered wire pair `{i, j}` is
skippable if and only if `{i, j} = {2, 3}`. -/
theorem uniqueSkipRightCircuit_skippable_iff (i j : Fin 6) :
    CircuitIsSkippablePair uniqueSkipRightRaw i j ↔
      (i = (2 : Fin 6) ∧ j = (3 : Fin 6)) ∨ (i = (3 : Fin 6) ∧ j = (2 : Fin 6)) := by
  constructor
  · rintro ⟨_, hij, v₀, _, _, ⟨c, hv₀⟩, _⟩
    have hij' : i ≠ j := hij
    by_contra hnot
    have hex23 : ∃ p : Fin 6, (p = 2 ∨ p = 3) ∧ p ≠ i ∧ p ≠ j := by
      fin_cases i <;> fin_cases j <;> simp at hnot hij' ⊢
    have hex014 : ∃ q : Fin 6, (q = 0 ∨ q = 1 ∨ q = 4) ∧ q ≠ i ∧ q ≠ j := by
      fin_cases i <;> fin_cases j <;>
        first | exact ⟨0, Or.inl rfl, by decide, by decide⟩
              | exact ⟨1, Or.inr (Or.inl rfl), by decide, by decide⟩
              | exact ⟨4, Or.inr (Or.inr rfl), by decide, by decide⟩
    obtain ⟨p, hp23, hpi, hpj⟩ := hex23
    obtain ⟨q, hq014, hqi, hqj⟩ := hex014
    have hpq : p ≠ q := by
      rcases hp23 with rfl | rfl <;> rcases hq014 with rfl | rfl | rfl <;> decide
    let base : Fin 6 → Bool := fun k =>
      if k = i then v₀.1 else if k = j then v₀.2 else false
    let other23 : Fin 6 := if p = 2 then 3 else 2
    let y0 : Fin 6 → Bool :=
      Function.update (Function.update base p (!base other23)) q false
    let y1 : Fin 6 → Bool :=
      Function.update (Function.update base p (!base other23)) q true
    have hy0i : y0 i = v₀.1 := by
      simp [y0, base, hqi.symm, hpi.symm]
    have hy0j : y0 j = v₀.2 := by
      simp [y0, base, hqj.symm, hpj.symm, hij'.symm]
    have hy1i : y1 i = v₀.1 := by
      simp [y1, base, hqi.symm, hpi.symm]
    have hy1j : y1 j = v₀.2 := by
      simp [y1, base, hqj.symm, hpj.symm, hij'.symm]
    have heq : evalCircuitVec uniqueSkipRightRaw y0 = evalCircuitVec uniqueSkipRightRaw y1 :=
      (hv₀ y0 hy0i hy0j).trans (hv₀ y1 hy1i hy1j).symm
    rw [evalCircuitVec_uniqueSkipRight, evalCircuitVec_uniqueSkipRight] at heq
    have hneq23_0 : (y0 2 == y0 3) = false := by
      rcases hp23 with rfl | rfl
      · have h2q : (2 : Fin 6) ≠ q := hpq
        have h3q : (3 : Fin 6) ≠ q := by
          rcases hq014 with rfl | rfl | rfl <;> decide
        simp [y0, other23, h2q, h3q]
      · have h3q : (3 : Fin 6) ≠ q := hpq
        have h2q : (2 : Fin 6) ≠ q := by
          rcases hq014 with rfl | rfl | rfl <;> decide
        simp [y0, other23, h2q, h3q]
    have hneq23_1 : (y1 2 == y1 3) = false := by
      rcases hp23 with rfl | rfl
      · have h2q : (2 : Fin 6) ≠ q := hpq
        have h3q : (3 : Fin 6) ≠ q := by
          rcases hq014 with rfl | rfl | rfl <;> decide
        simp [y1, other23, h2q, h3q]
      · have h3q : (3 : Fin 6) ≠ q := hpq
        have h2q : (2 : Fin 6) ≠ q := by
          rcases hq014 with rfl | rfl | rfl <;> decide
        simp [y1, other23, h2q, h3q]
    rw [hneq23_0, hneq23_1] at heq
    rcases hq014 with rfl | rfl | rfl <;> simp [y0, y1] at heq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by decide, by intro h; exact absurd (congrArg Fin.val h) (by decide),
        (false, false), (true, true), by decide,
        ⟨[true], fun x h2 h3 => by rw [evalCircuitVec_uniqueSkipRight x, h2, h3]; simp⟩,
        ⟨[true], fun x h2 h3 => by rw [evalCircuitVec_uniqueSkipRight x, h2, h3]; simp⟩⟩
    · refine ⟨by decide, by intro h; exact absurd (congrArg Fin.val h) (by decide),
        (false, false), (true, true), by decide,
        ⟨[true], fun x h3 h2 => by rw [evalCircuitVec_uniqueSkipRight x, h2, h3]; simp⟩,
        ⟨[true], fun x h3 h2 => by rw [evalCircuitVec_uniqueSkipRight x, h2, h3]; simp⟩⟩

end Papers.arxiv_2312_02514
