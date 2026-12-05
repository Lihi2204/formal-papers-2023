module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Elizabeth Thomas, K Vishnu
   Namboothiri, "On an exponential power sum", arXiv:2303.10853,
   https://arxiv.org/abs/2303.10853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2303_10853.Compositions

import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Shifted Decreasing Tuples, Binomial Chains, and Alternating Multinomial Sums

This module formalizes the binomial-chain and alternating multinomial coefficient evaluations used
in the proof of Proposition 2.1 in Section 2 of *On an exponential power sum* (`arXiv:2303.10853`):

1. **Shifted strictly decreasing tuples**: `strictDecTupleIn q p r`, its shift bijection
   `strictDecTupleInEquivStrictDecTuple` with `strictDecTuple r (p - q)`, the `q = 0` bijection
   `strictDecTupleInZeroEquiv`, and the composition bijection `strictDecTupleInEquivPosComp`.
2. **Descending binomial chains and multinomial factorization**: `descChainBinom`,
   `binomialChainProd`, `binomialChainProd_succ`, and
   `binomialChainProd_eq_choose_mul_multinomial`.
3. **Alternating multinomial and binomial-chain sums**:
   `sum_alternating_multinomial_posCompositionsOfLength` (proved via
   `oneSubSeries (fun i ↦ (-1 : ℚ) / i !) = PowerSeries.exp ℚ` and Gessel–Li inversion),
   `sum_alternating_binomialChainProd`, `sum_alternating_binomialChainProd_zero`, and the
   head-splitting recurrence `sum_alternating_binomialChainProd_split`.
4. **Formalization note witness**: `erratum_posCompositionsOfLength_swap`, demonstrating that
   swapping arguments from `C(r + 1, a)` to `C(a, r + 1)` in lines 202–203 of `main.tex` fails at
   `p = 2, a = 2`.

## Main declarations

- `Papers.arxiv_2303_10853.strictDecTupleIn`,
  `Papers.arxiv_2303_10853.strictDecTupleInEquivStrictDecTuple`,
  `Papers.arxiv_2303_10853.strictDecTupleInZeroEquiv`,
  `Papers.arxiv_2303_10853.card_strictDecTupleIn`,
  `Papers.arxiv_2303_10853.strictDecTupleInEquivPosComp`.
- `Papers.arxiv_2303_10853.descChainBinom`, `Papers.arxiv_2303_10853.binomialChainProd`,
  `Papers.arxiv_2303_10853.binomialChainProd_succ`,
  `Papers.arxiv_2303_10853.binomialChainProd_eq_choose_mul_multinomial`.
- `Papers.arxiv_2303_10853.sum_alternating_multinomial_posCompositionsOfLength`,
  `Papers.arxiv_2303_10853.sum_alternating_multinomial_posCompositionsOfLength_of_le`,
  `Papers.arxiv_2303_10853.sum_alternating_binomialChainProd`,
  `Papers.arxiv_2303_10853.sum_alternating_binomialChainProd_range`,
  `Papers.arxiv_2303_10853.sum_alternating_binomialChainProd_zero`,
  `Papers.arxiv_2303_10853.sum_alternating_binomialChainProd_split`,
  `Papers.arxiv_2303_10853.erratum_posCompositionsOfLength_swap`.

## Source correspondence

Source file: `main.tex` (Section 2):

- Eq. (4), Eq. (5), lines 168–205: `strictDecTupleIn`,
  `descChainBinom`, `binomialChainProd`, `binomialChainProd_eq_choose_mul_multinomial`,
  `sum_alternating_multinomial_posCompositionsOfLength`, `sum_alternating_binomialChainProd`,
  `sum_alternating_binomialChainProd_zero`, `sum_alternating_binomialChainProd_split`.
- Lines 202–203: the inner summation domain is written $C(a, r + 1)$ with swapped arguments
  instead of $C(r + 1, a)$ (compositions of $a$ of length $r + 1$).
  `erratum_posCompositionsOfLength_swap` certifies that the printed expression equals $2 \ne 1$ at
  $p = 2, a = 2$, while `sum_alternating_multinomial_posCompositionsOfLength_of_le` proves the
  corrected identity.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2303_10853

/-! ### Shifted tuples and composition bijections -/

/-- The type of strictly decreasing `r`-tuples `(i_0, ..., i_{r-1})` with entries in
`{q + 1, ..., p - 1}`. -/
@[expose] def strictDecTupleIn (q p r : ℕ) : Type :=
  {f : Fin r → ℕ // (∀ l, q + 1 ≤ f l ∧ f l ≤ p - 1) ∧ StrictAnti f}

/-- Definitional unfolding of `strictDecTupleIn`. -/
theorem strictDecTupleIn_def (q p r : ℕ) :
    strictDecTupleIn q p r = {f : Fin r → ℕ // (∀ l, q + 1 ≤ f l ∧ f l ≤ p - 1) ∧ StrictAnti f} :=
  rfl

/-- Extensionality for `strictDecTupleIn`: two tuples are equal when their entries agree. -/
@[ext]
theorem strictDecTupleIn_ext {q p r : ℕ} {f g : strictDecTupleIn q p r}
    (h : ∀ l, f.1 l = g.1 l) : f = g :=
  Subtype.ext (funext h)

/-- Shifting entries down by `q` gives a canonical equivalence between `strictDecTupleIn q p r`
and `strictDecTuple r (p - q)`. -/
def strictDecTupleInEquivStrictDecTuple (q p r : ℕ) :
    strictDecTupleIn q p r ≃ strictDecTuple r (p - q) where
  toFun f :=
    ⟨fun l ↦ f.1 l - q,
      ⟨fun l ↦ by have hf := f.2.1 l; dsimp; omega,
        fun a b hab ↦ by have := f.2.1 a; have := f.2.1 b; have := f.2.2 hab; dsimp; omega⟩⟩
  invFun g :=
    ⟨fun l ↦ g.1 l + q,
      ⟨fun l ↦ by have := g.2.1 l; dsimp; omega,
        fun _ _ hab ↦ by have := g.2.2 hab; dsimp; omega⟩⟩
  left_inv f := strictDecTupleIn_ext fun l ↦ by have := f.2.1 l; dsimp; omega
  right_inv _ := strictDecTuple_ext fun _ ↦ by dsimp; omega

/-- Forward evaluation of `strictDecTupleInEquivStrictDecTuple`. -/
@[simp]
theorem strictDecTupleInEquivStrictDecTuple_apply_coe (q p r : ℕ) (f : strictDecTupleIn q p r)
    (l : Fin r) :
    (strictDecTupleInEquivStrictDecTuple q p r f).1 l = f.1 l - q := by
  rfl

/-- Inverse evaluation of `strictDecTupleInEquivStrictDecTuple`. -/
@[simp]
theorem strictDecTupleInEquivStrictDecTuple_symm_apply_coe (q p r : ℕ)
    (g : strictDecTuple r (p - q)) (l : Fin r) :
    ((strictDecTupleInEquivStrictDecTuple q p r).symm g).1 l = g.1 l + q := by
  rfl

/-- Canonical identification of `strictDecTupleIn 0 p r` with `strictDecTuple r p`. -/
def strictDecTupleInZeroEquiv (p r : ℕ) : strictDecTupleIn 0 p r ≃ strictDecTuple r p where
  toFun g := ⟨g.1, ⟨fun l ↦ by have := g.2.1 l; omega, g.2.2⟩⟩
  invFun f := ⟨f.1, ⟨fun l ↦ by have := f.2.1 l; omega, f.2.2⟩⟩
  left_inv _ := strictDecTupleIn_ext fun _ ↦ rfl
  right_inv _ := strictDecTuple_ext fun _ ↦ rfl

/-- Forward evaluation of `strictDecTupleInZeroEquiv`. -/
@[simp]
theorem strictDecTupleInZeroEquiv_apply_coe (p r : ℕ) (g : strictDecTupleIn 0 p r) :
    (strictDecTupleInZeroEquiv p r g).1 = g.1 := by
  rfl

/-- Inverse evaluation of `strictDecTupleInZeroEquiv`. -/
@[simp]
theorem strictDecTupleInZeroEquiv_symm_apply_coe (p r : ℕ) (f : strictDecTuple r p) :
    ((strictDecTupleInZeroEquiv p r).symm f).1 = f.1 := by
  rfl

/-- Decidable equality on `strictDecTupleIn q p r`. -/
instance instDecidableEqStrictDecTupleIn (q p r : ℕ) : DecidableEq (strictDecTupleIn q p r) :=
  inferInstanceAs
    (DecidableEq {f : Fin r → ℕ // (∀ l, q + 1 ≤ f l ∧ f l ≤ p - 1) ∧ StrictAnti f})

/-- Fintype instance on `strictDecTupleIn q p r` via `strictDecTupleInEquivStrictDecTuple`. -/
instance instFintypeStrictDecTupleIn (q p r : ℕ) : Fintype (strictDecTupleIn q p r) :=
  Fintype.ofEquiv _ (strictDecTupleInEquivStrictDecTuple q p r).symm

/-- Enumeration of strictly decreasing `r`-tuples in `{q + 1, ..., p - 1}` for `q < p`:
`Fintype.card (strictDecTupleIn q p r) = (p - q - 1).choose r`. -/
theorem card_strictDecTupleIn {q p : ℕ} (hqp : q < p) (r : ℕ) :
    Fintype.card (strictDecTupleIn q p r) = (p - q - 1).choose r := by
  rw [Fintype.card_congr (strictDecTupleInEquivStrictDecTuple q p r),
    card_strictDecTuple r (p - q) (by omega)]

private def compositionOfLengthEquivPosComp (r n : ℕ) :
    {c : Composition n // c.length = r + 1} ≃
      {K : List ℕ // K ∈ Combinatorics.posCompositionsOfLength (r + 1) n} where
  toFun c :=
    ⟨c.1.blocks,
      Combinatorics.mem_posCompositionsOfLength_iff.mpr
        ⟨c.2, fun _ hk ↦ c.1.one_le_blocks hk, c.1.blocks_sum⟩⟩
  invFun K :=
    ⟨⟨K.1,
        fun hk ↦ (Combinatorics.mem_posCompositionsOfLength_iff.mp K.2).2.1 _ hk,
        (Combinatorics.mem_posCompositionsOfLength_iff.mp K.2).2.2⟩,
      (Combinatorics.mem_posCompositionsOfLength_iff.mp K.2).1⟩
  left_inv _ := Subtype.ext (Composition.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- For `q < p`, canonical bijection between `strictDecTupleIn q p r` and positive compositions of
`p - q` of length `r + 1`. -/
def strictDecTupleInEquivPosComp (q p r : ℕ) (hqp : q < p) :
    strictDecTupleIn q p r ≃
      {K : List ℕ // K ∈ Combinatorics.posCompositionsOfLength (r + 1) (p - q)} :=
  (strictDecTupleInEquivStrictDecTuple q p r).trans
    ((strictDecTupleEquivComposition r (p - q) (by omega)).trans
      (compositionOfLengthEquivPosComp r (p - q)))

/-! ### Descending binomial chains and multinomial factorization -/

/-- Descending binomial chain product along a list `[i_0, ..., i_{r-1}]` from `p` down to `q`:
`p.choose i_0 * i_0.choose i_1 * ... * i_{r-1}.choose q` (and `p.choose q` for `[]`). -/
def descChainBinom (p q : ℕ) : List ℕ → ℕ
  | [] => p.choose q
  | x :: xs => p.choose x * descChainBinom x q xs

/-- Base case of `descChainBinom` on the empty list. -/
@[simp]
theorem descChainBinom_nil (p q : ℕ) : descChainBinom p q [] = p.choose q := by
  rfl

/-- Cons step of `descChainBinom`. -/
@[simp]
theorem descChainBinom_cons (p q x : ℕ) (xs : List ℕ) :
    descChainBinom p q (x :: xs) = p.choose x * descChainBinom x q xs := by
  rfl

/-- Descending binomial chain product indexed by a `Fin r → ℕ` tuple `f`:
`p.choose (f 0) * (f 0).choose (f 1) * ... * (f (r - 1)).choose q` (and `p.choose q` for
`r = 0`). -/
def binomialChainProd (p q r : ℕ) (f : Fin r → ℕ) : ℕ :=
  descChainBinom p q (List.ofFn f)

/-- Definitional unfolding of `binomialChainProd`. -/
theorem binomialChainProd_def (p q r : ℕ) (f : Fin r → ℕ) :
    binomialChainProd p q r f = descChainBinom p q (List.ofFn f) := by
  rfl

/-- When `r = 0`, `binomialChainProd p q 0 f` equals `p.choose q`. -/
@[simp]
theorem binomialChainProd_zero (p q : ℕ) (f : Fin 0 → ℕ) :
    binomialChainProd p q 0 f = p.choose q := by
  rfl

/-- Explicit `Fin s` product expansion of `binomialChainProd p q (s + 1) f`:
`p.choose (f 0) * (∏ l : Fin s, (f l.castSucc).choose (f l.succ)) * (f (Fin.last s)).choose q`. -/
theorem binomialChainProd_succ (p q s : ℕ) (f : Fin (s + 1) → ℕ) :
    binomialChainProd p q (s + 1) f =
      p.choose (f 0) * (∏ l : Fin s, (f l.castSucc).choose (f l.succ)) *
        (f (Fin.last s)).choose q := by
  induction s generalizing p with
  | zero =>
    simp [binomialChainProd, List.ofFn_succ]
  | succ s ih =>
    rw [binomialChainProd, List.ofFn_succ, descChainBinom_cons]
    have htail : descChainBinom (f 0) q (List.ofFn fun i : Fin (s + 1) ↦ f i.succ) =
        binomialChainProd (f 0) q (s + 1) (Fin.tail f) := rfl
    rw [htail, ih (f 0) (Fin.tail f), Fin.prod_univ_succ]
    simp only [Fin.tail, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_succ,
      Fin.succ_last]
    ring

private theorem posComp_strictDecTupleIn_zero {q p : ℕ} (hqp : q < p) (f : strictDecTupleIn q p 0) :
    (strictDecTupleInEquivPosComp q p 0 hqp f).1 = [p - q] := by
  simp [strictDecTupleInEquivPosComp, compositionOfLengthEquivPosComp]

private theorem strictDecDiff_succ_tail {q p s : ℕ} (f : strictDecTupleIn q p (s + 1))
    (m : Fin (s + 1)) :
    strictDecDiff (s + 1) (p - q) (strictDecTupleInEquivStrictDecTuple q p (s + 1) f).1 m.succ =
      strictDecDiff s (f.1 0 - q) (fun j : Fin s ↦ f.1 j.succ - q) m := by
  rw [strictDecDiff_def, strictDecDiff_def]
  simp only [strictDecTupleInEquivStrictDecTuple_apply_coe, Fin.val_succ]
  have hm0 : m.1 + 1 ≠ 0 := Nat.succ_ne_zero m.1
  rw [dite_eq_right hm0]
  cases m with | mk m hm =>
    cases m with
    | zero =>
      dsimp only
      rw [dite_eq_left rfl]
      split_ifs with h1 h2
      · have : (⟨0, Nat.succ_pos s⟩ : Fin (s + 1)) = 0 := Fin.ext rfl
        have hcongr : f.1 ⟨0, Nat.succ_pos s⟩ = f.1 0 := congrArg f.1 this
        have hcongr2 : f.1 ⟨0 + 1, h1⟩ = f.1 (⟨0, h2⟩ : Fin s).succ :=
          congrArg f.1 (Fin.ext rfl)
        rw [hcongr, hcongr2]
      · omega
      · omega
      · have hcongr : f.1 ⟨0, Nat.succ_pos s⟩ = f.1 0 := congrArg f.1 (Fin.ext rfl)
        rw [hcongr]
    | succ k =>
      dsimp only
      have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      rw [dite_eq_right hk1]
      split_ifs with h1 h2
      · have hc1 : f.1 ⟨k + 1 + 1 - 1, by omega⟩ = f.1 (⟨k + 1 - 1, by omega⟩ : Fin s).succ :=
          congrArg f.1 (Fin.ext (by simp))
        have hc2 : f.1 ⟨k + 1 + 1, h1⟩ = f.1 (⟨k + 1, h2⟩ : Fin s).succ :=
          congrArg f.1 (Fin.ext rfl)
        rw [hc1, hc2]
      · omega
      · omega
      · have hc1 : f.1 ⟨k + 1 + 1 - 1, by omega⟩ = f.1 (⟨k + 1 - 1, by omega⟩ : Fin s).succ :=
          congrArg f.1 (Fin.ext (by simp))
        rw [hc1]

private theorem posComp_strictDecTupleIn_succ {q p s : ℕ} (hqp : q < p)
    (f : strictDecTupleIn q p (s + 1)) :
    let x := f.1 0
    have hqx : q < x := by have := f.2.1 0; omega
    let f' : strictDecTupleIn q x s :=
      ⟨Fin.tail f.1,
        ⟨fun j ↦ by
            have hj := f.2.1 j.succ
            have hlt : f.1 j.succ < f.1 0 := f.2.2 (Fin.succ_pos j)
            dsimp [Fin.tail]
            omega,
          fun _ _ h ↦ f.2.2 (Fin.succ_lt_succ_iff.mpr h)⟩⟩
    (strictDecTupleInEquivPosComp q p (s + 1) hqp f).1 =
      (p - x) :: (strictDecTupleInEquivPosComp q x s hqx f').1 := by
  intro x hqx f'
  have hL : (strictDecTupleInEquivPosComp q p (s + 1) hqp f).1 =
      List.ofFn (strictDecDiff (s + 1) (p - q)
        (strictDecTupleInEquivStrictDecTuple q p (s + 1) f).1) :=
    strictDecTupleEquivComposition_apply_blocks (by omega) _
  have hR : (strictDecTupleInEquivPosComp q x s hqx f').1 =
      List.ofFn (strictDecDiff s (x - q)
        (strictDecTupleInEquivStrictDecTuple q x s f').1) :=
    strictDecTupleEquivComposition_apply_blocks (by omega) _
  rw [hL, hR, List.ofFn_succ]
  congr 1
  · rw [strictDecDiff_def]
    simp only [Fin.val_zero, ↓reduceDIte, Nat.succ_pos s,
      strictDecTupleInEquivStrictDecTuple_apply_coe]
    have h0eq : (⟨0, Nat.succ_pos s⟩ : Fin (s + 1)) = 0 := Fin.ext rfl
    rw [h0eq]
    have := f.2.1 0
    omega
  · congr 1
    funext m
    exact strictDecDiff_succ_tail f m

private theorem binomialChainProd_mul_factorials :
    ∀ (r q p : ℕ) (hqp : q < p) (f : strictDecTupleIn q p r),
      binomialChainProd p q r f.1 * q ! *
          ((strictDecTupleInEquivPosComp q p r hqp f).1.map Nat.factorial).prod =
        p !
  | 0, q, p, hqp, f => by
    rw [binomialChainProd_zero, posComp_strictDecTupleIn_zero hqp f]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hqp)
  | s + 1, q, p, hqp, f => by
    let x := f.1 0
    have hx := f.2.1 0
    have hqx : q < x := by omega
    have hxp : x ≤ p := by omega
    let f' : strictDecTupleIn q x s :=
      ⟨Fin.tail f.1,
        ⟨fun j ↦ by
            have hj := f.2.1 j.succ
            have hlt : f.1 j.succ < f.1 0 := f.2.2 (Fin.succ_pos j)
            dsimp [Fin.tail]
            omega,
          fun _ _ h ↦ f.2.2 (Fin.succ_lt_succ_iff.mpr h)⟩⟩
    have hK := posComp_strictDecTupleIn_succ hqp f
    dsimp only at hK
    rw [hK, List.map_cons, List.prod_cons, binomialChainProd, List.ofFn_succ, descChainBinom_cons]
    have hIH := binomialChainProd_mul_factorials s q x hqx f'
    have hchain : descChainBinom x q (List.ofFn fun i : Fin s ↦ f.1 i.succ) =
        binomialChainProd x q s f'.1 := rfl
    rw [hchain]
    calc
      p.choose x * binomialChainProd x q s f'.1 * q ! *
          ((p - x)! * ((strictDecTupleInEquivPosComp q x s hqx f').1.map Nat.factorial).prod)
        = p.choose x *
            (binomialChainProd x q s f'.1 * q ! *
              ((strictDecTupleInEquivPosComp q x s hqx f').1.map Nat.factorial).prod) *
            (p - x)! := by ring
      _ = p.choose x * x ! * (p - x)! := by rw [hIH]
      _ = p ! := Nat.choose_mul_factorial_mul_factorial hxp

/-- Multinomial factorization of a descending binomial chain: for `q < p` and
`f : strictDecTupleIn q p r`, `binomialChainProd p q r f.1` equals `p.choose q` times the
multinomial coefficient of the associated composition in
`Combinatorics.posCompositionsOfLength (r + 1) (p - q)`. -/
theorem binomialChainProd_eq_choose_mul_multinomial {q p r : ℕ} (hqp : q < p)
    (f : strictDecTupleIn q p r) :
    binomialChainProd p q r f.1 =
      p.choose q *
        Nat.multinomial Finset.univ
          fun i : Fin (strictDecTupleInEquivPosComp q p r hqp f).1.length ↦
            (strictDecTupleInEquivPosComp q p r hqp f).1[i] := by
  let K := (strictDecTupleInEquivPosComp q p r hqp f).1
  have hK : K.sum = p - q := (Combinatorics.mem_posCompositionsOfLength_iff.mp
    (strictDecTupleInEquivPosComp q p r hqp f).2).2.2
  have hprod :
      (∏ i : Fin K.length, (K[i])!) = (K.map Nat.factorial).prod := by
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ by simp
  have hsum : (∑ i : Fin K.length, K[i]) = p - q := by
    rw [← List.sum_ofFn]
    simpa [Fin.getElem_fin] using hK
  have hspec := Nat.multinomial_spec Finset.univ (fun i : Fin K.length ↦ K[i])
  rw [hsum] at hspec
  have hfac := binomialChainProd_mul_factorials r q p hqp f
  have hpos : 0 < q ! * (p - q)! := Nat.mul_pos (Nat.factorial_pos q) (Nat.factorial_pos (p - q))
  apply Nat.mul_right_cancel hpos
  calc
    binomialChainProd p q r f.1 * (q ! * (p - q)!)
      = binomialChainProd p q r f.1 * q ! *
          ((K.map Nat.factorial).prod *
            Nat.multinomial Finset.univ (fun i : Fin K.length ↦ K[i])) := by
          rw [← hprod, hspec, mul_assoc]
    _ = (binomialChainProd p q r f.1 * q ! * (K.map Nat.factorial).prod) *
          Nat.multinomial Finset.univ (fun i : Fin K.length ↦ K[i]) := by ring
    _ = p ! * Nat.multinomial Finset.univ (fun i : Fin K.length ↦ K[i]) := by rw [hfac]
    _ = p.choose q * q ! * (p - q)! *
          Nat.multinomial Finset.univ (fun i : Fin K.length ↦ K[i]) := by
          rw [Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hqp)]
    _ = p.choose q * Nat.multinomial Finset.univ (fun i : Fin K.length ↦ K[i]) *
          (q ! * (p - q)!) := by ring

/-! ### Alternating multinomial and binomial-chain identities -/

private theorem oneSubSeries_neg_inv_fact :
    oneSubSeries (fun i ↦ (-1 : ℚ) / (i ! : ℚ)) = PowerSeries.exp ℚ := by
  ext n
  cases n with
  | zero => simp [coeff_oneSubSeries_zero]
  | succ n =>
    simp [coeff_oneSubSeries_succ, PowerSeries.coeff_exp, neg_div]

private theorem coeff_evalNegHom_exp (a : ℕ) :
    PowerSeries.coeff a (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
      (-1 : ℚ) ^ a / (a ! : ℚ) := by
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

private theorem inv_oneSubSeries_neg_inv_fact :
    (oneSubSeries (fun i ↦ (-1 : ℚ) / (i ! : ℚ)))⁻¹ =
      PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
  rw [oneSubSeries_neg_inv_fact]
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  rw [mul_comm]
  exact PowerSeries.exp_mul_exp_neg_eq_one

private theorem multinomial_posComp_rat (a : ℕ) (c : List ℕ)
    (hc : c ∈ Combinatorics.posCompositions a) :
    ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℚ) =
      (a ! : ℚ) * (c.map fun k ↦ (k ! : ℚ)⁻¹).prod := by
  have hcsum : c.sum = a := (Combinatorics.mem_posCompositions_iff.mp hc).2
  have hsum : (∑ i : Fin c.length, c[i]) = a := by
    rw [← List.sum_ofFn]
    simpa [Fin.getElem_fin] using hcsum
  have hspec := Nat.multinomial_spec Finset.univ (fun i : Fin c.length ↦ c[i])
  rw [hsum] at hspec
  have hprod : (∏ i : Fin c.length, ((c[i])! : ℚ)⁻¹) = (c.map fun k ↦ (k ! : ℚ)⁻¹).prod := by
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ by simp
  have hne : (∏ i : Fin c.length, ((c[i])! : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hspecQ : (∏ i : Fin c.length, ((c[i])! : ℚ)) *
      ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℚ) = (a ! : ℚ) := by
    exact_mod_cast hspec
  rw [← hprod, Finset.prod_inv_distrib, mul_comm (a ! : ℚ), ← div_eq_inv_mul]
  exact eq_div_of_mul_eq hne (by rw [mul_comm, hspecQ])

/-- Alternating multinomial sum over positive compositions of `a` (`1 ≤ a`):
`∑ r ∈ Finset.range a, (-1)^(a + r + 1) * ∑ c ∈ posCompositionsOfLength (r + 1) a, multinom c = 1`.
-/
theorem sum_alternating_multinomial_posCompositionsOfLength {a : ℕ} (ha : 1 ≤ a) :
    ∑ r ∈ Finset.range a, (-1 : ℤ) ^ (a + r + 1) *
        ∑ c ∈ Combinatorics.posCompositionsOfLength (r + 1) a,
          ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℤ) = 1 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hcoeff :
      PowerSeries.coeff a (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
        ∑ c ∈ Combinatorics.posCompositions a,
          (c.map fun i ↦ (-1 : ℚ) / (i ! : ℚ)).prod := by
    rw [← inv_oneSubSeries_neg_inv_fact, coeff_inv_oneSubSeries]
  rw [coeff_evalNegHom_exp] at hcoeff
  have hrat : (-1 : ℚ) ^ a * (a ! : ℚ) * ((-1 : ℚ) ^ a / (a ! : ℚ)) = 1 := by
    have hfac : (a ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hsq : (-1 : ℚ) ^ a * (-1 : ℚ) ^ a = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℚ) ^ a * (a ! : ℚ) * ((-1 : ℚ) ^ a / (a ! : ℚ))
        = ((-1 : ℚ) ^ a * (-1 : ℚ) ^ a) * ((a ! : ℚ) / (a ! : ℚ)) := by ring
      _ = 1 * 1 := by rw [hsq, div_self hfac]
      _ = 1 := one_mul 1
  rw [hcoeff, Finset.mul_sum] at hrat
  have hlen :
      ∑ c ∈ Combinatorics.posCompositions a,
          (-1 : ℚ) ^ a * (a ! : ℚ) * (c.map fun i ↦ (-1 : ℚ) / (i ! : ℚ)).prod =
        ∑ c ∈ Combinatorics.posCompositions a, (-1 : ℚ) ^ (a + c.length) *
          ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hmap :
        (c.map fun i ↦ (-1 : ℚ) / (i ! : ℚ)).prod =
          (-1 : ℚ) ^ c.length * (c.map fun k ↦ (k ! : ℚ)⁻¹).prod := by
      have hcongr : (c.map fun i ↦ (-1 : ℚ) / (i ! : ℚ)) =
          c.map (fun i ↦ (-1 : ℚ) * (i ! : ℚ)⁻¹) := by
        refine List.map_congr_left fun k _ ↦ div_eq_mul_inv _ _
      rw [hcongr]
      clear hcongr hc
      induction c with
      | nil => simp
      | cons k L ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        rw [ih]
        ring
    rw [hmap, multinomial_posComp_rat a c hc, pow_add]
    ring
  rw [hlen, Combinatorics.sum_posCompositions_eq_sum_posCompositionsOfLength,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos a),
    Combinatorics.posCompositionsOfLength_zero_left, ite_eq_right (by omega),
    Finset.sum_empty, zero_add] at hrat
  have hshift :
      ∑ ℓ ∈ Finset.Ico 1 (a + 1),
          ∑ c ∈ Combinatorics.posCompositionsOfLength ℓ a, (-1 : ℚ) ^ (a + c.length) *
            ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℚ) =
        ∑ r ∈ Finset.range a, (-1 : ℚ) ^ (a + r + 1) *
          ∑ c ∈ Combinatorics.posCompositionsOfLength (r + 1) a,
            ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℚ) := by
    refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1)
      (fun ℓ hℓ ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hℓ; omega))
      (fun _ h₁ _ h₂ h ↦ by rw [Finset.mem_Ico] at h₁ h₂; omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩,
        by simp⟩)
      (fun ℓ hℓ ↦ ?_)
    rw [Finset.mem_Ico] at hℓ
    have hsub : ℓ - 1 + 1 = ℓ := by omega
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hclen : c.length = ℓ := (Combinatorics.mem_posCompositionsOfLength_iff.mp hc).1
    have hpow : (-1 : ℚ) ^ (a + c.length) = (-1 : ℚ) ^ (a + (ℓ - 1) + 1) := by
      rw [hclen, show a + ℓ = a + (ℓ - 1) + 1 by omega]
    rw [hpow]
  rw [← hshift]
  exact hrat

/-- Extended-range variant of `sum_alternating_multinomial_posCompositionsOfLength` summing over
`r ∈ Finset.range p` for any `p ≥ a`. -/
theorem sum_alternating_multinomial_posCompositionsOfLength_of_le {a p : ℕ} (ha : 1 ≤ a)
    (hap : a ≤ p) :
    ∑ r ∈ Finset.range p, (-1 : ℤ) ^ (a + r + 1) *
        ∑ c ∈ Combinatorics.posCompositionsOfLength (r + 1) a,
          ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℤ) = 1 := by
  have hsum :
      ∑ r ∈ Finset.range p, (-1 : ℤ) ^ (a + r + 1) *
          ∑ c ∈ Combinatorics.posCompositionsOfLength (r + 1) a,
            ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℤ) =
        ∑ r ∈ Finset.range a, (-1 : ℤ) ^ (a + r + 1) *
          ∑ c ∈ Combinatorics.posCompositionsOfLength (r + 1) a,
            ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono hap) fun r _ hna ↦ ?_
    rw [Finset.mem_range] at hna
    rw [Combinatorics.posCompositionsOfLength_eq_empty_of_lt (by omega), Finset.sum_empty,
      mul_zero]
  rw [hsum, sum_alternating_multinomial_posCompositionsOfLength ha]

/-- Shifted alternating binomial-chain sum: for `1 ≤ a ≤ p`, summing
`(-1) ^ (p + r + 1) * binomialChainProd p (p - a) r f.1` over `r ∈ Finset.range a` and
`f : strictDecTupleIn (p - a) p r` equals `(-1) ^ (p - a) * p.choose a`. -/
theorem sum_alternating_binomialChainProd {p a : ℕ} (ha : 1 ≤ a) (hap : a ≤ p) :
    ∑ r ∈ Finset.range a, (-1 : ℤ) ^ (p + r + 1) *
        ∑ f : strictDecTupleIn (p - a) p r, (binomialChainProd p (p - a) r f.1 : ℤ) =
      (-1 : ℤ) ^ (p - a) * (p.choose a : ℤ) := by
  have hqp : p - a < p := by omega
  have hpa : p - (p - a) = a := by omega
  have hch : p.choose (p - a) = p.choose a := Nat.choose_symm hap
  have hterm : ∀ r : ℕ,
      ∑ f : strictDecTupleIn (p - a) p r, (binomialChainProd p (p - a) r f.1 : ℤ) =
        (p.choose a : ℤ) * ∑ c ∈ Combinatorics.posCompositionsOfLength (r + 1) a,
          ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℤ) := by
    intro r
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (Combinatorics.posCompositionsOfLength (r + 1) a)]
    let e : strictDecTupleIn (p - a) p r ≃
        {K : List ℕ // K ∈ Combinatorics.posCompositionsOfLength (r + 1) a} :=
      (strictDecTupleInEquivPosComp (p - a) p r hqp).trans
        (Equiv.subtypeEquivRight (α := List ℕ) fun L ↦ by rw [hpa])
    refine Fintype.sum_equiv e _
      (fun K : {K : List ℕ // K ∈ Combinatorics.posCompositionsOfLength (r + 1) a} ↦
        (p.choose a : ℤ) *
          ((Nat.multinomial Finset.univ fun i : Fin K.1.length ↦ K.1[i] : ℕ) : ℤ))
      fun f ↦ ?_
    have hfac := binomialChainProd_eq_choose_mul_multinomial hqp f
    rw [hch] at hfac
    exact_mod_cast hfac
  calc
    ∑ r ∈ Finset.range a, (-1 : ℤ) ^ (p + r + 1) *
        ∑ f : strictDecTupleIn (p - a) p r, (binomialChainProd p (p - a) r f.1 : ℤ)
      = ∑ r ∈ Finset.range a, (-1 : ℤ) ^ (p - a) * (p.choose a : ℤ) *
          ((-1 : ℤ) ^ (a + r + 1) *
            ∑ c ∈ Combinatorics.posCompositionsOfLength (r + 1) a,
              ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hterm r]
          have hsign : (-1 : ℤ) ^ (p + r + 1) = (-1 : ℤ) ^ (p - a) * (-1 : ℤ) ^ (a + r + 1) := by
            rw [← pow_add, show (p - a) + (a + r + 1) = p + r + 1 by omega]
          rw [hsign]
          ring
    _ = (-1 : ℤ) ^ (p - a) * (p.choose a : ℤ) *
          ∑ r ∈ Finset.range a, (-1 : ℤ) ^ (a + r + 1) *
            ∑ c ∈ Combinatorics.posCompositionsOfLength (r + 1) a,
              ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℤ) := by
          rw [← Finset.mul_sum]
    _ = (-1 : ℤ) ^ (p - a) * (p.choose a : ℤ) := by
          rw [sum_alternating_multinomial_posCompositionsOfLength ha, mul_one]

/-- Extended-range variant of `sum_alternating_binomialChainProd` over `r ∈ Finset.range p`. -/
theorem sum_alternating_binomialChainProd_range {p a : ℕ} (ha : 1 ≤ a) (hap : a ≤ p) :
    ∑ r ∈ Finset.range p, (-1 : ℤ) ^ (p + r + 1) *
        ∑ f : strictDecTupleIn (p - a) p r, (binomialChainProd p (p - a) r f.1 : ℤ) =
      (-1 : ℤ) ^ (p - a) * (p.choose a : ℤ) := by
  have hsum :
      ∑ r ∈ Finset.range p, (-1 : ℤ) ^ (p + r + 1) *
          ∑ f : strictDecTupleIn (p - a) p r, (binomialChainProd p (p - a) r f.1 : ℤ) =
        ∑ r ∈ Finset.range a, (-1 : ℤ) ^ (p + r + 1) *
          ∑ f : strictDecTupleIn (p - a) p r, (binomialChainProd p (p - a) r f.1 : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono hap) fun r _ hna ↦ ?_
    rw [Finset.mem_range] at hna
    have hempty : IsEmpty (strictDecTupleIn (p - a) p r) := by
      rw [← Fintype.card_eq_zero_iff, card_strictDecTupleIn (by omega : p - a < p)]
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [Fintype.sum_empty, mul_zero]
  rw [hsum, sum_alternating_binomialChainProd ha hap]

/-- Base `q = 0` specialization of the alternating binomial-chain sum: for `1 ≤ p`, summing
`(-1) ^ (p + r + 1) * binomialChainProd p 0 r f.1` over `r ∈ Finset.range p` and
`f : strictDecTuple r p` equals `1`. -/
theorem sum_alternating_binomialChainProd_zero {p : ℕ} (hp : 1 ≤ p) :
    ∑ r ∈ Finset.range p, (-1 : ℤ) ^ (p + r + 1) *
        ∑ f : strictDecTuple r p, (binomialChainProd p 0 r f.1 : ℤ) = 1 := by
  have h := sum_alternating_binomialChainProd hp le_rfl
  have hrhs : (-1 : ℤ) ^ (p - p) * (p.choose p : ℤ) = 1 := by simp
  rw [hrhs] at h
  have hlhs :
      ∑ r ∈ Finset.range p, (-1 : ℤ) ^ (p + r + 1) *
          ∑ f : strictDecTuple r p, (binomialChainProd p 0 r f.1 : ℤ) =
        ∑ r ∈ Finset.range p, (-1 : ℤ) ^ (p + r + 1) *
          ∑ f : strictDecTupleIn (p - p) p r, (binomialChainProd p (p - p) r f.1 : ℤ) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    let e : strictDecTuple r p ≃ strictDecTupleIn (p - p) p r :=
      ⟨fun f ↦ ⟨f.1, ⟨fun l ↦ by have := f.2.1 l; omega, f.2.2⟩⟩,
        fun g ↦ ⟨g.1, ⟨fun l ↦ by have := g.2.1 l; omega, g.2.2⟩⟩,
        fun _ ↦ strictDecTuple_ext fun _ ↦ rfl,
        fun _ ↦ strictDecTupleIn_ext fun _ ↦ rfl⟩
    refine Fintype.sum_equiv e
      (fun f : strictDecTuple r p ↦ (binomialChainProd p 0 r f.1 : ℤ))
      (fun g : strictDecTupleIn (p - p) p r ↦ (binomialChainProd p (p - p) r g.1 : ℤ))
      fun f ↦ ?_
    change (binomialChainProd p 0 r f.1 : ℤ) = (binomialChainProd p (p - p) r f.1 : ℤ)
    rw [Nat.sub_self]
  exact hlhs.trans h

private def strictDecTupleInSuccEquiv {q p r : ℕ} (hqp : q < p) :
    strictDecTupleIn q p (r + 1) ≃ Σ j : Finset.Ioo q p, strictDecTupleIn q j.1 r where
  toFun f :=
    ⟨⟨f.1 0, Finset.mem_Ioo.mpr (by have := f.2.1 0; omega)⟩,
      ⟨Fin.tail f.1,
        ⟨fun l ↦ by
            have := f.2.1 l.succ; have : f.1 l.succ < f.1 0 := f.2.2 (Fin.succ_pos l)
            dsimp [Fin.tail]; omega,
          fun _ _ h ↦ f.2.2 (Fin.succ_lt_succ_iff.mpr h)⟩⟩⟩
  invFun pjg :=
    ⟨Fin.cons pjg.1.1 pjg.2.1,
      ⟨fun l ↦ by
          cases l using Fin.cases with
          | zero => have := Finset.mem_Ioo.mp pjg.1.2; simp only [Fin.cons_zero]; omega
          | succ m =>
            have := pjg.2.2.1 m; have := Finset.mem_Ioo.mp pjg.1.2
            simp only [Fin.cons_succ]; omega,
        Fin.strictAnti_iff_succ_lt.mpr fun ⟨k, hk⟩ ↦ by
          cases k with
          | zero =>
            have := pjg.2.2.1 ⟨0, hk⟩; have := Finset.mem_Ioo.mp pjg.1.2
            change Fin.cons (α := fun _ ↦ ℕ) pjg.1.1 pjg.2.1 (Fin.succ ⟨0, hk⟩) <
              Fin.cons (α := fun _ ↦ ℕ) pjg.1.1 pjg.2.1 (Fin.castSucc ⟨0, hk⟩)
            rw [Fin.cons_succ, show (Fin.castSucc ⟨0, hk⟩ : Fin (r + 1)) = 0 from Fin.ext rfl,
              Fin.cons_zero]
            omega
          | succ k' =>
            have hlt : pjg.2.1 ⟨k' + 1, hk⟩ < pjg.2.1 ⟨k', by omega⟩ :=
              pjg.2.2.2 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))
            change Fin.cons (α := fun _ ↦ ℕ) pjg.1.1 pjg.2.1 (Fin.succ ⟨k' + 1, hk⟩) <
              Fin.cons (α := fun _ ↦ ℕ) pjg.1.1 pjg.2.1 (Fin.castSucc ⟨k' + 1, hk⟩)
            rw [show (Fin.castSucc ⟨k' + 1, hk⟩ : Fin (r + 1)) =
                  Fin.succ ⟨k', by omega⟩ from Fin.ext rfl,
              Fin.cons_succ, Fin.cons_succ]
            exact hlt⟩⟩
  left_inv f := strictDecTupleIn_ext fun l ↦ Fin.cases rfl (fun _ ↦ rfl) l
  right_inv pjg := by
    rcases pjg with ⟨⟨j, hj⟩, g⟩
    exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (strictDecTupleIn_ext fun _ ↦ rfl))

/-- Head-splitting recurrence for the alternating binomial-chain sum: for `q < p`, separating
`r = 0` and grouping `r ≥ 1` by the first entry `j = f 0 ∈ Finset.Ioo q p` expresses the sum
recursively over `j ∈ Finset.Ioo q p`. -/
theorem sum_alternating_binomialChainProd_split {q p : ℕ} (hqp : q < p) :
    ∑ r ∈ Finset.range (p - q), (-1 : ℤ) ^ (p + r + 1) *
        ∑ f : strictDecTupleIn q p r, (binomialChainProd p q r f.1 : ℤ) =
      (-1 : ℤ) ^ (p + 1) * (p.choose q : ℤ) +
        ∑ j ∈ Finset.Ioo q p, (-1 : ℤ) ^ (p + j + 1) * (p.choose j : ℤ) *
          ∑ r ∈ Finset.range (j - q), (-1 : ℤ) ^ (j + r + 1) *
            ∑ g : strictDecTupleIn q j r, (binomialChainProd j q r g.1 : ℤ) := by
  have hpq_pos : 0 < p - q := Nat.sub_pos_of_lt hqp
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpq_pos.ne'
  rw [hm, Finset.sum_range_succ']
  have hzero :
      (-1 : ℤ) ^ (p + 0 + 1) *
          ∑ f : strictDecTupleIn q p 0, (binomialChainProd p q 0 f.1 : ℤ) =
        (-1 : ℤ) ^ (p + 1) * (p.choose q : ℤ) := by
    let f0 : strictDecTupleIn q p 0 := ⟨Fin.elim0, fun l ↦ l.elim0, fun {a} _ _ ↦ a.elim0⟩
    have huniv : (Finset.univ : Finset (strictDecTupleIn q p 0)) = {f0} := by
      ext f
      simp only [Finset.mem_univ, true_iff, Finset.mem_singleton]
      exact strictDecTupleIn_ext fun l ↦ l.elim0
    change (-1 : ℤ) ^ (p + 0 + 1) *
        ∑ f ∈ (Finset.univ : Finset (strictDecTupleIn q p 0)),
          (binomialChainProd p q 0 f.1 : ℤ) = _
    rw [huniv, Finset.sum_singleton, binomialChainProd_zero, add_zero]
  rw [add_comm, hzero]
  congr 1
  have hstep :
      ∑ r ∈ Finset.range m, (-1 : ℤ) ^ (p + (r + 1) + 1) *
          ∑ f : strictDecTupleIn q p (r + 1), (binomialChainProd p q (r + 1) f.1 : ℤ) =
        ∑ r ∈ Finset.range m, ∑ j ∈ Finset.Ioo q p,
          (-1 : ℤ) ^ (p + j + 1) * (p.choose j : ℤ) *
            ((-1 : ℤ) ^ (j + r + 1) *
              ∑ g : strictDecTupleIn q j r, (binomialChainProd j q r g.1 : ℤ)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have heq :
        ∑ f : strictDecTupleIn q p (r + 1), (binomialChainProd p q (r + 1) f.1 : ℤ) =
          ∑ pjg : Σ j : Finset.Ioo q p, strictDecTupleIn q j.1 r,
            (p.choose pjg.1.1 : ℤ) * (binomialChainProd pjg.1.1 q r pjg.2.1 : ℤ) := by
      refine Fintype.sum_equiv (strictDecTupleInSuccEquiv hqp) _
        (fun pjg : Σ j : Finset.Ioo q p, strictDecTupleIn q j.1 r ↦
          (p.choose pjg.1.1 : ℤ) * (binomialChainProd pjg.1.1 q r pjg.2.1 : ℤ))
        fun f ↦ ?_
      rw [binomialChainProd, List.ofFn_succ, descChainBinom_cons, Nat.cast_mul]
      rfl
    rw [heq, Fintype.sum_sigma]
    dsimp only
    rw [Finset.sum_coe_sort (Finset.Ioo q p)
      (fun j ↦ ∑ g : strictDecTupleIn q j r,
        (p.choose j : ℤ) * (binomialChainProd j q r g.1 : ℤ)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsign : (-1 : ℤ) ^ (p + (r + 1) + 1) =
        (-1 : ℤ) ^ (p + j + 1) * (-1 : ℤ) ^ (j + r + 1) := by
      have hexp : p + j + 1 + (j + r + 1) = (p + (r + 1) + 1) + 2 * j := by omega
      have h2 : (-1 : ℤ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
      symm
      rw [← pow_add, hexp, pow_add, h2, mul_one]
    rw [hsign, ← Finset.mul_sum]
    ring
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_gt : q < j := (Finset.mem_Ioo.mp hj).1
  have hj_lt : j < p := (Finset.mem_Ioo.mp hj).2
  have hj_le : j - q ≤ m := by omega
  rw [← Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono hj_le) fun r _ hna ↦ ?_
  rw [Finset.mem_range] at hna
  have hempty : IsEmpty (strictDecTupleIn q j r) := by
    rw [← Fintype.card_eq_zero_iff, card_strictDecTupleIn hj_gt]
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [Fintype.sum_empty, mul_zero]

/-- Counterexample showing that swapping the arguments of `Combinatorics.posCompositionsOfLength`
from `(r + 1, a)` to `(a, r + 1)` yields `2 ≠ (-1) ^ (p - a) * p.choose a` at `p = 2, a = 2`. -/
theorem erratum_posCompositionsOfLength_swap :
    let p := 2
    let a := 2
    (-1 : ℤ) ^ (p - a) * (p.choose a : ℤ) *
        (∑ r ∈ Finset.range p, (-1 : ℤ) ^ (a + r + 1) *
          ∑ c ∈ Combinatorics.posCompositionsOfLength a (r + 1),
            ((Nat.multinomial Finset.univ fun i : Fin c.length ↦ c[i] : ℕ) : ℤ)) = 2 ∧
      (2 : ℤ) ≠ (-1 : ℤ) ^ (p - a) * (p.choose a : ℤ) := by
  dsimp only
  have h1 : Combinatorics.posCompositionsOfLength 2 1 = ∅ :=
    Combinatorics.posCompositionsOfLength_eq_empty_of_lt (by decide)
  have h2 : Combinatorics.posCompositionsOfLength 2 2 = {[1, 1]} := by
    ext K
    simp only [Combinatorics.mem_posCompositionsOfLength_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, hpos, hsum⟩
      rcases List.length_eq_two.mp hlen with ⟨x, y, rfl⟩
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      have hx : 1 ≤ x := hpos x (by simp)
      have hy : 1 ≤ y := hpos y (by simp)
      have hxy : x = 1 ∧ y = 1 := by omega
      simp [hxy]
    · rintro rfl
      simp
  have hmult :
      Nat.multinomial Finset.univ (fun i : Fin ([1, 1] : List ℕ).length ↦ [1, 1][i]) = 2 := by
    simp [Nat.multinomial, Fin.sum_univ_two, Fin.prod_univ_two]
  rw [Finset.sum_range_succ, Finset.sum_range_one, h1, h2, Finset.sum_empty,
    Finset.sum_singleton, hmult]
  norm_num

end Papers.arxiv_2303_10853
