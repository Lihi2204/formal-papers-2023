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

public import PaperLib.Combinatorics.Enumerative.Composition
public import PaperLib.Combinatorics.Enumerative.WeakComposition

/-!
# Strictly Decreasing Tuples, Compositions, and Gessel–Li Power Series Inversion

This module formalizes the combinatorial bijection and formal power series inversion lemmas of
Section 2 of *On an exponential power sum* (`arXiv:2303.10853`):

1. **Strictly decreasing tuples and integer compositions**: The type `strictDecTuple r p` of
   strictly decreasing `r`-tuples in `{1, ..., p - 1}`, its canonical bijection
   `strictDecTupleEquivComposition` with `{c : Composition p // c.length = r + 1}` for `1 ≤ p`,
   and the binomial enumeration `card_strictDecTuple`.
2. **Gessel–Li power series inverse identity**: For `oneSubSeries u = 1 - ∑_{i ≥ 1} u_i X^i`,
   `coeff_invOfUnit_oneSubSeries` (over any ring `R`) and `coeff_inv_oneSubSeries` (over a field)
   express the coefficients of the formal inverse as sums over `Combinatorics.posCompositions n`.

## Main declarations

- `Papers.arxiv_2303_10853.strictDecTuple`, `Papers.arxiv_2303_10853.strictDecDiff`,
  `Papers.arxiv_2303_10853.strictDecTupleEquivComposition`,
  `Papers.arxiv_2303_10853.card_strictDecTuple`.
- `Papers.arxiv_2303_10853.oneSubSeries`,
  `Papers.arxiv_2303_10853.coeff_invOfUnit_oneSubSeries`,
  `Papers.arxiv_2303_10853.coeff_inv_oneSubSeries`,
  `Papers.arxiv_2303_10853.coeff_invOfUnit_oneSubSeries_eq_sum_composition`,
  `Papers.arxiv_2303_10853.coeff_inv_oneSubSeries_eq_sum_composition`.

## Source correspondence

Source file: `main.tex` (Section 2):

- Lemma 2.2, Corollary 2.3 (lines 128–136): `strictDecTuple`,
  `strictDecTupleEquivComposition`, `card_strictDecTuple`.
- Lemma 2.4 (lines 140–142): `oneSubSeries`, `coeff_invOfUnit_oneSubSeries`,
  `coeff_inv_oneSubSeries`, `coeff_invOfUnit_oneSubSeries_eq_sum_composition`,
  `coeff_inv_oneSubSeries_eq_sum_composition`.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2303_10853

/-! ### Strictly decreasing tuples and bijection with compositions -/

/-- The type of strictly decreasing `r`-tuples `(i_0, ..., i_{r-1})` with entries in
`{1, ..., p - 1}`. -/
@[expose] def strictDecTuple (r p : ℕ) : Type :=
  {f : Fin r → ℕ // (∀ l, 1 ≤ f l ∧ f l ≤ p - 1) ∧ StrictAnti f}

/-- Definitional unfolding of `strictDecTuple`. -/
theorem strictDecTuple_def (r p : ℕ) :
    strictDecTuple r p = {f : Fin r → ℕ // (∀ l, 1 ≤ f l ∧ f l ≤ p - 1) ∧ StrictAnti f} :=
  rfl

/-- Extensionality for `strictDecTuple`: two tuples are equal when their entries agree. -/
@[ext]
theorem strictDecTuple_ext {r p : ℕ} {f g : strictDecTuple r p} (h : ∀ l, f.1 l = g.1 l) :
    f = g :=
  Subtype.ext (funext h)

/-- Decidable equality on `strictDecTuple r p`. -/
instance instDecidableEqStrictDecTuple (r p : ℕ) : DecidableEq (strictDecTuple r p) :=
  inferInstanceAs (DecidableEq {f : Fin r → ℕ // (∀ l, 1 ≤ f l ∧ f l ≤ p - 1) ∧ StrictAnti f})

/-- Fintype instance on `strictDecTuple r p` via the embedding into `Fin r → Fin p`. -/
instance instFintypeStrictDecTuple (r p : ℕ) : Fintype (strictDecTuple r p) :=
  Fintype.ofEquiv {g : Fin r → Fin p // (∀ l, 1 ≤ (g l : ℕ)) ∧ StrictAnti g}
    { toFun := fun g ↦
        ⟨fun l ↦ (g.1 l : ℕ),
          ⟨fun l ↦ by have h1 := g.2.1 l; have hlt := (g.1 l).isLt; dsimp only; omega,
            fun _ _ h ↦ g.2.2 h⟩⟩
      invFun := fun f ↦
        ⟨fun l ↦ ⟨f.1 l, by have := f.2.1 l; omega⟩,
          ⟨fun l ↦ (f.2.1 l).1, fun _ _ h ↦ f.2.2 h⟩⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ strictDecTuple_ext fun _ ↦ rfl }

/-- Successive difference function mapping a strictly decreasing tuple `(i_0, ..., i_{r-1})` in
`{1, ..., p - 1}` to the `(r + 1)` blocks `(p - i_0, i_0 - i_1, ..., i_{r-1})`. -/
@[expose] def strictDecDiff (r p : ℕ) (f : Fin r → ℕ) (m : Fin (r + 1)) : ℕ :=
  if hm0 : m.1 = 0 then (if hr : 0 < r then p - f ⟨0, hr⟩ else p)
  else if hl : m.1 < r then
    f ⟨m.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos) hl⟩ -
      f ⟨m.1, hl⟩
  else f ⟨m.1 - 1, by have := m.isLt; have := Nat.pos_of_ne_zero hm0; omega⟩

/-- Definitional unfolding of `strictDecDiff`. -/
theorem strictDecDiff_def (r p : ℕ) (f : Fin r → ℕ) (m : Fin (r + 1)) :
    strictDecDiff r p f m =
      if hm0 : m.1 = 0 then (if hr : 0 < r then p - f ⟨0, hr⟩ else p)
      else if hl : m.1 < r then
        f ⟨m.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos) hl⟩ -
          f ⟨m.1, hl⟩
      else f ⟨m.1 - 1, by have := m.isLt; have := Nat.pos_of_ne_zero hm0; omega⟩ :=
  rfl

private theorem strictDecDiff_pos {r p : ℕ} (hp : 1 ≤ p) (f : strictDecTuple r p)
    (m : Fin (r + 1)) : 0 < strictDecDiff r p f.1 m := by
  dsimp only [strictDecDiff]
  split_ifs with hm0 hr hl
  · have := f.2.1 ⟨0, hr⟩
    omega
  · omega
  · have hlt : (⟨m.1 - 1, by omega⟩ : Fin r) < ⟨m.1, hl⟩ := Fin.mk_lt_mk.mpr (by omega)
    have := f.2.2 hlt
    omega
  · have := f.2.1 ⟨m.1 - 1, by have := m.isLt; omega⟩
    omega

private theorem take_sum_ofFn_strictDecDiff {r p : ℕ} (f : strictDecTuple r p) :
    ∀ (k : ℕ), k ≤ r →
      ((List.ofFn (strictDecDiff r p f.1)).take (k + 1)).sum =
        if hkr : k < r then p - f.1 ⟨k, hkr⟩ else p
  | 0, _ => by
    have hlen : 0 < (List.ofFn (strictDecDiff r p f.1)).length := by simp
    rw [List.take_one, List.head?_eq_some_head (List.ne_nil_of_length_pos hlen)]
    simp [strictDecDiff]
  | k + 1, _ => by
    have hkr : k < r := by omega
    have hlt : k + 1 < (List.ofFn (strictDecDiff r p f.1)).length := by simp; omega
    rw [List.sum_take_succ _ _ hlt, take_sum_ofFn_strictDecDiff f k (by omega), dite_eq_left hkr]
    simp only [List.getElem_ofFn, strictDecDiff]
    have hne : ¬ ((⟨k + 1, by omega⟩ : Fin (r + 1)).1 = 0) := Nat.succ_ne_zero k
    rw [dite_eq_right hne]
    split_ifs with hnext
    · have h1 := f.2.1 ⟨k, hkr⟩
      have hltFin : (⟨k, hkr⟩ : Fin r) < ⟨k + 1, hnext⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
      have h2 : f.1 ⟨k + 1, hnext⟩ < f.1 ⟨k, hkr⟩ := f.2.2 hltFin
      have hcongr : f.1 ⟨(⟨k + 1, by omega⟩ : Fin (r + 1)).1 - 1,
          Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hne) Nat.one_pos) hnext⟩ =
          f.1 ⟨k, hkr⟩ :=
        congrArg f.1 (Fin.ext rfl)
      rw [hcongr]
      omega
    · have h1 := f.2.1 ⟨k, hkr⟩
      have hcongr : f.1 ⟨(⟨k + 1, by omega⟩ : Fin (r + 1)).1 - 1, by
          have := Nat.pos_of_ne_zero hne; omega⟩ = f.1 ⟨k, hkr⟩ :=
        congrArg f.1 (Fin.ext rfl)
      rw [hcongr]
      omega

private theorem sum_ofFn_strictDecDiff {r p : ℕ} (f : strictDecTuple r p) :
    (List.ofFn (strictDecDiff r p f.1)).sum = p := by
  have htake : (List.ofFn (strictDecDiff r p f.1)).take (r + 1) =
      List.ofFn (strictDecDiff r p f.1) :=
    List.take_of_length_le (by simp)
  rw [← htake, take_sum_ofFn_strictDecDiff f r le_rfl, dite_eq_right (lt_irrefl r)]

/-- For `1 ≤ p`, strictly decreasing `r`-tuples in `{1, ..., p - 1}` are in canonical bijection
with compositions of `p` of length `r + 1`, sending `(i_0, ..., i_{r-1})` to
`(p - i_0, i_0 - i_1, ..., i_{r-2} - i_{r-1}, i_{r-1})` (and `()` to `[p]` when `r = 0`). -/
def strictDecTupleEquivComposition (r p : ℕ) (hp : 1 ≤ p) :
    strictDecTuple r p ≃ {c : Composition p // c.length = r + 1} where
  toFun f :=
    ⟨⟨List.ofFn (strictDecDiff r p f.1),
        fun hk ↦ by
          rcases List.mem_ofFn.mp hk with ⟨m, rfl⟩
          exact strictDecDiff_pos hp f m,
        sum_ofFn_strictDecDiff f⟩,
      by simp [Composition.length]⟩
  invFun c :=
    ⟨fun l ↦ p - c.1.sizeUpTo (l.1 + 1),
      ⟨fun l ↦ by
          have hlen := c.2
          have hl1 : l.1 + 1 < c.1.length := by have := l.isLt; omega
          have h1 : 1 ≤ c.1.sizeUpTo 1 := by
            have h0 : 0 < c.1.length := by omega
            have hb : 1 ≤ c.1.blocks[0] := c.1.one_le_blocks' h0
            rw [c.1.sizeUpTo_succ h0, c.1.sizeUpTo_zero, zero_add]
            exact hb
          have hmono : c.1.sizeUpTo 1 ≤ c.1.sizeUpTo (l.1 + 1) :=
            c.1.monotone_sizeUpTo (Nat.succ_le_succ (Nat.zero_le _))
          have hstep : c.1.sizeUpTo (l.1 + 1) < c.1.sizeUpTo (l.1 + 2) :=
            c.1.sizeUpTo_strict_mono hl1
          have hle : c.1.sizeUpTo (l.1 + 2) ≤ p := c.1.sizeUpTo_le _
          dsimp only
          omega,
        fun a b hab ↦ by
          have hlen := c.2
          have ha : a.1 + 1 < c.1.length := by have := b.isLt; omega
          have hba : a.1 + 2 ≤ b.1 + 1 := Nat.succ_le_succ (Nat.succ_le_of_lt hab)
          have hstep : c.1.sizeUpTo (a.1 + 1) < c.1.sizeUpTo (a.1 + 2) :=
            c.1.sizeUpTo_strict_mono ha
          have hmono : c.1.sizeUpTo (a.1 + 2) ≤ c.1.sizeUpTo (b.1 + 1) :=
            c.1.monotone_sizeUpTo hba
          have hle : c.1.sizeUpTo (b.1 + 1) ≤ p := c.1.sizeUpTo_le _
          dsimp only
          omega⟩⟩
  left_inv f := by
    refine strictDecTuple_ext fun l ↦ ?_
    change p - ((List.ofFn (strictDecDiff r p f.1)).take (l.1 + 1)).sum = f.1 l
    rw [take_sum_ofFn_strictDecDiff f l.1 (Nat.le_of_lt l.isLt), dite_eq_left l.isLt]
    have hfl : f.1 ⟨l.1, l.isLt⟩ = f.1 l := congrArg f.1 (Fin.ext rfl)
    have hbd := f.2.1 l
    rw [hfl]
    omega
  right_inv c := by
    refine Subtype.ext (Composition.ext ?_)
    have hlen := c.2
    refine List.ext_getElem (by simp [hlen]) fun m hm1 hm2 ↦ ?_
    simp only [List.getElem_ofFn, strictDecDiff]
    cases m with
    | zero =>
      simp only [↓reduceDIte]
      split_ifs with hr
      · have h0 : 0 < c.1.length := by omega
        have hs1 : c.1.sizeUpTo 1 = c.1.blocks[0] := by
          rw [c.1.sizeUpTo_succ h0, c.1.sizeUpTo_zero, zero_add]
        have hs1le : c.1.sizeUpTo 1 ≤ p := c.1.sizeUpTo_le 1
        rw [Nat.zero_add]
        rw [hs1] at hs1le ⊢
        omega
      · have hlen1 : c.1.length = 1 := by omega
        have hs1 : c.1.sizeUpTo c.1.length = p := c.1.sizeUpTo_length
        rw [hlen1] at hs1
        have h0 : 0 < c.1.length := by omega
        rw [c.1.sizeUpTo_succ h0, c.1.sizeUpTo_zero, zero_add] at hs1
        exact hs1.symm
    | succ l =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_one_sub_one]
      split_ifs with hl
      · have hs1 : c.1.sizeUpTo (l + 2) = c.1.sizeUpTo (l + 1) + c.1.blocks[l + 1] :=
          c.1.sizeUpTo_succ (by omega)
        have hle1 : c.1.sizeUpTo (l + 1) ≤ p := c.1.sizeUpTo_le _
        have hle2 : c.1.sizeUpTo (l + 2) ≤ p := c.1.sizeUpTo_le _
        have hsub : l + 1 + 1 = l + 2 := rfl
        rw [hsub]
        omega
      · have hm1' : l + 1 < r + 1 := by simpa only [List.length_ofFn] using hm1
        have hlr : l + 1 = r := by omega
        have hs_end : c.1.sizeUpTo (l + 2) = p := by
          rw [show l + 2 = c.1.length by omega, c.1.sizeUpTo_length]
        have hs1 : c.1.sizeUpTo (l + 2) = c.1.sizeUpTo (l + 1) + c.1.blocks[l + 1] :=
          c.1.sizeUpTo_succ (by omega)
        have hle1 : c.1.sizeUpTo (l + 1) ≤ p := c.1.sizeUpTo_le _
        omega

/-- Forward block list of `strictDecTupleEquivComposition`. -/
theorem strictDecTupleEquivComposition_apply_blocks {r p : ℕ} (hp : 1 ≤ p)
    (f : strictDecTuple r p) :
    (strictDecTupleEquivComposition r p hp f).1.blocks = List.ofFn (strictDecDiff r p f.1) := by
  rfl

/-- For `r = 0` and `1 ≤ p`, `strictDecTupleEquivComposition` maps the unique empty tuple to the
single-block composition `[p]`. -/
@[simp]
theorem strictDecTupleEquivComposition_apply_blocks_zero (p : ℕ) (hp : 1 ≤ p)
    (f : strictDecTuple 0 p) :
    (strictDecTupleEquivComposition 0 p hp f).1.blocks = [p] := by
  refine List.ext_getElem (by simp [(strictDecTupleEquivComposition 0 p hp f).2]) fun i hi _ ↦ ?_
  have hlen : (strictDecTupleEquivComposition 0 p hp f).1.blocks.length = 1 :=
    (strictDecTupleEquivComposition 0 p hp f).2
  have hi0 : i = 0 := by omega
  subst hi0
  change strictDecDiff 0 p f.1 ⟨0, Nat.succ_pos 0⟩ = p
  simp [strictDecDiff]

/-- For `0 < r` and `1 ≤ p`, the first block of `strictDecTupleEquivComposition r p hp f` is
`p - f.1 ⟨0, hr⟩`. -/
@[simp]
theorem strictDecTupleEquivComposition_apply_blocks_head {r p : ℕ} (hp : 1 ≤ p) (hr : 0 < r)
    (f : strictDecTuple r p) :
    (strictDecTupleEquivComposition r p hp f).1.blocks[0]'(by
      simp [(strictDecTupleEquivComposition r p hp f).2]) = p - f.1 ⟨0, hr⟩ := by
  have h0 : (strictDecTupleEquivComposition r p hp f).1.blocks =
      List.ofFn (strictDecDiff r p f.1) := rfl
  simp only [h0, List.getElem_ofFn, strictDecDiff, ↓reduceDIte, dite_eq_left hr]

/-- For `l + 1 < r` and `1 ≤ p`, the `(l + 1)`-th block of
`strictDecTupleEquivComposition r p hp f` is `f.1 ⟨l, _⟩ - f.1 ⟨l + 1, hl⟩`. -/
@[simp]
theorem strictDecTupleEquivComposition_apply_blocks_inner {r p : ℕ} (hp : 1 ≤ p) {l : ℕ}
    (hl : l + 1 < r) (f : strictDecTuple r p) :
    (strictDecTupleEquivComposition r p hp f).1.blocks[l + 1]'(by
      simp [(strictDecTupleEquivComposition r p hp f).2]; omega) =
      f.1 ⟨l, by omega⟩ - f.1 ⟨l + 1, hl⟩ := by
  have h0 : (strictDecTupleEquivComposition r p hp f).1.blocks =
      List.ofFn (strictDecDiff r p f.1) := rfl
  simp only [h0, List.getElem_ofFn, strictDecDiff, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceDIte, Nat.add_one_sub_one, dite_eq_left hl]

/-- For `0 < r` and `1 ≤ p`, the last block of `strictDecTupleEquivComposition r p hp f` is
`f.1 ⟨r - 1, _⟩`. -/
@[simp]
theorem strictDecTupleEquivComposition_apply_blocks_last {r p : ℕ} (hp : 1 ≤ p) (hr : 0 < r)
    (f : strictDecTuple r p) :
    (strictDecTupleEquivComposition r p hp f).1.blocks[r]'(by
      simp [(strictDecTupleEquivComposition r p hp f).2]) =
      f.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have h0 : (strictDecTupleEquivComposition (s + 1) p hp f).1.blocks =
      List.ofFn (strictDecDiff (s + 1) p f.1) := rfl
  simp only [h0, List.getElem_ofFn, strictDecDiff]
  rw [dite_eq_right (Nat.succ_ne_zero s), dite_eq_right (lt_irrefl (s + 1))]

/-- Inverse evaluation of `strictDecTupleEquivComposition`: the `l`-th entry is
`p - c.1.sizeUpTo (l.1 + 1)`. -/
@[simp]
theorem strictDecTupleEquivComposition_symm_apply_coe {r p : ℕ} (hp : 1 ≤ p)
    (c : {c : Composition p // c.length = r + 1}) (l : Fin r) :
    ((strictDecTupleEquivComposition r p hp).symm c).1 l = p - c.1.sizeUpTo (l.1 + 1) := by
  rfl

/-- Enumeration of strictly decreasing `r`-tuples in `{1, ..., p - 1}`: for `1 ≤ p` and all
`r : ℕ`, `Fintype.card (strictDecTuple r p) = (p - 1).choose r`. -/
theorem card_strictDecTuple (r p : ℕ) (hp : 1 ≤ p) :
    Fintype.card (strictDecTuple r p) = (p - 1).choose r := by
  rw [Fintype.card_congr (strictDecTupleEquivComposition r p hp), Fintype.card_subtype]
  simpa using Composition.card_filter_length_eq_choose hp (Nat.succ_pos r)

/-! ### Gessel–Li formal power series inverse lemma -/

/-- The formal power series `1 - ∑_{i ≥ 1} u i * X ^ i` over a ring `R`. -/
noncomputable def oneSubSeries {R : Type*} [Ring R] (u : ℕ → R) : PowerSeries R :=
  1 - PowerSeries.mk fun i ↦ if i = 0 then (0 : R) else u i

/-- Definitional unfolding of `oneSubSeries`. -/
theorem oneSubSeries_def {R : Type*} [Ring R] (u : ℕ → R) :
    oneSubSeries u = 1 - PowerSeries.mk fun i ↦ if i = 0 then (0 : R) else u i := by
  rw [oneSubSeries]

/-- Coefficient of `oneSubSeries u` at degree `i`: `1` for `i = 0` and `-u i` for `i ≥ 1`. -/
theorem coeff_oneSubSeries {R : Type*} [Ring R] (u : ℕ → R) (i : ℕ) :
    PowerSeries.coeff i (oneSubSeries u) = if i = 0 then 1 else -u i := by
  rw [oneSubSeries, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  split_ifs <;> simp

/-- The constant coefficient of `oneSubSeries u` is `1`. -/
@[simp]
theorem constantCoeff_oneSubSeries {R : Type*} [Ring R] (u : ℕ → R) :
    PowerSeries.constantCoeff (oneSubSeries u) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_oneSubSeries, ite_eq_left rfl]

/-- The degree-`0` coefficient of `oneSubSeries u` is `1`. -/
@[simp]
theorem coeff_oneSubSeries_zero {R : Type*} [Ring R] (u : ℕ → R) :
    PowerSeries.coeff 0 (oneSubSeries u) = 1 := by
  simp [coeff_oneSubSeries]

/-- For any `i : ℕ`, the `(i + 1)`-th coefficient of `oneSubSeries u` is `-u (i + 1)`. -/
@[simp]
theorem coeff_oneSubSeries_succ {R : Type*} [Ring R] (u : ℕ → R) (i : ℕ) :
    PowerSeries.coeff (i + 1) (oneSubSeries u) = -u (i + 1) := by
  simp [coeff_oneSubSeries]

private theorem neg_one_pow_mul_map_neg_prod {R : Type*} [Ring R] (u : ℕ → R) (K : List ℕ) :
    (-1 : R) ^ K.length * (K.map fun k ↦ -u k).prod = (K.map u).prod := by
  induction K with
  | nil => simp
  | cons k L ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ', neg_mul, mul_neg,
      neg_neg, one_mul]
    rw [← mul_assoc, (Commute.neg_one_left (u k)).pow_left L.length |>.eq, mul_assoc, ih]

/-- Gessel–Li power series inverse formula over any ring `R`: the `n`-th coefficient of the
inverse `(oneSubSeries u)⁻¹` equals `∑ K ∈ Combinatorics.posCompositions n, (K.map u).prod`. -/
theorem coeff_invOfUnit_oneSubSeries {R : Type*} [Ring R] (u : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (oneSubSeries u) 1) =
      ∑ K ∈ Combinatorics.posCompositions n, (K.map u).prod := by
  rw [Combinatorics.coeff_invOfUnit_eq_posCompositionSignedSum (constantCoeff_oneSubSeries u) n,
    Combinatorics.posCompositionSignedSum_def]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hpos := (Combinatorics.mem_posCompositions_iff.mp hK).1
  have hmap : K.map (fun k ↦ PowerSeries.coeff k (oneSubSeries u)) = K.map fun k ↦ -u k := by
    refine List.map_congr_left fun k hk ↦ ?_
    rw [coeff_oneSubSeries, ite_eq_right (by have := hpos k hk; omega)]
  rw [hmap, neg_one_pow_mul_map_neg_prod]

/-- Field specialization of the Gessel–Li power series inverse formula: for any field `K`,
`PowerSeries.coeff n (oneSubSeries u)⁻¹ = ∑ L ∈ Combinatorics.posCompositions n, (L.map u).prod`. -/
theorem coeff_inv_oneSubSeries {K : Type*} [Field K] (u : ℕ → K) (n : ℕ) :
    PowerSeries.coeff n (oneSubSeries u)⁻¹ =
      ∑ L ∈ Combinatorics.posCompositions n, (L.map u).prod := by
  rw [← PowerSeries.invOfUnit_eq' (oneSubSeries u) 1 (by simp), coeff_invOfUnit_oneSubSeries]

/-- `Composition n`-indexed form of the Gessel–Li power series inverse formula over any ring `R`:
the `n`-th coefficient of `(oneSubSeries u)⁻¹` equals `∑ c : Composition n, (c.blocks.map u).prod`.
-/
theorem coeff_invOfUnit_oneSubSeries_eq_sum_composition {R : Type*} [Ring R] (u : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (oneSubSeries u) 1) =
      ∑ c : Composition n, (c.blocks.map u).prod := by
  rw [coeff_invOfUnit_oneSubSeries, Combinatorics.posCompositions_def, Finset.sum_map]
  rfl

/-- `Composition n`-indexed field specialization of the Gessel–Li power series inverse formula. -/
theorem coeff_inv_oneSubSeries_eq_sum_composition {K : Type*} [Field K] (u : ℕ → K) (n : ℕ) :
    PowerSeries.coeff n (oneSubSeries u)⁻¹ =
      ∑ c : Composition n, (c.blocks.map u).prod := by
  rw [coeff_inv_oneSubSeries, Combinatorics.posCompositions_def, Finset.sum_map]
  rfl

end Papers.arxiv_2303_10853
