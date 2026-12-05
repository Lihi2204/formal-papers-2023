module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Z. Kiss, Csaba Sándor, Quan-Hui
   Yang, "On monotone increasing representation functions", arXiv:2303.01314,
   https://arxiv.org/abs/2303.01314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01314.Lemma21
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness Lower Bound for Complement Representation Functions

This module formalizes the sharpness construction showing that for every `k ≥ 3` and every
function `f : ℕ → ℝ` tending to `+∞`, there exists a set `A ⊆ ℕ` whose counting function
eventually satisfies `A.natCount n < (k - 1) ^ (1 / (k - 1)) * n ^ ((k - 2) / (k - 1)) + f n`,
while the `k`-fold ordered representation function `Set.orderedRep Aᶜ k` drops strictly at
infinitely many `n ≥ 1`.

## Main declarations

- `Papers.arxiv_2303_01314.theorem_1_4`: existence of a sparse union of even arithmetic-block
  sets witnessing the tightness of the growth exponent `(k - 2) / (k - 1)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_01314

/-! ### Elementary Combinatorial and Algebraic Helpers -/

private lemma hockey_stick (a b : ℕ) :
    ∑ m ∈ Finset.range (b + 1), (m + a).choose a = (b + a + 1).choose (a + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, show b + 1 + a = b + a + 1 by omega,
      add_comm ((b + a + 1).choose (a + 1)), ← Nat.choose_succ_succ]

private lemma choose_le_pow_div_factorial (m r : ℕ) :
    (m.choose r : ℝ) ≤ (m : ℝ) ^ r / (r.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [le_div_iff₀ hfac, mul_comm]
  have hnat : r.factorial * m.choose r ≤ m ^ r := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow m r
  exact_mod_cast hnat

private lemma choose_le_pow_nat (m r : ℕ) : m.choose r ≤ m ^ r := by
  calc m.choose r ≤ r.factorial * m.choose r := Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
    _ = m.descFactorial r := (Nat.descFactorial_eq_factorial_mul_choose m r).symm
    _ ≤ m ^ r := Nat.descFactorial_le_pow m r

private lemma sub_pow_div_factorial_le_choose {m r : ℕ} (hrm : r ≤ m) :
    ((m : ℝ) - r) ^ r / (r.factorial : ℝ) ≤ (m.choose r : ℝ) := by
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [div_le_iff₀ hfac, mul_comm (m.choose r : ℝ)]
  have hnat : (m - r) ^ r ≤ r.factorial * m.choose r := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc (m - r) ^ r = ∏ _t ∈ Finset.range r, (m - r) := by simp
      _ ≤ ∏ t ∈ Finset.range r, (m - t) := by
        gcongr with t ht
        rw [Finset.mem_range] at ht; omega
  have hcast : (((m - r) ^ r : ℕ) : ℝ) ≤ ((r.factorial * m.choose r : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_sub hrm] using hcast

private lemma sub_pow_ge_linear {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (m : ℕ) :
    x ^ (m + 1) - (m + 1 : ℝ) * y * x ^ m ≤ (x - y) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hxy : 0 ≤ x - y := sub_nonneg.mpr hyx
    have hx : 0 ≤ x := hy.trans hyx
    have hmul := mul_le_mul_of_nonneg_left ih hxy
    have hextra : 0 ≤ (m + 1 : ℝ) * y ^ 2 * x ^ m := by positivity
    push_cast
    calc x ^ (m + 1 + 1) - ((m : ℝ) + 1 + 1) * y * x ^ (m + 1)
        ≤ x ^ (m + 1 + 1) - ((m : ℝ) + 1 + 1) * y * x ^ (m + 1) +
            (m + 1 : ℝ) * y ^ 2 * x ^ m := by linarith
      _ = (x - y) * (x ^ (m + 1) - (m + 1 : ℝ) * y * x ^ m) := by ring
      _ ≤ (x - y) * (x - y) ^ (m + 1) := hmul
      _ = (x - y) ^ (m + 1 + 1) := by ring

private lemma two_mul_pow_lt_hundred_mul_pred_pow {k : ℕ} (hk : 4 ≤ k) :
    2 * (k : ℝ) ^ k < 100 * ((k : ℝ) - 1) ^ k := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hratio_eq : (k : ℝ) / ((k : ℝ) - 1) = 1 / ((k : ℝ) - 1) + 1 := by field_simp; ring
  have h1 : (k : ℝ) / ((k : ℝ) - 1) ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
    rw [hratio_eq]; exact Real.add_one_le_exp _
  have hpow : ((k : ℝ) / ((k : ℝ) - 1)) ^ k ≤ Real.exp ((k : ℝ) / ((k : ℝ) - 1)) := by
    calc ((k : ℝ) / ((k : ℝ) - 1)) ^ k ≤ (Real.exp (1 / ((k : ℝ) - 1))) ^ k := by gcongr
      _ = Real.exp ((k : ℝ) * (1 / ((k : ℝ) - 1))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp ((k : ℝ) / ((k : ℝ) - 1)) := by rw [mul_one_div]
  have hfrac_le : (k : ℝ) / ((k : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hkm1_pos]; linarith
  have hexp_lt : Real.exp ((k : ℝ) / ((k : ℝ) - 1)) < 50 := by
    have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp ((k : ℝ) / ((k : ℝ) - 1)) ≤ Real.exp 2 := Real.exp_le_exp.mpr hfrac_le
      _ = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ < 3 * 3 := by nlinarith
      _ < 50 := by norm_num
  have hlt : ((k : ℝ) / ((k : ℝ) - 1)) ^ k < 50 := lt_of_le_of_lt hpow hexp_lt
  rw [div_pow, div_lt_iff₀ (pow_pos hkm1_pos k)] at hlt
  linarith

private def constC (k : ℕ) : ℕ := 100 * (k - 2) * (k - 1) ^ 3

private lemma constC_cast {k : ℕ} (hk : 3 ≤ k) :
    (constC k : ℝ) = 100 * ((k : ℝ) - 2) * ((k : ℝ) - 1) ^ 3 := by
  simp only [constC, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]

private lemma constC_add_lt {k : ℕ} (hk : 3 ≤ k) : constC k + k < 100 * k ^ 4 := by
  simp only [constC]
  zify [show 1 ≤ k by omega, show 2 ≤ k by omega]
  nlinarith [sq_nonneg (k : ℤ), sq_nonneg ((k : ℤ) - 1)]

private lemma le_constC {k : ℕ} (hk : 3 ≤ k) : k ≤ constC k := by
  simp only [constC]
  have h1 : 1 ≤ k - 2 := by omega
  have h2 : k - 1 ≤ (k - 1) ^ 3 := Nat.le_self_pow (by decide) (k - 1)
  have h3 : 100 * (k - 1) ≤ 100 * (k - 2) * (k - 1) ^ 3 := by
    calc 100 * (k - 1) = 100 * 1 * (k - 1) := by ring
      _ ≤ 100 * (k - 2) * (k - 1) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2
  omega

private lemma exp_d2 {k : ℕ} (hk : 4 ≤ k) : (k - 1) * (k - 2) = k ^ 2 - 3 * k + 2 := by
  have h3k : 3 * k ≤ k ^ 2 := by nlinarith
  zify [h3k, show 1 ≤ k by omega, show 2 ≤ k by omega]; ring

private lemma exp_d1 {k : ℕ} (hk : 4 ≤ k) :
    (k - 2) + (k - 1) * (k - 3) = k ^ 2 - 3 * k + 1 := by
  have h3k : 3 * k ≤ k ^ 2 := by nlinarith
  zify [h3k, show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega]; ring

private lemma exp_d1_sq {k : ℕ} (hk : 4 ≤ k) :
    (k - 3) + (k - 2) * (k - 2) = k ^ 2 - 3 * k + 1 := by
  have h3k : 3 * k ≤ k ^ 2 := by nlinarith
  zify [h3k, show 2 ≤ k by omega, show 3 ≤ k by omega]; ring

private lemma exp_sq_le {k : ℕ} (hk : 4 ≤ k) : (k - 2) * (k - 2) ≤ k ^ 2 - 3 * k := by
  have h3k : 3 * k ≤ k ^ 2 := by nlinarith
  zify [h3k, show 2 ≤ k by omega]; nlinarith

private lemma exp_bad_le {k : ℕ} (hk : 4 ≤ k) : (k - 3) * (k - 1) ≤ k ^ 2 - 3 * k := by
  have h3k : 3 * k ≤ k ^ 2 := by nlinarith
  zify [h3k, show 1 ≤ k by omega, show 3 ≤ k by omega]; nlinarith

private lemma ncard_le_of_injOn {α β : Type*} {s : Set α} {t : Set β}
    (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) (hinj : Set.InjOn f s) (ht : t.Finite) :
    s.ncard ≤ t.ncard := by
  have heq : s.ncard = (f '' s).ncard :=
    Set.ncard_congr (fun a _ ↦ f a) (fun a ha ↦ ⟨a, ha, rfl⟩)
      (fun _ _ ha hb h ↦ hinj ha hb h) (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)
  rw [heq]
  exact Set.ncard_le_ncard (by rintro _ ⟨a, ha, rfl⟩; exact hf a ha) ht

private lemma orderedRep_eq_zero_of_even_odd {A : Set ℕ} (hA : ∀ a ∈ A, Even a)
    {k m : ℕ} (hm : Odd m) : Set.orderedRep A k m = 0 := by
  rw [Set.orderedRep_def]
  have hemp : {f : Fin k → ℕ | (∀ i, f i ∈ A) ∧ ∑ i, f i = m} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hf hsum
    have hev : Even (∑ i : Fin k, f i) := Finset.even_sum _ fun i _ ↦ hA (f i) (hf i)
    rw [hsum] at hev
    exact (Nat.not_even_iff_odd.mpr hm) hev
  rw [hemp, Set.ncard_empty]

private lemma finite_sum_eq_tuples (k m : ℕ) :
    {y : Fin k → ℕ | ∑ t, y t = m}.Finite := by
  refine (Set.Finite.pi' fun _ : Fin k ↦ Set.finite_Iic m).subset fun y hy t ↦ ?_
  have hle : y t ≤ ∑ s, y s :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
  have hsum : ∑ s, y s = m := hy
  exact hsum ▸ hle

private lemma ncard_pos_tuples_eq_choose {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    {y : Fin k → ℕ | (∀ t, 1 ≤ y t) ∧ ∑ t, y t = m}.ncard = (m - 1).choose (k - 1) := by
  let S : Set (Fin k → ℕ) := {y | (∀ t, 1 ≤ y t) ∧ ∑ t, y t = m}
  let T : Set (Fin k → ℕ) := {z | (∀ t, z t ∈ (Set.univ : Set ℕ)) ∧ ∑ t, z t = m - k}
  have hcard : S.ncard = T.ncard := by
    refine Set.ncard_congr (fun y _ t ↦ y t - 1) ?_ ?_ ?_
    · intro y hy
      refine ⟨fun _ ↦ Set.mem_univ _, ?_⟩
      have hadd : (∑ t : Fin k, (y t - 1)) + k = m := by
        calc (∑ t : Fin k, (y t - 1)) + k
            = ∑ t : Fin k, (y t - 1) + ∑ _t : Fin k, 1 := by simp
          _ = ∑ t : Fin k, (y t - 1 + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ t : Fin k, y t := Finset.sum_congr rfl fun t _ ↦ Nat.sub_add_cancel (hy.1 t)
          _ = m := hy.2
      dsimp only
      omega
    · intro y₁ y₂ hy₁ hy₂ heq
      ext t
      have ht := congrFun heq t
      have h1 := hy₁.1 t
      have h2 := hy₂.1 t
      omega
    · intro z hz
      refine ⟨fun t ↦ z t + 1, ⟨fun _ ↦ Nat.succ_le_succ (Nat.zero_le _), ?_⟩, ?_⟩
      · calc ∑ t : Fin k, (z t + 1)
            = (∑ t : Fin k, z t) + ∑ _t : Fin k, 1 := Finset.sum_add_distrib
          _ = (m - k) + k := by simp [hz.2]
          _ = m := Nat.sub_add_cancel hkm
      · ext t; simp
  rw [hcard, ← Set.orderedRep_def, Set.orderedRep_univ k hk (m - k)]
  congr 1; omega

private lemma sum_choose_mul_orderedRep_le {A : Set ℕ} {k i v M : ℕ}
    (hik : i + 2 ≤ k) (hM : ∀ m ≤ v, Set.orderedRep A i (v - m) ≤ M) :
    ∑ m ∈ Finset.range (v + 1),
        (m + k - i - 2).choose (k - i - 2) * Set.orderedRep A i (v - m) ≤
      (v + k - i - 1).choose (k - i - 1) * M := by
  calc ∑ m ∈ Finset.range (v + 1),
          (m + k - i - 2).choose (k - i - 2) * Set.orderedRep A i (v - m)
      ≤ ∑ m ∈ Finset.range (v + 1), (m + k - i - 2).choose (k - i - 2) * M :=
        Finset.sum_le_sum fun m hm ↦
          Nat.mul_le_mul_left _ (hM m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    _ = (∑ m ∈ Finset.range (v + 1), (m + (k - i - 2)).choose (k - i - 2)) * M := by
        rw [← Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ by rw [show m + k - i - 2 = m + (k - i - 2) by omega]
    _ = (v + k - i - 1).choose (k - i - 1) * M := by
        rw [hockey_stick (k - i - 2) v, show v + (k - i - 2) + 1 = v + k - i - 1 by omega,
          show k - i - 2 + 1 = k - i - 1 by omega]

/-! ### Recursive Sequence `seqN` and Block Construction -/

private noncomputable def nextEven {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (B : ℝ) (L : ℕ) : ℕ :=
  2 * (max L (Classical.choose (Filter.tendsto_atTop_atTop.mp hf (B + 1))) + 1)

private lemma nextEven_even {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (B : ℝ) (L : ℕ) :
    Even (nextEven hf B L) :=
  ⟨max L (Classical.choose (Filter.tendsto_atTop_atTop.mp hf (B + 1))) + 1, by
    simp [nextEven, two_mul]⟩

private lemma lt_nextEven {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (B : ℝ) (L : ℕ) :
    L < nextEven hf B L := by
  dsimp only [nextEven]
  have h : L ≤ max L (Classical.choose (Filter.tendsto_atTop_atTop.mp hf (B + 1))) :=
    le_max_left _ _
  omega

private lemma lt_f_of_nextEven_le {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (B : ℝ) (L n : ℕ)
    (hn : nextEven hf B L ≤ n) : B < f n := by
  have hspec := Classical.choose_spec (Filter.tendsto_atTop_atTop.mp hf (B + 1))
  have hM : Classical.choose (Filter.tendsto_atTop_atTop.mp hf (B + 1)) ≤ n := by
    dsimp only [nextEven] at hn
    have hle : Classical.choose (Filter.tendsto_atTop_atTop.mp hf (B + 1)) ≤
        max L (Classical.choose (Filter.tendsto_atTop_atTop.mp hf (B + 1))) := le_max_right _ _
    omega
  linarith [hspec n hM]

private noncomputable def seqPair (k : ℕ) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) : ℕ → ℕ × ℕ
  | 0 =>
    let n0 := nextEven hf 0 (100 * k ^ 4)
    (n0, n0 ^ (k - 2))
  | j + 1 =>
    let prev := seqPair k hf j
    let nj := nextEven hf (((k - 1) * prev.2 : ℕ) : ℝ) (100 * k ^ 4 * prev.1 ^ (k - 1))
    (nj, prev.2 + nj ^ (k - 2))

private noncomputable def seqN (k : ℕ) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (j : ℕ) : ℕ :=
  (seqPair k hf j).1

private lemma seqPair_snd_eq (k : ℕ) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (j : ℕ) :
    (seqPair k hf j).2 = ∑ r ∈ Finset.range (j + 1), seqN k hf r ^ (k - 2) := by
  induction j with
  | zero => simp [seqPair, seqN]
  | succ j ih => rw [Finset.sum_range_succ, ← ih]; rfl

private lemma seqN_even (k : ℕ) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (j : ℕ) : Even (seqN k hf j) := by
  cases j with
  | zero => exact nextEven_even hf 0 (100 * k ^ 4)
  | succ j => exact nextEven_even hf _ _

private lemma seqN_step (k : ℕ) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (j : ℕ) :
    100 * k ^ 4 * seqN k hf j ^ (k - 1) < seqN k hf (j + 1) :=
  lt_nextEven hf _ _

private lemma seqN_strictMono {k : ℕ} (hk : 3 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) : StrictMono (seqN k hf) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have h1 : 1 ≤ 100 * k ^ 4 := by have := Nat.one_le_pow 4 k (by omega); omega
  have hpow : seqN k hf j ≤ seqN k hf j ^ (k - 1) := Nat.le_self_pow (by omega) _
  calc seqN k hf j ≤ 1 * seqN k hf j := by simp
    _ ≤ 100 * k ^ 4 * seqN k hf j ^ (k - 1) := Nat.mul_le_mul h1 hpow
    _ < seqN k hf (j + 1) := seqN_step k hf j

private lemma seqN_ge_base {k : ℕ} (hk : 3 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (j : ℕ) :
    100 * k ^ 4 ≤ seqN k hf j :=
  (lt_nextEven hf 0 (100 * k ^ 4)).le.trans ((seqN_strictMono hk hf).monotone (Nat.zero_le j))

private lemma seqN_pos {k : ℕ} (hk : 3 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (j : ℕ) : 0 < seqN k hf j := by
  have := seqN_ge_base hk hf j
  have := Nat.one_le_pow 4 k (by omega)
  omega

private lemma seqN_sum_lt_f (k : ℕ) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (j n : ℕ) (hn : seqN k hf j ≤ n) :
    (((k - 1) * ∑ r ∈ Finset.range j, seqN k hf r ^ (k - 2) : ℕ) : ℝ) < f n := by
  cases j with
  | zero => simpa using lt_f_of_nextEven_le hf 0 (100 * k ^ 4) n hn
  | succ j => rw [← seqPair_snd_eq k hf j]; exact lt_f_of_nextEven_le hf _ _ n hn

private lemma seqN_sum_le {k : ℕ} (hk : 3 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (j : ℕ) :
    ∑ r ∈ Finset.range j, seqN k hf r ^ (k - 2) ≤ seqN k hf j ^ (k - 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h2 : 2 * seqN k hf j ≤ seqN k hf (j + 1) := by
      have hk4 : 2 ≤ 100 * k ^ 4 := by have := Nat.one_le_pow 4 k (by omega); omega
      exact (Nat.mul_le_mul hk4 (Nat.le_self_pow (by omega) _)).trans (seqN_step k hf j).le
    calc (∑ r ∈ Finset.range j, seqN k hf r ^ (k - 2)) + seqN k hf j ^ (k - 2)
        ≤ 2 * seqN k hf j ^ (k - 2) := by omega
      _ ≤ 2 ^ (k - 2) * seqN k hf j ^ (k - 2) :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
      _ = (2 * seqN k hf j) ^ (k - 2) := (mul_pow 2 _ _).symm
      _ ≤ seqN k hf (j + 1) ^ (k - 2) := Nat.pow_le_pow_left h2 _

private def block (k : ℕ) (N : ℕ → ℕ) (j : ℕ) : Set ℕ :=
  {x : ℕ | ∃ t : ℕ, 1 ≤ t ∧ t ≤ (k - 1) * N j ^ (k - 2) ∧ x = t * N j}

private def blockUnion (k : ℕ) (N : ℕ → ℕ) : Set ℕ := ⋃ j : ℕ, block k N j

private lemma blockUnion_even (k : ℕ) {N : ℕ → ℕ} (hN : ∀ j, Even (N j)) :
    ∀ a ∈ blockUnion k N, Even a := by
  intro a ha
  rcases Set.mem_iUnion.mp ha with ⟨j, t, _, _, rfl⟩
  exact (hN j).mul_left t

private lemma block_finite (k : ℕ) (N : ℕ → ℕ) (j : ℕ) : (block k N j).Finite :=
  ((Finset.Icc 1 ((k - 1) * N j ^ (k - 2))).finite_toSet.image (· * N j)).subset
    fun _ ⟨t, ht1, ht2, hx⟩ ↦ ⟨t, by simp [ht1, ht2], hx.symm⟩

private lemma block_ncard_le (k : ℕ) (N : ℕ → ℕ) (j : ℕ) :
    (block k N j).ncard ≤ (k - 1) * N j ^ (k - 2) := by
  let I : Finset ℕ := Finset.Icc 1 ((k - 1) * N j ^ (k - 2))
  have hsub : block k N j ⊆ (· * N j) '' (I : Set ℕ) :=
    fun _ ⟨t, ht1, ht2, hx⟩ ↦ ⟨t, by simp [I, ht1, ht2], hx.symm⟩
  calc (block k N j).ncard ≤ ((· * N j) '' (I : Set ℕ)).ncard :=
        Set.ncard_le_ncard hsub (I.finite_toSet.image _)
    _ ≤ (I : Set ℕ).ncard := Set.ncard_image_le I.finite_toSet
    _ = (k - 1) * N j ^ (k - 2) := by rw [Set.ncard_coe_finset]; simp [I]

private lemma block_inter_Iic_ncard_le (k : ℕ) (N : ℕ → ℕ) (j n : ℕ) (hpos : 0 < N j) :
    (block k N j ∩ Set.Iic n).ncard ≤ min ((k - 1) * N j ^ (k - 2)) (n / N j) := by
  let l := min ((k - 1) * N j ^ (k - 2)) (n / N j)
  let I : Finset ℕ := Finset.Icc 1 l
  have hsub : block k N j ∩ Set.Iic n ⊆ (· * N j) '' (I : Set ℕ) := by
    intro x ⟨⟨t, ht1, ht2, hx⟩, hxn⟩
    have hdiv : t ≤ n / N j := (Nat.le_div_iff_mul_le hpos).mpr (by simpa [hx] using hxn)
    exact ⟨t, by simp [I, l, ht1, ht2, hdiv], hx.symm⟩
  calc (block k N j ∩ Set.Iic n).ncard ≤ ((· * N j) '' (I : Set ℕ)).ncard :=
        Set.ncard_le_ncard hsub (I.finite_toSet.image _)
    _ ≤ (I : Set ℕ).ncard := Set.ncard_image_le I.finite_toSet
    _ = l := by rw [Set.ncard_coe_finset]; simp [I]

private lemma blockUnion_natCount_le_of_lt {k : ℕ} (hk : 3 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) {j n : ℕ} (hn : n < seqN k hf (j + 1)) :
    (blockUnion k (seqN k hf)).natCount n ≤
      (k - 1) * (∑ r ∈ Finset.range j, seqN k hf r ^ (k - 2)) +
        min ((k - 1) * seqN k hf j ^ (k - 2)) (n / seqN k hf j) := by
  set N := seqN k hf
  rw [Set.natCount_def]
  have hsub : blockUnion k N ∩ Set.Iic n ⊆
      (⋃ r ∈ Finset.range j, block k N r) ∪ (block k N j ∩ Set.Iic n) := by
    intro x ⟨hxA, hxn⟩
    rcases Set.mem_iUnion.mp hxA with ⟨r, t, ht1, ht2, rfl⟩
    by_cases hrj : r < j
    · exact Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hrj) ⟨t, ht1, ht2, rfl⟩)
    · by_cases heq : r = j
      · subst heq; exact Or.inr ⟨⟨t, ht1, ht2, rfl⟩, hxn⟩
      · have hle1 : N (j + 1) ≤ N r := (seqN_strictMono hk hf).monotone (by omega)
        have hle2 : N r ≤ t * N r := Nat.le_mul_of_pos_left _ (by omega)
        have hle3 : t * N r ≤ n := hxn
        omega
  have hfin_pre : (⋃ r ∈ Finset.range j, block k N r).Finite :=
    (Finset.range j).finite_toSet.biUnion fun r _ ↦ block_finite k N r
  have hpre_card : (⋃ r ∈ Finset.range j, block k N r).ncard ≤
      ∑ r ∈ Finset.range j, (block k N r).ncard := by
    clear hsub hfin_pre hn
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
      have hunion : (⋃ r ∈ insert m (Finset.range m), block k N r) =
          block k N m ∪ ⋃ r ∈ Finset.range m, block k N r := by ext x; simp
      rw [hunion]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hpre_bound : ∑ r ∈ Finset.range j, (block k N r).ncard ≤
      (k - 1) * ∑ r ∈ Finset.range j, N r ^ (k - 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ ↦ block_ncard_le k N r
  calc (blockUnion k N ∩ Set.Iic n).ncard
      ≤ ((⋃ r ∈ Finset.range j, block k N r) ∪ (block k N j ∩ Set.Iic n)).ncard :=
        Set.ncard_le_ncard hsub (hfin_pre.union ((block_finite k N j).inter_of_left _))
    _ ≤ (⋃ r ∈ Finset.range j, block k N r).ncard + (block k N j ∩ Set.Iic n).ncard :=
        Set.ncard_union_le _ _
    _ ≤ (k - 1) * (∑ r ∈ Finset.range j, N r ^ (k - 2)) +
          min ((k - 1) * N j ^ (k - 2)) (n / N j) :=
        Nat.add_le_add (hpre_card.trans hpre_bound)
          (block_inter_Iic_ncard_le k N j n (seqN_pos hk hf j))

private lemma min_le_rpow_bound {k : ℕ} (hk : 3 ≤ k) (P n : ℕ) :
    ((min ((k - 1) * P ^ (k - 2)) (n / P) : ℕ) : ℝ) ≤
      ((k : ℝ) - 1) ^ (1 / ((k : ℝ) - 1)) *
        (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) := by
  set l : ℕ := min ((k - 1) * P ^ (k - 2)) (n / P)
  set rhs : ℝ :=
    ((k : ℝ) - 1) ^ (1 / ((k : ℝ) - 1)) * (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1))
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  refine le_of_pow_le_pow_left₀ (by omega : k - 1 ≠ 0) (by positivity : 0 ≤ rhs) ?_
  have hl_nat : l ^ (k - 1) ≤ (k - 1) * n ^ (k - 2) := by
    have hl1 : l ≤ (k - 1) * P ^ (k - 2) := min_le_left _ _
    have hl2 : l * P ≤ n :=
      (Nat.mul_le_mul_right P (min_le_right _ _)).trans (Nat.div_mul_le_self n P)
    calc l ^ (k - 1) = l * l ^ (k - 2) := by rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
      _ ≤ ((k - 1) * P ^ (k - 2)) * l ^ (k - 2) := Nat.mul_le_mul_right _ hl1
      _ = (k - 1) * (l * P) ^ (k - 2) := by rw [mul_pow]; ring
      _ ≤ (k - 1) * n ^ (k - 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl2 _)
  have hl_real : (l : ℝ) ^ (k - 1) ≤ ((k : ℝ) - 1) * (n : ℝ) ^ (k - 2) := by
    have hcast : ((l ^ (k - 1) : ℕ) : ℝ) ≤ (((k - 1) * n ^ (k - 2) : ℕ) : ℝ) := by
      exact_mod_cast hl_nat
    simpa [Nat.cast_sub (by omega : 1 ≤ k)] using hcast
  have hrhs_pow : rhs ^ (k - 1) = ((k : ℝ) - 1) * (n : ℝ) ^ (k - 2) := by
    dsimp only [rhs]
    rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) - 1) ^ _), ← Real.rpow_natCast ((n : ℝ) ^ _),
      ← Real.rpow_mul hk1_pos.le, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
    rw [hk1_cast, one_div_mul_cancel hk1_pos.ne', div_mul_cancel₀ _ hk1_pos.ne',
      ← hk2_cast, Real.rpow_one, Real.rpow_natCast]
  rw [hrhs_pow]
  exact hl_real

private lemma blockUnion_natCount_eventually_lt {k : ℕ} (hk : 3 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((blockUnion k (seqN k hf)).natCount n : ℝ) <
        ((k : ℝ) - 1) ^ (1 / ((k : ℝ) - 1)) *
          (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) + f n := by
  set N := seqN k hf
  rw [Filter.eventually_atTop]
  refine ⟨N 0, fun n hn0 ↦ ?_⟩
  have hex : ∃ m : ℕ, n < N (m + 1) := by
    have hmono : n + 1 ≤ N (n + 1) := (seqN_strictMono hk hf).id_le (n + 1)
    exact ⟨n, by omega⟩
  classical
  let j := Nat.find hex
  have hlt : n < N (j + 1) := Nat.find_spec hex
  have hge : N j ≤ n := by
    cases hj : j with
    | zero => exact hn0
    | succ m =>
      have hmin : ¬ n < N (m + 1) := Nat.find_min hex (by omega)
      omega
  have hcount : ((blockUnion k N).natCount n : ℝ) ≤
      (((k - 1) * ∑ r ∈ Finset.range j, N r ^ (k - 2) : ℕ) : ℝ) +
        ((min ((k - 1) * N j ^ (k - 2)) (n / N j) : ℕ) : ℝ) := by
    exact_mod_cast blockUnion_natCount_le_of_lt hk hf hlt
  linarith [seqN_sum_lt_f k hf j n hge, min_le_rpow_bound hk (N j) n]

private lemma blockUnion_natCount_le_two_mul {k : ℕ} (hk : 3 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) {j n : ℕ} (hn : n < seqN k hf (j + 1)) :
    (blockUnion k (seqN k hf)).natCount n ≤ 2 * (k - 1) * seqN k hf j ^ (k - 2) := by
  calc (blockUnion k (seqN k hf)).natCount n
      ≤ (k - 1) * (∑ r ∈ Finset.range j, seqN k hf r ^ (k - 2)) +
          min ((k - 1) * seqN k hf j ^ (k - 2)) (n / seqN k hf j) :=
        blockUnion_natCount_le_of_lt hk hf hn
    _ ≤ (k - 1) * seqN k hf j ^ (k - 2) + (k - 1) * seqN k hf j ^ (k - 2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (seqN_sum_le hk hf j)) (min_le_left _ _)
    _ = 2 * (k - 1) * seqN k hf j ^ (k - 2) := by ring

/-! ### Test Points `u j`, `v j` and Lower Bound on `R_{A,k}(u j)` -/

private def testU (k P : ℕ) : ℕ := (k - 1) * P ^ (k - 1) + constC k * P ^ (k - 2)

private def testV (k P : ℕ) : ℕ := if Odd k then testU k P else testU k P + 1

private def testM (k P : ℕ) : ℕ := (k - 1) * P ^ (k - 2) + constC k * P ^ (k - 3)

private lemma testM_mul_eq_testU {k : ℕ} (hk : 3 ≤ k) (P : ℕ) :
    testM k P * P = testU k P := by
  simp only [testM, testU, add_mul, mul_assoc]
  rw [← pow_succ, ← pow_succ, show k - 2 + 1 = k - 1 by omega, show k - 3 + 1 = k - 2 by omega]

private lemma testU_even {k P : ℕ} (hk : 3 ≤ k) (hP : Even P) : Even (testU k P) :=
  Even.add ((hP.pow_of_ne_zero (by omega)).mul_left _)
    ((hP.pow_of_ne_zero (by omega)).mul_left _)

private lemma testU_add_k_lt {k P : ℕ} (hk : 3 ≤ k) (hP : 100 * k ^ 4 ≤ P) :
    testU k P + k < k * P ^ (k - 1) := by
  have hPpos : 1 ≤ P ^ (k - 2) := Nat.one_le_pow _ _ (by
    have := Nat.one_le_pow 4 k (by omega); omega)
  have hpow : P * P ^ (k - 2) = P ^ (k - 1) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hmul_k : (k - 1) * P ^ (k - 1) + P ^ (k - 1) = k * P ^ (k - 1) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  calc testU k P + k
      ≤ (k - 1) * P ^ (k - 1) + constC k * P ^ (k - 2) + k * P ^ (k - 2) := by
        have := Nat.le_mul_of_pos_right k hPpos; unfold testU; omega
    _ = (k - 1) * P ^ (k - 1) + (constC k + k) * P ^ (k - 2) := by ring
    _ < (k - 1) * P ^ (k - 1) + P * P ^ (k - 2) := by
        have hmul := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (constC_add_lt hk) hP) hPpos
        omega
    _ = k * P ^ (k - 1) := by rw [hpow, hmul_k]

private lemma testV_lt_seqN_succ {k : ℕ} (hk : 3 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (j : ℕ) :
    testV k (seqN k hf j) < seqN k hf (j + 1) := by
  have hlt1 := testU_add_k_lt hk (seqN_ge_base hk hf j)
  have hV_le : testV k (seqN k hf j) ≤ testU k (seqN k hf j) + 1 := by
    unfold testV; split_ifs <;> omega
  have hk4 : k ≤ 100 * k ^ 4 := by have := Nat.le_self_pow (n := 4) (by decide) k; omega
  have hmul := Nat.mul_le_mul_right (seqN k hf j ^ (k - 1)) hk4
  have hstep := seqN_step k hf j
  omega

private lemma testV_strictMono {k : ℕ} (hk : 3 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    StrictMono (fun j ↦ testV k (seqN k hf j)) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hlt := testV_lt_seqN_succ hk hf j
  have hge : seqN k hf (j + 1) ≤ testV k (seqN k hf (j + 1)) := by
    have hpow := Nat.le_self_pow (by omega : k - 1 ≠ 0) (seqN k hf (j + 1))
    have hmul := hpow.trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ k - 1))
    unfold testV testU; split_ifs <;> omega
  omega

private lemma parity_last_term {A : Set ℕ} (hA : ∀ a ∈ A, Even a)
    {k P : ℕ} (hk : 3 ≤ k) (hP_ev : Even P) (hP_pos : 0 < P) :
    (-1 : ℤ) ^ k *
        ((Set.orderedRep A k (testV k P) : ℤ) - Set.orderedRep A k (testV k P - 1)) =
      -(Set.orderedRep A k (testU k P) : ℤ) := by
  have hu_ev : Even (testU k P) := testU_even hk hP_ev
  have hu_pos : 1 ≤ testU k P := by
    have : 1 ≤ (k - 1) * P ^ (k - 1) := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hP_pos)
    unfold testU; omega
  by_cases hodd : Odd k
  · have hv : testV k P = testU k P := ite_eq_left_iff.mpr fun h ↦ (h hodd).elim
    have hsub_odd : Odd (testU k P - 1) := by rcases hu_ev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    rw [hodd.neg_one_pow, hv, orderedRep_eq_zero_of_even_odd hA hsub_odd, Nat.cast_zero,
      sub_zero, neg_one_mul]
  · have hev : Even k := Nat.not_odd_iff_even.mp hodd
    have hv : testV k P = testU k P + 1 := ite_eq_right_iff.mpr fun h ↦ (hodd h).elim
    rw [hev.neg_one_pow, hv, orderedRep_eq_zero_of_even_odd hA hu_ev.add_one,
      Nat.add_sub_cancel, Nat.cast_zero, zero_sub, one_mul]

private lemma orderedRep_testU_ge {k : ℕ} (hk : 3 ≤ k) {N : ℕ → ℕ} (j : ℕ) (hP_pos : 0 < N j) :
    ((testM k (N j) - 1).choose (k - 1) : ℝ) -
        (k : ℝ) * (constC k : ℝ) ^ (k - 1) * (N j : ℝ) ^ ((k - 3) * (k - 1)) ≤
      (Set.orderedRep (blockUnion k N) k (testU k (N j)) : ℝ) := by
  set P := N j
  set B := (k - 1) * P ^ (k - 2)
  set D := constC k * P ^ (k - 3)
  set M := testM k P
  have hkD : k ≤ D := (le_constC hk).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hP_pos))
  have hkM : k ≤ M := hkD.trans (Nat.le_add_left D B)
  let Good : Set (Fin k → ℕ) := {y | (∀ t, 1 ≤ y t ∧ y t ≤ B) ∧ ∑ t, y t = M}
  let AllPos : Set (Fin k → ℕ) := {y | (∀ t, 1 ≤ y t) ∧ ∑ t, y t = M}
  let Bad : Fin k → Set (Fin k → ℕ) := fun s ↦ {y | (∀ t, 1 ≤ y t) ∧ ∑ t, y t = M ∧ B < y s}
  let Rep : Set (Fin k → ℕ) := {x | (∀ t, x t ∈ blockUnion k N) ∧ ∑ t, x t = testU k P}
  have hGood_le_Rep : Good.ncard ≤ Rep.ncard := by
    refine ncard_le_of_injOn (fun y t ↦ y t * P) ?_ ?_
      ((finite_sum_eq_tuples k (testU k P)).subset fun _ h ↦ h.2)
    · intro y hy
      exact ⟨fun t ↦ Set.mem_iUnion.mpr ⟨j, y t, (hy.1 t).1, (hy.1 t).2, rfl⟩, by
        rw [← Finset.sum_mul, hy.2, testM_mul_eq_testU hk P]⟩
    · intro y₁ _ y₂ _ heq
      ext t; exact Nat.eq_of_mul_eq_mul_right hP_pos (congrFun heq t)
  have hBad_le : ∀ s : Fin k, (Bad s).ncard ≤ D ^ (k - 1) := by
    intro s
    let PosD : Set (Fin k → ℕ) := {z | (∀ t, 1 ≤ z t) ∧ ∑ t, z t = D}
    let φ : (Fin k → ℕ) → (Fin k → ℕ) := fun y ↦ Function.update y s (y s - B)
    have hle : (Bad s).ncard ≤ PosD.ncard := by
      refine ncard_le_of_injOn φ ?_ ?_ ((finite_sum_eq_tuples k D).subset fun _ h ↦ h.2)
      · intro y hy
        refine ⟨fun t ↦ ?_, ?_⟩
        · by_cases hts : t = s
          · subst hts; simp only [φ, Function.update_self]; have := hy.2.2; omega
          · simp only [φ, Function.update_of_ne hts]; exact hy.1 t
        · have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (φ y) (Finset.mem_univ s)
          have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) y (Finset.mem_univ s)
          have hrest : ∑ t ∈ Finset.univ.erase s, φ y t = ∑ t ∈ Finset.univ.erase s, y t :=
            Finset.sum_congr rfl fun t ht ↦ Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
          have hs : φ y s = y s - B := Function.update_self s (y s - B) y
          have hlt := hy.2.2
          have hsum_y : ∑ t : Fin k, y t = B + D := hy.2.1
          omega
      · intro y₁ hy₁ y₂ hy₂ heq
        ext t
        by_cases hts : t = s
        · subst hts
          have hs := congrFun heq t
          simp only [φ, Function.update_self] at hs
          have := hy₁.2.2; have := hy₂.2.2; omega
        · simpa [φ, Function.update_of_ne hts] using congrFun heq t
    calc (Bad s).ncard ≤ PosD.ncard := hle
      _ = (D - 1).choose (k - 1) := ncard_pos_tuples_eq_choose (by omega) hkD
      _ ≤ (D - 1) ^ (k - 1) := choose_le_pow_nat (D - 1) (k - 1)
      _ ≤ D ^ (k - 1) := Nat.pow_le_pow_left (Nat.sub_le D 1) (k - 1)
  have hcover : AllPos ⊆ Good ∪ ⋃ s : Fin k, Bad s := by
    intro y hy
    by_cases hle : ∀ t, y t ≤ B
    · exact Or.inl ⟨fun t ↦ ⟨hy.1 t, hle t⟩, hy.2⟩
    · push Not at hle; rcases hle with ⟨s, hs⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨s, hy.1, hy.2, hs⟩)
  have hBad_union_le : (⋃ s : Fin k, Bad s).ncard ≤ k * D ^ (k - 1) := by
    have hfin_u : ∀ S : Finset (Fin k), (⋃ s ∈ S, Bad s).ncard ≤ ∑ s ∈ S, (Bad s).ncard := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, show (⋃ s ∈ insert a S, Bad s) = Bad a ∪ ⋃ s ∈ S, Bad s by
          ext x; simp]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    rw [show (⋃ s : Fin k, Bad s) = ⋃ s ∈ (Finset.univ : Finset (Fin k)), Bad s by ext x; simp]
    calc (⋃ s ∈ (Finset.univ : Finset (Fin k)), Bad s).ncard
        ≤ ∑ s ∈ (Finset.univ : Finset (Fin k)), (Bad s).ncard := hfin_u Finset.univ
      _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin k)), D ^ (k - 1) :=
          Finset.sum_le_sum fun s _ ↦ hBad_le s
      _ = k * D ^ (k - 1) := by simp
  have hnat_bound : (M - 1).choose (k - 1) ≤
      Set.orderedRep (blockUnion k N) k (testU k P) + k * D ^ (k - 1) := by
    have hGood_fin : Good.Finite := (finite_sum_eq_tuples k M).subset fun _ h ↦ h.2
    have hUnion_fin : (⋃ s : Fin k, Bad s).Finite :=
      Set.finite_iUnion fun _ ↦ (finite_sum_eq_tuples k M).subset fun _ h ↦ h.2.1
    rw [Set.orderedRep_def]
    calc (M - 1).choose (k - 1) = AllPos.ncard := (ncard_pos_tuples_eq_choose (by omega) hkM).symm
      _ ≤ (Good ∪ ⋃ s : Fin k, Bad s).ncard :=
          Set.ncard_le_ncard hcover (hGood_fin.union hUnion_fin)
      _ ≤ Good.ncard + (⋃ s : Fin k, Bad s).ncard := Set.ncard_union_le _ _
      _ ≤ Rep.ncard + k * D ^ (k - 1) := Nat.add_le_add hGood_le_Rep hBad_union_le
  have hreal : ((M - 1).choose (k - 1) : ℝ) ≤
      (Set.orderedRep (blockUnion k N) k (testU k P) : ℝ) + (k : ℝ) * (D : ℝ) ^ (k - 1) := by
    exact_mod_cast hnat_bound
  have hD_pow : (D : ℝ) ^ (k - 1) = (constC k : ℝ) ^ (k - 1) * (P : ℝ) ^ ((k - 3) * (k - 1)) := by
    simp only [D, Nat.cast_mul, Nat.cast_pow, mul_pow, pow_mul]
  rw [hD_pow] at hreal
  linarith

/-! ### Negativity of First Difference for `k = 3` -/

private lemma diff_lt_zero_k_eq_three {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (j : ℕ) :
    Set.orderedRep (blockUnion 3 (seqN 3 hf))ᶜ 3 (testV 3 (seqN 3 hf j)) <
      Set.orderedRep (blockUnion 3 (seqN 3 hf))ᶜ 3 (testV 3 (seqN 3 hf j) - 1) := by
  set N := seqN 3 hf
  set A := blockUnion 3 N
  set P := N j
  have hP_ge : 8100 ≤ P := by have := seqN_ge_base (k := 3) (by omega) hf j; omega
  have hP_pos : 0 < P := by omega
  have hv_eq : testV 3 P = testU 3 P := ite_eq_left_iff.mpr fun h ↦ (h ⟨1, rfl⟩).elim
  have hu_eq : testU 3 P = 2 * P ^ 2 + 800 * P := by simp [testU, constC]
  have hM_eq : testM 3 P = 2 * P + 800 := by simp [testM, constC]
  have hv_pos : 1 ≤ testV 3 P := by rw [hv_eq, hu_eq]; nlinarith
  have hL21 := lemma_2_1 A (k := 3) (n := testV 3 P) (by omega) hv_pos
  rw [parity_last_term (blockUnion_even 3 (seqN_even 3 hf)) (by omega) (seqN_even 3 hf j)
    hP_pos] at hL21
  have hrep2 : Set.orderedRep A 2 (testV 3 P) ≤ 4 * P := by
    have h1 := Set.orderedRep_succ_le_natCount_pow A 1 (testV 3 P)
    have h2 := blockUnion_natCount_le_two_mul (k := 3) (by omega) hf
      (testV_lt_seqN_succ (by omega) hf j)
    rw [pow_one] at h1
    exact h1.trans (by simpa [A, N, P] using h2)
  have hchoose2 : ((2 * P + 799).choose 2 : ℝ) =
      2 * (P : ℝ) ^ 2 + 1597 * (P : ℝ) + 318801 := by
    have hnat : 2 * (2 * P + 799).choose 2 = (2 * P + 799) * (2 * P + 798) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (2 * P + 799) 2
      simp only [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
        Nat.sub_zero] at h
      have hsub : 2 * P + 799 - 1 = 2 * P + 798 := by omega
      rw [hsub] at h; linarith
    have hcast : ((2 * (2 * P + 799).choose 2 : ℕ) : ℝ) =
        (((2 * P + 799) * (2 * P + 798) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith
  have hL21_real :
      (Set.orderedRep Aᶜ 3 (testV 3 P) : ℝ) - (Set.orderedRep Aᶜ 3 (testV 3 P - 1) : ℝ) ≤
        ((testV 3 P : ℝ) + 1) + 3 * (Set.orderedRep A 2 (testV 3 P) : ℝ) -
          (Set.orderedRep A 3 (testU 3 P) : ℝ) := by
    have hint :
        (Set.orderedRep Aᶜ 3 (testV 3 P) : ℤ) - Set.orderedRep Aᶜ 3 (testV 3 P - 1) ≤
          ((testV 3 P : ℤ) + 1) + 3 * (Set.orderedRep A 2 (testV 3 P) : ℤ) -
            (Set.orderedRep A 3 (testU 3 P) : ℤ) := by
      rw [show testV 3 P + 3 - 2 = testV 3 P + 1 by omega, show (3 : ℕ) - 2 = 1 by rfl,
        show (3 : ℕ) - 1 = 2 by rfl] at hL21
      norm_num at hL21
      have hsum_nn : (0 : ℤ) ≤ ∑ x ∈ Finset.range (testV 3 P + 1),
          (Set.orderedRep A 1 (testV 3 P - x) : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
    exact_mod_cast hint
  have hv_real : (testV 3 P : ℝ) = 2 * (P : ℝ) ^ 2 + 800 * (P : ℝ) := by
    rw [hv_eq, hu_eq]; push_cast; ring
  have hrep2_real : (Set.orderedRep A 2 (testV 3 P) : ℝ) ≤ 4 * (P : ℝ) := by exact_mod_cast hrep2
  have hrep3 := orderedRep_testU_ge (k := 3) (by omega) (N := N) j hP_pos
  have hM1 : testM 3 P - 1 = 2 * P + 799 := by rw [hM_eq]; omega
  have hC3 : constC 3 = 800 := by decide
  rw [hM1, hC3, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 3 = 0 by rfl, hchoose2] at hrep3
  norm_num at hrep3
  have hP_real : (8100 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge
  have hdiff_real :
      (Set.orderedRep Aᶜ 3 (testV 3 P) : ℝ) - (Set.orderedRep Aᶜ 3 (testV 3 P - 1) : ℝ) < 0 := by
    dsimp only [A, N, P] at hL21_real hv_real hrep2_real hrep3 hP_real ⊢
    linarith [hL21_real, hv_real, hrep2_real, hrep3, hP_real]
  exact_mod_cast (sub_neg.mp hdiff_real)

/-! ### Asymptotic Bounds for `k ≥ 4` -/

private lemma choose_v_upper_k_ge_four {k : ℕ} (hk : 4 ≤ k) :
    ∃ c5 : ℝ, ∀ P : ℕ, 1 ≤ P →
      (((testV k P + k - 2).choose (k - 2) : ℕ) : ℝ) ≤
        (((k : ℝ) - 1) ^ (k - 2) * (P : ℝ) ^ (k ^ 2 - 3 * k + 2) +
          100 * ((k : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ k * (P : ℝ) ^ (k ^ 2 - 3 * k + 1) +
          c5 * (P : ℝ) ^ (k ^ 2 - 3 * k)) / ((k - 2).factorial : ℝ) := by
  set d := k ^ 2 - 3 * k
  let c5 : ℝ :=
    (k : ℝ) * ((k : ℝ) - 1) ^ (k - 3) * ((k : ℝ) - 2) +
      ∑ t ∈ Finset.Icc 2 (k - 2),
        ((constC k : ℝ) + (k : ℝ)) ^ t * ((k : ℝ) - 1) ^ (k - 2 - t) *
          ((k - 2).choose t : ℝ)
  refine ⟨c5, fun P hP ↦ ?_⟩
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hfac_pos : (0 : ℝ) < ((k - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine (choose_le_pow_div_factorial _ _).trans ((div_le_div_iff_of_pos_right hfac_pos).mpr ?_)
  set a : ℝ := ((k : ℝ) - 1) * (P : ℝ) ^ (k - 1)
  set b : ℝ := (constC k : ℝ) * (P : ℝ) ^ (k - 2) + (k : ℝ)
  have hv_le : ((testV k P + k - 2 : ℕ) : ℝ) ≤ b + a := by
    have hnat : testV k P + k - 2 ≤ (k - 1) * P ^ (k - 1) + constC k * P ^ (k - 2) + k := by
      unfold testV testU; split_ifs <;> omega
    have hcast : ((testV k P + k - 2 : ℕ) : ℝ) ≤
        (((k - 1) * P ^ (k - 1) + constC k * P ^ (k - 2) + k : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
    linarith
  have hpow_le : ((testV k P + k - 2 : ℕ) : ℝ) ^ (k - 2) ≤ (b + a) ^ (k - 2) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hv_le (k - 2)
  rw [add_pow, show Finset.range (k - 2 + 1) = insert 0 (insert 1 (Finset.Icc 2 (k - 2))) by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hpow_le
  have ht0 : b ^ 0 * a ^ (k - 2 - 0) * ((k - 2).choose 0 : ℝ) =
      ((k : ℝ) - 1) ^ (k - 2) * (P : ℝ) ^ (d + 2) := by
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, a]
    rw [mul_pow, ← pow_mul, exp_d2 hk]
  have ht1 : b ^ 1 * a ^ (k - 2 - 1) * ((k - 2).choose 1 : ℝ) ≤
      100 * ((k : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ k * (P : ℝ) ^ (d + 1) +
        (k : ℝ) * ((k : ℝ) - 1) ^ (k - 3) * ((k : ℝ) - 2) * (P : ℝ) ^ d := by
    rw [pow_one, show k - 2 - 1 = k - 3 by omega, Nat.choose_one_right,
      Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
    have ha : a ^ (k - 3) = ((k : ℝ) - 1) ^ (k - 3) * (P : ℝ) ^ ((k - 1) * (k - 3)) := by
      dsimp only [a]; rw [mul_pow, ← pow_mul]
    rw [ha]
    have hpart1 :
        (constC k : ℝ) * (P : ℝ) ^ (k - 2) *
            (((k : ℝ) - 1) ^ (k - 3) * (P : ℝ) ^ ((k - 1) * (k - 3))) * ((k : ℝ) - 2) =
          100 * ((k : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ k * (P : ℝ) ^ (d + 1) := by
      rw [constC_cast (by omega : 3 ≤ k)]
      calc 100 * ((k : ℝ) - 2) * ((k : ℝ) - 1) ^ 3 * (P : ℝ) ^ (k - 2) *
              (((k : ℝ) - 1) ^ (k - 3) * (P : ℝ) ^ ((k - 1) * (k - 3))) * ((k : ℝ) - 2)
          = 100 * ((k : ℝ) - 2) ^ 2 *
              (((k : ℝ) - 1) ^ 3 * ((k : ℝ) - 1) ^ (k - 3)) *
              ((P : ℝ) ^ (k - 2) * (P : ℝ) ^ ((k - 1) * (k - 3))) := by ring
        _ = 100 * ((k : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ k * (P : ℝ) ^ (d + 1) := by
            rw [← pow_add, show 3 + (k - 3) = k by omega, ← pow_add, exp_d1 hk]
    have hpart2 :
        (k : ℝ) * (((k : ℝ) - 1) ^ (k - 3) * (P : ℝ) ^ ((k - 1) * (k - 3))) * ((k : ℝ) - 2) ≤
          (k : ℝ) * ((k : ℝ) - 1) ^ (k - 3) * ((k : ℝ) - 2) * (P : ℝ) ^ d := by
      have hP_le : (P : ℝ) ^ ((k - 1) * (k - 3)) ≤ (P : ℝ) ^ d :=
        pow_le_pow_right₀ hP1 (by rw [mul_comm]; exact exp_bad_le hk)
      have hnonneg : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) ^ (k - 3) * ((k : ℝ) - 2) := by
        have : 0 ≤ (k : ℝ) - 1 := by linarith
        have : 0 ≤ (k : ℝ) - 2 := by linarith
        positivity
      calc (k : ℝ) * (((k : ℝ) - 1) ^ (k - 3) * (P : ℝ) ^ ((k - 1) * (k - 3))) * ((k : ℝ) - 2)
          = ((k : ℝ) * ((k : ℝ) - 1) ^ (k - 3) * ((k : ℝ) - 2)) *
              (P : ℝ) ^ ((k - 1) * (k - 3)) := by ring
        _ ≤ ((k : ℝ) * ((k : ℝ) - 1) ^ (k - 3) * ((k : ℝ) - 2)) * (P : ℝ) ^ d :=
            mul_le_mul_of_nonneg_left hP_le hnonneg
    dsimp only [b]; rw [add_mul, add_mul, hpart1]; linarith
  have htail :
      ∑ t ∈ Finset.Icc 2 (k - 2), b ^ t * a ^ (k - 2 - t) * ((k - 2).choose t : ℝ) ≤
        (∑ t ∈ Finset.Icc 2 (k - 2),
          ((constC k : ℝ) + (k : ℝ)) ^ t * ((k : ℝ) - 1) ^ (k - 2 - t) *
            ((k - 2).choose t : ℝ)) * (P : ℝ) ^ d := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    have hb_le : b ≤ ((constC k : ℝ) + (k : ℝ)) * (P : ℝ) ^ (k - 2) := by
      have := le_mul_of_one_le_right (Nat.cast_nonneg k) (one_le_pow₀ hP1 (n := k - 2))
      dsimp only [b]; linarith
    have hb_pow : b ^ t ≤ ((constC k : ℝ) + (k : ℝ)) ^ t * (P : ℝ) ^ ((k - 2) * t) := by
      calc b ^ t ≤ (((constC k : ℝ) + (k : ℝ)) * (P : ℝ) ^ (k - 2)) ^ t :=
            pow_le_pow_left₀ (by positivity) hb_le t
        _ = ((constC k : ℝ) + (k : ℝ)) ^ t * (P : ℝ) ^ ((k - 2) * t) := by
            rw [mul_pow, ← pow_mul]
    have hexp_t : (k - 2) * t + (k - 1) * (k - 2 - t) ≤ d := by
      have hsub : (k - 1) * (k - 2 - t) + (k - 1) * t = d + 2 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel ht.2, exp_d2 hk]
      have hdiff : (k - 1) * t = (k - 2) * t + t := by
        rw [show k - 1 = (k - 2) + 1 by omega, add_mul, one_mul]
      omega
    have hk1_0 : 0 ≤ (k : ℝ) - 1 := by linarith
    calc b ^ t * a ^ (k - 2 - t) * ((k - 2).choose t : ℝ)
        ≤ (((constC k : ℝ) + (k : ℝ)) ^ t * (P : ℝ) ^ ((k - 2) * t)) *
            a ^ (k - 2 - t) * ((k - 2).choose t : ℝ) := by gcongr
      _ = (((constC k : ℝ) + (k : ℝ)) ^ t * ((k : ℝ) - 1) ^ (k - 2 - t) *
            ((k - 2).choose t : ℝ)) * (P : ℝ) ^ ((k - 2) * t + (k - 1) * (k - 2 - t)) := by
          dsimp only [a]; rw [mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ (((constC k : ℝ) + (k : ℝ)) ^ t * ((k : ℝ) - 1) ^ (k - 2 - t) *
            ((k - 2).choose t : ℝ)) * (P : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hexp_t) (by positivity)
  dsimp only [c5]; linarith

private lemma orderedRep_u_lower_k_ge_four {k : ℕ} (hk : 4 ≤ k) :
    ∃ c10 : ℝ, ∀ (N : ℕ → ℕ) (j : ℕ), 1 ≤ N j →
      (((k : ℝ) - 1) ^ (k - 1) * (N j : ℝ) ^ (k ^ 2 - 3 * k + 2) +
          100 * ((k : ℝ) - 2) * ((k : ℝ) - 1) ^ (k + 2) * (N j : ℝ) ^ (k ^ 2 - 3 * k + 1)) /
          ((k - 1).factorial : ℝ) -
        c10 * (N j : ℝ) ^ (k ^ 2 - 3 * k) ≤
      (Set.orderedRep (blockUnion k N) k (testU k (N j)) : ℝ) := by
  set d := k ^ 2 - 3 * k
  let c10 : ℝ :=
    (((k : ℝ) - 1) * (k : ℝ) * (((k : ℝ) - 1) + (constC k : ℝ)) ^ (k - 2)) /
        ((k - 1).factorial : ℝ) +
      (k : ℝ) * (constC k : ℝ) ^ (k - 1)
  refine ⟨c10, fun N j hP ↦ ?_⟩
  set P := N j
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbase := orderedRep_testU_ge (by omega : 3 ≤ k) (N := N) j (by omega)
  have hkM : k ≤ testM k P := by
    have h1 := le_constC (by omega : 3 ≤ k)
    have h3 : constC k ≤ constC k * P ^ (k - 3) :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    unfold testM; omega
  have hch_ge :
      ((testM k P : ℝ) - (k : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤
        ((testM k P - 1).choose (k - 1) : ℝ) := by
    have h := sub_pow_div_factorial_le_choose (m := testM k P - 1) (r := k - 1) (by omega)
    have heq : ((testM k P - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) = (testM k P : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ testM k P), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    simpa [heq] using h
  set x : ℝ := (testM k P : ℝ)
  have hx_eq : x = ((k : ℝ) - 1) * (P : ℝ) ^ (k - 2) + (constC k : ℝ) * (P : ℝ) ^ (k - 3) := by
    dsimp only [x, testM]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hlin : x ^ (k - 1) - ((k : ℝ) - 1) * (k : ℝ) * x ^ (k - 2) ≤ (x - (k : ℝ)) ^ (k - 1) := by
    have hkM_R : (k : ℝ) ≤ x := by change (k : ℝ) ≤ (testM k P : ℝ); exact_mod_cast hkM
    have h := sub_pow_ge_linear (Nat.cast_nonneg k) hkM_R (k - 2)
    have hm1R : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]; ring
    simpa [show k - 2 + 1 = k - 1 by omega, hm1R] using h
  have hx_pow_ge :
      ((k : ℝ) - 1) ^ (k - 1) * (P : ℝ) ^ (d + 2) +
          100 * ((k : ℝ) - 2) * ((k : ℝ) - 1) ^ (k + 2) * (P : ℝ) ^ (d + 1) ≤
        x ^ (k - 1) := by
    set u : ℝ := (constC k : ℝ) * (P : ℝ) ^ (k - 3)
    set w : ℝ := ((k : ℝ) - 1) * (P : ℝ) ^ (k - 2)
    rw [show x = u + w by rw [hx_eq]; ring, add_pow]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k - 1 + 1) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at ht ⊢
      omega
    have hk1_0 : 0 ≤ (k : ℝ) - 1 := by linarith
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
      (by positivity : 0 ≤ u ^ t * w ^ (k - 1 - t) * ((k - 1).choose t : ℝ))
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsum_ge
    have ht0 : u ^ 0 * w ^ (k - 1 - 0) * ((k - 1).choose 0 : ℝ) =
        ((k : ℝ) - 1) ^ (k - 1) * (P : ℝ) ^ (d + 2) := by
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, w]
      rw [mul_pow, ← pow_mul, mul_comm (k - 2) (k - 1), exp_d2 hk]
    have ht1 : u ^ 1 * w ^ (k - 1 - 1) * ((k - 1).choose 1 : ℝ) =
        100 * ((k : ℝ) - 2) * ((k : ℝ) - 1) ^ (k + 2) * (P : ℝ) ^ (d + 1) := by
      rw [pow_one, show k - 1 - 1 = k - 2 by omega, Nat.choose_one_right,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      dsimp only [u, w]
      rw [constC_cast (by omega : 3 ≤ k), mul_pow, ← pow_mul]
      calc 100 * ((k : ℝ) - 2) * ((k : ℝ) - 1) ^ 3 * (P : ℝ) ^ (k - 3) *
              (((k : ℝ) - 1) ^ (k - 2) * (P : ℝ) ^ ((k - 2) * (k - 2))) * ((k : ℝ) - 1)
          = 100 * ((k : ℝ) - 2) *
              (((k : ℝ) - 1) ^ 3 * ((k : ℝ) - 1) ^ (k - 2) * ((k : ℝ) - 1)) *
              ((P : ℝ) ^ (k - 3) * (P : ℝ) ^ ((k - 2) * (k - 2))) := by ring
        _ = 100 * ((k : ℝ) - 2) * ((k : ℝ) - 1) ^ (k + 2) * (P : ℝ) ^ (d + 1) := by
            rw [← pow_add, ← pow_succ, show 3 + (k - 2) + 1 = k + 2 by omega, ← pow_add,
              exp_d1_sq hk]
    linarith
  have hx_err :
      ((k : ℝ) - 1) * (k : ℝ) * x ^ (k - 2) ≤
        ((k : ℝ) - 1) * (k : ℝ) * (((k : ℝ) - 1) + (constC k : ℝ)) ^ (k - 2) * (P : ℝ) ^ d := by
    have hx_le : x ≤ (((k : ℝ) - 1) + (constC k : ℝ)) * (P : ℝ) ^ (k - 2) := by
      have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (by omega : k - 3 ≤ k - 2))
        (Nat.cast_nonneg (constC k))
      rw [hx_eq]; linarith
    have hk1_0 : 0 ≤ (k : ℝ) - 1 := by linarith
    calc ((k : ℝ) - 1) * (k : ℝ) * x ^ (k - 2)
        ≤ ((k : ℝ) - 1) * (k : ℝ) *
            ((((k : ℝ) - 1) + (constC k : ℝ)) * (P : ℝ) ^ (k - 2)) ^ (k - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hx_le _) (by positivity)
      _ = (((k : ℝ) - 1) * (k : ℝ) * (((k : ℝ) - 1) + (constC k : ℝ)) ^ (k - 2)) *
            (P : ℝ) ^ ((k - 2) * (k - 2)) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (((k : ℝ) - 1) * (k : ℝ) * (((k : ℝ) - 1) + (constC k : ℝ)) ^ (k - 2)) *
            (P : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (exp_sq_le hk)) (by positivity)
  have hbad_le :
      (k : ℝ) * (constC k : ℝ) ^ (k - 1) * (P : ℝ) ^ ((k - 3) * (k - 1)) ≤
        (k : ℝ) * (constC k : ℝ) ^ (k - 1) * (P : ℝ) ^ d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (exp_bad_le hk)) (by positivity)
  have hdiv_ge :
      (((k : ℝ) - 1) ^ (k - 1) * (P : ℝ) ^ (d + 2) +
          100 * ((k : ℝ) - 2) * ((k : ℝ) - 1) ^ (k + 2) * (P : ℝ) ^ (d + 1)) /
          ((k - 1).factorial : ℝ) -
        (((k : ℝ) - 1) * (k : ℝ) * (((k : ℝ) - 1) + (constC k : ℝ)) ^ (k - 2)) /
          ((k - 1).factorial : ℝ) * (P : ℝ) ^ d ≤
        (x - (k : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
    rw [div_mul_eq_mul_div, ← sub_div]
    exact (div_le_div_iff_of_pos_right hfac_pos).mpr (by linarith)
  dsimp only [c10]; rw [add_mul]; linarith

private lemma mid_terms_upper_k_ge_four {k : ℕ} (hk : 4 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∃ c8 : ℝ, ∀ j : ℕ,
      let A := blockUnion k (seqN k hf)
      let P := seqN k hf j
      let v := testV k P
      ((∑ i ∈ Finset.Icc 1 (k - 2),
          (k.choose i : ℤ) * (-1 : ℤ) ^ i *
            ∑ m ∈ Finset.range (v + 1),
              (((m + k - i - 2).choose (k - i - 2) : ℤ) *
                (Set.orderedRep A i (v - m) : ℤ))) +
        (-1 : ℤ) ^ (k - 1) * (k : ℤ) * (Set.orderedRep A (k - 1) v : ℤ) : ℝ) ≤
        (2 * (k : ℝ) ^ k / ((k - 3).factorial : ℝ)) * (P : ℝ) ^ (k ^ 2 - 3 * k + 1) +
          c8 * (P : ℝ) ^ (k ^ 2 - 3 * k) := by
  set d := k ^ 2 - 3 * k
  let c8 : ℝ :=
    (∑ i ∈ Finset.Icc 3 (k - 2),
      (k.choose i : ℝ) * (2 * (k : ℝ)) ^ (i - 1) * (k : ℝ) ^ (k - i - 1)) +
      (k : ℝ) * (2 * (k : ℝ)) ^ (k - 2)
  refine ⟨c8, fun j ↦ ?_⟩
  dsimp only
  set N := seqN k hf
  set A := blockUnion k N
  set P := N j
  set v := testV k P
  have hP_ge : 100 * k ^ 4 ≤ P := seqN_ge_base (by omega : 3 ≤ k) hf j
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by
    have : 1 ≤ P := by have := Nat.one_le_pow 4 k (by omega); omega
    exact_mod_cast this
  have hAv : A.natCount v ≤ 2 * k * P ^ (k - 2) :=
    (blockUnion_natCount_le_two_mul (by omega : 3 ≤ k) hf
      (testV_lt_seqN_succ (by omega : 3 ≤ k) hf j)).trans (Nat.mul_le_mul_right _ (by omega))
  have hrep_le : ∀ {i m : ℕ}, 1 ≤ i → m ≤ v →
      Set.orderedRep A i (v - m) ≤ (2 * k * P ^ (k - 2)) ^ (i - 1) := by
    intro i m hi _
    have h1 : Set.orderedRep A i (v - m) ≤ A.natCount (v - m) ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      exact Set.orderedRep_succ_le_natCount_pow A (i - 1) (v - m)
    exact h1.trans (Nat.pow_le_pow_left ((Set.natCount_mono A (Nat.sub_le v m)).trans hAv) _)
  have hv_bound : v + k - 3 ≤ k * P ^ (k - 1) := by
    have hlt := testU_add_k_lt (by omega : 3 ≤ k) hP_ge
    have hv_le : v ≤ testU k P + 1 := by dsimp only [v, testV]; split_ifs <;> omega
    omega
  have hi1_le :
      ((k.choose 1 : ℝ) * (-1 : ℝ) ^ 1 *
        ∑ m ∈ Finset.range (v + 1),
          ((m + k - 1 - 2).choose (k - 1 - 2) : ℝ) * (Set.orderedRep A 1 (v - m) : ℝ)) ≤ 0 := by
    have hsum : (0 : ℝ) ≤ ∑ m ∈ Finset.range (v + 1),
        ((m + k - 1 - 2).choose (k - 1 - 2) : ℝ) * (Set.orderedRep A 1 (v - m) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hk0 : (0 : ℝ) ≤ (k.choose 1 : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hi2_le :
      ((k.choose 2 : ℝ) * (-1 : ℝ) ^ 2 *
        ∑ m ∈ Finset.range (v + 1),
          ((m + k - 2 - 2).choose (k - 2 - 2) : ℝ) * (Set.orderedRep A 2 (v - m) : ℝ)) ≤
        (2 * (k : ℝ) ^ k / ((k - 3).factorial : ℝ)) * (P : ℝ) ^ (d + 1) := by
    have hinner := sum_choose_mul_orderedRep_le (A := A) (k := k) (i := 2) (v := v) (by omega)
      (fun m hm ↦ by simpa using hrep_le (i := 2) (by omega) hm)
    have hcast_inner :
        ∑ m ∈ Finset.range (v + 1),
            ((m + k - 2 - 2).choose (k - 2 - 2) : ℝ) * (Set.orderedRep A 2 (v - m) : ℝ) ≤
          ((v + k - 3).choose (k - 3) : ℝ) * (2 * (k : ℝ) * (P : ℝ) ^ (k - 2)) := by
      have h1 : v + k - 2 - 1 = v + k - 3 := by omega
      have h2 : k - 2 - 1 = k - 3 := by omega
      rw [h1, h2] at hinner
      exact_mod_cast hinner
    have hch_v : ((v + k - 3).choose (k - 3) : ℝ) ≤
        ((k : ℝ) * (P : ℝ) ^ (k - 1)) ^ (k - 3) / ((k - 3).factorial : ℝ) := by
      have hfac : (0 : ℝ) < ((k - 3).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      exact (choose_le_pow_div_factorial _ _).trans ((div_le_div_iff_of_pos_right hfac).mpr
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hv_bound) _))
    have hch2_real : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast choose_le_pow_nat k 2
    simp only [even_two, Even.neg_one_pow, mul_one]
    calc (k.choose 2 : ℝ) *
            ∑ m ∈ Finset.range (v + 1),
              ((m + k - 2 - 2).choose (k - 2 - 2) : ℝ) * (Set.orderedRep A 2 (v - m) : ℝ)
        ≤ (k : ℝ) ^ 2 * (((v + k - 3).choose (k - 3) : ℝ) *
            (2 * (k : ℝ) * (P : ℝ) ^ (k - 2))) := by gcongr
      _ ≤ (k : ℝ) ^ 2 * ((((k : ℝ) * (P : ℝ) ^ (k - 1)) ^ (k - 3) / ((k - 3).factorial : ℝ)) *
            (2 * (k : ℝ) * (P : ℝ) ^ (k - 2))) := by gcongr
      _ = (2 * ((k : ℝ) ^ 2 * (k : ℝ) ^ (k - 3) * (k : ℝ)) / ((k - 3).factorial : ℝ)) *
            ((P : ℝ) ^ (k - 2) * (P : ℝ) ^ ((k - 1) * (k - 3))) := by
          rw [mul_pow, ← pow_mul]; ring
      _ = (2 * (k : ℝ) ^ k / ((k - 3).factorial : ℝ)) * (P : ℝ) ^ (d + 1) := by
          rw [← pow_add, ← pow_succ, show 2 + (k - 3) + 1 = k by omega, ← pow_add, exp_d1 hk]
  have hi_rest_le :
      (∑ i ∈ Finset.Icc 3 (k - 2),
        (k.choose i : ℝ) * (-1 : ℝ) ^ i *
          ∑ m ∈ Finset.range (v + 1),
            ((m + k - i - 2).choose (k - i - 2) : ℝ) * (Set.orderedRep A i (v - m) : ℝ)) ≤
        (∑ i ∈ Finset.Icc 3 (k - 2),
          (k.choose i : ℝ) * (2 * (k : ℝ)) ^ (i - 1) * (k : ℝ) ^ (k - i - 1)) * (P : ℝ) ^ d := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hsign : (-1 : ℝ) ^ i ≤ 1 := by
      rcases Nat.even_or_odd i with h | h
      · rw [h.neg_one_pow]
      · rw [h.neg_one_pow]; norm_num
    have hinner := sum_choose_mul_orderedRep_le (A := A) (k := k) (i := i) (v := v) (by omega)
      (fun m hm ↦ hrep_le (by omega) hm)
    have hch_i : (v + k - i - 1).choose (k - i - 1) ≤ (k * P ^ (k - 1)) ^ (k - i - 1) :=
      (choose_le_pow_nat _ _).trans (Nat.pow_le_pow_left (by omega) _)
    have hcast_i :
        ∑ m ∈ Finset.range (v + 1),
            ((m + k - i - 2).choose (k - i - 2) : ℝ) * (Set.orderedRep A i (v - m) : ℝ) ≤
          ((k : ℝ) * (P : ℝ) ^ (k - 1)) ^ (k - i - 1) *
            (2 * (k : ℝ) * (P : ℝ) ^ (k - 2)) ^ (i - 1) := by
      exact_mod_cast hinner.trans (Nat.mul_le_mul_right _ hch_i)
    have hexp_i : (k - 1) * (k - i - 1) + (k - 2) * (i - 1) ≤ d := by
      have h1 : (k - 1) * (k - i - 1) + (k - 1) * (i - 1) = d + 2 := by
        rw [← Nat.mul_add, show k - i - 1 + (i - 1) = k - 2 by omega, exp_d2 hk]
      have h2 : (k - 1) * (i - 1) = (k - 2) * (i - 1) + (i - 1) := by
        rw [show k - 1 = (k - 2) + 1 by omega, add_mul, one_mul]
      omega
    have hsum_0 : 0 ≤ ∑ m ∈ Finset.range (v + 1),
        ((m + k - i - 2).choose (k - i - 2) : ℝ) * (Set.orderedRep A i (v - m) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    calc (k.choose i : ℝ) * (-1 : ℝ) ^ i *
            ∑ m ∈ Finset.range (v + 1),
              ((m + k - i - 2).choose (k - i - 2) : ℝ) * (Set.orderedRep A i (v - m) : ℝ)
        ≤ (k.choose i : ℝ) * 1 *
            ∑ m ∈ Finset.range (v + 1),
              ((m + k - i - 2).choose (k - i - 2) : ℝ) * (Set.orderedRep A i (v - m) : ℝ) := by
          gcongr
      _ ≤ (k.choose i : ℝ) * (((k : ℝ) * (P : ℝ) ^ (k - 1)) ^ (k - i - 1) *
            (2 * (k : ℝ) * (P : ℝ) ^ (k - 2)) ^ (i - 1)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hcast_i (Nat.cast_nonneg _)
      _ = ((k.choose i : ℝ) * (2 * (k : ℝ)) ^ (i - 1) * (k : ℝ) ^ (k - i - 1)) *
            (P : ℝ) ^ ((k - 1) * (k - i - 1) + (k - 2) * (i - 1)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
      _ ≤ ((k.choose i : ℝ) * (2 * (k : ℝ)) ^ (i - 1) * (k : ℝ) ^ (k - i - 1)) * (P : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hexp_i) (by positivity)
  have hkm1_le :
      ((-1 : ℝ) ^ (k - 1) * (k : ℝ) * (Set.orderedRep A (k - 1) v : ℝ)) ≤
        (k : ℝ) * (2 * (k : ℝ)) ^ (k - 2) * (P : ℝ) ^ d := by
    have hsign : (-1 : ℝ) ^ (k - 1) ≤ 1 := by
      rcases Nat.even_or_odd (k - 1) with h | h
      · rw [h.neg_one_pow]
      · rw [h.neg_one_pow]; norm_num
    have hrep : Set.orderedRep A (k - 1) v ≤ (2 * k * P ^ (k - 2)) ^ (k - 2) := by
      simpa [show k - 1 - 1 = k - 2 by omega] using hrep_le (i := k - 1) (m := 0) (by omega)
        (Nat.zero_le v)
    have hrep_real : (Set.orderedRep A (k - 1) v : ℝ) ≤
        (2 * (k : ℝ)) ^ (k - 2) * (P : ℝ) ^ ((k - 2) * (k - 2)) := by
      have hcast : (Set.orderedRep A (k - 1) v : ℝ) ≤
          (2 * (k : ℝ) * (P : ℝ) ^ (k - 2)) ^ (k - 2) := by exact_mod_cast hrep
      rw [mul_pow, ← pow_mul] at hcast; exact hcast
    calc (-1 : ℝ) ^ (k - 1) * (k : ℝ) * (Set.orderedRep A (k - 1) v : ℝ)
        ≤ 1 * (k : ℝ) * (Set.orderedRep A (k - 1) v : ℝ) := by gcongr
      _ ≤ (k : ℝ) * ((2 * (k : ℝ)) ^ (k - 2) * (P : ℝ) ^ ((k - 2) * (k - 2))) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hrep_real (Nat.cast_nonneg k)
      _ = ((k : ℝ) * (2 * (k : ℝ)) ^ (k - 2)) * (P : ℝ) ^ ((k - 2) * (k - 2)) := by ring
      _ ≤ ((k : ℝ) * (2 * (k : ℝ)) ^ (k - 2)) * (P : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (exp_sq_le hk)) (by positivity)
  have hsplit : Finset.Icc 1 (k - 2) = insert 1 (insert 2 (Finset.Icc 3 (k - 2))) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit]
  push_cast
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  dsimp only [c8]; rw [add_mul]; linarith

private lemma diff_lt_zero_eventually_k_ge_four {k : ℕ} (hk : 4 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∃ J : ℕ, ∀ j ≥ J,
      Set.orderedRep (blockUnion k (seqN k hf))ᶜ k (testV k (seqN k hf j)) <
        Set.orderedRep (blockUnion k (seqN k hf))ᶜ k (testV k (seqN k hf j) - 1) := by
  set d := k ^ 2 - 3 * k
  obtain ⟨c5, hc5⟩ := choose_v_upper_k_ge_four hk
  obtain ⟨c10, hc10⟩ := orderedRep_u_lower_k_ge_four hk
  obtain ⟨c8, hc8⟩ := mid_terms_upper_k_ge_four hk hf
  have hfac3_pos : (0 : ℝ) < ((k - 3).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hkm2_ne : (k : ℝ) - 2 ≠ 0 := by linarith
  have hfac2_eq : ((k - 2).factorial : ℝ) = ((k : ℝ) - 2) * ((k - 3).factorial : ℝ) := by
    have hnat : (k - 2).factorial = (k - 2) * (k - 3).factorial := by
      conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega, Nat.factorial_succ]
      rw [show k - 3 + 1 = k - 2 by omega]
    rw [hnat, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
  have hfac1_eq :
      ((k - 1).factorial : ℝ) = ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k - 3).factorial : ℝ) := by
    have hnat : (k - 1).factorial = (k - 1) * (k - 2).factorial := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ]
      rw [show k - 2 + 1 = k - 1 by omega]
    rw [hnat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, hfac2_eq]; ring
  set α : ℝ := (100 * ((k : ℝ) - 1) ^ k - 2 * (k : ℝ) ^ k) / ((k - 3).factorial : ℝ)
  have hα_pos : 0 < α :=
    div_pos (sub_pos.mpr (two_mul_pow_lt_hundred_mul_pred_pow hk)) hfac3_pos
  set Cerr : ℝ := c5 / ((k - 2).factorial : ℝ) + c8 + c10
  refine ⟨Nat.ceil (Cerr / α) + 1, fun j hj ↦ ?_⟩
  set N := seqN k hf
  set A := blockUnion k N
  set P := N j
  set v := testV k P
  have hP_pos : 0 < P := seqN_pos (by omega : 3 ≤ k) hf j
  have hv_pos : 1 ≤ v := by
    have : 1 ≤ (k - 1) * P ^ (k - 1) := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hP_pos)
    dsimp only [v, testV, testU]; split_ifs <;> omega
  have hL21 := lemma_2_1 A (k := k) (n := v) (by omega) hv_pos
  rw [parity_last_term (blockUnion_even k (seqN_even k hf)) (by omega : 3 ≤ k)
    (seqN_even k hf j) hP_pos] at hL21
  have hL21_real :
      (Set.orderedRep Aᶜ k v : ℝ) - (Set.orderedRep Aᶜ k (v - 1) : ℝ) =
        (((v + k - 2).choose (k - 2) : ℕ) : ℝ) +
          ((∑ i ∈ Finset.Icc 1 (k - 2),
              (k.choose i : ℤ) * (-1 : ℤ) ^ i *
                ∑ m ∈ Finset.range (v + 1),
                  (((m + k - i - 2).choose (k - i - 2) : ℤ) *
                    (Set.orderedRep A i (v - m) : ℤ))) +
            (-1 : ℤ) ^ (k - 1) * (k : ℤ) * (Set.orderedRep A (k - 1) v : ℤ) : ℝ) -
          (Set.orderedRep A k (testU k P) : ℝ) := by
    have hcast := congrArg (Int.cast (R := ℝ)) hL21
    push_cast at hcast ⊢
    linarith
  have h1 := hc5 P hP_pos
  have h2 := hc8 j
  dsimp only at h2
  have h3 := hc10 N j hP_pos
  have hcancel_d2 :
      ((k : ℝ) - 1) ^ (k - 2) / ((k - 2).factorial : ℝ) -
        ((k : ℝ) - 1) ^ (k - 1) / ((k - 1).factorial : ℝ) = 0 := by
    rw [show ((k : ℝ) - 1) ^ (k - 1) = ((k : ℝ) - 1) * ((k : ℝ) - 1) ^ (k - 2) by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ'], hfac2_eq, hfac1_eq]
    field_simp [hkm1_ne, hkm2_ne, hfac3_pos.ne']; ring
  have hcoeff_d1 :
      100 * ((k : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ k / ((k - 2).factorial : ℝ) +
          2 * (k : ℝ) ^ k / ((k - 3).factorial : ℝ) -
        100 * ((k : ℝ) - 2) * ((k : ℝ) - 1) ^ (k + 2) / ((k - 1).factorial : ℝ) = -α := by
    dsimp only [α]
    rw [show ((k : ℝ) - 1) ^ (k + 2) = ((k : ℝ) - 1) * ((k : ℝ) - 1) * ((k : ℝ) - 1) ^ k by
      rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]; ring, hfac2_eq, hfac1_eq]
    field_simp [hkm1_ne, hkm2_ne, hfac3_pos.ne']; ring
  have hcomb :
      (Set.orderedRep Aᶜ k v : ℝ) - (Set.orderedRep Aᶜ k (v - 1) : ℝ) ≤
        -α * (P : ℝ) ^ (d + 1) + Cerr * (P : ℝ) ^ d := by
    have hrew :
        (((k : ℝ) - 1) ^ (k - 2) * (P : ℝ) ^ (d + 2) +
            100 * ((k : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ k * (P : ℝ) ^ (d + 1) +
            c5 * (P : ℝ) ^ d) / ((k - 2).factorial : ℝ) +
          ((2 * (k : ℝ) ^ k / ((k - 3).factorial : ℝ)) * (P : ℝ) ^ (d + 1) +
            c8 * (P : ℝ) ^ d) -
          ((((k : ℝ) - 1) ^ (k - 1) * (P : ℝ) ^ (d + 2) +
              100 * ((k : ℝ) - 2) * ((k : ℝ) - 1) ^ (k + 2) * (P : ℝ) ^ (d + 1)) /
            ((k - 1).factorial : ℝ) - c10 * (P : ℝ) ^ d) =
          (((k : ℝ) - 1) ^ (k - 2) / ((k - 2).factorial : ℝ) -
              ((k : ℝ) - 1) ^ (k - 1) / ((k - 1).factorial : ℝ)) * (P : ℝ) ^ (d + 2) +
            (100 * ((k : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ k / ((k - 2).factorial : ℝ) +
              2 * (k : ℝ) ^ k / ((k - 3).factorial : ℝ) -
              100 * ((k : ℝ) - 2) * ((k : ℝ) - 1) ^ (k + 2) / ((k - 1).factorial : ℝ)) *
              (P : ℝ) ^ (d + 1) + Cerr * (P : ℝ) ^ d := by
      dsimp only [Cerr]; ring
    rw [hcancel_d2, hcoeff_d1, zero_mul, zero_add] at hrew
    rw [hL21_real, ← hrew]
    exact sub_le_sub (add_le_add h1 h2) h3
  have hP_large : Cerr < α * (P : ℝ) := by
    have hj_le_P : (j : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (seqN_strictMono (by omega : 3 ≤ k) hf).id_le j
    have hceil : Cerr / α < (j : ℝ) := by
      have h1 : Cerr / α ≤ (Nat.ceil (Cerr / α) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Cerr / α) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hlt := (div_lt_iff₀ hα_pos).mp (lt_of_lt_of_le hceil hj_le_P)
    linarith
  have hneg : -α * (P : ℝ) ^ (d + 1) + Cerr * (P : ℝ) ^ d < 0 := by
    rw [show -α * (P : ℝ) ^ (d + 1) + Cerr * (P : ℝ) ^ d = (P : ℝ) ^ d * (Cerr - α * (P : ℝ)) by
      rw [pow_succ]; ring]
    exact mul_neg_of_pos_of_neg (pow_pos (Nat.cast_pos.mpr hP_pos) d) (sub_neg.mpr hP_large)
  have hlt_real : (Set.orderedRep Aᶜ k v : ℝ) < (Set.orderedRep Aᶜ k (v - 1) : ℝ) := by linarith
  exact_mod_cast hlt_real

/-! ### Main Theorem -/

/-- For every `k ≥ 3` and every function `f : ℕ → ℝ` tending to `+∞`, there exists a set
`A ⊆ ℕ` whose counting function eventually satisfies
`A.natCount n < (k - 1) ^ (1 / (k - 1)) * n ^ ((k - 2) / (k - 1)) + f n`, while the
`k`-fold ordered representation function of `Aᶜ` drops strictly at infinitely many `n ≥ 1`. -/
theorem theorem_1_4 {k : ℕ} (hk : 3 ≤ k) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∃ A : Set ℕ,
      (∀ᶠ n : ℕ in Filter.atTop,
        (A.natCount n : ℝ) <
          ((k : ℝ) - 1) ^ (1 / ((k : ℝ) - 1)) *
            (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) + f n) ∧
      Set.Infinite {n : ℕ | 1 ≤ n ∧ Set.orderedRep Aᶜ k n < Set.orderedRep Aᶜ k (n - 1)} := by
  refine ⟨blockUnion k (seqN k hf), blockUnion_natCount_eventually_lt hk hf, ?_⟩
  have hdrop : ∃ J : ℕ, ∀ j ≥ J,
      Set.orderedRep (blockUnion k (seqN k hf))ᶜ k (testV k (seqN k hf j)) <
        Set.orderedRep (blockUnion k (seqN k hf))ᶜ k (testV k (seqN k hf j) - 1) := by
    by_cases hk3 : k = 3
    · subst hk3; exact ⟨0, fun j _ ↦ diff_lt_zero_k_eq_three hf j⟩
    · exact diff_lt_zero_eventually_k_ge_four (by omega) hf
  obtain ⟨J, hJ⟩ := hdrop
  refine Set.infinite_of_injective_forall_mem
    (f := fun j ↦ testV k (seqN k hf (j + J))) ?_ ?_
  · intro j₁ j₂ heq
    have := (testV_strictMono hk hf).injective heq
    omega
  · intro j
    refine ⟨?_, hJ (j + J) (Nat.le_add_left J j)⟩
    have : 1 ≤ (k - 1) * seqN k hf (j + J) ^ (k - 1) :=
      Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (seqN_pos hk hf (j + J)))
    dsimp only [testV, testU]; split_ifs <;> omega

end Papers.arxiv_2303_01314
