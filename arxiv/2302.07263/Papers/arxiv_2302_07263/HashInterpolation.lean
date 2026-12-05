module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naren Sarayu Manoj, Nathan Srebro,
   "Interpolation Learning With Minimum Description Length", arXiv:2302.07263 (v1),
   https://arxiv.org/abs/2302.07263v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2302_07263.InfoTheoryBounds
public import Papers.arxiv_2302_07263.LearningSetup
public import Papers.arxiv_2302_07263.OracleLanguage

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Integral
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FinCases

/-!
# Short Interpolating Programs via Seeded Hash Families and MDL Length Bounds

Formalizes seeded binary hash families, the computable
lexicographic hash evaluator `genHashEval`, sample-wise and
quenched expected MDL description length bounds, and the
disambiguation prefix-length tightness lower bound (`paper_interpolation.tex:166`) for Manoj and
Srebro (`arXiv:2302.07263v1`).

## Main declarations

- `hashSeedLen`, `le_hashSeedLen`, `hash_table_exists_of_le`, `hash_table_exists`: seeded binary
  hash family existence.
- `genHashEval`, `primrec_genHashEval`, `computable_genHashEval`, `C_short`,
  `short_hash_table_refined`, `short_hash_table`, `short_hash_table_padZeros`: computable
  lexicographic hash program and description-length bounds.
- `C_mdl`, `mdlLength_le_of_sampleConsistent`, `interpolates_mdlProgram_of_sampleConsistent`,
  `isInterpolatingRule_mdlProgram`, `integrable_mdlLength`, `expected_mdlLength_le`,
  `expected_mdlLength_le_ciInf`: deterministic and quenched expected MDL length bounds.
- `exists_pair_no_short_interpolator`: tightness of disambiguation prefix length dependence.

## Source correspondence
`paper_interpolation.tex` (,
, , ,
`arXiv:2302.07263v1`).

## Formalization Notes
* `paper_interpolation.tex` (, lines 33–47 and 105–112 of
  `arXiv:2302.07263v1`): in a prefix-free universal programming language over infinite bit-streams,
  self-delimiting encodings of integer headers and the variable-length seed contribute an extra
  `log₂ r + O(log log m + log log b + 1)` bits and specifying the prefix length `b` adds a second
  `log₂ b` term; all overheads are absorbed by `O(log₂ m + log₂ b + 1)` in
  .
-/

public section

namespace Papers.arxiv_2302_07263

open Computability InformationTheory MeasureTheory ProbabilityTheory Real Set

/-! ### 1. Seeded hash family existence -/

section HashTableExists

/-- Prescribed seed length `⌈m * H(k / m) + log₂ m + log₂ b + 1⌉₊` for
. -/
noncomputable def hashSeedLen (m k b : ℕ) : ℕ :=
  ⌈(m : ℝ) * binEntropyBits ((k : ℝ) / m) + Real.logb 2 m + Real.logb 2 b + 1⌉₊

lemma hashSeedLen_def (m k b : ℕ) : hashSeedLen m k b =
    ⌈(m : ℝ) * binEntropyBits ((k : ℝ) / m) + Real.logb 2 m + Real.logb 2 b + 1⌉₊ := by rfl

/-- `hashSeedLen m k b` dominates the real threshold of . -/
lemma le_hashSeedLen (m k b : ℕ) :
    (m : ℝ) * binEntropyBits ((k : ℝ) / m) + Real.logb 2 m + Real.logb 2 b + 1 ≤
      (hashSeedLen m k b : ℝ) := Nat.le_ceil _

private lemma logb_two_natCast_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)

private lemma mul_binEntropyBits_div_nonneg {m k : ℕ} (hk : k ≤ m) :
    0 ≤ (m : ℝ) * binEntropyBits ((k : ℝ) / m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  exact mul_nonneg (by positivity) (binEntropyBits_nonneg (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)))

private lemma choose_le_pow : ∀ n m : ℕ, n.choose m ≤ n ^ m
  | 0, 0 | 0, _ + 1 | _ + 1, 0 => by simp
  | n + 1, m + 1 => by
    calc (n + 1).choose (m + 1) = n.choose m + n.choose (m + 1) := Nat.choose_succ_succ n m
      _ ≤ n ^ m + n ^ (m + 1) := Nat.add_le_add (choose_le_pow n m) (choose_le_pow n (m + 1))
      _ ≤ (n + 1) ^ m * (n + 1) := by
        rw [show n ^ m + n ^ (m + 1) = n ^ m * (n + 1) by rw [Nat.pow_succ]; ring]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) m)
      _ = (n + 1) ^ (m + 1) := (Nat.pow_succ (n + 1) m).symm

private lemma choose_lt_two_pow {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) : m.choose k < 2 ^ m := by
  have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (m + 1) := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hi']; exact Finset.mem_range.mpr (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ m.choose i) hsub
  rw [Finset.sum_pair hk0.ne, Nat.choose_zero_right, Nat.sum_range_choose] at hsum; omega

private lemma bernoulli_pow_eq_rpow_binEntropyBits {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    ((k : ℝ) / m) ^ k * (1 - (k : ℝ) / m) ^ (m - k) =
      (2 : ℝ) ^ (-(m : ℝ) * binEntropyBits ((k : ℝ) / m)) := by
  set α : ℝ := (k : ℝ) / m
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hk0 hkm.le)
  have hα0 : 0 < α := by positivity
  have h1α : 0 < 1 - α := by rw [sub_pos, div_lt_one hm]; exact_mod_cast hkm
  have hmk : ((m - k : ℕ) : ℝ) = (m : ℝ) * (1 - α) := by
    rw [Nat.cast_sub hkm.le]; dsimp [α]; field_simp [hm.ne']
  have hk_eq : (k : ℝ) = (m : ℝ) * α := by dsimp [α]; field_simp [hm.ne']
  rw [← Real.rpow_natCast α k, ← Real.rpow_natCast (1 - α) (m - k), Real.rpow_def_of_pos hα0,
    Real.rpow_def_of_pos h1α, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1; have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hmk, hk_eq, binEntropyBits_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_def]
  field_simp [hm.ne', hlog2]; ring

private lemma sum_ite_forall_prod {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (P : α → β → Prop) [DecidableRel P] [DecidablePred fun g : α → β ↦ ∀ a, P a (g a)]
    (f : α → β → ℝ) :
    (∑ g : α → β, if ∀ a, P a (g a) then ∏ a, f a (g a) else 0) =
      ∏ a : α, ∑ b : β, if P a b then f a b else 0 := by
  rw [Fintype.prod_sum (fun a b ↦ if P a b then f a b else 0)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg : ∀ a, P a (g a)
  · rw [ite_eq_left hg]; exact Finset.prod_congr rfl fun a _ ↦ (ite_eq_left (hg a)).symm
  · rw [ite_eq_right hg]; push Not at hg; rcases hg with ⟨a₀, ha₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ a₀) (ite_eq_right ha₀)).symm

private lemma row_weight_sum_one (b : ℕ) (α : ℝ) :
    ∑ H : (Fin b → Bool) → Bool, (∏ x : Fin b → Bool, cond (H x) α (1 - α)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin b → Bool) (β : Bool) ↦ cond β α (1 - α))]
  convert Finset.prod_const_one with x; rw [Fintype.sum_bool]; simp

private lemma row_weight_sum_interp {b m k : ℕ} (α : ℝ) {A B : Finset (Fin b → Bool)}
    (hBA : B ⊆ A) (hA : A.card = m) (hB : B.card = k) :
    (∑ H : (Fin b → Bool) → Bool,
      if ∀ x ∈ A, H x = decide (x ∈ B) then ∏ x : Fin b → Bool, cond (H x) α (1 - α) else 0) =
      α ^ k * (1 - α) ^ (m - k) := by
  classical
  rw [sum_ite_forall_prod (fun x β ↦ x ∈ A → β = decide (x ∈ B)) (fun _ β ↦ cond β α (1 - α))]
  have hterm : ∀ x : Fin b → Bool,
      (∑ β : Bool, if x ∈ A → β = decide (x ∈ B) then cond β α (1 - α) else 0) =
        if x ∈ A then (if x ∈ B then α else 1 - α) else 1 := fun x ↦ by
    rw [Fintype.sum_bool]; by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  simp_rw [hterm]; rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
  have hcompl : ∏ x ∈ Finset.univ.filter (fun x ↦ ¬x ∈ A),
      (if x ∈ A then (if x ∈ B then α else 1 - α) else 1) = 1 :=
    Finset.prod_eq_one fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2
  rw [hcompl, mul_one, show Finset.univ.filter (· ∈ A) = A by ext x; simp,
    show ∏ x ∈ A, (if x ∈ A then (if x ∈ B then α else 1 - α) else 1) =
      ∏ x ∈ A, (if x ∈ B then α else 1 - α) from Finset.prod_congr rfl fun x hx ↦ ite_eq_left hx,
    ← Finset.prod_filter_mul_prod_filter_not A (· ∈ B),
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 hBA), Finset.filter_notMem_eq_sdiff,
    Finset.prod_congr rfl (fun x hx ↦ ite_eq_left hx : ∀ x ∈ B, (if x ∈ B then α else 1 - α) = α),
    Finset.prod_congr rfl (fun x hx ↦ ite_eq_right (Finset.mem_sdiff.mp hx).2 :
      ∀ x ∈ A \ B, (if x ∈ B then α else 1 - α) = 1 - α),
    Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.2 hBA, hA, hB]

private lemma bad_pairs_weight_lt_one {m b k r : ℕ} (hk_pos : 0 < k) (hkm : k < m)
    (hb_pos : 0 < b)
    (hr : (m : ℝ) * binEntropyBits ((k : ℝ) / m) + Real.logb 2 m + Real.logb 2 b + 1 ≤ r) :
    (((2 ^ b).choose m * m.choose k : ℕ) : ℝ) *
      (1 - ((k : ℝ) / m) ^ k * (1 - (k : ℝ) / m) ^ (m - k)) ^ (2 ^ r) < 1 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hk_pos hkm.le)
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  set α : ℝ := (k : ℝ) / m
  set p : ℝ := α ^ k * (1 - α) ^ (m - k)
  have hα0 : 0 < α := by positivity
  have h1α : 0 < 1 - α := by dsimp [α]; rw [sub_pos, div_lt_one hmR]; exact_mod_cast hkm
  have hp_lt_one : p < 1 := by
    dsimp [p]; nlinarith [pow_lt_one₀ hα0.le (by linarith) hk_pos.ne',
      pow_le_one₀ h1α.le (by linarith : 1 - α ≤ 1) (n := m - k), pow_pos h1α (m - k)]
  have hcount_nat : (2 ^ b).choose m * m.choose k < 2 ^ (2 * m * b) := by
    have h1 : (2 ^ b).choose m ≤ 2 ^ (m * b) :=
      (choose_le_pow (2 ^ b) m).trans_eq (by rw [← Nat.pow_mul, mul_comm])
    have h2 : m.choose k < 2 ^ m := choose_lt_two_pow hk_pos hkm
    have h3 : (2 ^ b).choose m * m.choose k < 2 ^ (m * b) * 2 ^ m := by
      rcases Nat.eq_zero_or_pos ((2 ^ b).choose m) with h0 | hpos
      · rw [h0, zero_mul]; positivity
      · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h2 hpos) (Nat.mul_le_mul_right _ h1)
    rw [← Nat.pow_add] at h3; exact h3.trans_le (Nat.pow_le_pow_right (by omega) (by nlinarith))
  have h2pow_le_exp : (2 : ℝ) ^ (2 * m * b) ≤ Real.exp (2 * (m : ℝ) * b) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * m * b), Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_; push_cast
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      show (0 : ℝ) ≤ 2 * (m : ℝ) * b by positivity]
  have hp2r : 2 * (m : ℝ) * b ≤ p * (2 : ℝ) ^ r := by
    rw [show p = (2 : ℝ) ^ (-(m : ℝ) * binEntropyBits α) from
      bernoulli_pow_eq_rpow_binEntropyBits hk_pos hkm,
      ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_add (by norm_num)]
    calc 2 * (m : ℝ) * b = (2 : ℝ) ^ (Real.logb 2 m + Real.logb 2 b + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hmR,
            Real.rpow_logb (by norm_num) (by norm_num) hbR, Real.rpow_one]; ring
      _ ≤ (2 : ℝ) ^ (-(m : ℝ) * binEntropyBits α + (r : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [α]; linarith)
  have h1p_pos : 0 < (1 - p) ^ (2 ^ r) := pow_pos (by linarith) _
  have h1p_le_exp : (1 - p) ^ (2 ^ r) ≤ Real.exp (-(2 * (m : ℝ) * b)) := by
    calc (1 - p) ^ (2 ^ r) ≤ (Real.exp (-p)) ^ (2 ^ r) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) (2 ^ r)
      _ = Real.exp (-p * ((2 ^ r : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(2 * (m : ℝ) * b)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat]; exact Real.exp_le_exp.mpr (by linarith)
  calc (((2 ^ b).choose m * m.choose k : ℕ) : ℝ) * (1 - p) ^ (2 ^ r)
      < (2 : ℝ) ^ (2 * m * b) * (1 - p) ^ (2 ^ r) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hcount_nat) h1p_pos
    _ ≤ Real.exp (2 * (m : ℝ) * b) * Real.exp (-(2 * (m : ℝ) * b)) :=
        mul_le_mul h2pow_le_exp h1p_le_exp h1p_pos.le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Probabilistic-method existence of a seeded hash table for any `r` above the real threshold
(, `paper_interpolation.tex:66-100`). -/
theorem hash_table_exists_of_le (m b k r : ℕ) (hk : k ≤ m)
    (hr : (m : ℝ) * binEntropyBits ((k : ℝ) / m) + Real.logb 2 m + Real.logb 2 b + 1 ≤ r) :
    ∃ hashFn : (Fin r → Bool) × (Fin b → Bool) → Bool,
      ∀ (x : Fin m → (Fin b → Bool)) (y : Fin m → Bool),
        Function.Injective x → (Finset.univ.filter (fun i : Fin m ↦ y i = true)).card = k →
        ∃ seed : Fin r → Bool, ∀ i : Fin m, hashFn (seed, x i) = y i := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨fun _ ↦ false, fun _ y _ hy ↦ ⟨fun _ ↦ false, fun i ↦ ?_⟩⟩
    have hnot : i ∉ Finset.univ.filter (fun j : Fin m ↦ y j = true) := by
      rw [Finset.card_eq_zero.mp hy]; simp
    simpa using hnot
  rcases hk.eq_or_lt with rfl | hkm
  · refine ⟨fun _ ↦ true, fun _ y _ hy ↦ ⟨fun _ ↦ false, fun i ↦ ?_⟩⟩
    have hfull : Finset.univ.filter (fun j : Fin k ↦ y j = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hy, Finset.card_fin])
    have hi : i ∈ Finset.univ.filter (fun j : Fin k ↦ y j = true) := by rw [hfull]; simp
    exact ((Finset.mem_filter.mp hi).2).symm
  rcases eq_or_ne b 0 with rfl | hb0
  · refine ⟨fun _ ↦ false, fun x _ hx _ ↦ False.elim ?_⟩
    have hcard := Fintype.card_le_of_injective x hx
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Nat.pow_zero] at hcard; omega
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hk_pos hkm.le)
  let α : ℝ := (k : ℝ) / m
  have hα0 : 0 < α := by positivity
  have h1α : 0 < 1 - α := by dsimp [α]; rw [sub_pos, div_lt_one hmR]; exact_mod_cast hkm
  let rowW (H : (Fin b → Bool) → Bool) : ℝ := ∏ x : Fin b → Bool, cond (H x) α (1 - α)
  let W (G : (Fin r → Bool) → (Fin b → Bool) → Bool) : ℝ := ∏ s : Fin r → Bool, rowW (G s)
  have hW_nn : ∀ G, 0 ≤ W G := fun G ↦ Finset.prod_nonneg fun s _ ↦
    Finset.prod_nonneg fun x _ ↦ by cases G s x <;> simp <;> linarith
  have hW_sum : ∑ G : (Fin r → Bool) → (Fin b → Bool) → Bool, W G = 1 := by
    dsimp [W]; rw [← Fintype.prod_sum (fun (_ : Fin r → Bool) H ↦ rowW H)]
    exact Finset.prod_eq_one fun _ _ ↦ row_weight_sum_one b α
  let pairs : Finset (Finset (Fin b → Bool) × Finset (Fin b → Bool)) :=
    (Finset.powersetCard m Finset.univ).biUnion fun A ↦
      (Finset.powersetCard k A).map ⟨fun B ↦ (A, B), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hpairs_card : pairs.card = (2 ^ b).choose m * m.choose k := by
    dsimp [pairs]; rw [Finset.card_biUnion]
    · trans ∑ _A ∈ Finset.powersetCard m (Finset.univ : Finset (Fin b → Bool)), m.choose k
      · exact Finset.sum_congr rfl fun A hA ↦ by
          rw [Finset.card_map, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hA).2]
      · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    · intro A₁ _ A₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      rintro ⟨_, _⟩ h1 h2; rcases Finset.mem_map.mp h1 with ⟨_, _, e1⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, e2⟩
      exact hne ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
  let p : ℝ := α ^ k * (1 - α) ^ (m - k)
  let fails (q : Finset (Fin b → Bool) × Finset (Fin b → Bool))
      (G : (Fin r → Bool) → (Fin b → Bool) → Bool) : Prop :=
    ∀ s : Fin r → Bool, ¬∀ x ∈ q.1, G s x = decide (x ∈ q.2)
  have hfail_sum : ∀ q ∈ pairs,
      (∑ G : (Fin r → Bool) → (Fin b → Bool) → Bool, if fails q G then W G else 0) =
        (1 - p) ^ (2 ^ r) := by
    rintro ⟨A, B⟩ hq; rcases Finset.mem_biUnion.mp hq with ⟨A', hA', hmap⟩
    rcases Finset.mem_map.mp hmap with ⟨B', hB', heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    dsimp [fails, W]
    rw [sum_ite_forall_prod (α := Fin r → Bool)
      (fun _ H ↦ ¬∀ x ∈ A', H x = decide (x ∈ B')) (fun _ H ↦ rowW H)]
    have hrow_compl : (∑ H : (Fin b → Bool) → Bool,
        if ¬∀ x ∈ A', H x = decide (x ∈ B') then rowW H else 0) = 1 - p := by
      have htot := row_weight_sum_one b α
      have hgood := row_weight_sum_interp α (Finset.mem_powersetCard.mp hB').1
        (Finset.mem_powersetCard.mp hA').2 (Finset.mem_powersetCard.mp hB').2
      have hadd : (∑ H, if ∀ x ∈ A', H x = decide (x ∈ B') then rowW H else 0) +
          (∑ H, if ¬∀ x ∈ A', H x = decide (x ∈ B') then rowW H else 0) = ∑ H, rowW H := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun H _ ↦ ?_
        by_cases h : ∀ x ∈ A', H x = decide (x ∈ B')
        · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), add_zero]
        · rw [ite_eq_right h, ite_eq_left h, zero_add]
      dsimp [rowW, p] at hadd ⊢; linarith
    rw [Finset.prod_const, hrow_compl, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
  have hbad_lt_one : (pairs.card : ℝ) * (1 - p) ^ (2 ^ r) < 1 := by
    rw [hpairs_card]
    exact bad_pairs_weight_lt_one hk_pos hkm (Nat.pos_of_ne_zero hb0) hr
  have hexG : ∃ G : (Fin r → Bool) → (Fin b → Bool) → Bool, ∀ q ∈ pairs, ¬fails q G := by
    by_contra hno; push Not at hno
    have hpt : ∀ G, W G ≤ ∑ q ∈ pairs, if fails q G then W G else 0 := fun G ↦ by
      rcases hno G with ⟨q₀, hq₀, hfq₀⟩
      exact (ite_eq_left hfq₀).symm.trans_le (Finset.single_le_sum
        (f := fun q ↦ if fails q G then W G else 0)
        (fun q _ ↦ by by_cases h : fails q G <;> simp [h, hW_nn G]) hq₀)
    have hsum_le : (1 : ℝ) ≤ (pairs.card : ℝ) * (1 - p) ^ (2 ^ r) := by
      calc (1 : ℝ) = ∑ G, W G := hW_sum.symm
        _ ≤ ∑ G, ∑ q ∈ pairs, if fails q G then W G else 0 := Finset.sum_le_sum fun G _ ↦ hpt G
        _ = ∑ q ∈ pairs, ∑ G, if fails q G then W G else 0 := Finset.sum_comm
        _ = ∑ _q ∈ pairs, (1 - p) ^ (2 ^ r) := Finset.sum_congr rfl hfail_sum
        _ = (pairs.card : ℝ) * (1 - p) ^ (2 ^ r) := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  rcases hexG with ⟨G, hG⟩
  refine ⟨fun u ↦ G u.1 u.2, fun x y hx hy ↦ ?_⟩
  let A : Finset (Fin b → Bool) := Finset.univ.image x
  let B : Finset (Fin b → Bool) := (Finset.univ.filter (fun i : Fin m ↦ y i = true)).image x
  have hmem : (A, B) ∈ pairs := Finset.mem_biUnion.mpr
    ⟨A, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩,
      Finset.mem_map.mpr ⟨B, Finset.mem_powersetCard.mpr
        ⟨Finset.image_subset_image (Finset.filter_subset _ _),
          by rw [Finset.card_image_of_injective _ hx, hy]⟩, rfl⟩⟩
  have hsucc : ∃ seed : Fin r → Bool, ∀ z ∈ A, G seed z = decide (z ∈ B) := by
    by_contra h; exact hG (A, B) hmem fun s hs ↦ h ⟨s, hs⟩
  rcases hsucc with ⟨seed, hseed⟩; refine ⟨seed, fun i ↦ ?_⟩
  have hB_iff : x i ∈ B ↔ y i = true := by
    simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hxj⟩ ↦ hx hxj ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  simpa [hB_iff] using hseed (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))

/-- **Seeded hash table existence** (,
`paper_interpolation.tex:66-75`). -/
theorem hash_table_exists (m b : ℕ) {k : ℕ} (hk : k ≤ m) :
    ∃ hashFn : (Fin (hashSeedLen m k b) → Bool) × (Fin b → Bool) → Bool,
      ∀ (x : Fin m → (Fin b → Bool)) (y : Fin m → Bool),
        Function.Injective x → (Finset.univ.filter (fun i : Fin m ↦ y i = true)).card = k →
        ∃ seed : Fin (hashSeedLen m k b) → Bool, ∀ i : Fin m, hashFn (seed, x i) = y i :=
  hash_table_exists_of_le m b k (hashSeedLen m k b) hk (le_hashSeedLen m k b)

end HashTableExists

/-! ### 2. Short interpolating program construction -/

section ShortHashTable

private def evalHashTable (r b : ℕ) (T s x : List Bool) : Bool :=
  T.getD ((wordsOfLength (r + b)).findIdx (fun w ↦ decide (w = s ++ x))) false

private lemma primrec_evalHashTable :
    Primrec fun q : (ℕ × ℕ) × (List Bool × List Bool × List Bool) ↦
      evalHashTable q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 := by
  have hdom := primrec_wordsOfLength.comp (Primrec.nat_add.comp
    (Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := List Bool × List Bool × List Bool)))
    (Primrec.snd.comp Primrec.fst))
  have hcat := Primrec.list_append.comp
    (Primrec.fst.comp (Primrec.snd.comp
      (Primrec.snd (α := ℕ × ℕ) (β := List Bool × List Bool × List Bool))))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_getD false).comp (Primrec.fst.comp Primrec.snd)
    (Primrec.list_findIdx hdom (Primrec.eq.decide.comp Primrec.snd (hcat.comp Primrec.fst)).to₂)

private def sublistsList {α : Type*} (L : List α) : List (List α) :=
  L.foldr (fun a acc ↦ acc ++ acc.map (a :: ·)) [[]]

private lemma sublistsList_eq_sublists' {α : Type*} (L : List α) :
    sublistsList L = L.sublists' := by
  induction L with
  | nil => rfl
  | cons a l ih => simp [sublistsList, List.sublists'_cons, ← ih]

private lemma primrec_sublistsList {α : Type*} [Primcodable α] : Primrec (sublistsList (α := α)) :=
  Primrec.list_foldr Primrec.id (Primrec.const [[]]) (Primrec.list_append.comp
    (Primrec.snd.comp Primrec.snd) (Primrec.list_map (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd).to₂)).to₂

private lemma primrec_listAll {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).all (p a) :=
  (Primrec.list_foldr hf (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
    dsimp only; induction f a <;> simp_all [List.all_cons]

private lemma primrec_listAny {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).any (p a) :=
  (Primrec.list_foldr hf (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
    dsimp only; induction f a <;> simp_all [List.any_cons]

private def memWordList (B : List (List Bool)) (u : List Bool) : Bool :=
  B.any fun v ↦ decide (v = u)

private lemma primrec_memWordList : Primrec₂ memWordList :=
  (primrec_listAny Primrec.fst
    (Primrec.eq.decide.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂

private def seedFitsPair (rb : ℕ × ℕ) (T : List Bool) (AB : List (List Bool) × List (List Bool))
    (s : List Bool) : Bool :=
  AB.1.all fun u ↦ decide (evalHashTable rb.1 rb.2 T s u = memWordList AB.2 u)

private lemma primrec_seedFitsPair :
    Primrec fun q : ((ℕ × ℕ) × List Bool) × (List (List Bool) × List (List Bool)) × List Bool ↦
      seedFitsPair q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hev : Primrec fun p : (((ℕ × ℕ) × List Bool) ×
      (List (List Bool) × List (List Bool)) × List Bool) × List Bool ↦
      evalHashTable p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.2 p.2 :=
    primrec_evalHashTable.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
  have hmem : Primrec fun p : (((ℕ × ℕ) × List Bool) ×
      (List (List Bool) × List (List Bool)) × List Bool) × List Bool ↦ memWordList p.1.2.1.2 p.2 :=
    primrec_memWordList.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      Primrec.snd
  exact primrec_listAll (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.eq.decide.comp hev hmem).to₂

private def someSeedFits (rb : ℕ × ℕ) (T : List Bool)
    (AB : List (List Bool) × List (List Bool)) : Bool :=
  (wordsOfLength rb.1).any (seedFitsPair rb T AB)

private lemma primrec_someSeedFits :
    Primrec fun q : ((ℕ × ℕ) × List Bool) × (List (List Bool) × List (List Bool)) ↦
      someSeedFits q.1.1 q.1.2 q.2 :=
  primrec_listAny (primrec_wordsOfLength.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    (primrec_seedFitsPair.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂

private def allSubB (k : ℕ) (rb : ℕ × ℕ) (T : List Bool) (A : List (List Bool)) : Bool :=
  (sublistsList A).all fun B ↦ !decide (B.length = k) || someSeedFits rb T (A, B)

private lemma primrec_allSubB :
    Primrec fun q : (ℕ × (ℕ × ℕ) × List Bool) × List (List Bool) ↦
      allSubB q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have hk_chk : Primrec fun p : ((ℕ × (ℕ × ℕ) × List Bool) × List (List Bool)) ×
      List (List Bool) ↦ !decide (p.2.length = p.1.1.1) :=
    Primrec.not.comp (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hfit : Primrec fun p : ((ℕ × (ℕ × ℕ) × List Bool) × List (List Bool)) ×
      List (List Bool) ↦ someSeedFits p.1.1.2.1 p.1.1.2.2 (p.1.2, p.2) :=
    primrec_someSeedFits.comp ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  exact primrec_listAll (primrec_sublistsList.comp Primrec.snd) (Primrec.or.comp hk_chk hfit).to₂

private def isValidHashTable (m k b r : ℕ) (T : List Bool) : Bool :=
  (sublistsList (wordsOfLength b)).all fun A ↦ !decide (A.length = m) || allSubB k (r, b) T A

private lemma primrec_isValidHashTable :
    Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × List Bool ↦
      isValidHashTable q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := by
  let fst4 := Primrec.fst.comp
    (Primrec.fst (α := (ℕ × ℕ × ℕ × ℕ) × List Bool) (β := List (List Bool)))
  have hm_chk := Primrec.not.comp (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.snd)
    (Primrec.fst.comp fst4))
  have hsub := primrec_allSubB.comp (((Primrec.fst.comp (Primrec.snd.comp fst4)).pair
    (((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp fst4))).pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp fst4)))).pair
      (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)
  exact primrec_listAll (primrec_sublistsList.comp (primrec_wordsOfLength.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
    (Primrec.or.comp hm_chk hsub).to₂

private def firstHashTable (m k b r : ℕ) : List Bool :=
  let tables := wordsOfLength (wordsOfLength (r + b)).length
  tables.getD (tables.findIdx (isValidHashTable m k b r)) []

private lemma primrec_firstHashTable :
    Primrec fun q : ℕ × ℕ × ℕ × ℕ ↦ firstHashTable q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have htables : Primrec fun q : ℕ × ℕ × ℕ × ℕ ↦
      wordsOfLength (wordsOfLength (q.2.2.2 + q.2.2.1)).length :=
    primrec_wordsOfLength.comp (Primrec.list_length.comp (primrec_wordsOfLength.comp
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  exact (Primrec.list_getD []).comp htables (Primrec.list_findIdx htables
    (primrec_isValidHashTable.comp (Primrec.fst.pair Primrec.snd)).to₂)

/-- Explicit computable prefix evaluator for : parses
`data = prefixBinNat m ++ prefixBinNat k ++ prefixBinNat b ++ seed`, waits for `b` input bits, and
evaluates the lexicographically first `(m, k, b, seed.length)` hash table on `(seed, w.take b)`. -/
def genHashEval (dw : List Bool × List Bool) : Option Bool :=
  match decodePrefixBinNat dw.1 with
  | none => some false
  | some (m, r1) => match decodePrefixBinNat r1 with
    | none => some false
    | some (k, r2) => match decodePrefixBinNat r2 with
      | none => some false
      | some (b, seed) => if b ≤ dw.2.length then
          some (evalHashTable seed.length b (firstHashTable m k b seed.length) seed (dw.2.take b))
        else none

/-- The evaluator `genHashEval` is primitive recursive. -/
theorem primrec_genHashEval : Primrec genHashEval := by
  let S3 := (((List Bool × List Bool) × (ℕ × List Bool)) × (ℕ × List Bool)) × (ℕ × List Bool)
  have hm : Primrec fun s : S3 ↦ s.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hk : Primrec fun s : S3 ↦ s.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec fun s : S3 ↦ s.2.1 := Primrec.fst.comp Primrec.snd
  have hseed : Primrec fun s : S3 ↦ s.2.2 := Primrec.snd.comp Primrec.snd
  have hr : Primrec fun s : S3 ↦ s.2.2.length := Primrec.list_length.comp hseed
  have hw : Primrec fun s : S3 ↦ s.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hleaf := Primrec.ite (Primrec.nat_le.comp hb (Primrec.list_length.comp hw))
    (Primrec.option_some.comp (primrec_evalHashTable.comp ((hr.pair hb).pair
      ((primrec_firstHashTable.comp (hm.pair (hk.pair (hb.pair hr)))).pair
        (hseed.pair (Primrec.list_take.comp hb hw)))))) (Primrec.const none)
  refine (Primrec.option_casesOn (primrec_decodePrefixBinNat.comp Primrec.fst)
    (Primrec.const (some false))
    (Primrec.option_casesOn (primrec_decodePrefixBinNat.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const (some false))
      (Primrec.option_casesOn (primrec_decodePrefixBinNat.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const (some false)) hleaf.to₂).to₂).to₂).of_eq fun dw ↦ ?_
  dsimp only [genHashEval]
  rcases decodePrefixBinNat dw.1 with _ | ⟨m, r1⟩; · simp
  rcases h2 : decodePrefixBinNat r1 with _ | ⟨k, r2⟩; · simp [h2]
  rcases h3 : decodePrefixBinNat r2 with _ | ⟨b, seed⟩ <;> simp [h2, h3]

/-- The evaluator `genHashEval` is computable. -/
theorem computable_genHashEval : Computable genHashEval := primrec_genHashEval.to_comp

private noncomputable def genHashCode : Nat.Partrec.Code :=
  ofComputablePrefixFn computable_genHashEval

private lemma isValidHashTable_iff {m k b r : ℕ} {T : List Bool} :
    isValidHashTable m k b r T = true ↔
      ∀ A, List.Sublist A (wordsOfLength b) → A.length = m →
        ∀ B, List.Sublist B A → B.length = k →
          ∃ s ∈ wordsOfLength r, ∀ u ∈ A,
            evalHashTable r b T s u = B.any (fun v ↦ decide (v = u)) := by
  simp only [isValidHashTable, allSubB, someSeedFits, seedFitsPair, memWordList, List.all_eq_true,
    List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    sublistsList_eq_sublists', List.mem_sublists']
  refine ⟨fun h A hA hAm B hB hBk ↦ ?_, fun h A hA ↦ ?_⟩
  · rcases ((h A hA).resolve_left (not_not.mpr hAm) B hB).resolve_left (not_not.mpr hBk) with
      ⟨s, hs, hfit⟩
    exact ⟨s, hs, fun u hu ↦ of_decide_eq_true (hfit u hu)⟩
  · by_cases hAm : A.length = m
    · right; intro B hB; by_cases hBk : B.length = k
      · right; rcases h A hA hAm B hB hBk with ⟨s, hs, hfit⟩
        exact ⟨s, hs, fun u hu ↦ decide_eq_true (hfit u hu)⟩
      · left; exact hBk
    · left; exact hAm

private lemma exists_seed_firstHashTable {m b k r : ℕ} (hk : k ≤ m)
    (hr : (m : ℝ) * binEntropyBits ((k : ℝ) / m) + Real.logb 2 m + Real.logb 2 b + 1 ≤ r)
    (x : Fin m → (Fin b → Bool)) (y : Fin m → Bool) (hx : Function.Injective x)
    (hy : (Finset.univ.filter (fun i : Fin m ↦ y i = true)).card = k) :
    ∃ seed : List Bool, seed.length = r ∧
      ∀ i : Fin m, evalHashTable r b (firstHashTable m k b r) seed (List.ofFn (x i)) = y i := by
  classical
  have hvalid_first : isValidHashTable m k b r (firstHashTable m k b r) = true := by
    rcases hash_table_exists_of_le m b k r hk hr with ⟨hashFn, hfn⟩
    let T₀ : List Bool := (wordsOfLength (r + b)).map fun u ↦
      hashFn (fun i ↦ u.getD i.1 false, fun j ↦ u.getD (r + j.1) false)
    have hT₀_eval : ∀ (seed : Fin r → Bool) (xi : Fin b → Bool),
        evalHashTable r b T₀ (List.ofFn seed) (List.ofFn xi) = hashFn (seed, xi) := fun s xi ↦ by
      let u := List.ofFn s ++ List.ofFn xi; let dom := wordsOfLength (r + b)
      have hlt : dom.findIdx (fun w ↦ decide (w = u)) < dom.length :=
        List.findIdx_lt_length_of_exists ⟨u, by simp [u, dom], decide_eq_true rfl⟩
      rw [evalHashTable, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
        of_decide_eq_true (List.findIdx_getElem (w := hlt))]
      congr 1; refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
      · dsimp only [u]; have hi : i.1 < (List.ofFn s).length := by simp [i.2]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
          List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
      · dsimp only [u]; have hge : (List.ofFn s).length ≤ r + j.1 := by simp
        have hj : r + j.1 - (List.ofFn s).length < (List.ofFn xi).length := by simp [j.2]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
          List.getElem?_eq_getElem hj, Option.getD_some, List.getElem_ofFn]
        congr 1; ext; simp
    have hT₀_val : isValidHashTable m k b r T₀ = true := isValidHashTable_iff.mpr
      fun A hA hAm B hBA hBk ↦ by
        have hAn : A.Nodup := hA.nodup (nodup_wordsOfLength b)
        let x' : Fin m → (Fin b → Bool) := fun i j ↦ (A[i.1]'(by omega)).getD j.1 false
        have hofFn : ∀ i : Fin m, List.ofFn (x' i) = A[i.1]'(by omega) := fun i ↦ by
          have hl := mem_wordsOfLength.mp (hA.subset (List.getElem_mem (by omega : i.1 < A.length)))
          exact List.ext_getElem (by simp [hl]) fun j _ _ ↦ by
            simp [x', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        have hinjA : Function.Injective (fun i : Fin m ↦ A[i.1]'(by omega)) :=
          fun i₁ i₂ h ↦ Fin.ext ((hAn.getElem_inj_iff).mp h)
        have hx' : Function.Injective x' := fun i₁ i₂ h ↦
          hinjA (show A[i₁.1]'(by omega) = A[i₂.1]'(by omega) by rw [← hofFn i₁, ← hofFn i₂, h])
        let y' : Fin m → Bool := fun i ↦ B.any (fun v ↦ decide (v = A[i.1]'(by omega)))
        have hy' : (Finset.univ.filter (fun i : Fin m ↦ y' i = true)).card = k := by
          have himg : (Finset.univ.filter (fun i : Fin m ↦ y' i = true)).image
              (fun i : Fin m ↦ A[i.1]'(by omega)) = B.toFinset := by
            ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, y',
              List.any_eq_true, decide_eq_true_eq, List.mem_toFinset]
            refine ⟨fun ⟨i, ⟨v, hvB, hvu⟩, hiu⟩ ↦ hiu ▸ hvu ▸ hvB, fun huB ↦ ?_⟩
            rcases List.mem_iff_getElem.mp (hBA.subset huB) with ⟨idx, hidx, rfl⟩
            exact ⟨⟨idx, by omega⟩, ⟨_, huB, rfl⟩, rfl⟩
          rw [← Finset.card_image_of_injective _ hinjA, himg,
            List.toFinset_card_of_nodup (hBA.nodup hAn), hBk]
        rcases hfn x' y' hx' hy' with ⟨seed, hseed⟩
        refine ⟨List.ofFn seed, by simp, fun u huA ↦ ?_⟩
        rcases List.mem_iff_getElem.mp huA with ⟨idx, hidx, rfl⟩
        let i : Fin m := ⟨idx, by omega⟩
        rw [show A[idx] = List.ofFn (x' i) from (hofFn i).symm, hT₀_eval seed (x' i), hseed i]
        simp [y', i, hofFn i]
    let tables := wordsOfLength (wordsOfLength (r + b)).length
    have hlt : tables.findIdx (isValidHashTable m k b r) < tables.length :=
      List.findIdx_lt_length_of_exists ⟨T₀, mem_wordsOfLength.mpr (List.length_map _), hT₀_val⟩
    rw [firstHashTable, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.findIdx_getElem (w := hlt)
  let Sx : Finset (List Bool) := Finset.univ.image (fun i : Fin m ↦ List.ofFn (x i))
  let Sy : Finset (List Bool) :=
    (Finset.univ.filter (fun i : Fin m ↦ y i = true)).image (fun i : Fin m ↦ List.ofFn (x i))
  let A : List (List Bool) := (wordsOfLength b).filter (· ∈ Sx)
  let B : List (List Bool) := A.filter (· ∈ Sy)
  have hofFn_inj : Function.Injective (fun i : Fin m ↦ List.ofFn (x i)) :=
    fun i₁ i₂ h ↦ hx (List.ofFn_inj.mp h)
  have hAn : A.Nodup := List.filter_sublist.nodup (nodup_wordsOfLength b)
  have hA_fin : A.toFinset = Sx := by
    ext u; simp only [A, List.mem_toFinset, List.mem_filter, mem_wordsOfLength, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hu ↦ ⟨by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; simp, hu⟩⟩
  have hB_fin : B.toFinset = Sy := by
    ext u; simp only [B, A, List.mem_toFinset, List.mem_filter, mem_wordsOfLength,
      decide_eq_true_eq]
    refine ⟨fun h ↦ h.2, fun hu ↦
      ⟨⟨?_, Finset.image_subset_image (Finset.filter_subset _ _) hu⟩, hu⟩⟩
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; simp
  have hAm : A.length = m := by
    rw [← List.toFinset_card_of_nodup hAn, hA_fin, Finset.card_image_of_injective _ hofFn_inj,
      Finset.card_fin]
  have hBk : B.length = k := by
    rw [← List.toFinset_card_of_nodup (List.filter_sublist.nodup hAn), hB_fin,
      Finset.card_image_of_injective _ hofFn_inj, hy]
  rcases isValidHashTable_iff.mp hvalid_first A List.filter_sublist hAm B List.filter_sublist hBk
    with ⟨seed, hseed_mem, hseed⟩
  refine ⟨seed, mem_wordsOfLength.mp hseed_mem, fun i ↦ ?_⟩
  have hxi_A : List.ofFn (x i) ∈ A := by
    rw [← List.mem_toFinset, hA_fin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [hseed _ hxi_A, Bool.eq_iff_iff]; simp only [List.any_eq_true, decide_eq_true_eq]
  have hB_iff : List.ofFn (x i) ∈ B ↔ y i = true := by
    simp only [← List.mem_toFinset, hB_fin, Sy, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hxj⟩ ↦ hofFn_inj hxj ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  exact ⟨fun ⟨_, hv, hvu⟩ ↦ hB_iff.mp (hvu ▸ hv), fun hyi ↦ ⟨_, hB_iff.mpr hyi, rfl⟩⟩

private lemma length_prefixBinNat_le_logb_loglog (n : ℕ) :
    ((prefixBinNat n).length : ℝ) ≤
      Real.logb 2 (n : ℝ) + 2 * Real.logb 2 (Real.logb 2 (n : ℝ) + 1) + 4 := by
  have hlog2 : ∀ k : ℕ, (Nat.log2 k : ℝ) ≤ Real.logb 2 (k : ℝ) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk; · simp
    calc (Nat.log2 k : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log2 k) := by
          rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (k : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (by exact_mod_cast Nat.log2_self_le hk)
  have h1 : ((prefixBinNat n).length : ℝ) ≤
      (Nat.log2 n : ℝ) + 2 * (Nat.log2 (Nat.log2 n + 1) : ℝ) + 4 := by
    exact_mod_cast length_prefixBinNat_le n
  have h2 := hlog2 n
  have h3 : (Nat.log2 (Nat.log2 n + 1) : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ) + 1) :=
    (hlog2 (Nat.log2 n + 1)).trans (by
      push_cast; exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith))
  linarith

private lemma logb_add_one_le_two_mul {u : ℝ} (hu : 0 ≤ u) : Real.logb 2 (u + 1) ≤ 2 * u := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.log_le_sub_one_of_pos (by linarith : 0 < u + 1), Real.log_nonneg (by linarith : 1 ≤ u + 1)]

private lemma hashSeedLen_le_real {m k : ℕ} (hk : k ≤ m) (b : ℕ) :
    (hashSeedLen m k b : ℝ) ≤
      (m : ℝ) * binEntropyBits ((k : ℝ) / m) + Real.logb 2 m + Real.logb 2 b + 2 := by
  rw [hashSeedLen_def]
  have hnn : 0 ≤ (m : ℝ) * binEntropyBits ((k : ℝ) / m) + Real.logb 2 m + Real.logb 2 b + 1 := by
    linarith [mul_binEntropyBits_div_nonneg hk, logb_two_natCast_nonneg m,
      logb_two_natCast_nonneg b]
  linarith [Nat.ceil_lt_add_one hnn]

private lemma logb_hashSeedLen_le {m k : ℕ} (hk : k ≤ m) (b : ℕ) :
    Real.logb 2 (hashSeedLen m k b : ℝ) ≤
      Real.logb 2 m + Real.logb 2 (Real.logb 2 m + 1) + Real.logb 2 (Real.logb 2 b + 1) + 3 := by
  let Lm : ℝ := Real.logb 2 m + 1; let Lb : ℝ := Real.logb 2 b + 1
  have hLm1 : 1 ≤ Lm := by dsimp [Lm]; linarith [logb_two_natCast_nonneg m]
  have hLb1 : 1 ≤ Lb := by dsimp [Lb]; linarith [logb_two_natCast_nonneg b]
  have hr1 : (1 : ℝ) ≤ (hashSeedLen m k b : ℝ) := by
    linarith [le_hashSeedLen m k b, mul_binEntropyBits_div_nonneg hk,
      logb_two_natCast_nonneg m, logb_two_natCast_nonneg b]
  have hr_upper : (hashSeedLen m k b : ℝ) ≤ 4 * (((m : ℝ) + 1) * Lm * Lb) := by
    have hmb : (m : ℝ) * binEntropyBits ((k : ℝ) / m) ≤ m :=
      (mul_le_mul_of_nonneg_left (binEntropyBits_le_one _) (by positivity)).trans_eq (mul_one _)
    have hm1 : 1 ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hLbLm : 1 ≤ Lm * Lb := by nlinarith
    have ha : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) * (Lm * Lb) :=
      le_mul_of_one_le_right (by positivity) hLbLm
    have hb' : Lm ≤ Lm * (((m : ℝ) + 1) * Lb) :=
      le_mul_of_one_le_right (by linarith) (by nlinarith)
    have hc : Lb ≤ Lb * (((m : ℝ) + 1) * Lm) :=
      le_mul_of_one_le_right (by linarith) (by nlinarith)
    have h1 : 1 ≤ ((m : ℝ) + 1) * (Lm * Lb) := one_le_mul_of_one_le_of_one_le hm1 hLbLm
    dsimp [Lm, Lb] at ha hb' hc h1 ⊢; linarith [hashSeedLen_le_real hk b]
  have hm1_log : Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
    calc Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 (2 * (m : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity)
            (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm])
      _ = Real.logb 2 m + 1 := by
          rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one (by norm_num)]; ring
  calc Real.logb 2 (hashSeedLen m k b : ℝ)
      ≤ Real.logb 2 (4 * (((m : ℝ) + 1) * Lm * Lb)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hr_upper
    _ = 2 + Real.logb 2 ((m : ℝ) + 1) + Real.logb 2 Lm + Real.logb 2 Lb := by
        rw [Real.logb_mul (by norm_num) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          Real.logb_rpow (by norm_num) (by norm_num)]; push_cast; ring
    _ ≤ Real.logb 2 m + Real.logb 2 Lm + Real.logb 2 Lb + 3 := by linarith

/-- Universal additive-overhead constant `C_short` for . -/
noncomputable def C_short : ℝ :=
  ((1 + (prefixBinNat (Encodable.encode genHashCode).bits.length).length +
    (Encodable.encode genHashCode).bits.length + 34 : ℕ) : ℝ)

/-- Nonnegativity of `C_short`. -/
lemma C_short_nonneg : 0 ≤ C_short := Nat.cast_nonneg _

private lemma short_hash_table_core (m b : ℕ) (x : Fin m → (Fin b → Bool)) (y : Fin m → Bool)
    (hx : Function.Injective x) :
    let k := (Finset.univ.filter (fun i : Fin m ↦ y i = true)).card
    let cOver := 1 + (prefixBinNat (Encodable.encode genHashCode).bits.length).length +
      (Encodable.encode genHashCode).bits.length
    ∃ p : List Bool, IsTotalProg p ∧
      (∀ z : ℕ → Bool, ∀ i : Fin m,
        prefixBits b z = List.ofFn (x i) → evalOracleProg p z = Part.some (y i)) ∧
      (p.length : ℝ) ≤ (m : ℝ) * binEntropyBits ((k : ℝ) / m) +
        3 * Real.logb 2 m + 2 * Real.logb 2 b + Real.logb 2 (hashSeedLen m k b : ℝ) +
        7 * Real.logb 2 (Real.logb 2 m + 1) + 5 * Real.logb 2 (Real.logb 2 b + 1) +
        ((cOver : ℝ) + 31) := by
  intro k cOver
  have hk : k ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
  let r := hashSeedLen m k b
  rcases exists_seed_firstHashTable hk (le_hashSeedLen m k b) x y hx rfl with ⟨seed, hseed_len, hs0⟩
  let data := prefixBinNat m ++ prefixBinNat k ++ prefixBinNat b ++ seed
  let p := encodeCompactProg genHashCode data
  have hp_eval : ∀ z : ℕ → Bool, evalOracleProg p z =
      Part.some (evalHashTable r b (firstHashTable m k b r) seed (prefixBits b z)) := fun z ↦ by
    dsimp only [p, genHashCode]; rw [evalOracleProg_encodeCompactProg_ofComputablePrefixFn]
    let f (s : ℕ) := genHashEval (data, prefixBits s z)
    have hlt : ∀ s < b, f s = none := fun s hs ↦ by
      simp [f, genHashEval, data, List.append_assoc, hs.not_ge]
    have hge : ∀ s ≥ b, f s =
        some (evalHashTable r b (firstHashTable m k b r) seed (prefixBits b z)) := fun s hs ↦ by
      have htk : (prefixBits s z).take b = prefixBits b z :=
        List.ext_getElem (by simp [hs]) fun i _ _ ↦ by simp [prefixBits_def]
      simp [f, genHashEval, data, r, List.append_assoc, hs, hseed_len, htk]
    have hdom : (Nat.rfindOpt f).Dom := Nat.rfindOpt_dom.mpr ⟨b, _, hge b le_rfl⟩
    refine Part.eq_some_iff.mpr ⟨hdom, ?_⟩
    rcases Nat.rfindOpt_spec (Part.get_mem hdom) with ⟨s, hs⟩; rw [Option.mem_def] at hs
    by_cases hsb : s < b
    · rw [hlt s hsb] at hs; cases hs
    · rw [hge s (not_lt.mp hsb)] at hs; exact (Option.some.inj hs).symm
  refine ⟨p, ⟨encodeCompactProg_mem_validOracleProg _ _, fun z ↦ by rw [hp_eval z]; trivial⟩,
    fun z i hz ↦ by rw [hp_eval z, hz, hs0 i], ?_⟩
  have hpk_le : (prefixBinNat k).length ≤ (prefixBinNat m).length := by
    simp only [prefixBinNat_def, List.length_append, length_selfDelim, Nat.size_eq_bits_len]
    have h1 := Nat.size_le_size hk; have h2 := Nat.size_le_size h1; omega
  have hpm := length_prefixBinNat_le_logb_loglog m
  have hpk := (Nat.cast_le.mpr hpk_le).trans hpm
  have hpb := length_prefixBinNat_le_logb_loglog b
  let Lm : ℝ := Real.logb 2 m + 1; let Lb : ℝ := Real.logb 2 b + 1
  have hLm1 : 1 ≤ Lm := by dsimp [Lm]; linarith [logb_two_natCast_nonneg m]
  have hLb1 : 1 ≤ Lb := by dsimp [Lb]; linarith [logb_two_natCast_nonneg b]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
    dsimp [r]; linarith [le_hashSeedLen m k b, mul_binEntropyBits_div_nonneg hk,
      logb_two_natCast_nonneg m, logb_two_natCast_nonneg b]
  have hd1 : 1 ≤ data.length := by
    have hr_nat : 1 ≤ r := by exact_mod_cast hr1
    simp [data, hseed_len]; omega
  have hdata_le : (data.length : ℝ) ≤ 32 * ((r : ℝ) * Lm * Lb) := by
    have hd_eq : (data.length : ℝ) = ((prefixBinNat m).length : ℝ) +
        ((prefixBinNat k).length : ℝ) + ((prefixBinNat b).length : ℝ) + (r : ℝ) := by
      simp [data, hseed_len, Nat.cast_add]; ring
    have hm5 : ((prefixBinNat m).length : ℝ) ≤ 5 * Real.logb 2 m + 4 := by
      linarith [hpm, logb_add_one_le_two_mul (logb_two_natCast_nonneg m)]
    have hk5 := (Nat.cast_le.mpr hpk_le).trans hm5
    have hb5 : ((prefixBinNat b).length : ℝ) ≤ 5 * Real.logb 2 b + 4 := by
      linarith [hpb, logb_add_one_le_two_mul (logb_two_natCast_nonneg b)]
    have hLbLm : 1 ≤ Lm * Lb := by nlinarith
    have h_r : (r : ℝ) ≤ (r : ℝ) * (Lm * Lb) := le_mul_of_one_le_right (by linarith) hLbLm
    have h_m : Lm ≤ Lm * ((r : ℝ) * Lb) := le_mul_of_one_le_right (by linarith) (by nlinarith)
    have h_b : Lb ≤ Lb * ((r : ℝ) * Lm) := le_mul_of_one_le_right (by linarith) (by nlinarith)
    have h_1 : 1 ≤ (r : ℝ) * (Lm * Lb) := one_le_mul_of_one_le_of_one_le hr1 hLbLm
    dsimp [Lm, Lb] at h_r h_m h_b h_1 ⊢; linarith
  have hlogD : Real.logb 2 (data.length : ℝ) ≤
      Real.logb 2 (r : ℝ) + Real.logb 2 Lm + Real.logb 2 Lb + 5 := by
    calc Real.logb 2 (data.length : ℝ) ≤ Real.logb 2 (32 * ((r : ℝ) * Lm * Lb)) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hd1) hdata_le
      _ = Real.logb 2 (r : ℝ) + Real.logb 2 Lm + Real.logb 2 Lb + 5 := by
          rw [Real.logb_mul (by norm_num) (by positivity),
            Real.logb_mul (by positivity) (by positivity),
            Real.logb_mul (by positivity) (by positivity),
            show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
            Real.logb_rpow (by norm_num) (by norm_num)]; push_cast; ring
  have hllD : Real.logb 2 (Real.logb 2 (data.length : ℝ) + 1) ≤
      Real.logb 2 Lm + Real.logb 2 Lb + 4 := by
    have h1 : Real.logb 2 (data.length : ℝ) + 1 ≤ 16 * (Lm * Lb) := by
      have hlLm := logb_add_one_le_two_mul (logb_two_natCast_nonneg m)
      have hlLb := logb_add_one_le_two_mul (logb_two_natCast_nonneg b)
      have hlogr := logb_hashSeedLen_le hk b
      have hLm_p : Lm ≤ Lm * Lb := le_mul_of_one_le_right (by linarith) hLb1
      have hLb_p : Lb ≤ Lm * Lb := le_mul_of_one_le_left (by linarith) hLm1
      have h1_p : 1 ≤ Lm * Lb := by nlinarith
      dsimp [Lm, Lb, r] at hlogD hLm_p hLb_p h1_p ⊢; linarith
    have hnn : 0 ≤ Real.logb 2 (data.length : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hd1)
    calc Real.logb 2 (Real.logb 2 (data.length : ℝ) + 1) ≤ Real.logb 2 (16 * (Lm * Lb)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) h1
      _ = Real.logb 2 Lm + Real.logb 2 Lb + 4 := by
          rw [Real.logb_mul (by norm_num) (by positivity),
            Real.logb_mul (by positivity) (by positivity),
            show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            Real.logb_rpow (by norm_num) (by norm_num)]; push_cast; ring
  have hplen : (p.length : ℝ) = (cOver : ℝ) + ((prefixBinNat data.length).length : ℝ) +
      ((prefixBinNat m).length : ℝ) + ((prefixBinNat k).length : ℝ) +
      ((prefixBinNat b).length : ℝ) + (r : ℝ) := by
    have hlen_nat : p.length = cOver + (prefixBinNat data.length).length +
        (prefixBinNat m).length + (prefixBinNat k).length + (prefixBinNat b).length + r := by
      dsimp [p, data, cOver]; rw [length_encodeCompactProg]
      simp only [List.length_append, hseed_len]; omega
    rw [hlen_nat]; push_cast; ring
  rw [hplen]; dsimp [Lm, Lb, r] at hlogD hllD ⊢
  linarith [length_prefixBinNat_le_logb_loglog data.length, hashSeedLen_le_real hk b]

/-- **Refined short interpolating program bound** (,
`paper_interpolation.tex:33-47,143`). -/
theorem short_hash_table_refined (m b : ℕ) (x : Fin m → (Fin b → Bool)) (y : Fin m → Bool)
    (hx : Function.Injective x) :
    let k := (Finset.univ.filter (fun i : Fin m ↦ y i = true)).card
    ∃ p : List Bool, IsTotalProg p ∧
      (∀ z : ℕ → Bool, ∀ i : Fin m,
        prefixBits b z = List.ofFn (x i) → evalOracleProg p z = Part.some (y i)) ∧
      (p.length : ℝ) ≤ (m : ℝ) * binEntropyBits ((k : ℝ) / m) +
        3 * Real.logb 2 m + 2 * Real.logb 2 b + Real.logb 2 (hashSeedLen m k b : ℝ) +
        C_short * (Real.logb 2 (Real.logb 2 m + 1) + Real.logb 2 (Real.logb 2 b + 1) + 1) := by
  intro k; rcases short_hash_table_core m b x y hx with ⟨p, htot, hinterp, hlen⟩
  refine ⟨p, htot, hinterp, hlen.trans ?_⟩
  let cOver := 1 + (prefixBinNat (Encodable.encode genHashCode).bits.length).length +
    (Encodable.encode genHashCode).bits.length
  have hC_eq : C_short = (cOver : ℝ) + 34 := by simp [C_short, cOver, Nat.cast_add]
  nlinarith [Nat.cast_nonneg (α := ℝ) cOver,
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by linarith [logb_two_natCast_nonneg m] : 1 ≤ Real.logb 2 m + 1),
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by linarith [logb_two_natCast_nonneg b] : 1 ≤ Real.logb 2 b + 1)]

/-- **Short interpolating program theorem** (,
`paper_interpolation.tex:33-47`). -/
theorem short_hash_table (m b : ℕ) (x : Fin m → (Fin b → Bool)) (y : Fin m → Bool)
    (hx : Function.Injective x) :
    let k := (Finset.univ.filter (fun i : Fin m ↦ y i = true)).card
    ∃ p : List Bool, IsTotalProg p ∧
      (∀ z : ℕ → Bool, ∀ i : Fin m,
        prefixBits b z = List.ofFn (x i) → evalOracleProg p z = Part.some (y i)) ∧
      (p.length : ℝ) ≤ (m : ℝ) * binEntropyBits ((k : ℝ) / m) +
        C_short * (Real.logb 2 m + Real.logb 2 b + 1) := by
  intro k; have hk : k ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
  rcases short_hash_table_core m b x y hx with ⟨p, htot, hinterp, hlen⟩
  refine ⟨p, htot, hinterp, hlen.trans ?_⟩
  let cOver := 1 + (prefixBinNat (Encodable.encode genHashCode).bits.length).length +
    (Encodable.encode genHashCode).bits.length
  have hC_eq : C_short = (cOver : ℝ) + 34 := by simp [C_short, cOver, Nat.cast_add]
  nlinarith [Nat.cast_nonneg (α := ℝ) cOver, logb_two_natCast_nonneg m, logb_two_natCast_nonneg b,
    logb_add_one_le_two_mul (logb_two_natCast_nonneg m),
    logb_add_one_le_two_mul (logb_two_natCast_nonneg b), logb_hashSeedLen_le hk b]

/-- Specialization of `short_hash_table` to zero-padded bit-strings `padZeros (x i)`. -/
theorem short_hash_table_padZeros (m b : ℕ) (x : Fin m → (Fin b → Bool)) (y : Fin m → Bool)
    (hx : Function.Injective x) :
    let k := (Finset.univ.filter (fun i : Fin m ↦ y i = true)).card
    ∃ p : List Bool, IsTotalProg p ∧
      (∀ i : Fin m, evalOracleProg p (padZeros (x i)) = Part.some (y i)) ∧
      (p.length : ℝ) ≤ (m : ℝ) * binEntropyBits ((k : ℝ) / m) +
        C_short * (Real.logb 2 m + Real.logb 2 b + 1) := by
  rcases short_hash_table m b x y hx with ⟨p, htot, hinterp, hlen⟩
  exact ⟨p, htot, fun i ↦ hinterp (padZeros (x i)) i (prefixBits_padZeros (x i)), hlen⟩

end ShortHashTable

/-! ### 3. MDL program length bounds -/

section MDLLength

variable {D : Measure ((ℕ → Bool) × Bool)}

/-- Universal additive-overhead constant `C_mdl` for . -/
noncomputable def C_mdl : ℝ := C_short + (xorProgOverhead : ℝ)

lemma C_mdl_def : C_mdl = C_short + (xorProgOverhead : ℝ) := by rfl

/-- Nonnegativity of `C_mdl`. -/
lemma C_mdl_nonneg : 0 ≤ C_mdl := add_nonneg C_short_nonneg (Nat.cast_nonneg _)

private lemma exists_xor_interpolator_of_sampleConsistent {m : ℕ} (hm : 1 ≤ m)
    {S : Fin m → (ℕ → Bool) × Bool} (hS : SampleConsistent S) {p : List Bool}
    (hp : IsTotalProg p) :
    ∃ q : List Bool, IsTotalProg q ∧ Interpolates S q ∧
      (q.length : ℝ) ≤ (p.length : ℝ) + (m : ℝ) * binEntropyBits (trainError S p) +
        C_mdl * (Real.logb 2 m + Real.logb 2 (disambigPrefixLen S : ℝ) + 1) := by
  classical
  let b := disambigPrefixLen S
  have hdis := disambiguates_iff.mp (disambiguates_disambigPrefixLen hS)
  let z : Fin m → Bool := fun i ↦ xor (evalProgBool p (S i).1) (S i).2
  let k := (Finset.univ.filter (fun i : Fin m ↦ z i = true)).card
  have hk_le : k ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
  have htrain_eq : trainError S p = (k : ℝ) / m := by
    rw [trainError_def, ite_eq_right (by omega : m ≠ 0)]; congr 1
  let w : Fin m → (Fin b → Bool) := fun i j ↦ (S i).1 j.1
  have hofFn_w : ∀ i : Fin m, List.ofFn (w i) = prefixBits b (S i).1 :=
    fun i ↦ (prefixBits_def b (S i).1).symm
  let U : Finset (Fin b → Bool) := Finset.univ.image w
  let m' := U.card
  have hm'_pos : 1 ≤ m' := Finset.card_pos.mpr
    ⟨w ⟨0, by omega⟩, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
  have hm'_le : m' ≤ m := Finset.card_image_le.trans_eq (Finset.card_fin m)
  let e : Fin m' ≃ U := U.equivFin.symm
  let x' : Fin m' → (Fin b → Bool) := fun u ↦ (e u).1
  have hx'_inj : Function.Injective x' := fun u₁ u₂ h ↦ e.injective (Subtype.ext h)
  let rep : Fin m' → Fin m := fun u ↦ (Finset.mem_image.mp (e u).2).choose
  have hrep_w : ∀ u : Fin m', w (rep u) = x' u :=
    fun u ↦ (Finset.mem_image.mp (e u).2).choose_spec.2
  have hrep_inj : Function.Injective rep := fun u₁ u₂ h ↦
    hx'_inj (by rw [← hrep_w u₁, ← hrep_w u₂, h])
  let y' : Fin m' → Bool := fun u ↦ z (rep u)
  let k' := (Finset.univ.filter (fun u : Fin m' ↦ y' u = true)).card
  have hent_le : (m' : ℝ) * binEntropyBits ((k' : ℝ) / m') ≤
      (m : ℝ) * binEntropyBits (trainError S p) := by
    let R : Finset (Fin m) := Finset.univ.image rep
    have hR_card : R.card = m' := by
      rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_fin]
    have himg : (Finset.univ.filter (fun u : Fin m' ↦ y' u = true)).image rep =
        R.filter (fun i : Fin m ↦ z i = true) := by
      ext i; simp only [R, y', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, rfl⟩, hu⟩,
        by rintro ⟨⟨u, rfl⟩, hi⟩; exact ⟨u, hi, rfl⟩⟩
    have hR_true : (R.filter (fun i : Fin m ↦ z i = true)).card = k' := by
      rw [← himg, Finset.card_image_of_injective _ hrep_inj]
    have hk'_le_m' : k' ≤ m' := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m')
    have hk'_le_k : k' ≤ k := by
      rw [← hR_true]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hR_not : (R.filter (fun i : Fin m ↦ ¬z i = true)).card = m' - k' := by
      have hp := Finset.card_filter_add_card_filter_not (s := R) (fun i : Fin m ↦ z i = true)
      rw [hR_true, hR_card] at hp; omega
    have hU_not : (Finset.univ.filter (fun i : Fin m ↦ ¬z i = true)).card = m - k := by
      have hp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m ↦ z i = true)
      rw [Finset.card_fin] at hp; dsimp [k] at *; omega
    have hneg_le : m' - k' ≤ m - k := by
      rw [← hR_not, ← hU_not]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have h1 : k - k' ≤ k := by omega
    have h2 : (m - k) - (m' - k') ≤ m - k := by omega
    have h3 : (k - k') + ((m - k) - (m' - k')) < m := by omega
    have heq_m : m - ((k - k') + ((m - k) - (m' - k'))) = m' := by omega
    have heq_k : k - (k - k') = k' := by omega
    have hrem := removing_duplicates_entropy_le hk_le h1 h2 h3
    rwa [heq_m, heq_k, ← htrain_eq] at hrem
  rcases short_hash_table m' b x' y' hx'_inj with ⟨pTilde, htotTilde, hinterpTilde, hlenTilde⟩
  let q := xorProg p pTilde
  have htot_q : IsTotalProg q := isTotalProg_xorProg hp htotTilde
  have hinterp_q : Interpolates S q := by
    refine interpolates_iff.mpr ⟨htot_q.mem_valid, fun i ↦ ?_⟩
    let u : Fin m' := e.symm ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩
    have hx'u : x' u = w i := by simp [x', u]
    have hSi : S (rep u) = S i := hdis (rep u) i (by rw [← hofFn_w, ← hofFn_w, hrep_w, hx'u])
    have hev_p : evalOracleProg p (S i).1 = Part.some (evalProgBool p (S i).1) := by
      rw [evalOracleProg_eq_some_evalTotalProg p hp, evalTotalProg_eq_evalProgBool]
    have hev_t : evalOracleProg pTilde (S i).1 = Part.some (z i) := by
      rw [show z i = y' u by simp [y', z, hSi]]
      exact hinterpTilde (S i).1 u (by rw [← hofFn_w i, hx'u])
    rw [evalOracleProg_xorProg hp.mem_valid htotTilde.mem_valid, hev_p, hev_t]
    simp only [Part.bind_some, Part.map_some, Part.some_inj, z]
    cases evalProgBool p (S i).1 <;> cases (S i).2 <;> rfl
  refine ⟨q, htot_q, hinterp_q, ?_⟩
  have hq_len : (q.length : ℝ) ≤ (p.length : ℝ) + (pTilde.length : ℝ) + (xorProgOverhead : ℝ) := by
    exact_mod_cast length_xorProg_le hp.mem_valid htotTilde.mem_valid
  have hlog_mono : Real.logb 2 (m' : ℝ) ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm'_pos) (by exact_mod_cast hm'_le)
  rw [C_mdl_def]; dsimp [b] at hlenTilde ⊢
  nlinarith [C_short_nonneg, Nat.cast_nonneg (α := ℝ) xorProgOverhead,
    logb_two_natCast_nonneg m, logb_two_natCast_nonneg b]

/-- **Deterministic sample-wise MDL description length bound** (`paper_interpolation.tex:59-62`). -/
theorem mdlLength_le_of_sampleConsistent {m : ℕ} (hm : 1 ≤ m) {S : Fin m → (ℕ → Bool) × Bool}
    (hS : SampleConsistent S) {p : List Bool} (hp : IsTotalProg p) :
    (mdlLength S : ℝ) ≤ (p.length : ℝ) + (m : ℝ) * binEntropyBits (trainError S p) +
      C_mdl * (Real.logb 2 m + Real.logb 2 (disambigPrefixLen S : ℝ) + 1) := by
  rcases exists_xor_interpolator_of_sampleConsistent hm hS hp with ⟨q, _, hInt, hlen⟩
  refine (?_ : (mdlLength S : ℝ) ≤ (q.length : ℝ)).trans hlen
  rw [mdlLength_def]; exact_mod_cast mdlProgram_length_le hInt.mem_validOracleProg
    hInt.evalOracleProg_eq

/-- Every finite label-consistent sample `S` is interpolated by `mdlProgram S`. -/
theorem interpolates_mdlProgram_of_sampleConsistent {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool}
    (hS : SampleConsistent S) : Interpolates S (mdlProgram S) := by
  refine interpolates_iff.mpr ⟨mdlProgram_mem_validOracleProg S, mdlProgram_interpolates ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨defaultProg, defaultProg_mem_validOracleProg, fun i ↦ Fin.elim0 i⟩
  · rcases exists_xor_interpolator_of_sampleConsistent hm hS isTotalProg_defaultProg with
      ⟨q, _, hInt, _⟩
    exact ⟨q, hInt.mem_validOracleProg, hInt.evalOracleProg_eq⟩

/-- Under any label-consistent source distribution `D`, `mdlProgram` is an interpolating learning
rule (`paper_results.tex:21-27`). -/
theorem isInterpolatingRule_mdlProgram [IsProbabilityMeasure D] (hD : LabelConsistent D)
    (m : ℕ) : IsInterpolatingRule D (mdlProgram (m := m)) :=
  isInterpolatingRule_iff.mpr ⟨measurable_mdlProgram,
    (ae_sampleConsistent_of_labelConsistent hD m).mono fun _ ↦
      interpolates_mdlProgram_of_sampleConsistent⟩

/-- Integrability of `(mdlLength S : ℝ)` whenever `log₂ b(S)` is integrable (`1 ≤ m`). -/
theorem integrable_mdlLength [IsProbabilityMeasure D] (hD : LabelConsistent D) {m : ℕ}
    (hm : 1 ≤ m)
    (hint : Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m)) :
    Integrable (fun S ↦ (mdlLength S : ℝ)) (iidSampleMeasure D m) := by
  let boundFn (S : Fin m → (ℕ → Bool) × Bool) : ℝ :=
    (defaultProg.length : ℝ) + (m : ℝ) +
      C_mdl * (Real.logb 2 m + Real.logb 2 (disambigPrefixLen S : ℝ) + 1)
  have hbound_int : Integrable boundFn (iidSampleMeasure D m) :=
    (integrable_const ((defaultProg.length : ℝ) + (m : ℝ))).add
      (((integrable_const (Real.logb 2 m)).add hint |>.add (integrable_const 1)).const_mul C_mdl)
  have hmeas : Measurable (fun S : Fin m → (ℕ → Bool) × Bool ↦ (mdlLength S : ℝ)) :=
    (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp measurable_mdlLength
  refine hbound_int.mono' hmeas.aestronglyMeasurable
    ((ae_sampleConsistent_of_labelConsistent hD m).mono fun S hS ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hent : (m : ℝ) * binEntropyBits (trainError S defaultProg) ≤ m :=
    (mul_le_mul_of_nonneg_left (binEntropyBits_le_one _) (by positivity)).trans_eq (mul_one _)
  dsimp [boundFn]; linarith [mdlLength_le_of_sampleConsistent hm hS isTotalProg_defaultProg]

/-- **Expected MDL description length bound** (,
`paper_interpolation.tex:51-62`). -/
theorem expected_mdlLength_le [IsProbabilityMeasure D] (hD : LabelConsistent D) {m : ℕ}
    (hm : 1 ≤ m)
    (hint : Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m))
    {p : List Bool} (hp : IsTotalProg p) :
    ∫ S, (mdlLength S : ℝ) ∂(iidSampleMeasure D m) ≤
      (p.length : ℝ) + (m : ℝ) * binEntropyBits (popError D p) +
        C_mdl * (Real.logb 2 m + Real.logb 2 (quenchedPrefixLen D m) + 1) := by
  have htrain_int : Integrable (fun S ↦ trainError S p) (iidSampleMeasure D m) :=
    Integrable.of_bound (measurable_trainError p).aestronglyMeasurable 1 (ae_of_all _ fun S ↦ by
      rw [Real.norm_of_nonneg (trainError_nonneg S p)]; exact trainError_le_one S p)
  have hent_int : Integrable (fun S ↦ binEntropyBits (trainError S p)) (iidSampleMeasure D m) :=
    Integrable.of_bound
      (continuous_binEntropyBits.measurable.comp (measurable_trainError p)).aestronglyMeasurable 1
      (ae_of_all _ fun S ↦ by
        rw [Real.norm_of_nonneg (binEntropyBits_nonneg (trainError_nonneg S p)
          (trainError_le_one S p))]; exact binEntropyBits_le_one _)
  let f1 (S : Fin m → (ℕ → Bool) × Bool) : ℝ :=
    (p.length : ℝ) + (m : ℝ) * binEntropyBits (trainError S p)
  let f2 (S : Fin m → (ℕ → Bool) × Bool) : ℝ :=
    C_mdl * (Real.logb 2 m + Real.logb 2 (disambigPrefixLen S : ℝ) + 1)
  have hg1 : Integrable (fun S ↦ Real.logb 2 m + Real.logb 2 (disambigPrefixLen S : ℝ))
      (iidSampleMeasure D m) := (integrable_const _).add hint
  have hf1 : Integrable f1 (iidSampleMeasure D m) :=
    (integrable_const (p.length : ℝ)).add (hent_int.const_mul (m : ℝ))
  have hf2 : Integrable f2 (iidSampleMeasure D m) := (hg1.add (integrable_const 1)).const_mul C_mdl
  have hmono : ∫ S, (mdlLength S : ℝ) ∂(iidSampleMeasure D m) ≤
      ∫ S, (f1 S + f2 S) ∂(iidSampleMeasure D m) :=
    integral_mono_ae (integrable_mdlLength hD hm hint) (hf1.add hf2)
      ((ae_sampleConsistent_of_labelConsistent hD m).mono fun S hS ↦
        mdlLength_le_of_sampleConsistent hm hS hp)
  have hjensen : ∫ S, binEntropyBits (trainError S p) ∂(iidSampleMeasure D m) ≤
      binEntropyBits (popError D p) := by
    have hj := strictConcaveOn_binEntropyBits.concaveOn.le_map_integral
      continuous_binEntropyBits.continuousOn isClosed_Icc
      (ae_of_all _ fun S ↦ ⟨trainError_nonneg S p, trainError_le_one S p⟩) htrain_int hent_int
    rwa [integral_trainError_eq_popError hm p] at hj
  have if1 : ∫ S, f1 S ∂(iidSampleMeasure D m) =
      (p.length : ℝ) + (m : ℝ) * ∫ S, binEntropyBits (trainError S p) ∂(iidSampleMeasure D m) := by
    dsimp [f1]; rw [integral_add (integrable_const _) (hent_int.const_mul _), integral_const_mul,
      integral_const]; simp [probReal_univ]
  have if2 : ∫ S, f2 S ∂(iidSampleMeasure D m) =
      C_mdl * (Real.logb 2 m + Real.logb 2 (quenchedPrefixLen D m) + 1) := by
    dsimp [f2]; rw [integral_const_mul, integral_add hg1 (integrable_const _),
      integral_add (integrable_const _) hint, integral_const, integral_const]
    simp [probReal_univ, logb_quenchedPrefixLen]
  rw [integral_add hf1 hf2, if1, if2] at hmono
  linarith [mul_le_mul_of_nonneg_left hjensen (Nat.cast_nonneg (α := ℝ) m)]

/-- Infimum formulation of  (`paper_interpolation.tex:54-56`). -/
theorem expected_mdlLength_le_ciInf [IsProbabilityMeasure D] (hD : LabelConsistent D) {m : ℕ}
    (hm : 1 ≤ m)
    (hint : Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ)) (iidSampleMeasure D m)) :
    ∫ S, (mdlLength S : ℝ) ∂(iidSampleMeasure D m) ≤
      ⨅ p : {p : List Bool // IsTotalProg p},
        ((p.1.length : ℝ) + (m : ℝ) * binEntropyBits (popError D p.1) +
          C_mdl * (Real.logb 2 m + Real.logb 2 (quenchedPrefixLen D m) + 1)) := by
  have : Nonempty {p : List Bool // IsTotalProg p} := ⟨⟨defaultProg, isTotalProg_defaultProg⟩⟩
  exact le_ciInf fun p ↦ expected_mdlLength_le hD hm hint p.2

end MDLLength

/-! ### 4. Tightness of disambiguation prefix length (`paper_interpolation.tex:166`) -/

section PrefixLengthTightness

/-- **Tightness of disambiguation prefix length dependence** (`paper_interpolation.tex:166`): for
every `b ≥ 1`, there exist distinct `b`-bit strings `x₁ ≠ x₂` whose 2-point zero-padded sample
`![(padZeros x₁, false), (padZeros x₂, true)]` is disambiguated at length `b` yet admits no valid
interpolating oracle program of length strictly less than `log₂ b`. -/
theorem exists_pair_no_short_interpolator (b : ℕ) (hb : 1 ≤ b) :
    ∃ x₁ x₂ : Fin b → Bool, x₁ ≠ x₂ ∧
      let S : Fin 2 → (ℕ → Bool) × Bool := ![(padZeros x₁, false), (padZeros x₂, true)]
      Disambiguates S b ∧ disambigPrefixLen S ≤ b ∧
        (∀ p ∈ ValidOracleProg, (p.length : ℝ) < Real.logb 2 b → ¬Interpolates S p) ∧
        Real.logb 2 b ≤ (mdlLength S : ℝ) := by
  classical
  have hex_pair : ∃ x₁ x₂ : Fin b → Bool, x₁ ≠ x₂ ∧
      ∀ p ∈ ValidOracleProg, (p.length : ℝ) < Real.logb 2 b →
        ¬Interpolates ![(padZeros x₁, false), (padZeros x₂, true)] p := by
    rcases eq_or_lt_of_le hb with rfl | hb2
    · refine ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by simpa using congrFun h ⟨0, Nat.one_pos⟩,
        fun p hp hlt _ ↦ ?_⟩
      rw [Nat.cast_one, Real.logb_one] at hlt
      have hp_pos : (1 : ℝ) ≤ p.length := by
        exact_mod_cast List.length_pos_iff.mpr (fun hnil ↦ nil_notMem_validOracleProg (hnil ▸ hp))
      linarith
    · let L : ℕ := ⌈Real.logb 2 (b : ℝ)⌉₊
      have hL1 : 1 ≤ L := Nat.cast_le (α := ℝ).mp (by
        push_cast
        refine (?_ : (1 : ℝ) ≤ Real.logb 2 (b : ℝ)).trans (Nat.le_ceil _)
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hb2))
      let r : ℕ := L - 1
      have h2r_lt_b : 2 ^ r < b := by
        have hr_lt : (r : ℝ) < Real.logb 2 (b : ℝ) :=
          not_le.mp (mt Nat.ceil_le.mpr (by omega : ¬(L ≤ r)))
        have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr_lt
        rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hpow
        exact_mod_cast hpow
      let P := {σ : List Bool | σ ∈ ValidOracleProg ∧ σ.length ≤ r}
      have : Finite P := finite_mem_and_length_le ValidOracleProg r
      let _ : Fintype P := Fintype.ofFinite P
      have hP_card : Fintype.card P < b := by
        rw [← Nat.card_eq_fintype_card]
        exact (isPrefixFree_validOracleProg.natCard_length_le r).trans_lt h2r_lt_b
      let φ : (Fin b → Bool) → (P → Bool) := fun x q ↦ evalProgBool q.1 (padZeros x)
      have hcard_lt : Fintype.card (P → Bool) < Fintype.card (Fin b → Bool) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.pow_lt_pow_right one_lt_two hP_card
      rcases Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt with ⟨x₁, x₂, hne, hφ⟩
      refine ⟨x₁, x₂, hne, fun p hp hlt hInt ↦ ?_⟩
      have hp_lt_L : p.length < L := Nat.cast_lt.mp (hlt.trans_le (Nat.le_ceil _))
      have heq : evalProgBool p (padZeros x₁) = evalProgBool p (padZeros x₂) :=
        congrFun hφ ⟨p, hp, by omega⟩
      have h0 : evalProgBool p (padZeros x₁) = false := hInt.evalProgBool_eq 0
      have h1 : evalProgBool p (padZeros x₂) = true := hInt.evalProgBool_eq 1
      rw [h0, h1] at heq; exact Bool.false_ne_true heq
  rcases hex_pair with ⟨x₁, x₂, hne, hno⟩
  let S : Fin 2 → (ℕ → Bool) × Bool := ![(padZeros x₁, false), (padZeros x₂, true)]
  have hdis : Disambiguates S b := disambiguates_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · change prefixBits b (padZeros x₁) = prefixBits b (padZeros x₂) at hij
      rw [prefixBits_padZeros, prefixBits_padZeros, List.ofFn_inj] at hij; exact absurd hij hne
    · change prefixBits b (padZeros x₂) = prefixBits b (padZeros x₁) at hij
      rw [prefixBits_padZeros, prefixBits_padZeros, List.ofFn_inj] at hij; exact absurd hij.symm hne
    · rfl
  have hmdl_interp := interpolates_mdlProgram_of_sampleConsistent
    (exists_disambiguates_iff_sampleConsistent.mp ⟨b, hdis⟩)
  have hmdl_ge : Real.logb 2 b ≤ (mdlLength S : ℝ) := by
    by_contra hlt; rw [not_le, mdlLength_def] at hlt
    exact hno (mdlProgram S) (mdlProgram_mem_validOracleProg S) hlt hmdl_interp
  exact ⟨x₁, x₂, hne, hdis, disambigPrefixLen_le hdis, hno, hmdl_ge⟩

end PrefixLengthTightness

end Papers.arxiv_2302_07263

end
