module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa and Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", lipics-mfcs-2023-85, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.85. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_85.PiecewiseUpperBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.lipics_mfcs_2023_85.CircuitBuilders
import CslibFrontier.Computability.Circuit.Basic
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Tight Threshold Circuit Upper Bounds for `CD_n` and `EQ_n`

Formalizes Theorems 2 / 13 and Theorem 14 of Kei Uchizawa and Haruki Abe, "Exponential Lower
Bounds for Threshold Circuits of Sub-Linear Depth and Energy" (LIPIcs MFCS 2023,
`doi:10.4230/LIPIcs.MFCS.2023.85`):

* **Theorem 2 / Theorem 13** (`theorem13_small_n_counterexample`, `theorem13_cd_upper_bound`,
  `theorem2_cd_upper_bound`): refutes the literal `1 ≤ n < (e - 1) * (d - 1)` regime (where the
  weight bound `< 1` forces zero integer weights) and proves the sharp repaired upper bound for
  `CD_n` for all `2 ≤ e`, `2 ≤ d`, `(e - 1) * (d - 1) ≤ n` with exact depth `d`, energy `≤ e`,
  size `≤ (e - 1) * (d - 1) * 2 ^ (n / ((e - 1) * (d - 1)))`, and integer weight
  `≤ (n / ((e - 1) * (d - 1))) ^ 2`.
* **Theorem 14** (`theorem14_small_n_counterexample`, `theorem14_eq_upper_bound`): proves the
  corresponding small-`n` counterexample and sharp repaired upper bound for `EQ_n` for all
  `2 ≤ e`, `2 ≤ d`, `(e - 1) * (d - 1) ≤ n`.
-/

public section

namespace Papers.lipics_mfcs_2023_85

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Balanced Block Partition and Neural Set Lifting -/

private theorem combineInputs_eta {n : ℕ} (x : BitString (2 * n)) :
    combineInputs (fun i ↦ x ((inputSplit n).symm (.inl i)))
      (fun i ↦ x ((inputSplit n).symm (.inr i))) = x := by
  funext i
  obtain ⟨s, rfl⟩ := (inputSplit n).symm.surjective i
  cases s with
  | inl u => exact combineInputs_inl _ _ u
  | inr u => exact combineInputs_inr _ _ u

private theorem card_filter_fin_lt {z r : ℕ} (hr : r < z) :
    (Finset.univ.filter fun j : Fin z ↦ j.val < r).card = r := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have himg : (Finset.univ.filter fun j : Fin z ↦ j.val < r).image Fin.val = Finset.range r := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨j, hj, hv⟩ ↦ hv ▸ hj, fun hv ↦ ⟨⟨v, lt_trans hv hr⟩, hv, rfl⟩⟩
  rw [himg, Finset.card_range]

private def blockSize (n z : ℕ) (j : Fin z) : ℕ :=
  if j.val < n % z then n / z + 1 else n / z

private def blockStart (n z : ℕ) (j : Fin z) : ℕ :=
  if j.val < n % z then j.val * (n / z + 1)
  else (n % z) * (n / z + 1) + (j.val - n % z) * (n / z)

private theorem blockStart_add_size_le {n z : ℕ} (j : Fin z) :
    blockStart n z j + blockSize n z j ≤ n := by
  unfold blockStart blockSize
  set q := n / z
  set r := n % z
  have hqr : z * q + r = n := Nat.div_add_mod n z
  have hr_lt : r < z := Nat.mod_lt n (Nat.pos_of_ne_zero (Fin.pos j).ne')
  have hj_lt : j.val < z := j.isLt
  split_ifs with h
  · have h1 : (j.val + 1) * (q + 1) ≤ r * (q + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : r * (q + 1) ≤ z * q + r := by
      have : r ≤ z := hr_lt.le
      nlinarith
    linarith
  · have h1 : r ≤ j.val := by omega
    have h2 : j.val + 1 ≤ z := j.isLt
    have h3 : r * (q + 1) + (j.val - r) * q + q = (j.val + 1) * q + r := by zify [h1]; ring
    have h4 : (j.val + 1) * q ≤ z * q := Nat.mul_le_mul_right q h2
    omega

private def blockEmb {n z : ℕ} (j : Fin z) : Fin (blockSize n z j) ↪ Fin n where
  toFun t := ⟨blockStart n z j + t.val, lt_of_lt_of_le (by omega) (blockStart_add_size_le j)⟩
  inj' t₁ t₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private def balancedBlock (n z : ℕ) (j : Fin z) : Finset (Fin n) :=
  Finset.univ.map (blockEmb j)

private theorem balancedBlock_disjoint {n z : ℕ} :
    Pairwise fun j₁ j₂ : Fin z ↦ Disjoint (balancedBlock n z j₁) (balancedBlock n z j₂) := by
  intro j₁ j₂ hne
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  obtain ⟨t₁, _, rfl⟩ := Finset.mem_map.mp hi₁
  obtain ⟨t₂, _, heq⟩ := Finset.mem_map.mp hi₂
  have hval : blockStart n z j₁ + t₁.val = blockStart n z j₂ + t₂.val :=
    (congrArg Fin.val heq).symm
  have hmono : ∀ a b : Fin z, a < b → blockStart n z a + blockSize n z a ≤ blockStart n z b := by
    intro a b hab
    unfold blockStart blockSize
    set q := n / z
    set r := n % z
    have hab' : a.val < b.val := hab
    split_ifs with ha hb hb
    · have : a.val + 1 ≤ b.val := hab'
      nlinarith
    · have h1 : a.val * (q + 1) + (q + 1) = (a.val + 1) * (q + 1) := by ring
      have h2 : (a.val + 1) * (q + 1) ≤ r * (q + 1) := Nat.mul_le_mul_right _ ha
      omega
    · omega
    · have h1 : r ≤ a.val := by omega
      have h2 : a.val + 1 ≤ b.val := hab'
      have h3 : (a.val - r) + 1 ≤ b.val - r := by omega
      have h4 : (a.val - r) * q + q ≤ (b.val - r) * q := by nlinarith
      omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := hmono j₁ j₂ hlt; have := t₁.isLt; omega
  · have := hmono j₂ j₁ hgt; have := t₂.isLt; omega

private theorem balancedBlock_cover {n z : ℕ} (hz1 : 1 ≤ z) (hzn : z ≤ n) :
    Finset.univ.biUnion (balancedBlock n z) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  set q := n / z
  set r := n % z
  have hqr : z * q + r = n := Nat.div_add_mod n z
  have hq_pos : 1 ≤ q := Nat.div_pos hzn (by omega)
  have hr_lt : r < z := Nat.mod_lt n (by omega)
  have hi_lt : i.val < n := i.isLt
  by_cases hi : i.val < r * (q + 1)
  · have hj_lt : i.val / (q + 1) < z :=
      lt_trans (Nat.div_lt_of_lt_mul (by linarith)) hr_lt
    let j : Fin z := ⟨i.val / (q + 1), hj_lt⟩
    have hjr : j.val < r := Nat.div_lt_of_lt_mul (by linarith)
    refine ⟨j, Finset.mem_map.mpr ⟨⟨i.val % (q + 1), ?_⟩, Finset.mem_univ _, Fin.ext ?_⟩⟩
    · unfold blockSize; change i.val % (q + 1) < if j.val < r then q + 1 else q
      simp only [hjr, ↓reduceIte]; exact Nat.mod_lt _ (Nat.succ_pos q)
    · dsimp only [blockEmb]; unfold blockStart
      change (if j.val < r then j.val * (q + 1) else r * (q + 1) + (j.val - r) * q) +
        i.val % (q + 1) = i.val
      simp only [hjr, ↓reduceIte]
      have hdm := Nat.div_add_mod i.val (q + 1)
      dsimp only [j]; linarith
  · have hge : r * (q + 1) ≤ i.val := Nat.le_of_not_lt hi
    have hdiff_lt : i.val - r * (q + 1) < (z - r) * q := by
      have : r * (q + 1) + (z - r) * q = z * q + r := by zify [hr_lt.le]; ring
      omega
    have hdiv_lt : (i.val - r * (q + 1)) / q < z - r :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm q (z - r)]; exact hdiff_lt)
    have hj_lt : r + (i.val - r * (q + 1)) / q < z := Nat.add_lt_of_lt_sub' hdiv_lt
    let j : Fin z := ⟨r + (i.val - r * (q + 1)) / q, hj_lt⟩
    have hjr : ¬ (j.val < r) := by
      change ¬ (r + (i.val - r * (q + 1)) / q < r)
      exact Nat.not_lt_of_le (Nat.le_add_right r _)
    refine ⟨j, Finset.mem_map.mpr ⟨⟨(i.val - r * (q + 1)) % q, ?_⟩, Finset.mem_univ _, Fin.ext ?_⟩⟩
    · unfold blockSize; change (i.val - r * (q + 1)) % q < if j.val < r then q + 1 else q
      simp only [hjr, ↓reduceIte]; exact Nat.mod_lt _ (by omega)
    · dsimp only [blockEmb]; unfold blockStart
      change (if j.val < r then j.val * (q + 1) else r * (q + 1) + (j.val - r) * q) +
        (i.val - r * (q + 1)) % q = i.val
      simp only [hjr, ↓reduceIte]
      have hsub : j.val - r = (i.val - r * (q + 1)) / q := Nat.add_sub_cancel_left r _
      rw [hsub, mul_comm ((i.val - r * (q + 1)) / q) q, add_assoc, Nat.div_add_mod,
        Nat.add_sub_of_le hge]

private theorem blockSize_le_ceil {n z : ℕ} (hz1 : 1 ≤ z) (j : Fin z) :
    blockSize n z j ≤ (n + z - 1) / z := by
  unfold blockSize
  set q := n / z
  set r := n % z
  have hqr : z * q + r = n := Nat.div_add_mod n z
  split_ifs with h
  · have hr1 : 1 ≤ r := by omega
    have hmul : (q + 1) * z ≤ n + z - 1 := by
      have : (q + 1) * z = z * q + z := by ring
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  · exact Nat.div_le_div_right (by omega)

private noncomputable def liftNeuralSet {n m : ℕ} (emb : Fin m ↪ Fin n)
    (S : NeuralSet (2 * m)) : NeuralSet (2 * n) where
  size := S.size
  gates k :=
    { weight := combineWeights
        (fun i ↦ if h : ∃ t : Fin m, emb t = i then
          (S.gates k).weight ((inputSplit m).symm (.inl h.choose)) else 0)
        (fun i ↦ if h : ∃ t : Fin m, emb t = i then
          (S.gates k).weight ((inputSplit m).symm (.inr h.choose)) else 0)
      threshold := (S.gates k).threshold }

private theorem liftNeuralSet_weightedSum {n m : ℕ} (emb : Fin m ↪ Fin n)
    (S : NeuralSet (2 * m)) (k : Fin S.size) (a b : BitString n) :
    (∑ i : Fin (2 * n), (((liftNeuralSet emb S).gates k).weight i : ℝ) *
      (combineInputs a b i).toNat) =
    (∑ i : Fin (2 * m), (((S.gates k).weight i : ℝ) *
      (combineInputs (a ∘ emb) (b ∘ emb) i).toNat)) := by
  dsimp only [liftNeuralSet]
  rw [sum_combineWeights_combineInputs, sum_fin_two_mul]
  simp only [combineInputs_inl, combineInputs_inr, Function.comp_apply]
  congr 1
  · symm
    refine Finset.sum_of_injOn emb (fun t₁ _ t₂ _ h ↦ emb.injective h)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun i _ hnot ↦ ?_)
      (fun t _ ↦ ?_)
    · have hne : ¬ ∃ t : Fin m, emb t = i := fun ⟨t, ht⟩ ↦
        hnot ⟨t, Finset.mem_coe.mpr (Finset.mem_univ t), ht⟩
      simp [hne]
    · have hex : ∃ t' : Fin m, emb t' = emb t := ⟨t, rfl⟩
      have hch : hex.choose = t := emb.injective hex.choose_spec
      simp only [hex, ↓reduceDIte, hch]
  · symm
    refine Finset.sum_of_injOn emb (fun t₁ _ t₂ _ h ↦ emb.injective h)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun i _ hnot ↦ ?_)
      (fun t _ ↦ ?_)
    · have hne : ¬ ∃ t : Fin m, emb t = i := fun ⟨t, ht⟩ ↦
        hnot ⟨t, Finset.mem_coe.mpr (Finset.mem_univ t), ht⟩
      simp [hne]
    · have hex : ∃ t' : Fin m, emb t' = emb t := ⟨t, rfl⟩
      have hch : hex.choose = t := emb.injective hex.choose_spec
      simp only [hex, ↓reduceDIte, hch]

private theorem liftNeuralSet_maxWeight_le {n m w : ℕ} (emb : Fin m ↪ Fin n)
    {S : NeuralSet (2 * m)} (hwt : S.maxWeight ≤ w) :
    (liftNeuralSet emb S).maxWeight ≤ w := by
  rw [NeuralSet.maxWeight_le_iff]
  intro k
  rw [ThresholdGate.maxWeight_le_iff]
  intro i
  dsimp only [liftNeuralSet]
  refine natAbs_combineWeights_le (fun j ↦ ?_) (fun j ↦ ?_) i
  · split_ifs
    · exact (ThresholdGate.maxWeight_le_iff.mp ((NeuralSet.maxWeight_le_iff.mp hwt) k)) _
    · exact Nat.zero_le _
  · split_ifs
    · exact (ThresholdGate.maxWeight_le_iff.mp ((NeuralSet.maxWeight_le_iff.mp hwt) k)) _
    · exact Nat.zero_le _

private theorem liftNeuralSet_activeCount {n m : ℕ} (emb : Fin m ↪ Fin n)
    (S : NeuralSet (2 * m)) (a b : BitString n) :
    (liftNeuralSet emb S).activeCount (combineInputs a b) =
      S.activeCount (combineInputs (a ∘ emb) (b ∘ emb)) := by
  simp only [NeuralSet.activeCount_eq]
  change (Finset.univ.filter fun k : Fin S.size ↦
      ((liftNeuralSet emb S).gates k).eval (combineInputs a b) = true).card =
    (Finset.univ.filter fun k : Fin S.size ↦
      (S.gates k).eval (combineInputs (a ∘ emb) (b ∘ emb)) = true).card
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ThresholdGate.eval_eq, ThresholdGate.eval_eq]
  exact iff_of_eq (congrArg (fun s ↦ decide ((S.gates k).threshold ≤ s) = true)
    (liftNeuralSet_weightedSum emb S k a b))

/-! ### Theorem 2 / Theorem 13: Counterexample and Tight Upper Bound for `CD_n` -/

/-- **Counterexample to literal Theorem 2 / Theorem 13 (`1 ≤ n < (e - 1) * (d - 1)`)**:
when `n < (e - 1) * (d - 1)`, the weight bound `(w : ℝ) ≤ (n / ((e - 1) * (d - 1))) ^ 2 < 1`
forces integer weight `w = 0`, so no depth-`d` threshold circuit can compute `CD_n`. -/
theorem theorem13_small_n_counterexample {n e d : ℕ}
    (hn : 1 ≤ n) (hsmall : n < (e - 1) * (d - 1)) :
    ¬ ∃ (c : Circuit WeightedThreshold.signature (2 * n) 1) (w : ℕ),
      c.depth = d ∧
      HasIntWeightsLe c.program w ∧
      (w : ℝ) ≤ ((n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ)) ^ 2 ∧
      ComputesTwoPart c (coincidenceDetection n) := by
  rintro ⟨c, w, hdep, hwt, hwle, hcomp⟩
  have hd : 2 ≤ d := by
    by_contra hlt
    have hd0 : d - 1 = 0 := by omega
    rw [hd0, mul_zero] at hsmall; omega
  have hz_pos : (0 : ℝ) < (((e - 1) * (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (e - 1) * (d - 1))
  have hlt1 : (n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hz_pos]
    exact_mod_cast hsmall
  have hnn : 0 ≤ (n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ) := by positivity
  have hsq : ((n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ)) ^ 2 < 1 := by nlinarith
  have hw0 : w = 0 := by
    have : (w : ℝ) < 1 := lt_of_le_of_lt hwle hsq
    have : w < 1 := by exact_mod_cast this
    omega
  rw [hw0] at hwt
  let a0 : BitString n := fun _ ↦ false
  let a1 : BitString n := fun _ ↦ true
  have hconst := thresholdCircuitOutput_const_of_hasIntWeightsLe_zero c (by omega) hwt a0 a0 a1 a1
  rw [hcomp.apply a0 a0, hcomp.apply a1 a1, coincidenceDetection_false_left] at hconst
  have hcd1 : coincidenceDetection n a1 a1 = true := by
    rw [coincidenceDetection_eq_true_iff]
    exact ⟨⟨0, hn⟩, rfl, rfl⟩
  rw [hcd1] at hconst
  exact Bool.false_ne_true hconst

/-- Reindexing a sum over `{j : Fin m | j.val < k}` as a sum over `Fin k` when `k ≤ m`. -/
private theorem sum_filter_lt_eq_sum_fin {m k : ℕ} (hk : k ≤ m) (f : Fin m → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), f j =
      ∑ t : Fin k, f ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ := by
  symm
  refine Finset.sum_of_injOn
    (fun t : Fin k ↦ (⟨t.val, lt_of_lt_of_le t.isLt hk⟩ : Fin m))
    (fun t₁ _ t₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun t _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩))
    (fun j hj hnot ↦ ?_)
    (fun _ _ ↦ rfl)
  have hlt : j.val < k := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
  exact (hnot ⟨⟨j.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩).elim

/-- Weight-1 selective neural set for `CD_m` (`m ≥ 1`) of size `2 ^ m - 1` and excess margin
`< 1`. -/
private theorem exists_cdWeight1NeuralSet (m : ℕ) :
    ∃ S : NeuralSet (2 * m),
      S.size = 2 ^ m - 1 ∧
      S.maxWeight ≤ 1 ∧
      (∀ a b : BitString m,
        S.activeCount (combineInputs a b) = (coincidenceDetection m a b).toNat) ∧
      (∀ (k : Fin S.size) (x : BitString (2 * m)),
        (∑ i : Fin (2 * m), ((S.gates k).weight i : ℝ) * (x i).toNat) -
          (S.gates k).threshold < (1 : ℝ)) := by
  classical
  let sz : Fin m → ℕ := fun i ↦ 2 ^ i.val
  have hsum_sz : ∑ i : Fin m, sz i = 2 ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      dsimp only [sz] at ih ⊢
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
  let eBits (i : Fin m) : Fin (sz i) ≃ BitString i.val :=
    (Fintype.equivFinOfCardEq BitString.card).symm
  let eAll : (Σ i : Fin m, Fin (sz i)) ≃ Fin (2 ^ m - 1) :=
    finSigmaFinEquiv.trans (finCongr hsum_sz)
  let mkGate (i : Fin m) (c : BitString i.val) : ThresholdGate (2 * m) :=
    { weight := combineWeights
        (fun j ↦ if h : j.val < i.val then (if c ⟨j.val, h⟩ then 1 else -1)
          else if j = i then 1 else 0)
        (fun j ↦ if h : j.val < i.val then (if c ⟨j.val, h⟩ then -1 else 0)
          else if j = i then 1 else 0)
      threshold := (BitString.weight c : ℝ) + 2 }
  let S : NeuralSet (2 * m) :=
    ⟨2 ^ m - 1, fun k ↦ mkGate (eAll.symm k).1 (eBits (eAll.symm k).1 (eAll.symm k).2)⟩
  have hpot_le : ∀ (i : Fin m) (c : BitString i.val) (a b : BitString m),
      (∑ t : Fin (2 * m), ((mkGate i c).weight t : ℝ) * (combineInputs a b t).toNat) ≤
        (BitString.weight c : ℝ) + 2 ∧
      ((∑ t : Fin (2 * m), ((mkGate i c).weight t : ℝ) * (combineInputs a b t).toNat) =
        (BitString.weight c : ℝ) + 2 ↔
        (∀ (j : Fin m) (h : j.val < i.val),
          (c ⟨j.val, h⟩ = true ∧ a j = true ∧ b j = false) ∨
          (c ⟨j.val, h⟩ = false ∧ a j = false)) ∧
        a i = true ∧ b i = true) := by
    intro i c a b
    dsimp only [mkGate]
    rw [sum_combineWeights_combineInputs, ← Finset.sum_add_distrib]
    let term (j : Fin m) : ℝ :=
      ((if h : j.val < i.val then (if c ⟨j.val, h⟩ then (1 : ℤ) else -1)
          else if j = i then 1 else 0 : ℤ) : ℝ) * (a j).toNat +
      ((if h : j.val < i.val then (if c ⟨j.val, h⟩ then (-1 : ℤ) else 0)
          else if j = i then 1 else 0 : ℤ) : ℝ) * (b j).toNat
    let cap (j : Fin m) : ℝ :=
      if h : j.val < i.val then ((c ⟨j.val, h⟩).toNat : ℝ)
      else if j = i then 2 else 0
    have hsum_cap : ∑ j : Fin m, cap j = (BitString.weight c : ℝ) + 2 := by
      have hsplit : ∑ j : Fin m, cap j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < i.val), cap j) + cap i := by
        symm
        rw [add_comm, ← Finset.sum_insert (by simp)]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
        have h1 : ¬ (j.val < i.val) := fun h ↦
          hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have h2 : j ≠ i := fun h ↦ hnot (h ▸ Finset.mem_insert_self _ _)
        dsimp only [cap]; simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
      rw [hsplit]
      have hcap_i : cap i = 2 := by simp [cap]
      have hcap_lt : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < i.val), cap j =
          (BitString.weight c : ℝ) := by
        rw [sum_filter_lt_eq_sum_fin i.isLt.le, BitString.weight_eq_sum_toNat, Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [cap]; simp only [t.isLt, ↓reduceDIte]
      rw [hcap_lt, hcap_i]
    have hterm_le : ∀ j : Fin m, term j ≤ cap j := fun j ↦ by
      dsimp only [term, cap]
      by_cases h1 : j.val < i.val
      · simp only [h1, ↓reduceDIte]
        cases c ⟨j.val, h1⟩ <;> cases a j <;> cases b j <;> norm_num
      · by_cases h2 : j = i
        · subst h2; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
          cases a j <;> cases b j <;> norm_num
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]; norm_num
    have hterm_eq : ∀ j : Fin m, term j = cap j ↔
        (∀ h : j.val < i.val,
          (c ⟨j.val, h⟩ = true ∧ a j = true ∧ b j = false) ∨
          (c ⟨j.val, h⟩ = false ∧ a j = false)) ∧
        (j = i → a j = true ∧ b j = true) := fun j ↦ by
      dsimp only [term, cap]
      by_cases h1 : j.val < i.val
      · have hne : j ≠ i := fun h ↦ by subst h; exact lt_irrefl _ h1
        simp only [h1, ↓reduceDIte, hne, false_implies, and_true]
        cases hc : c ⟨j.val, h1⟩ <;> cases a j <;> cases b j <;> simp [hc]
        norm_num
      · by_cases h2 : j = i
        · subst h2
          simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, IsEmpty.forall_iff, true_and, true_implies]
          cases a j <;> cases b j <;> simp
          norm_num
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, IsEmpty.forall_iff, and_self, iff_true]
          norm_num
    refine ⟨(Finset.sum_le_sum fun j _ ↦ hterm_le j).trans hsum_cap.le, ?_⟩
    rw [← hsum_cap, Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hterm_le j)]
    constructor
    · intro hall
      refine ⟨fun j h ↦ ((hterm_eq j).mp (hall j (Finset.mem_univ j))).1 h,
        ((hterm_eq i).mp (hall i (Finset.mem_univ i))).2 rfl⟩
    · rintro ⟨hpref, hai, hbi⟩ j _
      rw [hterm_eq j]
      exact ⟨fun h ↦ hpref j h, fun hji ↦ hji ▸ ⟨hai, hbi⟩⟩
  refine ⟨S, rfl, ?_, ?_, ?_⟩
  · rw [NeuralSet.maxWeight_le_iff]
    intro k
    rw [ThresholdGate.maxWeight_le_iff]
    intro t
    dsimp only [S, mkGate]
    exact natAbs_combineWeights_le
      (fun j ↦ by split_ifs <;> decide) (fun j ↦ by split_ifs <;> decide) t
  · intro a b
    rw [NeuralSet.activeCount_eq]
    have hev : ∀ k : Fin (2 ^ m - 1),
        ((S.gates k).eval (combineInputs a b) = true) ↔
        (let i := (eAll.symm k).1
         let c := eBits i (eAll.symm k).2
         (∀ (j : Fin m) (h : j.val < i.val),
           (c ⟨j.val, h⟩ = true ∧ a j = true ∧ b j = false) ∨
           (c ⟨j.val, h⟩ = false ∧ a j = false)) ∧
         a i = true ∧ b i = true) := fun k ↦ by
      rw [ThresholdGate.eval_eq, decide_eq_true_iff]
      dsimp only [S]
      have ⟨hle, heq⟩ := hpot_le (eAll.symm k).1 (eBits (eAll.symm k).1 (eAll.symm k).2) a b
      rw [← heq]
      exact ⟨fun hge ↦ le_antisymm hle hge, fun h ↦ h.ge⟩
    by_cases hcd : ∃ i : Fin m, a i = true ∧ b i = true
    · have hcd_true : coincidenceDetection m a b = true :=
        (coincidenceDetection_eq_true_iff a b).mpr hcd
      rw [hcd_true]
      let posSet := Finset.univ.filter fun i : Fin m ↦ a i = true ∧ b i = true
      have hne : posSet.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := hcd; exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
      let i0 : Fin m := posSet.min' hne
      have hi0_true : a i0 = true ∧ b i0 = true := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hi0_min : ∀ j : Fin m, j.val < i0.val → ¬ (a j = true ∧ b j = true) := fun j hj htr ↦
        not_le_of_gt hj (Finset.min'_le posSet j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩))
      let c0 : BitString i0.val := fun t ↦ a ⟨t.val, lt_trans t.isLt i0.isLt⟩
      let k0 : Fin (2 ^ m - 1) := eAll ⟨i0, (eBits i0).symm c0⟩
      have hsing :
          (Finset.univ.filter fun k : Fin (2 ^ m - 1) ↦
            (S.gates k).eval (combineInputs a b) = true) = {k0} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hev]
        constructor
        · rintro ⟨hpref, hai, hbi⟩
          have hi_eq : (eAll.symm k).1 = i0 := by
            apply le_antisymm
            · by_contra hgt
              have hlt : i0.val < (eAll.symm k).1.val := Nat.lt_of_not_ge hgt
              rcases hpref i0 hlt with ⟨_, _, hb0⟩ | ⟨_, ha0⟩
              · rw [hi0_true.2] at hb0; exact Bool.false_ne_true hb0.symm
              · rw [hi0_true.1] at ha0; exact Bool.false_ne_true ha0.symm
            · exact Finset.min'_le posSet _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai, hbi⟩)
          have hsig : eAll.symm k = ⟨i0, (eBits i0).symm c0⟩ := by
            cases hsk : eAll.symm k with
            | mk idx1 idx2 =>
              rw [hsk] at hi_eq hpref
              dsimp at hi_eq
              subst hi_eq
              congr 1
              apply (eBits i0).injective
              rw [Equiv.apply_symm_apply]
              funext t
              have ht := hpref ⟨t.val, lt_trans t.isLt i0.isLt⟩ t.isLt
              dsimp only [c0]
              rcases ht with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
          exact eAll.symm.injective (by rw [hsig, Equiv.symm_apply_apply])
        · intro hk
          subst hk
          dsimp only [k0]
          rw [Equiv.symm_apply_apply]
          dsimp only
          rw [Equiv.apply_symm_apply]
          refine ⟨fun j hlt ↦ ?_, hi0_true.1, hi0_true.2⟩
          have hnot := hi0_min j hlt
          dsimp only [c0]
          cases ha : a j <;> cases hb : b j <;> simp_all
      change (Finset.univ.filter fun k : Fin (2 ^ m - 1) ↦
        (S.gates k).eval (combineInputs a b) = true).card = 1
      rw [hsing, Finset.card_singleton]
    · have hcd_false : coincidenceDetection m a b = false :=
        Bool.eq_false_iff.mpr (fun h ↦ hcd ((coincidenceDetection_eq_true_iff a b).mp h))
      rw [hcd_false]
      have hemp : (Finset.univ.filter fun k : Fin (2 ^ m - 1) ↦
          (S.gates k).eval (combineInputs a b) = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hk
        obtain ⟨_, hai, hbi⟩ := (hev k).mp hk
        exact hcd ⟨(eAll.symm k).1, hai, hbi⟩
      change (Finset.univ.filter fun k : Fin (2 ^ m - 1) ↦
        (S.gates k).eval (combineInputs a b) = true).card = 0
      rw [hemp, Finset.card_empty]
  · intro k x
    rw [← combineInputs_eta x]
    have hle := (hpot_le (eAll.symm k).1 (eBits (eAll.symm k).1 (eAll.symm k).2)
      (fun i ↦ x ((inputSplit m).symm (.inl i))) (fun i ↦ x ((inputSplit m).symm (.inr i)))).1
    dsimp only [S, mkGate]
    linarith

/-- Weight-2 selective neural set for `CD_m` (`m ≥ 1`) of size `2 ^ (m - 1)` and excess margin
`< 2`. -/
private theorem exists_cdWeight2NeuralSet (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : NeuralSet (2 * m),
      S.size = 2 ^ (m - 1) ∧
      S.maxWeight ≤ 2 ∧
      (∀ a b : BitString m,
        S.activeCount (combineInputs a b) = (coincidenceDetection m a b).toNat) ∧
      (∀ (k : Fin S.size) (x : BitString (2 * m)),
        (∑ i : Fin (2 * m), ((S.gates k).weight i : ℝ) * (x i).toNat) -
          (S.gates k).threshold < (2 : ℝ)) := by
  classical
  let sz : Fin m → ℕ := fun i ↦ if i.val = 0 then 1 else 2 ^ (i.val - 1)
  have hsum_sz : ∑ i : Fin m, sz i = 2 ^ (m - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    clear hm
    induction k with
    | zero => simp [sz]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      dsimp only [sz] at ih ⊢
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      ring
  let eBits (i : Fin m) : Fin (sz i) ≃ BitString (i.val - 1) :=
    (Fintype.equivFinOfCardEq (by
      rw [BitString.card]; dsimp only [sz]; split_ifs with h <;> simp [h])).symm
  let eAll : (Σ i : Fin m, Fin (sz i)) ≃ Fin (2 ^ (m - 1)) :=
    finSigmaFinEquiv.trans (finCongr hsum_sz)
  let mkGate (i : Fin m) (c : BitString (i.val - 1)) : ThresholdGate (2 * m) :=
    if i.val = 0 then
      { weight := combineWeights
          (fun j ↦ if j = i then 1 else 0) (fun j ↦ if j = i then 1 else 0)
        threshold := 2 }
    else
      { weight := combineWeights
          (fun j ↦ if h : j.val < i.val - 1 then (if c ⟨j.val, h⟩ then 2 else -2)
            else if j.val = i.val - 1 then -1
            else if j = i then 2 else 0)
          (fun j ↦ if h : j.val < i.val - 1 then (if c ⟨j.val, h⟩ then -2 else 0)
            else if j.val = i.val - 1 then -1
            else if j = i then 2 else 0)
        threshold := 2 * (BitString.weight c : ℝ) + 3 }
  let S : NeuralSet (2 * m) :=
    ⟨2 ^ (m - 1), fun k ↦ mkGate (eAll.symm k).1 (eBits (eAll.symm k).1 (eAll.symm k).2)⟩
  have hpot_props : ∀ (i : Fin m) (c : BitString (i.val - 1)) (a b : BitString m),
      (∑ t : Fin (2 * m), ((mkGate i c).weight t : ℝ) * (combineInputs a b t).toNat) -
        (mkGate i c).threshold < (2 : ℝ) ∧
      ((mkGate i c).eval (combineInputs a b) = true ↔
        (∀ (j : Fin m) (h : j.val < i.val - 1),
          (c ⟨j.val, h⟩ = true ∧ a j = true ∧ b j = false) ∨
          (c ⟨j.val, h⟩ = false ∧ a j = false)) ∧
        (∀ j : Fin m, j.val = i.val - 1 → i.val ≠ 0 → ¬ (a j = true ∧ b j = true)) ∧
        a i = true ∧ b i = true) := by
    intro i c a b
    dsimp only [mkGate]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte, ThresholdGate.eval_eq, decide_eq_true_iff,
        sum_combineWeights_combineInputs]
      have hx : ∑ j : Fin m, ((if j = i then (1 : ℤ) else 0 : ℤ) : ℝ) * (a j).toNat =
          ((a i).toNat : ℝ) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hy : ∑ j : Fin m, ((if j = i then (1 : ℤ) else 0 : ℤ) : ℝ) * (b j).toNat =
          ((b i).toNat : ℝ) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hx, hy]
      cases ha : a i <;> cases hb : b i <;> simp <;> norm_num
    · simp only [hi0, ↓reduceIte, ThresholdGate.eval_eq, decide_eq_true_iff,
        sum_combineWeights_combineInputs, ← Finset.sum_add_distrib]
      let p : Fin m := ⟨i.val - 1, by omega⟩
      let term (j : Fin m) : ℝ :=
        ((if h : j.val < i.val - 1 then (if c ⟨j.val, h⟩ then (2 : ℤ) else -2)
          else if j.val = i.val - 1 then -1
          else if j = i then 2 else 0 : ℤ) : ℝ) * (a j).toNat +
        ((if h : j.val < i.val - 1 then (if c ⟨j.val, h⟩ then (-2 : ℤ) else 0)
          else if j.val = i.val - 1 then -1
          else if j = i then 2 else 0 : ℤ) : ℝ) * (b j).toNat
      let cap (j : Fin m) : ℝ :=
        if h : j.val < i.val - 1 then 2 * ((c ⟨j.val, h⟩).toNat : ℝ)
        else if j.val = i.val - 1 then 0
        else if j = i then 4 else 0
      have hterm_le : ∀ j : Fin m, term j ≤ cap j := fun j ↦ by
        dsimp only [term, cap]
        by_cases h1 : j.val < i.val - 1
        · simp only [h1, ↓reduceDIte]
          cases c ⟨j.val, h1⟩ <;> cases a j <;> cases b j <;> norm_num
        · by_cases h2 : j.val = i.val - 1
          · simp only [h1, ↓reduceDIte]
            simp only [h2, ↓reduceIte]
            cases a j <;> cases b j <;> norm_num
          · by_cases h3 : j = i
            · subst h3; simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
              cases a j <;> cases b j <;> norm_num
            · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, h3]; norm_num
      have hsum_cap : ∑ j : Fin m, cap j = 2 * (BitString.weight c : ℝ) + 4 := by
        have hsplit : ∑ j : Fin m, cap j =
            (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < i.val - 1), cap j) + cap i := by
          symm
          rw [add_comm, ← Finset.sum_insert (by simp)]
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
          have h1 : ¬ (j.val < i.val - 1) := fun h ↦
            hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have h2 : j ≠ i := fun h ↦ hnot (h ▸ Finset.mem_insert_self _ _)
          dsimp only [cap]; split_ifs <;> simp_all
        rw [hsplit]
        have hcap_i : cap i = 4 := by
          dsimp only [cap]
          have h1 : ¬ (i.val < i.val - 1) := by omega
          have h2 : ¬ (i.val = i.val - 1) := by omega
          simp [h1, h2]
        have hcap_lt : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < i.val - 1), cap j =
            2 * (BitString.weight c : ℝ) := by
          rw [sum_filter_lt_eq_sum_fin (by have := i.isLt; omega),
            BitString.weight_eq_sum_toNat, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [cap]; simp only [t.isLt, ↓reduceDIte]
        rw [hcap_lt, hcap_i]
      have htot_le : ∑ j : Fin m, term j ≤ 2 * (BitString.weight c : ℝ) + 4 :=
        (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans hsum_cap.le
      refine ⟨by linarith, ?_⟩
      have hgap_ge2_of_pref : ∀ (j : Fin m) (h : j.val < i.val - 1),
          ¬ ((c ⟨j.val, h⟩ = true ∧ a j = true ∧ b j = false) ∨
             (c ⟨j.val, h⟩ = false ∧ a j = false)) →
          term j + 2 ≤ cap j := by
        intro j h hnot
        dsimp only [term, cap]
        simp only [h, ↓reduceDIte]
        cases hc : c ⟨j.val, h⟩ <;> cases ha : a j <;> cases hb : b j <;> simp_all
      have hgap_ge2_of_p : ∀ j : Fin m, j.val = i.val - 1 → a j = true → b j = true →
          term j + 2 ≤ cap j := by
        intro j hj ha hb
        dsimp only [term, cap]
        have hnot : ¬ (j.val < i.val - 1) := by omega
        simp only [hnot, ↓reduceDIte]
        simp only [hj, ↓reduceIte, ha, hb, Bool.toNat_true]
        norm_num
      have hgap_ge2_of_i : ¬ (a i = true ∧ b i = true) → term i + 2 ≤ cap i := by
        intro hnot
        dsimp only [term, cap]
        have h1 : ¬ (i.val < i.val - 1) := by omega
        have h2 : ¬ (i.val = i.val - 1) := by omega
        simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
        cases ha : a i <;> cases hb : b i <;> simp_all <;> norm_num
      have hsum_le_of_gap : ∀ j₀ : Fin m, term j₀ + 2 ≤ cap j₀ →
          ∑ j : Fin m, term j ≤ 2 * (BitString.weight c : ℝ) + 2 := by
        intro j₀ hj₀
        have hsum_gap : ∑ j : Fin m, (cap j - term j) ≥ 2 := by
          have h1 : 2 ≤ cap j₀ - term j₀ := by linarith
          exact h1.trans (Finset.single_le_sum
            (f := fun j : Fin m ↦ cap j - term j)
            (fun j _ ↦ sub_nonneg.mpr (hterm_le j)) (Finset.mem_univ j₀))
        rw [Finset.sum_sub_distrib, hsum_cap] at hsum_gap
        linarith
      constructor
      · intro hge
        refine ⟨fun j h ↦ ?_, fun j hj _ htr ↦ ?_, ?_⟩
        · by_contra hnot
          have := hsum_le_of_gap j (hgap_ge2_of_pref j h hnot)
          linarith
        · have := hsum_le_of_gap j (hgap_ge2_of_p j hj htr.1 htr.2)
          linarith
        · by_contra hnot
          have := hsum_le_of_gap i (hgap_ge2_of_i hnot)
          linarith
      · rintro ⟨hpref, hp, hai, hbi⟩
        have hgap_le : ∀ j : Fin m, cap j - term j ≤ if j = p then 1 else 0 := by
          intro j
          by_cases h1 : j.val < i.val - 1
          · have hnep : j ≠ p := fun h ↦ by subst h; dsimp [p] at h1; omega
            simp only [hnep, ↓reduceIte]
            dsimp only [term, cap]; simp only [h1, ↓reduceDIte]
            rcases hpref j h1 with ⟨hc, ha, hb⟩ | ⟨hc, ha⟩
            · simp [hc, ha, hb]
            · cases b j <;> simp [hc, ha]
          · by_cases h2 : j.val = i.val - 1
            · have heqp : j = p := Fin.ext h2
              simp only [heqp, ↓reduceIte]
              dsimp only [term, cap]
              have h1' : ¬ (p.val < i.val - 1) := by dsimp [p]; omega
              have h2' : p.val = i.val - 1 := rfl
              simp only [h1', ↓reduceDIte]
              simp only [h2', ↓reduceIte]
              have hnp := hp p rfl hi0
              cases ha : a p <;> cases hb : b p <;> simp_all
            · have hnep : j ≠ p := fun h ↦ h2 (by rw [h])
              simp only [hnep, ↓reduceIte]
              dsimp only [term, cap]
              simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
              by_cases h3 : j = i
              · subst h3; simp [hai, hbi]; norm_num
              · simp [h3]
        have hsum_gap : ∑ j : Fin m, (cap j - term j) ≤ 1 := by
          calc ∑ j : Fin m, (cap j - term j)
              ≤ ∑ j : Fin m, (if j = p then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun j _ ↦ hgap_le j
            _ = 1 := by simp
        rw [Finset.sum_sub_distrib, hsum_cap] at hsum_gap
        linarith
  refine ⟨S, rfl, ?_, ?_, ?_⟩
  · rw [NeuralSet.maxWeight_le_iff]
    intro k
    rw [ThresholdGate.maxWeight_le_iff]
    intro t
    dsimp only [S, mkGate]
    split_ifs
    · exact natAbs_combineWeights_le (fun _ ↦ by split_ifs <;> decide)
        (fun _ ↦ by split_ifs <;> decide) t
    · exact natAbs_combineWeights_le (fun _ ↦ by split_ifs <;> decide)
        (fun _ ↦ by split_ifs <;> decide) t
  · intro a b
    rw [NeuralSet.activeCount_eq]
    by_cases hcd : ∃ i : Fin m, a i = true ∧ b i = true
    · have hcd_true : coincidenceDetection m a b = true :=
        (coincidenceDetection_eq_true_iff a b).mpr hcd
      rw [hcd_true]
      let posSet := Finset.univ.filter fun i : Fin m ↦ a i = true ∧ b i = true
      have hne : posSet.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := hcd; exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
      let i0 : Fin m := posSet.min' hne
      have hi0_true : a i0 = true ∧ b i0 = true := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hi0_min : ∀ j : Fin m, j.val < i0.val → ¬ (a j = true ∧ b j = true) := fun j hj htr ↦
        not_le_of_gt hj (Finset.min'_le posSet j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩))
      let c0 : BitString (i0.val - 1) :=
        fun t ↦ a ⟨t.val, by have := t.isLt; have := i0.isLt; omega⟩
      let k0 : Fin (2 ^ (m - 1)) := eAll ⟨i0, (eBits i0).symm c0⟩
      have hsing :
          (Finset.univ.filter fun k : Fin (2 ^ (m - 1)) ↦
            (S.gates k).eval (combineInputs a b) = true) = {k0} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        dsimp only [S]
        rw [(hpot_props (eAll.symm k).1 (eBits (eAll.symm k).1 (eAll.symm k).2) a b).2]
        constructor
        · rintro ⟨hpref, hp, hai, hbi⟩
          have hi_eq : (eAll.symm k).1 = i0 := by
            apply le_antisymm
            · by_contra hgt
              have hlt : i0.val < (eAll.symm k).1.val := Nat.lt_of_not_ge hgt
              by_cases heq1 : i0.val = (eAll.symm k).1.val - 1
              · exact hp i0 heq1 (by omega) hi0_true
              · have hlt1 : i0.val < (eAll.symm k).1.val - 1 := by omega
                rcases hpref i0 hlt1 with ⟨_, _, hb0⟩ | ⟨_, ha0⟩
                · rw [hi0_true.2] at hb0; exact Bool.false_ne_true hb0.symm
                · rw [hi0_true.1] at ha0; exact Bool.false_ne_true ha0.symm
            · exact Finset.min'_le posSet _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai, hbi⟩)
          have hsig : eAll.symm k = ⟨i0, (eBits i0).symm c0⟩ := by
            cases hsk : eAll.symm k with
            | mk idx1 idx2 =>
              rw [hsk] at hi_eq hpref
              dsimp at hi_eq
              subst hi_eq
              congr 1
              apply (eBits i0).injective
              rw [Equiv.apply_symm_apply]
              funext t
              have ht := hpref ⟨t.val, by have := t.isLt; have := i0.isLt; omega⟩ t.isLt
              dsimp only [c0]
              rcases ht with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
          exact eAll.symm.injective (by rw [hsig, Equiv.symm_apply_apply])
        · intro hk
          subst hk
          dsimp only [k0]
          rw [Equiv.symm_apply_apply]
          dsimp only
          rw [Equiv.apply_symm_apply]
          refine ⟨fun j hlt ↦ ?_, fun j hj hne0 ↦ hi0_min j (by omega), hi0_true.1, hi0_true.2⟩
          have hnot := hi0_min j (by omega)
          dsimp only [c0]
          cases ha : a j <;> cases hb : b j <;> simp_all
      change (Finset.univ.filter fun k : Fin (2 ^ (m - 1)) ↦
        (S.gates k).eval (combineInputs a b) = true).card = 1
      rw [hsing, Finset.card_singleton]
    · have hcd_false : coincidenceDetection m a b = false :=
        Bool.eq_false_iff.mpr (fun h ↦ hcd ((coincidenceDetection_eq_true_iff a b).mp h))
      rw [hcd_false]
      have hemp : (Finset.univ.filter fun k : Fin (2 ^ (m - 1)) ↦
          (S.gates k).eval (combineInputs a b) = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hk
        dsimp only [S] at hk
        obtain ⟨_, _, hai, hbi⟩ :=
          (hpot_props (eAll.symm k).1 (eBits (eAll.symm k).1 (eAll.symm k).2) a b).2.mp hk
        exact hcd ⟨(eAll.symm k).1, hai, hbi⟩
      change (Finset.univ.filter fun k : Fin (2 ^ (m - 1)) ↦
        (S.gates k).eval (combineInputs a b) = true).card = 0
      rw [hemp, Finset.card_empty]
  · intro k x
    rw [← combineInputs_eta x]
    exact (hpot_props (eAll.symm k).1 (eBits (eAll.symm k).1 (eAll.symm k).2)
      (fun i ↦ x ((inputSplit m).symm (.inl i))) (fun i ↦ x ((inputSplit m).symm (.inr i)))).1

/-- Analytic bound used in Theorem 13 when `n / z = 1`: for every `u ≥ 0`,
`1 + 2 * u + 1 / 2 ≤ 2 * 2 ^ u`. -/
private theorem linear_le_two_mul_rpow_two {u : ℝ} (hu : 0 ≤ u) :
    1 + 2 * u + (1 : ℝ) / 2 ≤ 2 * (2 : ℝ) ^ u := by
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ht_nn : 0 ≤ u * Real.log 2 := mul_nonneg hu (by linarith)
  have hexp : 1 + u * Real.log 2 + (u * Real.log 2) ^ 2 / 2 ≤ Real.exp (u * Real.log 2) := by
    have hsum := Real.sum_le_exp_of_nonneg ht_nn 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hrpow : (2 : ℝ) ^ u = Real.exp (u * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [hrpow]
  have hquad : 0 ≤ (0.5 : ℝ) - 0.62 * u + 0.4761 * u ^ 2 := by
    nlinarith [sq_nonneg (0.69 * u - 0.45)]
  have hmul : 0.69 * u ≤ u * Real.log 2 := by nlinarith
  have hsq : (0.69 * u) ^ 2 ≤ (u * Real.log 2) ^ 2 := by nlinarith
  nlinarith

/-- **Repaired Theorem 13 (Theorem 2 restated)**: for ALL integers `2 ≤ e`, `2 ≤ d`, and
`(e - 1) * (d - 1) ≤ n`, `CD_n` is computable by a threshold circuit of exact depth `d`,
energy at most `e`, size at most `(e - 1) * (d - 1) * 2 ^ (n / ((e - 1) * (d - 1)))`, and
integer weight at most `(n / ((e - 1) * (d - 1))) ^ 2`. -/
theorem theorem13_cd_upper_bound {n e d : ℕ}
    (he : 2 ≤ e) (hd : 2 ≤ d) (hn : (e - 1) * (d - 1) ≤ n) :
    ∃ (c : Circuit WeightedThreshold.signature (2 * n) 1) (w : ℕ),
      (c.size : ℝ) ≤
        (((e - 1) * (d - 1) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ)) ∧
      c.depth = d ∧
      WeightedThreshold.gateActivity c.program ≤ e ∧
      HasIntWeightsLe c.program w ∧
      (w : ℝ) ≤ ((n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ)) ^ 2 ∧
      ComputesTwoPart c (coincidenceDetection n) := by
  classical
  set z := (e - 1) * (d - 1)
  have he1 : 1 ≤ e - 1 := by omega
  have hd1 : 1 ≤ d - 1 := by omega
  have hz1 : 1 ≤ z := Nat.mul_pos he1 hd1
  have hdz : d - 1 ≤ z := Nat.le_mul_of_pos_left (d - 1) he1
  set q := n / z
  set r := n % z
  have hqr : z * q + r = n := Nat.div_add_mod n z
  have hq1 : 1 ≤ q := Nat.div_pos hn (by omega)
  have hr_lt : r < z := Nat.mod_lt n (by omega)
  let D : PiecewiseDecomp n z (coincidenceDetection n) :=
    { blocks := balancedBlock n z
      pieces := fun j x y ↦ coincidenceDetection (blockSize n z j) (x ∘ blockEmb j) (y ∘ blockEmb j)
      disjoint := balancedBlock_disjoint
      cover := balancedBlock_cover hz1 hn
      card_le := fun j ↦ by
        rw [balancedBlock, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        exact blockSize_le_ceil hz1 j
      dependsOn := fun j x₁ y₁ x₂ y₂ h ↦ by
        have hcomp_x : x₁ ∘ blockEmb j = x₂ ∘ blockEmb j := funext fun t ↦
          (h (blockEmb j t) (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩)).1
        have hcomp_y : y₁ ∘ blockEmb j = y₂ ∘ blockEmb j := funext fun t ↦
          (h (blockEmb j t) (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩)).2
        rw [hcomp_x, hcomp_y]
      negated := false
      eval_eq := fun x y ↦ by
        rw [Bool.eq_iff_iff, coincidenceDetection_eq_true_iff]
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
          coincidenceDetection_eq_true_iff]
        constructor
        · rintro ⟨i, hxi, hyi⟩
          have hi : i ∈ Finset.univ.biUnion (balancedBlock n z) := by
            rw [balancedBlock_cover hz1 hn]; exact Finset.mem_univ i
          obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
          obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hij
          exact ⟨j, t, hxi, hyi⟩
        · rintro ⟨j, t, hxt, hyt⟩
          exact ⟨blockEmb j t, hxt, hyt⟩ }
  have hbs_pos : ∀ j : Fin z, 1 ≤ blockSize n z j := fun j ↦ by
    unfold blockSize; change 1 ≤ if j.val < r then q + 1 else q; split_ifs <;> omega
  have hzr_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  by_cases hq_eq : q = 1
  · choose S0 hS0_sz hS0_wt hS0_comp hS0_marg using
      fun j : Fin z ↦ exists_cdWeight1NeuralSet (blockSize n z j)
    let S : Fin z → NeuralSet (2 * n) := fun j ↦ liftNeuralSet (blockEmb j) (S0 j)
    have hS_pos : ∀ j : Fin z, 1 ≤ (S j).size := fun j ↦ by
      change 1 ≤ (S0 j).size
      rw [hS0_sz j]
      have h2 : 2 ≤ 2 ^ blockSize n z j :=
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ blockSize n z j := Nat.pow_le_pow_right (by decide) (hbs_pos j)
      omega
    have hS_marg : ∀ (j : Fin z) (t : Fin (S j).size) (x : BitString (2 * n)),
        (∑ i : Fin (2 * n), (((S j).gates t).weight i : ℝ) * (x i).toNat) -
          ((S j).gates t).threshold < ((1 : ℕ) : ℝ) := by
      intro j t x
      rw [← combineInputs_eta x, Nat.cast_one]
      let a : BitString n := fun i ↦ x ((inputSplit n).symm (.inl i))
      let b : BitString n := fun i ↦ x ((inputSplit n).symm (.inr i))
      have ht := hS0_marg j t (combineInputs (a ∘ blockEmb j) (b ∘ blockEmb j))
      rw [← liftNeuralSet_weightedSum (blockEmb j) (S0 j) t a b] at ht
      exact ht
    obtain ⟨c, hcs, _, hcd_eq, hca, hcw, hcc⟩ :=
      buildLayeredPiecewiseCircuit he hd le_rfl (W_inh := 1) (w_bound := 1) le_rfl le_rfl D S
        (fun j ↦ liftNeuralSet_maxWeight_le (blockEmb j) (hS0_wt j))
        (fun j a b ↦ by
          dsimp only [S, D]
          rw [liftNeuralSet_activeCount, hS0_comp j])
        hS_marg
    have hsum_sz : ∑ j : Fin z, (S j).size = z + 2 * r := by
      have hterm : ∀ j : Fin z, (S j).size = if j.val < r then 3 else 1 := fun j ↦ by
        change (S0 j).size = _
        rw [hS0_sz j]
        unfold blockSize
        change 2 ^ (if j.val < r then q + 1 else q) - 1 = _
        split_ifs <;> simp [hq_eq]
      calc ∑ j : Fin z, (S j).size
          = ∑ j : Fin z, (if j.val < r then 3 else 1) := Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = ∑ j : Fin z, (1 + if j.val < r then 2 else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
        _ = z + ∑ j : Fin z, (if j.val < r then 2 else 0) := by
            rw [Finset.sum_add_distrib]; simp
        _ = z + 2 * r := by
            congr 1
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
              mul_comm, card_filter_fin_lt hr_lt]
    have hsize_le : (c.size : ℝ) ≤ (z : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (z : ℝ)) := by
      rw [hcs, hsum_sz]
      have hn_eq : (n : ℝ) = (z : ℝ) + (r : ℝ) := by
        have : n = z + r := by rw [hq_eq, mul_one] at hqr; omega
        exact_mod_cast this
      have hdiv_eq : (n : ℝ) / (z : ℝ) = 1 + (r : ℝ) / (z : ℝ) := by
        rw [hn_eq, add_div, div_self hzr_pos.ne']
      rw [hdiv_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      by_cases hr0 : r = 0
      · rw [hr0]
        simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one, mul_zero, add_zero]
        have hz1r : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
        push_cast; linarith
      · have hz2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 2 ≤ z)
        have hu_nn : 0 ≤ (r : ℝ) / (z : ℝ) := by positivity
        have hlin := linear_le_two_mul_rpow_two hu_nn
        have hmul := mul_le_mul_of_nonneg_left hlin hzr_pos.le
        have hcancel : (z : ℝ) * ((r : ℝ) / (z : ℝ)) = (r : ℝ) := mul_div_cancel₀ _ hzr_pos.ne'
        push_cast
        nlinarith
    have hw_bound : ((1 : ℕ) : ℝ) ≤ ((n : ℝ) / (z : ℝ)) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) / (z : ℝ) := by
        rw [one_le_div hzr_pos]; exact_mod_cast hn
      rw [Nat.cast_one]; nlinarith
    exact ⟨c, 1, hsize_le, hcd_eq hdz hS_pos, hca, hcw, hw_bound, hcc⟩
  · have hq2 : 2 ≤ q := by omega
    choose S0 hS0_sz hS0_wt hS0_comp hS0_marg using
      fun j : Fin z ↦ exists_cdWeight2NeuralSet (blockSize n z j) (hbs_pos j)
    let S : Fin z → NeuralSet (2 * n) := fun j ↦ liftNeuralSet (blockEmb j) (S0 j)
    have hS_pos : ∀ j : Fin z, 1 ≤ (S j).size := fun j ↦ by
      change 1 ≤ (S0 j).size
      rw [hS0_sz j]
      exact Nat.one_le_pow _ 2 (by decide)
    have hS_marg : ∀ (j : Fin z) (t : Fin (S j).size) (x : BitString (2 * n)),
        (∑ i : Fin (2 * n), (((S j).gates t).weight i : ℝ) * (x i).toNat) -
          ((S j).gates t).threshold < ((2 : ℕ) : ℝ) := by
      intro j t x
      rw [← combineInputs_eta x, Nat.cast_ofNat]
      let a : BitString n := fun i ↦ x ((inputSplit n).symm (.inl i))
      let b : BitString n := fun i ↦ x ((inputSplit n).symm (.inr i))
      have ht := hS0_marg j t (combineInputs (a ∘ blockEmb j) (b ∘ blockEmb j))
      rw [← liftNeuralSet_weightedSum (blockEmb j) (S0 j) t a b] at ht
      exact ht
    obtain ⟨c, hcs, _, hcd_eq, hca, hcw, hcc⟩ :=
      buildLayeredPiecewiseCircuit he hd le_rfl (W_inh := 2) (w_bound := 2) (by decide) le_rfl D S
        (fun j ↦ liftNeuralSet_maxWeight_le (blockEmb j) (hS0_wt j))
        (fun j a b ↦ by
          dsimp only [S, D]
          rw [liftNeuralSet_activeCount, hS0_comp j])
        hS_marg
    have hsum_sz : ∑ j : Fin z, (S j).size = (z + r) * 2 ^ (q - 1) := by
      have hterm : ∀ j : Fin z, (S j).size =
          2 ^ (q - 1) + if j.val < r then 2 ^ (q - 1) else 0 := fun j ↦ by
        change (S0 j).size = _
        rw [hS0_sz j]
        unfold blockSize
        change 2 ^ ((if j.val < r then q + 1 else q) - 1) = _
        split_ifs with h
        · have : q + 1 - 1 = (q - 1) + 1 := by omega
          rw [this, pow_succ]; ring
        · omega
      calc ∑ j : Fin z, (S j).size
          = ∑ j : Fin z, (2 ^ (q - 1) + if j.val < r then 2 ^ (q - 1) else 0) :=
            Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = z * 2 ^ (q - 1) + ∑ j : Fin z, (if j.val < r then 2 ^ (q - 1) else 0) := by
            rw [Finset.sum_add_distrib]; simp
        _ = z * 2 ^ (q - 1) + r * 2 ^ (q - 1) := by
            congr 1
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
              card_filter_fin_lt hr_lt]
        _ = (z + r) * 2 ^ (q - 1) := by ring
    have hsize_nat : c.size ≤ z * 2 ^ q := by
      rw [hcs, hsum_sz]
      have h1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ 2 (by decide)
      have h2 : z + r + 1 ≤ 2 * z := by omega
      have hpow : 2 * 2 ^ (q - 1) = 2 ^ q := by
        have : q = (q - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        ring
      calc (z + r) * 2 ^ (q - 1) + 1
          ≤ (z + r + 1) * 2 ^ (q - 1) := by nlinarith
        _ ≤ (2 * z) * 2 ^ (q - 1) := Nat.mul_le_mul_right _ h2
        _ = z * (2 * 2 ^ (q - 1)) := by ring
        _ = z * 2 ^ q := by rw [hpow]
    have hsize_le : (c.size : ℝ) ≤ (z : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (z : ℝ)) := by
      have hq_le : (q : ℝ) ≤ (n : ℝ) / (z : ℝ) := by
        rw [le_div_iff₀ hzr_pos]
        exact_mod_cast (by nlinarith : q * z ≤ n)
      calc (c.size : ℝ) ≤ ((z * 2 ^ q : ℕ) : ℝ) := by exact_mod_cast hsize_nat
        _ = (z : ℝ) * (2 : ℝ) ^ (q : ℝ) := by push_cast; rw [Real.rpow_natCast]
        _ ≤ (z : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (z : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le) hzr_pos.le
    have hw_bound : ((2 : ℕ) : ℝ) ≤ ((n : ℝ) / (z : ℝ)) ^ 2 := by
      have hge2 : (2 : ℝ) ≤ (n : ℝ) / (z : ℝ) := by
        rw [le_div_iff₀ hzr_pos]
        exact_mod_cast (by nlinarith : 2 * z ≤ n)
      norm_num; nlinarith
    exact ⟨c, 2, hsize_le, hcd_eq hdz hS_pos, hca, hcw, hw_bound, hcc⟩

/-- **Theorem 2 (restatement of Theorem 13)**: tight upper bound for `CD_n`. -/
theorem theorem2_cd_upper_bound {n e d : ℕ}
    (he : 2 ≤ e) (hd : 2 ≤ d) (hn : (e - 1) * (d - 1) ≤ n) :
    ∃ (c : Circuit WeightedThreshold.signature (2 * n) 1) (w : ℕ),
      (c.size : ℝ) ≤
        (((e - 1) * (d - 1) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ)) ∧
      c.depth = d ∧
      WeightedThreshold.gateActivity c.program ≤ e ∧
      HasIntWeightsLe c.program w ∧
      (w : ℝ) ≤ ((n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ)) ^ 2 ∧
      ComputesTwoPart c (coincidenceDetection n) :=
  theorem13_cd_upper_bound he hd hn

/-! ### Theorem 14: Counterexample and Tight Upper Bound for `EQ_n` -/

/-- **Counterexample to literal Theorem 14 (`1 ≤ n < (e - 1) * (d - 1)`)**:
when `n < (e - 1) * (d - 1)`, the weight bound `(w : ℝ) ≤ n / ((e - 1) * (d - 1)) < 1` forces
integer weight `w = 0`, so no depth-`d` (`2 ≤ d`) threshold circuit can compute `EQ_n`. -/
theorem theorem14_small_n_counterexample {n e d : ℕ}
    (hn : 1 ≤ n) (hsmall : n < (e - 1) * (d - 1)) :
    ¬ ∃ (c : Circuit WeightedThreshold.signature (2 * n) 1) (w : ℕ),
      c.depth = d ∧
      HasIntWeightsLe c.program w ∧
      (w : ℝ) ≤ (n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ) ∧
      ComputesTwoPart c (equalityFun n) := by
  rintro ⟨c, w, hdep, hwt, hwle, hcomp⟩
  have hd : 2 ≤ d := by
    by_contra hlt
    have hd0 : d - 1 = 0 := by omega
    rw [hd0, mul_zero] at hsmall; omega
  have hz_pos : (0 : ℝ) < (((e - 1) * (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (e - 1) * (d - 1))
  have hlt1 : (n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hz_pos]
    exact_mod_cast hsmall
  have hw0 : w = 0 := by
    have : (w : ℝ) < 1 := lt_of_le_of_lt hwle hlt1
    have : w < 1 := by exact_mod_cast this
    omega
  rw [hw0] at hwt
  let a0 : BitString n := fun _ ↦ false
  let a1 : BitString n := fun _ ↦ true
  have hconst := thresholdCircuitOutput_const_of_hasIntWeightsLe_zero c (by omega) hwt a0 a0 a0 a1
  rw [hcomp.apply a0 a0, hcomp.apply a0 a1] at hconst
  have heq00 : equalityFun n a0 a0 = true := (equalityFun_eq_true_iff a0 a0).mpr rfl
  have heq01 : equalityFun n a0 a1 = false := Bool.eq_false_iff.mpr fun h ↦ by
    have hfun := (equalityFun_eq_true_iff a0 a1).mp h
    have := congrFun hfun ⟨0, hn⟩
    exact Bool.false_ne_true this
  rw [heq00, heq01] at hconst
  exact Bool.false_ne_true hconst.symm

/-- Weight-1 selective neural set for `!EQ_m` (`m ≥ 1`) of size `2 ^ (m + 1) - 2` and excess
margin `< 1`. -/
private theorem exists_neqWeight1NeuralSet (m : ℕ) :
    ∃ S : NeuralSet (2 * m),
      S.size = 2 ^ (m + 1) - 2 ∧
      S.maxWeight ≤ 1 ∧
      (∀ a b : BitString m, S.activeCount (combineInputs a b) = (!(equalityFun m a b)).toNat) ∧
      (∀ (k : Fin S.size) (x : BitString (2 * m)),
        (∑ i : Fin (2 * m), ((S.gates k).weight i : ℝ) * (x i).toNat) -
          (S.gates k).threshold < (1 : ℝ)) := by
  classical
  let sz : Fin m → ℕ := fun i ↦ 2 ^ (i.val + 1)
  have hsum_sz : ∑ i : Fin m, sz i = 2 ^ (m + 1) - 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      dsimp only [sz] at ih ⊢
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have h1 : 2 ≤ 2 ^ (m + 1) :=
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
      omega
  let eBits (i : Fin m) : Fin (sz i) ≃ BitString i.val × Bool :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, BitString.card, Fintype.card_bool]
      dsimp only [sz]; rw [pow_succ])).symm
  let eAll : (Σ i : Fin m, Fin (sz i)) ≃ Fin (2 ^ (m + 1) - 2) :=
    finSigmaFinEquiv.trans (finCongr hsum_sz)
  let mkGate (i : Fin m) (cb : BitString i.val × Bool) : ThresholdGate (2 * m) :=
    { weight := combineWeights
        (fun j ↦ if h : j.val < i.val then (if cb.1 ⟨j.val, h⟩ then 1 else -1)
          else if j = i then (if cb.2 then 1 else -1) else 0)
        (fun j ↦ if h : j.val < i.val then (if cb.1 ⟨j.val, h⟩ then 1 else -1)
          else if j = i then (if cb.2 then -1 else 1) else 0)
      threshold := 2 * (BitString.weight cb.1 : ℝ) + 1 }
  let S : NeuralSet (2 * m) :=
    ⟨2 ^ (m + 1) - 2, fun k ↦ mkGate (eAll.symm k).1 (eBits (eAll.symm k).1 (eAll.symm k).2)⟩
  have hpot_le : ∀ (i : Fin m) (cb : BitString i.val × Bool) (a b : BitString m),
      (∑ t : Fin (2 * m), ((mkGate i cb).weight t : ℝ) * (combineInputs a b t).toNat) ≤
        2 * (BitString.weight cb.1 : ℝ) + 1 ∧
      ((∑ t : Fin (2 * m), ((mkGate i cb).weight t : ℝ) * (combineInputs a b t).toNat) =
        2 * (BitString.weight cb.1 : ℝ) + 1 ↔
        (∀ (j : Fin m) (h : j.val < i.val), a j = cb.1 ⟨j.val, h⟩ ∧ b j = cb.1 ⟨j.val, h⟩) ∧
        a i = cb.2 ∧ b i = !cb.2) := by
    intro i cb a b
    dsimp only [mkGate]
    rw [sum_combineWeights_combineInputs, ← Finset.sum_add_distrib]
    let term (j : Fin m) : ℝ :=
      ((if h : j.val < i.val then (if cb.1 ⟨j.val, h⟩ then (1 : ℤ) else -1)
        else if j = i then (if cb.2 then 1 else -1) else 0 : ℤ) : ℝ) * (a j).toNat +
      ((if h : j.val < i.val then (if cb.1 ⟨j.val, h⟩ then (1 : ℤ) else -1)
        else if j = i then (if cb.2 then -1 else 1) else 0 : ℤ) : ℝ) * (b j).toNat
    let cap (j : Fin m) : ℝ :=
      if h : j.val < i.val then 2 * ((cb.1 ⟨j.val, h⟩).toNat : ℝ)
      else if j = i then 1 else 0
    have hsum_cap : ∑ j : Fin m, cap j = 2 * (BitString.weight cb.1 : ℝ) + 1 := by
      have hsplit : ∑ j : Fin m, cap j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < i.val), cap j) + cap i := by
        symm
        rw [add_comm, ← Finset.sum_insert (by simp)]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
        have h1 : ¬ (j.val < i.val) := fun h ↦
          hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have h2 : j ≠ i := fun h ↦ hnot (h ▸ Finset.mem_insert_self _ _)
        dsimp only [cap]; simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
      rw [hsplit]
      have hcap_i : cap i = 1 := by simp [cap]
      have hcap_lt : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < i.val), cap j =
          2 * (BitString.weight cb.1 : ℝ) := by
        rw [sum_filter_lt_eq_sum_fin i.isLt.le,
          BitString.weight_eq_sum_toNat, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [cap]; simp only [t.isLt, ↓reduceDIte]
      rw [hcap_lt, hcap_i]
    have hterm_le : ∀ j : Fin m, term j ≤ cap j := fun j ↦ by
      dsimp only [term, cap]
      by_cases h1 : j.val < i.val
      · simp only [h1, ↓reduceDIte]
        cases cb.1 ⟨j.val, h1⟩ <;> cases a j <;> cases b j <;> norm_num
      · by_cases h2 : j = i
        · subst h2; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
          cases cb.2 <;> cases a j <;> cases b j <;> norm_num
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]; norm_num
    have hterm_eq : ∀ j : Fin m, term j = cap j ↔
        (∀ h : j.val < i.val, a j = cb.1 ⟨j.val, h⟩ ∧ b j = cb.1 ⟨j.val, h⟩) ∧
        (j = i → a j = cb.2 ∧ b j = !cb.2) := fun j ↦ by
      dsimp only [term, cap]
      by_cases h1 : j.val < i.val
      · have hne : j ≠ i := fun h ↦ by subst h; exact lt_irrefl _ h1
        simp only [h1, ↓reduceDIte, hne, false_implies, and_true]
        cases hc : cb.1 ⟨j.val, h1⟩ <;> cases a j <;> cases b j <;> simp [hc]
        norm_num
      · by_cases h2 : j = i
        · subst h2
          simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, IsEmpty.forall_iff, true_and, true_implies]
          cases cb.2 <;> cases a j <;> cases b j <;> simp <;> norm_num
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, IsEmpty.forall_iff, and_self, iff_true]
          norm_num
    refine ⟨(Finset.sum_le_sum fun j _ ↦ hterm_le j).trans hsum_cap.le, ?_⟩
    rw [← hsum_cap, Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hterm_le j)]
    constructor
    · intro hall
      refine ⟨fun j h ↦ ((hterm_eq j).mp (hall j (Finset.mem_univ j))).1 h,
        ((hterm_eq i).mp (hall i (Finset.mem_univ i))).2 rfl⟩
    · rintro ⟨hpref, hai, hbi⟩ j _
      rw [hterm_eq j]
      exact ⟨fun h ↦ hpref j h, fun hji ↦ by subst hji; exact ⟨hai, hbi⟩⟩
  refine ⟨S, rfl, ?_, ?_, ?_⟩
  · rw [NeuralSet.maxWeight_le_iff]
    intro k
    rw [ThresholdGate.maxWeight_le_iff]
    intro t
    dsimp only [S, mkGate]
    exact natAbs_combineWeights_le
      (fun j ↦ by split_ifs <;> decide) (fun j ↦ by split_ifs <;> decide) t
  · intro a b
    rw [NeuralSet.activeCount_eq]
    have hev : ∀ k : Fin (2 ^ (m + 1) - 2),
        ((S.gates k).eval (combineInputs a b) = true) ↔
        (let i := (eAll.symm k).1
         let cb := eBits i (eAll.symm k).2
         (∀ (j : Fin m) (h : j.val < i.val), a j = cb.1 ⟨j.val, h⟩ ∧ b j = cb.1 ⟨j.val, h⟩) ∧
         a i = cb.2 ∧ b i = !cb.2) := fun k ↦ by
      rw [ThresholdGate.eval_eq, decide_eq_true_iff]
      dsimp only [S]
      have ⟨hle, heq⟩ := hpot_le (eAll.symm k).1 (eBits (eAll.symm k).1 (eAll.symm k).2) a b
      rw [← heq]
      exact ⟨fun hge ↦ le_antisymm hle hge, fun h ↦ h.ge⟩
    by_cases hneq : a ≠ b
    · have heq_false : equalityFun m a b = false :=
        Bool.eq_false_iff.mpr fun h ↦ hneq ((equalityFun_eq_true_iff a b).mp h)
      rw [heq_false]
      have hex : ∃ i : Fin m, a i ≠ b i := by
        by_contra hall; push Not at hall; exact hneq (funext hall)
      let diffSet := Finset.univ.filter fun i : Fin m ↦ a i ≠ b i
      have hne : diffSet.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := hex; exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
      let i0 : Fin m := diffSet.min' hne
      have hi0_diff : a i0 ≠ b i0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hi0_min : ∀ j : Fin m, j.val < i0.val → a j = b j := fun j hj ↦ by
        by_contra hne'
        exact not_le_of_gt hj
          (Finset.min'_le diffSet j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩))
      let cb0 : BitString i0.val × Bool :=
        (fun t ↦ a ⟨t.val, lt_trans t.isLt i0.isLt⟩, a i0)
      let k0 : Fin (2 ^ (m + 1) - 2) := eAll ⟨i0, (eBits i0).symm cb0⟩
      have hsing :
          (Finset.univ.filter fun k : Fin (2 ^ (m + 1) - 2) ↦
            (S.gates k).eval (combineInputs a b) = true) = {k0} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hev]
        constructor
        · rintro ⟨hpref, hai, hbi⟩
          have hi_diff : a (eAll.symm k).1 ≠ b (eAll.symm k).1 := by
            rw [hai, hbi]; cases (eBits (eAll.symm k).1 (eAll.symm k).2).2 <;> decide
          have hi_eq : (eAll.symm k).1 = i0 := by
            apply le_antisymm
            · by_contra hgt
              have hlt : i0.val < (eAll.symm k).1.val := Nat.lt_of_not_ge hgt
              obtain ⟨ha0, hb0⟩ := hpref i0 hlt
              exact hi0_diff (ha0.trans hb0.symm)
            · exact Finset.min'_le diffSet _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_diff⟩)
          have hsig : eAll.symm k = ⟨i0, (eBits i0).symm cb0⟩ := by
            cases hsk : eAll.symm k with
            | mk idx1 idx2 =>
              rw [hsk] at hi_eq hpref hai
              dsimp at hi_eq
              subst hi_eq
              congr 1
              apply (eBits i0).injective
              rw [Equiv.apply_symm_apply]
              apply Prod.ext
              · funext t
                exact ((hpref ⟨t.val, lt_trans t.isLt i0.isLt⟩ t.isLt).1).symm
              · exact hai.symm
          exact eAll.symm.injective (by rw [hsig, Equiv.symm_apply_apply])
        · intro hk
          subst hk
          dsimp only [k0]
          rw [Equiv.symm_apply_apply]
          dsimp only
          rw [Equiv.apply_symm_apply]
          refine ⟨fun j hlt ↦ ⟨rfl, (hi0_min j hlt).symm⟩, rfl, ?_⟩
          dsimp only [cb0]
          cases ha : a i0 <;> cases hb : b i0 <;> simp_all
      change (Finset.univ.filter fun k : Fin (2 ^ (m + 1) - 2) ↦
        (S.gates k).eval (combineInputs a b) = true).card = 1
      rw [hsing, Finset.card_singleton]
    · push Not at hneq
      subst hneq
      have heq_true : equalityFun m a a = true := (equalityFun_eq_true_iff a a).mpr rfl
      rw [heq_true]
      have hemp : (Finset.univ.filter fun k : Fin (2 ^ (m + 1) - 2) ↦
          (S.gates k).eval (combineInputs a a) = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hk
        obtain ⟨_, hai, hbi⟩ := (hev k).mp hk
        rw [hai] at hbi
        cases (eBits (eAll.symm k).1 (eAll.symm k).2).2 <;> simp at hbi
      change (Finset.univ.filter fun k : Fin (2 ^ (m + 1) - 2) ↦
        (S.gates k).eval (combineInputs a a) = true).card = 0
      rw [hemp, Finset.card_empty]
  · intro k x
    rw [← combineInputs_eta x]
    have hle := (hpot_le (eAll.symm k).1 (eBits (eAll.symm k).1 (eAll.symm k).2)
      (fun i ↦ x ((inputSplit m).symm (.inl i))) (fun i ↦ x ((inputSplit m).symm (.inr i)))).1
    dsimp only [S, mkGate]
    linarith

/-- **Repaired Theorem 14**: for ALL integers `2 ≤ e`, `2 ≤ d`, and `(e - 1) * (d - 1) ≤ n`,
`EQ_n` is computable by a threshold circuit of exact depth `d`, energy at most `e`, size at most
`(e - 1) * (d - 1) * 2 ^ (2 * n / ((e - 1) * (d - 1)))`, and integer weight at most
`n / ((e - 1) * (d - 1))`. -/
theorem theorem14_eq_upper_bound {n e d : ℕ}
    (he : 2 ≤ e) (hd : 2 ≤ d) (hn : (e - 1) * (d - 1) ≤ n) :
    ∃ (c : Circuit WeightedThreshold.signature (2 * n) 1) (w : ℕ),
      (c.size : ℝ) ≤
        (((e - 1) * (d - 1) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((2 * n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ)) ∧
      c.depth = d ∧
      WeightedThreshold.gateActivity c.program ≤ e ∧
      HasIntWeightsLe c.program w ∧
      (w : ℝ) ≤ (n : ℝ) / (((e - 1) * (d - 1) : ℕ) : ℝ) ∧
      ComputesTwoPart c (equalityFun n) := by
  classical
  set z := (e - 1) * (d - 1)
  have he1 : 1 ≤ e - 1 := by omega
  have hd1 : 1 ≤ d - 1 := by omega
  have hz1 : 1 ≤ z := Nat.mul_pos he1 hd1
  have hdz : d - 1 ≤ z := Nat.le_mul_of_pos_left (d - 1) he1
  set q := n / z
  set r := n % z
  have hqr : z * q + r = n := Nat.div_add_mod n z
  have hq1 : 1 ≤ q := Nat.div_pos hn (by omega)
  have hr_lt : r < z := Nat.mod_lt n (by omega)
  let D : PiecewiseDecomp n z (equalityFun n) :=
    { blocks := balancedBlock n z
      pieces := fun j x y ↦ !(equalityFun (blockSize n z j) (x ∘ blockEmb j) (y ∘ blockEmb j))
      disjoint := balancedBlock_disjoint
      cover := balancedBlock_cover hz1 hn
      card_le := fun j ↦ by
        rw [balancedBlock, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        exact blockSize_le_ceil hz1 j
      dependsOn := fun j x₁ y₁ x₂ y₂ h ↦ by
        have hcomp_x : x₁ ∘ blockEmb j = x₂ ∘ blockEmb j := funext fun t ↦
          (h (blockEmb j t) (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩)).1
        have hcomp_y : y₁ ∘ blockEmb j = y₂ ∘ blockEmb j := funext fun t ↦
          (h (blockEmb j t) (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩)).2
        rw [hcomp_x, hcomp_y]
      negated := true
      eval_eq := fun x y ↦ by
        rw [Bool.eq_iff_iff, equalityFun_eq_true_iff]
        simp only [↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
          Bool.not_eq_false, equalityFun_eq_true_iff]
        constructor
        · intro hxy j; subst hxy; rfl
        · intro hall
          funext i
          have hi : i ∈ Finset.univ.biUnion (balancedBlock n z) := by
            rw [balancedBlock_cover hz1 hn]; exact Finset.mem_univ i
          obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
          obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hij
          exact congrFun (hall j) t }
  have hbs_pos : ∀ j : Fin z, 1 ≤ blockSize n z j := fun j ↦ by
    unfold blockSize; change 1 ≤ if j.val < r then q + 1 else q; split_ifs <;> omega
  choose S0 hS0_sz hS0_wt hS0_comp hS0_marg using
    fun j : Fin z ↦ exists_neqWeight1NeuralSet (blockSize n z j)
  let S : Fin z → NeuralSet (2 * n) := fun j ↦ liftNeuralSet (blockEmb j) (S0 j)
  have hS_pos : ∀ j : Fin z, 1 ≤ (S j).size := fun j ↦ by
    change 1 ≤ (S0 j).size
    rw [hS0_sz j]
    have h4 : 4 ≤ 2 ^ (blockSize n z j + 1) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (blockSize n z j + 1) :=
          Nat.pow_le_pow_right (by decide) (by have := hbs_pos j; omega)
    omega
  have hS_marg : ∀ (j : Fin z) (t : Fin (S j).size) (x : BitString (2 * n)),
      (∑ i : Fin (2 * n), (((S j).gates t).weight i : ℝ) * (x i).toNat) -
        ((S j).gates t).threshold < ((1 : ℕ) : ℝ) := by
    intro j t x
    rw [← combineInputs_eta x, Nat.cast_one]
    let a : BitString n := fun i ↦ x ((inputSplit n).symm (.inl i))
    let b : BitString n := fun i ↦ x ((inputSplit n).symm (.inr i))
    have ht := hS0_marg j t (combineInputs (a ∘ blockEmb j) (b ∘ blockEmb j))
    rw [← liftNeuralSet_weightedSum (blockEmb j) (S0 j) t a b] at ht
    exact ht
  obtain ⟨c, hcs, _, hcd_eq, hca, hcw, hcc⟩ :=
    buildLayeredPiecewiseCircuit he hd le_rfl (W_inh := 1) (w_bound := 1) le_rfl le_rfl D S
      (fun j ↦ liftNeuralSet_maxWeight_le (blockEmb j) (hS0_wt j))
      (fun j a b ↦ by
        dsimp only [S, D]
        rw [liftNeuralSet_activeCount, hS0_comp j])
      hS_marg
  have hsum_sz : ∑ j : Fin z, (S j).size + 2 * z = (z + r) * 2 ^ (q + 1) := by
    have hterm : ∀ j : Fin z, (S j).size + 2 =
        2 ^ (q + 1) + if j.val < r then 2 ^ (q + 1) else 0 := fun j ↦ by
      change (S0 j).size + 2 = _
      rw [hS0_sz j]
      have hge2 : 2 ≤ 2 ^ (blockSize n z j + 1) :=
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (blockSize n z j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.sub_add_cancel hge2]
      unfold blockSize
      change 2 ^ ((if j.val < r then q + 1 else q) + 1) = _
      split_ifs
      · rw [show q + 1 + 1 = (q + 1) + 1 from rfl, pow_succ]; ring
      · simp
    have hadd : ∑ j : Fin z, ((S j).size + 2) = ∑ j : Fin z, (S j).size + 2 * z := by
      rw [Finset.sum_add_distrib]; simp [mul_comm]
    rw [← hadd]
    calc ∑ j : Fin z, ((S j).size + 2)
        = ∑ j : Fin z, (2 ^ (q + 1) + if j.val < r then 2 ^ (q + 1) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = z * 2 ^ (q + 1) + r * 2 ^ (q + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
          congr 1
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            card_filter_fin_lt hr_lt]
      _ = (z + r) * 2 ^ (q + 1) := by ring
  have hzr_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hc_le_zr : c.size ≤ (z + r) * 2 ^ (q + 1) := by
    have h2z : 1 ≤ 2 * z := by omega
    rw [hcs]
    linarith
  have hsize_le : (c.size : ℝ) ≤ (z : ℝ) * (2 : ℝ) ^ ((2 * n : ℝ) / (z : ℝ)) := by
    by_cases hq_eq : q = 1
    · have hn_eq : (n : ℝ) = (z : ℝ) + (r : ℝ) := by
        have : n = z + r := by rw [hq_eq, mul_one] at hqr; omega
        exact_mod_cast this
      have hdiv_eq : (2 * (n : ℝ)) / (z : ℝ) = 2 + 2 * ((r : ℝ) / (z : ℝ)) := by
        rw [hn_eq]; field_simp [hzr_pos.ne']
      rw [hdiv_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [h22]
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hu_nn : 0 ≤ (r : ℝ) / (z : ℝ) := by positivity
      have hexp : 1 + (r : ℝ) / (z : ℝ) ≤ (2 : ℝ) ^ (2 * ((r : ℝ) / (z : ℝ))) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := Real.add_one_le_exp (Real.log 2 * (2 * ((r : ℝ) / (z : ℝ))))
        nlinarith
      have hc_real : (c.size : ℝ) ≤ ((z : ℝ) + (r : ℝ)) * 4 := by
        have h1 : (c.size : ℝ) ≤ (((z + r) * 2 ^ (1 + 1) : ℕ) : ℝ) := by
          exact_mod_cast (hq_eq ▸ hc_le_zr)
        push_cast at h1; linarith
      have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 4 * (z : ℝ))
      have hcancel : (z : ℝ) * ((r : ℝ) / (z : ℝ)) = (r : ℝ) := mul_div_cancel₀ _ hzr_pos.ne'
      nlinarith
    · have hq2 : 2 ≤ q := by omega
      have hnat : c.size ≤ z * 2 ^ (2 * q) := by
        calc c.size ≤ (z + r) * 2 ^ (q + 1) := hc_le_zr
          _ ≤ (2 * z) * 2 ^ (q + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = z * 2 ^ (q + 2) := by rw [pow_succ]; ring
          _ ≤ z * 2 ^ (2 * q) := Nat.mul_le_mul_left z
              (Nat.pow_le_pow_right (by decide) (by omega))
      have h2q_le : ((2 * q : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / (z : ℝ) := by
        rw [le_div_iff₀ hzr_pos]
        exact_mod_cast (by nlinarith : 2 * q * z ≤ 2 * n)
      calc (c.size : ℝ) ≤ ((z * 2 ^ (2 * q) : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (z : ℝ) * (2 : ℝ) ^ ((2 * q : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ (z : ℝ) * (2 : ℝ) ^ ((2 * (n : ℝ)) / (z : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2q_le) hzr_pos.le
  have hw_bound : ((1 : ℕ) : ℝ) ≤ (n : ℝ) / (z : ℝ) := by
    rw [Nat.cast_one, one_le_div hzr_pos]; exact_mod_cast hn
  exact ⟨c, 1, hsize_le, hcd_eq hdz hS_pos, hca, hcw, hw_bound, hcc⟩

end Papers.lipics_mfcs_2023_85
