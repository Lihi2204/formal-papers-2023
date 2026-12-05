module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Depth
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Data.Fin.Tuple.Basic
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core definitions for shallow quantum sampling advantage (`arXiv:2301.00995`)

This module defines the target Boolean functions (`majmod`, `pmmajmod`), total variation distance
bridges on `PMF`, biased Bernoulli input distributions, `d`-local and bilocally bounded functions,
classical circuit locality bridges, layered constant-depth quantum circuits, and the heap-indexed
balanced binary tree `B_n` with its path-parity map `h`.
-/

public section

namespace Papers.arxiv_2301_00995

open Finset
open scoped Cslib.Probability.PMF

/-! ### Hamming weight, parity, and majority-mod-`p` -/

/-- Hamming weight `|x| = ∑ i, x_i` of an `n`-bit string. -/
@[expose] def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, (x i).toNat

/-- Parity of an integer (`j mod 2`). -/
@[expose] def intParity (j : ℤ) : Bool :=
  decide (j % 2 ≠ 0)

/-- Parity of an `n`-bit string (`|x| mod 2`). -/
@[expose] def parity {n : ℕ} (x : Fin n → Bool) : Bool :=
  intParity (hammingWeight x)

/-- `MM_p(j)`: `false` (`0`) if `(j mod p) < p / 2`, `true` (`1`) otherwise (for odd `p`,
`(j mod p) > p / 2`). -/
@[expose] def mmMod (p : ℕ) (j : ℤ) : Bool :=
  decide ((p : ℤ) ≤ 2 * (j % (p : ℤ)))

/-- `majmod_p(x) = MM_p(|x|)`. -/
@[expose] def majmod (p : ℕ) {n : ℕ} (x : Fin n → Bool) : Bool :=
  mmMod p (hammingWeight x)

/-- `majmod_p(x) ⊕ parity(x)`. -/
@[expose] def majmodParity (p : ℕ) {n : ℕ} (x : Fin n → Bool) : Bool :=
  xor (majmod p x) (parity x)

theorem hammingWeight_eq {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = ∑ i : Fin n, (x i).toNat := rfl

theorem intParity_eq (j : ℤ) : intParity j = decide (j % 2 ≠ 0) := rfl

theorem parity_eq {n : ℕ} (x : Fin n → Bool) : parity x = intParity (hammingWeight x) := rfl

theorem mmMod_eq (p : ℕ) (j : ℤ) : mmMod p j = decide ((p : ℤ) ≤ 2 * (j % (p : ℤ))) := rfl

theorem majmod_eq (p : ℕ) {n : ℕ} (x : Fin n → Bool) :
    majmod p x = mmMod p (hammingWeight x) := rfl

theorem majmodParity_eq (p : ℕ) {n : ℕ} (x : Fin n → Bool) :
    majmodParity p x = xor (majmod p x) (parity x) := rfl

theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  calc hammingWeight x = ∑ i : Fin n, (x i).toNat := rfl
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by cases x i <;> decide
    _ = n := by simp

theorem hammingWeight_zero (n : ℕ) : hammingWeight (fun _ : Fin n => false) = 0 := by
  simp [hammingWeight]

theorem hammingWeight_eq_zero_iff {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = 0 ↔ x = fun _ => false := by
  constructor
  · intro h
    funext i
    have hi : (x i).toNat = 0 :=
      (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    cases hx : x i <;> simp_all
  · rintro rfl
    exact hammingWeight_zero n

theorem intParity_add (a b : ℤ) : intParity (a + b) = xor (intParity a) (intParity b) := by
  unfold intParity
  have h1 : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
  have h2 : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;>
    simp [Int.add_emod, ha, hb]

theorem intParity_mul (a b : ℤ) : intParity (a * b) = (intParity a && intParity b) := by
  unfold intParity
  have h1 : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
  have h2 : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;>
    simp [Int.mul_emod, ha, hb]

theorem mmMod_emod (p : ℕ) (j : ℤ) : mmMod p (j % (p : ℤ)) = mmMod p j := by
  simp [mmMod]

/-! ### Target distributions and total variation distance -/

/-- The target distribution `(X, f(X))` over `{0, 1}^{n + 1}` with uniformly random `X`. -/
@[expose] noncomputable def targetDist {n : ℕ} (f : (Fin n → Bool) → Bool) :
    PMF (Fin (n + 1) → Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map (fun x => Fin.snoc x (f x))

theorem targetDist_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    targetDist f =
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map
        (fun x => Fin.snoc x (f x)) := rfl

/-- Total variation distance `Δ(D₁, D₂)` between two finite PMFs, directly using
`Cslib.Probability.PMF`'s statistical distance metric. -/
noncomputable abbrev tvd {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  dist p q

theorem tvd_eq_half_sum {α : Type*} [Fintype α] (p q : PMF α) :
    tvd p q = (1 / 2 : ℝ) * ∑ a : α, |(p a).toReal - (q a).toReal| := by
  rw [tvd, Cslib.Probability.PMF.dist_eq]
  ring

/-- Any statistical test `T : Finset α` gives a lower bound on total variation distance. -/
theorem abs_prob_sub_le_tvd {α : Type*} [Fintype α] (p q : PMF α) (T : Finset α) :
    |∑ a ∈ T, (p a).toReal - ∑ a ∈ T, (q a).toReal| ≤ tvd p q := by
  classical
  have hsum : ∑ a : α, ((p a).toReal - (q a).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal,
      Cslib.Probability.PMF.sum_toReal, sub_self]
  have hcompl : ∑ a ∈ Tᶜ, ((p a).toReal - (q a).toReal) =
      -(∑ a ∈ T, ((p a).toReal - (q a).toReal)) := by
    have hsplit := Finset.sum_add_sum_compl T (fun a => (p a).toReal - (q a).toReal)
    linarith
  have h1 : |∑ a ∈ T, ((p a).toReal - (q a).toReal)| ≤
      ∑ a ∈ T, |(p a).toReal - (q a).toReal| := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ a ∈ T, ((p a).toReal - (q a).toReal)| ≤
      ∑ a ∈ Tᶜ, |(p a).toReal - (q a).toReal| := by
    rw [← abs_neg, ← hcompl]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : ∑ a ∈ T, |(p a).toReal - (q a).toReal| +
      ∑ a ∈ Tᶜ, |(p a).toReal - (q a).toReal| = ∑ a : α, |(p a).toReal - (q a).toReal| :=
    Finset.sum_add_sum_compl T (fun a => |(p a).toReal - (q a).toReal|)
  rw [← Finset.sum_sub_distrib, tvd_eq_half_sum]
  linarith

/-- Total variation distance is achieved by the optimal distinguishing event `{a | q a < p a}`. -/
theorem tvd_eq_prob_sub_optimal {α : Type*} [Fintype α] (p q : PMF α) :
    let T := Finset.univ.filter (fun a : α => (q a).toReal < (p a).toReal)
    tvd p q = ∑ a ∈ T, (p a).toReal - ∑ a ∈ T, (q a).toReal := by
  intro T
  rw [tvd, Cslib.Probability.PMF.dist_eq_sum_filter_lt, Finset.sum_sub_distrib]

/-- Event-probability lower bound on `tvd` via `PMF.toOuterMeasure`. -/
theorem abs_toOuterMeasure_sub_le_tvd {α : Type*} [Fintype α] (p q : PMF α) (S : Set α) :
    |(p.toOuterMeasure S).toReal - (q.toOuterMeasure S).toReal| ≤ tvd p q := by
  classical
  let T : Finset α := Finset.univ.filter (fun a => a ∈ S)
  have hEq (r : PMF α) : (r.toOuterMeasure S).toReal = ∑ a ∈ T, (r a).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
  rw [hEq p, hEq q]
  exact abs_prob_sub_le_tvd p q T

theorem targetDist_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (z : Fin (n + 1) → Bool) :
    (targetDist f z).toReal =
      if z (Fin.last n) = f (Fin.init z) then (2 : ℝ)⁻¹ ^ n else 0 := by
  rw [targetDist, PMF.map_apply, tsum_fintype]
  by_cases hz : z (Fin.last n) = f (Fin.init z)
  · rw [Finset.sum_eq_single (Fin.init z)]
    · have hsnoc : z = Fin.snoc (Fin.init z) (f (Fin.init z)) := by
        rw [← hz, Fin.snoc_init_self]
      simp only [hz, ↓reduceIte, hsnoc.symm, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ENNReal.toReal_inv,
        Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat, inv_pow]
    · intro a _ ha
      have hne : z ≠ Fin.snoc a (f a) := by
        intro hEq
        apply ha
        have := congrArg Fin.init hEq
        simpa [Fin.init_snoc] using this.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [hz]
    · intro a _
      have hne : z ≠ Fin.snoc a (f a) := by
        intro hEq
        have h1 : Fin.init z = a := by
          simpa [Fin.init_snoc] using congrArg Fin.init hEq
        have h2 : z (Fin.last n) = f a := by
          simpa [Fin.snoc_last] using congrFun hEq (Fin.last n)
        exact hz (h1 ▸ h2)
      simp [hne]

theorem targetDist_support_card {n : ℕ} (f : (Fin n → Bool) → Bool)
    (T : Finset (Fin (n + 1) → Bool)) :
    ∑ z ∈ T, (targetDist f z).toReal ≤ (T.card : ℝ) / (2 : ℝ) ^ n := by
  calc ∑ z ∈ T, (targetDist f z).toReal
      ≤ ∑ _z ∈ T, (2 : ℝ)⁻¹ ^ n := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [targetDist_apply]
        split_ifs
        · exact le_rfl
        · positivity
    _ = (T.card : ℝ) / (2 : ℝ) ^ n := by
        simp [Finset.sum_const, inv_pow, div_eq_mul_inv]

/-- Any distribution supported on at most `2^{n - 1}` points has TVD at least `1 / 2` from
`targetDist f` when `f : {0, 1}^n → {0, 1}`. -/
theorem tvd_ge_half_of_card_le {n ℓ : ℕ} (hℓ : ℓ < n) (p : PMF (Fin ℓ → Bool))
    (g : (Fin ℓ → Bool) → Fin (n + 1) → Bool) (f : (Fin n → Bool) → Bool) :
    (1 / 2 : ℝ) ≤ tvd (p.map g) (targetDist f) := by
  classical
  let T : Finset (Fin (n + 1) → Bool) := Finset.univ.image g
  have hpT : ∑ z ∈ T, (p.map g z).toReal = 1 := by
    have hsub : (p.map g).support ⊆ (T : Set (Fin (n + 1) → Bool)) := by
      intro z hz
      rw [PMF.mem_support_map_iff] at hz
      obtain ⟨u, _, rfl⟩ := hz
      exact Finset.mem_image_of_mem g (Finset.mem_univ u)
    rw [← Cslib.Probability.PMF.sum_toReal (p.map g)]
    refine Finset.sum_subset (Finset.subset_univ T) fun z _ hz => ?_
    have hz' : z ∉ (p.map g).support := fun h => hz (hsub h)
    rw [(PMF.apply_eq_zero_iff (p.map g) z).mpr hz', ENNReal.toReal_zero]
  have hqT : ∑ z ∈ T, (targetDist f z).toReal ≤ 1 / 2 := by
    refine (targetDist_support_card f T).trans ?_
    have hcard : T.card ≤ 2 ^ ℓ := by
      simpa using Finset.card_image_le (f := g) (s := (Finset.univ : Finset (Fin ℓ → Bool)))
    have hpow : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ n / 2 := by
      have hle : 2 ^ (ℓ + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hℓ
      have hle' : ((2 ^ (ℓ + 1) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hle'
      rw [pow_succ] at hle'
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ hpos]
    calc (T.card : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hcard
      _ ≤ (2 : ℝ) ^ n / 2 := hpow
      _ = 1 / 2 * (2 : ℝ) ^ n := by ring
  have hle := abs_prob_sub_le_tvd (p.map g) (targetDist f) T
  have hge : 1 / 2 ≤ ∑ z ∈ T, (p.map g z).toReal - ∑ z ∈ T, (targetDist f z).toReal := by
    linarith
  exact hge.trans ((le_abs_self _).trans hle)

/-! ### Biased Bernoulli distributions -/

/-- Bernoulli distribution `B_b` with bias `b ∈ [-1/2, 1/2]`: `false` (`0`) has probability
`1/2 + b` and `true` (`1`) has probability `1/2 - b`. -/
@[expose] noncomputable def bernoulliPMF (b : ℝ) (hb : |b| ≤ 1 / 2) : PMF Bool :=
  PMF.ofFintype (fun x : Bool => ENNReal.ofReal (if x then 1 / 2 - b else 1 / 2 + b)) <| by
    have hb' := abs_le.mp hb
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    norm_num

@[simp] theorem bernoulliPMF_apply_toReal (b : ℝ) (hb : |b| ≤ 1 / 2) (x : Bool) :
    (bernoulliPMF b hb x).toReal = if x then 1 / 2 - b else 1 / 2 + b := by
  have hb' := abs_le.mp hb
  cases x
  · simp only [bernoulliPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
    exact ENNReal.toReal_ofReal (by linarith)
  · simp only [bernoulliPMF, PMF.ofFintype_apply, ↓reduceIte]
    exact ENNReal.toReal_ofReal (by linarith)

/-- `ℓ` i.i.d. Bernoulli random variables `B_b^{⊗ ℓ}` with bias `b`. -/
@[expose] noncomputable def iidBernoulliPMF (ℓ : ℕ) (b : ℝ) (hb : |b| ≤ 1 / 2) :
    PMF (Fin ℓ → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin ℓ => bernoulliPMF b hb)

theorem iidBernoulliPMF_eq (ℓ : ℕ) (b : ℝ) (hb : |b| ≤ 1 / 2) :
    iidBernoulliPMF ℓ b hb = Cslib.Probability.PMF.pi (fun _ : Fin ℓ => bernoulliPMF b hb) := rfl

theorem iidBernoulliPMF_zero (ℓ : ℕ) :
    iidBernoulliPMF ℓ 0 (by norm_num) =
      Cslib.Probability.PMF.uniformOfFintype (Fin ℓ → Bool) := by
  ext x
  simp only [iidBernoulliPMF, Cslib.Probability.PMF.pi_apply, bernoulliPMF, PMF.ofFintype_apply,
    sub_zero, add_zero, ite_self, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ENNReal)⁻¹ by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
  rw [← ENNReal.inv_pow]
  norm_cast

/-! ### Local functions and classical circuit locality bridge -/

/-- Essential input coordinates influencing output `j` of `f`. -/
def depInputs {ℓ m : ℕ} (f : (Fin ℓ → Bool) → Fin m → Bool) (j : Fin m) :
    Finset (Fin ℓ) :=
  Finset.univ.filter fun i => ∃ x : Fin ℓ → Bool, f (Function.update x i (!x i)) j ≠ f x j

/-- Essential output coordinates influenced by input `i` of `f`. -/
def depOutputs {ℓ m : ℕ} (f : (Fin ℓ → Bool) → Fin m → Bool) (i : Fin ℓ) :
    Finset (Fin m) :=
  Finset.univ.filter fun j => ∃ x : Fin ℓ → Bool, f (Function.update x i (!x i)) j ≠ f x j

theorem mem_depInputs_iff {ℓ m : ℕ} (f : (Fin ℓ → Bool) → Fin m → Bool) (i : Fin ℓ) (j : Fin m) :
    i ∈ depInputs f j ↔ ∃ x : Fin ℓ → Bool, f (Function.update x i (!x i)) j ≠ f x j := by
  classical
  simp [depInputs]

theorem mem_depOutputs_iff {ℓ m : ℕ} (f : (Fin ℓ → Bool) → Fin m → Bool) (i : Fin ℓ) (j : Fin m) :
    j ∈ depOutputs f i ↔ i ∈ depInputs f j := by
  classical
  simp [depOutputs, depInputs]

/-- Output `j` of `f` depends only on the coordinates in `depInputs f j`. -/
theorem eq_of_agree_depInputs {ℓ m : ℕ} (f : (Fin ℓ → Bool) → Fin m → Bool) (j : Fin m)
    {x y : Fin ℓ → Bool} (h : ∀ i ∈ depInputs f j, x i = y i) : f x j = f y j := by
  classical
  have key : ∀ (S : Finset (Fin ℓ)) (x' : Fin ℓ → Bool),
      (∀ i, i ∉ S → x' i = y i) →
      (∀ i ∈ S, i ∉ depInputs f j) → f x' j = f y j := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x' hxy _
      have : x' = y := funext fun i => hxy i (Finset.notMem_empty i)
      rw [this]
    | @insert a s ha ih =>
      intro x' hxy hnot
      by_cases hxa : x' a = y a
      · exact ih x' (fun i hi => by
          by_cases hia : i = a
          · exact hia ▸ hxa
          · exact hxy i (by simp [hia, hi])) (fun i hi => hnot i (Finset.mem_insert_of_mem hi))
      · have hflip : f (Function.update x' a (!x' a)) j = f x' j := by
          have ha' := hnot a (Finset.mem_insert_self a s)
          rw [mem_depInputs_iff] at ha'
          push Not at ha'
          exact ha' x'
        rw [← hflip]
        refine ih (Function.update x' a (!x' a)) (fun i hi => ?_)
          (fun i hi => hnot i (Finset.mem_insert_of_mem hi))
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self]
          cases hx : x' i <;> cases hy : y i <;> simp_all
        · rw [Function.update_of_ne hia]
          exact hxy i (by simp [hia, hi])
  let S := Finset.univ.filter fun i : Fin ℓ => x i ≠ y i
  exact key S x (fun i hi => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi) (fun i hi hmem => (Finset.mem_filter.mp hi).2 (h i hmem))

/-- A function `f : {0, 1}^ℓ → {0, 1}^m` is `d`-local if each output bit depends on at most `d`
input bits. -/
@[expose] def IsLocalFunction {ℓ m : ℕ} (d : ℕ) (f : (Fin ℓ → Bool) → Fin m → Bool) : Prop :=
  ∀ j : Fin m, (depInputs f j).card ≤ d

/-- A function `f : {0, 1}^ℓ → {0, 1}^m` is `d`-local in both input and output (bounded fan-in
and fan-out) if each output bit depends on at most `d` input bits and each input bit influences
at most `d` output bits. -/
@[expose] def IsBilocallyBounded {ℓ m : ℕ} (d : ℕ) (f : (Fin ℓ → Bool) → Fin m → Bool) : Prop :=
  IsLocalFunction d f ∧ ∀ i : Fin ℓ, (depOutputs f i).card ≤ d

/-- Any classical circuit with fan-in at most `r` and depth `D` computes a `(max 1 r ^ D)`-local
function. -/
theorem isLocalFunction_of_circuit {σ : Cslib.Circuits.Signature} {ℓ m r : ℕ}
    (c : Cslib.Circuits.Circuit σ ℓ m) (I : Cslib.Circuits.Interpretation σ Bool)
    (hr : c.FanInAtMost r) :
    IsLocalFunction (max 1 r ^ c.depth) (c.eval I) := by
  intro j
  have hsub : depInputs (c.eval I) j ⊆ c.program.wireSupport (c.outputs j) := by
    intro i hi
    rw [mem_depInputs_iff] at hi
    obtain ⟨x, hx⟩ := hi
    by_contra hnot
    apply hx
    exact c.program.trace_congr I (Function.update x i (!x i)) x (c.outputs j) fun k hk =>
      Function.update_of_ne (by intro hk'; subst hk'; exact hnot hk) _ _
  calc (depInputs (c.eval I) j).card
      ≤ (c.program.wireSupport (c.outputs j)).card := Finset.card_le_card hsub
    _ ≤ max 1 r ^ c.program.wireDepths (c.outputs j) :=
        c.program.card_wireSupport_le_pow hr (c.outputs j)
    _ ≤ max 1 r ^ c.depth :=
        Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 r))
          (c.outputDepths_le_depth j)

/-- Specialization of `isLocalFunction_of_circuit` to fan-in-2 classical circuits. -/
theorem isLocalFunction_of_circuit_fanInTwo {σ : Cslib.Circuits.Signature} {ℓ m : ℕ}
    (c : Cslib.Circuits.Circuit σ ℓ m) (I : Cslib.Circuits.Interpretation σ Bool)
    (h2 : c.FanInAtMost 2) :
    IsLocalFunction (2 ^ c.depth) (c.eval I) := by
  simpa using isLocalFunction_of_circuit c I h2

/-! ### Layered constant-depth quantum circuits -/

/-- A layered quantum circuit on `N` qubits: a list of layers, where gates in the same layer act
on pairwise disjoint qubits. -/
structure LayeredQuantumCircuit (N : ℕ) where
  /-- Sequence of parallel layers of placed gates. -/
  layers : List (List (Cslib.Quantum.PlacedGate N))
  /-- Gates in the same layer act on pairwise disjoint qubits. -/
  disjoint_layers : ∀ L ∈ layers, L.Pairwise fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j

namespace LayeredQuantumCircuit

/-- The depth of a layered quantum circuit is its number of parallel layers. -/
@[expose] def depth {N : ℕ} (C : LayeredQuantumCircuit N) : ℕ :=
  C.layers.length

/-- Every gate in the layered circuit has arity at most `m`. -/
@[expose] def ArityAtMost {N : ℕ} (m : ℕ) (C : LayeredQuantumCircuit N) : Prop :=
  ∀ L ∈ C.layers, ∀ g ∈ L, g.arity ≤ m

/-- Flatten a layered quantum circuit into a `Cslib.Quantum.Circuit`. -/
@[expose] def toCircuit {N : ℕ} (C : LayeredQuantumCircuit N) : Cslib.Quantum.Circuit N :=
  C.layers.flatten

/-- Action of a layered quantum circuit on `N`-qubit states. -/
@[expose] noncomputable def eval {N : ℕ} (C : LayeredQuantumCircuit N) :
    Cslib.Quantum.Qubits N ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits N :=
  C.toCircuit.eval

/-- Output distribution when starting from an arbitrary normalized state `ψ`. -/
@[expose] noncomputable def measureState {N : ℕ} (C : LayeredQuantumCircuit N)
    (ψ : Cslib.Quantum.Qubits N) (hψ : ‖ψ‖ = 1) : PMF (Fin N → Bool) :=
  Cslib.Quantum.measure (C.eval ψ) (by rw [LinearIsometryEquiv.norm_map, hψ])

theorem depth_eq {N : ℕ} (C : LayeredQuantumCircuit N) : C.depth = C.layers.length := rfl

theorem toCircuit_eq {N : ℕ} (C : LayeredQuantumCircuit N) :
    C.toCircuit = C.layers.flatten := rfl

theorem eval_eq {N : ℕ} (C : LayeredQuantumCircuit N) : C.eval = C.toCircuit.eval := rfl

theorem measureState_eq {N : ℕ} (C : LayeredQuantumCircuit N)
    (ψ : Cslib.Quantum.Qubits N) (hψ : ‖ψ‖ = 1) :
    C.measureState ψ hψ =
      Cslib.Quantum.measure (C.eval ψ) (by rw [LinearIsometryEquiv.norm_map, hψ]) := rfl

/-- Output distribution when starting from the computational basis state `|0^N⟩`. -/
@[expose] noncomputable def measureZero {N : ℕ} (C : LayeredQuantumCircuit N) :
    PMF (Fin N → Bool) :=
  C.toCircuit.measure (fun _ => false)

/-- Sequential composition of two layered quantum circuits. -/
@[expose] def append {N : ℕ} (C₁ C₂ : LayeredQuantumCircuit N) : LayeredQuantumCircuit N where
  layers := C₁.layers ++ C₂.layers
  disjoint_layers := by
    intro L hL
    rcases List.mem_append.mp hL with h1 | h2
    · exact C₁.disjoint_layers L h1
    · exact C₂.disjoint_layers L h2

theorem depth_append {N : ℕ} (C₁ C₂ : LayeredQuantumCircuit N) :
    (C₁.append C₂).depth = C₁.depth + C₂.depth :=
  List.length_append

theorem toCircuit_append {N : ℕ} (C₁ C₂ : LayeredQuantumCircuit N) :
    (C₁.append C₂).toCircuit = C₁.toCircuit ++ C₂.toCircuit :=
  List.flatten_append

theorem arityAtMost_append {N m : ℕ} {C₁ C₂ : LayeredQuantumCircuit N}
    (h₁ : C₁.ArityAtMost m) (h₂ : C₂.ArityAtMost m) :
    (C₁.append C₂).ArityAtMost m := by
  intro L hL
  rcases List.mem_append.mp hL with h | h
  · exact h₁ L h
  · exact h₂ L h

end LayeredQuantumCircuit

/-! ### Balanced binary tree `B_n`, path-parity map `h`, and `pmmajmod_p` -/

/-- Parent of vertex `k` in the heap-indexed balanced binary tree `B_n` (root is `0`). -/
@[expose] def treeParent (k : ℕ) : ℕ :=
  (k - 1) / 2

theorem treeParent_lt {k : ℕ} (hk : 0 < k) : treeParent k < k := by
  unfold treeParent
  omega

/-- Non-root vertices (equivalently edge indices `1, ..., n - 1`) along the unique path from the
root `0` to vertex `k` in `B_n`. -/
@[expose] def treePathNodes : ℕ → List ℕ
  | 0 => []
  | k + 1 => (k + 1) :: treePathNodes (k / 2)
termination_by k => k
decreasing_by omega

theorem treePathNodes_mem_pos {k v : ℕ} (hv : v ∈ treePathNodes k) : 0 < v ∧ v ≤ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [treePathNodes] at hv
    | succ k =>
      rw [treePathNodes] at hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨Nat.succ_pos k, le_rfl⟩
      · have h := ih (k / 2) (by omega) hv'
        exact ⟨h.1, by omega⟩

theorem treePathNodes_nodup (k : ℕ) : (treePathNodes k).Nodup := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [treePathNodes]
    | succ k =>
      rw [treePathNodes, List.nodup_cons]
      refine ⟨?_, ih (k / 2) (by omega)⟩
      intro hmem
      have h := (treePathNodes_mem_pos hmem).2
      omega

/-- Path-parity map `h : {0, 1}^m → {0, 1}^m` (where `m = n - 1`) for the balanced binary tree
`B_n`: `h(d)_i` is the XOR of `d_j` over all edges `e_j` on the path from root `0` to vertex
`i + 1`. -/
@[expose] def treePathParity {m : ℕ} (d : Fin m → Bool) (i : Fin m) : Bool :=
  (treePathNodes (i.1 + 1)).foldl
    (fun acc v => if h : 0 < v ∧ v ≤ m then xor acc (d ⟨v - 1, by omega⟩) else acc) false

/-- Inverse of `treePathParity`: recovers edge bit `d_i` as `x_i ⊕ x_{parent(i)}`. -/
@[expose] def treePathParityInv {m : ℕ} (x : Fin m → Bool) (i : Fin m) : Bool :=
  if h : i.1 = 0 ∨ i.1 = 1 then x i
  else xor (x i) (x ⟨(i.1 - 2) / 2, by omega⟩)

/-- Helper: `treePathParity d` satisfies the parent-child recurrence. -/
theorem treePathParity_recurrence {m : ℕ} (d : Fin m → Bool) (i : Fin m) :
    treePathParity d i =
      if i.1 = 0 ∨ i.1 = 1 then d i
      else xor (d i) (treePathParity d ⟨(i.1 - 2) / 2, by omega⟩) := by
  have hfold : ∀ (L : List ℕ) (a : Bool),
      L.foldl (fun acc v => if h : 0 < v ∧ v ≤ m then xor acc (d ⟨v - 1, by omega⟩) else acc) a =
      xor a (L.foldl
        (fun acc v => if h : 0 < v ∧ v ≤ m then xor acc (d ⟨v - 1, by omega⟩) else acc) false) := by
    intro L
    induction L with
    | nil => intro a; simp
    | cons v vs ih =>
      intro a
      simp only [List.foldl_cons]
      rw [ih, ih (a := if h : 0 < v ∧ v ≤ m then xor false (d ⟨v - 1, by omega⟩) else false)]
      split_ifs <;> simp
  unfold treePathParity
  rw [treePathNodes, List.foldl_cons]
  have hcond : 0 < i.1 + 1 ∧ i.1 + 1 ≤ m := ⟨Nat.succ_pos _, i.2⟩
  rw [dite_eq_left hcond, Bool.false_xor]
  have hsub : (⟨i.1 + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
  rw [hsub, hfold]
  split_ifs with h01
  · have hdiv : i.1 / 2 = 0 := by omega
    simp [hdiv, treePathNodes]
  · have hdiv : i.1 / 2 = (i.1 - 2) / 2 + 1 := by omega
    rw [hdiv]

/-- `treePathParityInv` is a left inverse to `treePathParity`. -/
theorem treePathParityInv_treePathParity {m : ℕ} (d : Fin m → Bool) :
    treePathParityInv (treePathParity d) = d := by
  funext i
  unfold treePathParityInv
  rw [treePathParity_recurrence d i]
  split_ifs with h
  · rfl
  · rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- `treePathParity` is a left inverse to `treePathParityInv`. -/
theorem treePathParity_treePathParityInv {m : ℕ} (x : Fin m → Bool) :
    treePathParity (treePathParityInv x) = x := by
  funext i
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [treePathParity_recurrence]
    dsimp only
    split_ifs with h
    · simp [treePathParityInv, h]
    · have hlt : (k - 2) / 2 < k := by omega
      have hkm : (k - 2) / 2 < m := by omega
      have ih' := ih ((k - 2) / 2) hlt hkm
      rw [ih']
      simp [treePathParityInv, h]

/-- The path-parity map `h` is a bijection on `{0, 1}^m`. -/
@[expose] def treePathParityEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := treePathParity
  invFun := treePathParityInv
  left_inv := treePathParityInv_treePathParity
  right_inv := treePathParity_treePathParityInv

/-- Signed tree sum `S(x, d) = ∑_{i=1}^{n-1} x_i (-1)^{h(d)_i}`. -/
@[expose] def pmmajmodSum {m : ℕ} (x d : Fin m → Bool) : ℤ :=
  ∑ i : Fin m, if x i then (if treePathParity d i then (-1 : ℤ) else 1) else 0

/-- Split a `(2m)`-bit string into edge bits `d` (first `m` bits) and vertex bits `x`
(next `m` bits), matching Definition 7.4 (`defn:pmmajmod`). -/
@[expose] def splitEdgeBits {m : ℕ} (z : Fin (2 * m) → Bool) : Fin m → Bool :=
  fun i => z ⟨i.1, by omega⟩

/-- Extract vertex bits `x` (second `m` bits) from a `(2m)`-bit string. -/
@[expose] def splitVertexBits {m : ℕ} (z : Fin (2 * m) → Bool) : Fin m → Bool :=
  fun i => z ⟨m + i.1, by omega⟩

/-- The Poor Man's majority-mod-`p` function `pmmajmod_p : {0, 1}^{2m} → {0, 1}`
(Definition 7.4, `defn:pmmajmod`, with `m = n - 1`). -/
@[expose] def pmmajmod (p : ℕ) {m : ℕ} (z : Fin (2 * m) → Bool) : Bool :=
  xor (mmMod p (pmmajmodSum (splitVertexBits z) (splitEdgeBits z)))
    (parity (splitVertexBits z))

/-- Extension of `pmmajmod_p` to odd input length `2m + 1` (for even total output length
`2m + 2`): the extra bit is treated as an additional vertex bit with fixed sign `+1`. -/
@[expose] def pmmajmodOdd (p : ℕ) {m : ℕ} (z : Fin (2 * m + 1) → Bool) : Bool :=
  let z' : Fin (2 * m) → Bool := fun i => z ⟨i.1, by omega⟩
  let xExtra : Bool := z ⟨2 * m, by omega⟩
  let S : ℤ := pmmajmodSum (splitVertexBits z') (splitEdgeBits z') + (xExtra.toNat : ℤ)
  xor (mmMod p S) (xor (parity (splitVertexBits z')) xExtra)

/-- Unified `pmmajmod_p` function on `{0, 1}^N` for every `N : ℕ`: `pmmajmod` for even `N = 2m`
and `pmmajmodOdd` for odd `N = 2m + 1`. -/
@[expose] def pmmajmodAny (p : ℕ) : (N : ℕ) → (Fin N → Bool) → Bool
  | 0, _ => false
  | N, z =>
    if h : N % 2 = 0 then
      pmmajmod p (m := N / 2) (fun i => z ⟨i.1, by omega⟩)
    else
      pmmajmodOdd p (m := N / 2) (fun i => z ⟨i.1, by omega⟩)

theorem treePathParityInv_eq {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    treePathParityInv x i =
      if _ : i.1 = 0 ∨ i.1 = 1 then x i
      else xor (x i) (x ⟨(i.1 - 2) / 2, by omega⟩) := rfl

theorem pmmajmodSum_eq {m : ℕ} (x d : Fin m → Bool) :
    pmmajmodSum x d =
      ∑ i : Fin m, if x i then (if treePathParity d i then (-1 : ℤ) else 1) else 0 := rfl

theorem splitEdgeBits_eq {m : ℕ} (z : Fin (2 * m) → Bool) (i : Fin m) :
    splitEdgeBits z i = z ⟨i.1, by omega⟩ := rfl

theorem splitVertexBits_eq {m : ℕ} (z : Fin (2 * m) → Bool) (i : Fin m) :
    splitVertexBits z i = z ⟨m + i.1, by omega⟩ := rfl

theorem pmmajmod_eq (p : ℕ) {m : ℕ} (z : Fin (2 * m) → Bool) :
    pmmajmod p z =
      xor (mmMod p (pmmajmodSum (splitVertexBits z) (splitEdgeBits z)))
        (parity (splitVertexBits z)) := rfl

theorem pmmajmodOdd_eq (p : ℕ) {m : ℕ} (z : Fin (2 * m + 1) → Bool) :
    pmmajmodOdd p z =
      let z' : Fin (2 * m) → Bool := fun i => z ⟨i.1, by omega⟩
      let xExtra : Bool := z ⟨2 * m, by omega⟩
      let S : ℤ := pmmajmodSum (splitVertexBits z') (splitEdgeBits z') + (xExtra.toNat : ℤ)
      xor (mmMod p S) (xor (parity (splitVertexBits z')) xExtra) := rfl

theorem pmmajmodAny_zero (p : ℕ) (z : Fin 0 → Bool) :
    pmmajmodAny p 0 z = false := rfl

theorem pmmajmodAny_succ (p : ℕ) (N : ℕ) (z : Fin (N + 1) → Bool) :
    pmmajmodAny p (N + 1) z =
      if _ : (N + 1) % 2 = 0 then
        pmmajmod p (m := (N + 1) / 2) (fun i => z ⟨i.1, by omega⟩)
      else
        pmmajmodOdd p (m := (N + 1) / 2) (fun i => z ⟨i.1, by omega⟩) := rfl

end Papers.arxiv_2301_00995
