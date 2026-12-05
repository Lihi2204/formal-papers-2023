module

/- Source paper attribution (adapted work):
   Adapted from: Wlodzimierz Bryc and Yizao Wang, "Limit theorems for random Motzkin paths near
   boundary", arXiv:2304.00924 (https://arxiv.org/abs/2304.00924), Bernoulli (2024),
   DOI: https://doi.org/10.3150/23-bej1669. Copyright (c) 2023 Wlodzimierz Bryc and Yizao Wang.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

/-!
# Random Motzkin Paths Near Boundary: Definitions, Operators, and Path Splitting

Foundational definitions, discrete path-space measures, boundary processes, limit Markov kernels,
and finite-prefix tridiagonal operator factorizations for Bryc and Wang,
*Limit theorems for random Motzkin paths near boundary* (`arXiv:2304.00924`).

## Main declarations

- Weights & path measures: `motzkinStepWeight₃`, `motzkinPathWeight₃`, `motzkinWeightSum₃`,
  `motzkinWeightSum_const_pos`, `motzkinWeightSum_const_mul_pow_le`,
  `sum_motzkinWeightSum_const_le_pow`, `MotzkinPathSpace`, `motzkinNormConst`,
  `motzkinConstNormConst`, `summable_motzkinNormConst_of_const`,
  `summable_motzkinNormConst_of_geom`, `motzkinConstNormConst_pos_of_pos`, `motzkinPathMeasure`,
  `isProbabilityMeasure_motzkinPathMeasure`, `integral_motzkinPathMeasure`.
- Boundary processes & limit chains: `motzkinForwardPath`, `motzkinReversedPath`,
  `motzkinShiftedReversedPath`, `motzkinReversedStep`, `abs_forward_step_le_one`,
  `motzkinReversedStep_eq_of_le`, `qNat`, `motzkinQWeight`, `motzkinPWeight`, `motzkinQKernel`,
  `motzkinPKernel`, `motzkinInitAlphaRhoNormConst`, `motzkinInitAlphaRhoPMF`,
  `motzkinInitAlphaPMF`, `motzkinBesselChainLaw`, `motzkinQChainLaw`, `motzkinXiPMF`,
  `motzkinXiSeqLaw`.
- Tridiagonal operator & splitting: `tridiagOp`, `tridiagOp_chebyshev`, `tridiagOp_geom`,
  `tridiagOp_listFoldl_geom_sub`, `abs_listFoldr_tridiagOp_le`, `tridiagOp_adjoint_tsum`,
  `motzkinSplitWeight_tsum_eq`, `summable_motzkinSplitWeight`, `motzkinSplitWeight_tsum_prod_eq`,
  `integral_motzkinPathMeasure_split_eq`.

## Source correspondence (`arXiv:2304.00924v3`)

- Section 1.1–1.3 (`\label{w}`, `\label{Wij}`, `\label{CL}`, `\label{eq:abc}`, `\label{M-trans}`,
  `\label{ini-law}`, `\label{Z-trans}`, `\label{eq:Z_0 1}`): weights, `Pr_L`, boundary processes,
  Bessel and `q`-Bessel kernels, initial laws, and increment law `ξ_k`.
- Sections 3–4 (`\label{*}`, `\label{u(rho)}`): tridiagonal operator `M_t`, Chebyshev
  eigenrelation, geometric remainder identity, adjointness, and path-splitting factorization.
-/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Combinatorics
open scoped ENNReal Topology

namespace Papers.arxiv_2304_00924

/-! ### General 3-sequence weights and constant specialization -/

/-- Step weight starting at height `y` for up, level, and down steps from `a`, `b`, `c`. -/
def motzkinStepWeight₃ (a b c : ℕ → ℝ) (y : ℕ) : MotzkinStep → ℝ
  | .up => a y | .level => b y | .down => c y
@[simp, grind =] theorem motzkinStepWeight₃_up (a b c : ℕ → ℝ) (y : ℕ) :
    motzkinStepWeight₃ a b c y .up = a y := rfl
@[simp, grind =] theorem motzkinStepWeight₃_level (a b c : ℕ → ℝ) (y : ℕ) :
    motzkinStepWeight₃ a b c y .level = b y := rfl
@[simp, grind =] theorem motzkinStepWeight₃_down (a b c : ℕ → ℝ) (y : ℕ) :
    motzkinStepWeight₃ a b c y .down = c y := rfl
theorem motzkinStepWeight₃_const_eq (σ : ℝ) (y : ℕ) (s : MotzkinStep) :
    motzkinStepWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) y s =
      s.weight (fun _ ↦ σ) (fun _ ↦ 1) y := by cases s <;> rfl

/-- Multiplicative weight of a Motzkin path under weight sequences `a`, `b`, `c`. -/
def motzkinPathWeight₃ (a b c : ℕ → ℝ) : ∀ {L m n : ℕ}, MotzkinPath L m n → ℝ
  | _, _, _, .nil _ => 1
  | _, m, _, .cons s _ tail => motzkinStepWeight₃ a b c m s * motzkinPathWeight₃ a b c tail
@[simp, grind =] theorem motzkinPathWeight₃_nil (a b c : ℕ → ℝ) (m : ℕ) :
    motzkinPathWeight₃ a b c (MotzkinPath.nil m) = 1 := rfl
@[simp, grind =] theorem motzkinPathWeight₃_cons (a b c : ℕ → ℝ) {L m k n : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? m = some k) (tail : MotzkinPath L k n) :
    motzkinPathWeight₃ a b c (.cons s hs tail) =
      motzkinStepWeight₃ a b c m s * motzkinPathWeight₃ a b c tail := rfl
@[simp, grind =] theorem motzkinPathWeight₃_snoc (a b c : ℕ → ℝ) {L m k n : ℕ}
    (ω : MotzkinPath L m k) (s : MotzkinStep) (hs : s.nextHeight? k = some n) :
    motzkinPathWeight₃ a b c (ω.snoc s hs) =
      motzkinPathWeight₃ a b c ω * motzkinStepWeight₃ a b c k s := by
  induction ω with | nil _ => simp | cons _ _ _ ih => simp [ih, mul_assoc]

/-- Product formula expressing `motzkinPathWeight₃` over the `L` edges of `ω`. -/
theorem motzkinPathWeight₃_eq_prod (a b c : ℕ → ℝ) {L m n : ℕ} (ω : MotzkinPath L m n) :
    motzkinPathWeight₃ a b c ω =
      ∏ t : Fin L, motzkinStepWeight₃ a b c (ω.height t.castSucc) (ω.step t) := by
  induction ω with
  | nil _ => simp | cons _ _ _ ih => rw [motzkinPathWeight₃_cons, Fin.prod_univ_succ, ih]; rfl

/-- Nonnegativity of `motzkinPathWeight₃` when all three step-weight sequences are nonnegative. -/
theorem motzkinPathWeight₃_nonneg {a b c : ℕ → ℝ} (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y)
    (hc : ∀ y, 0 ≤ c y) {L m n : ℕ} (ω : MotzkinPath L m n) :
    0 ≤ motzkinPathWeight₃ a b c ω := by
  induction ω with
  | nil _ => norm_num | cons s _ _ ih => refine mul_nonneg ?_ ih; cases s <;> simp [ha, hb, hc]

/-- Specialization of `motzkinPathWeight₃` to constant step weights `(1, σ, 1)`. -/
theorem motzkinPathWeight₃_const_eq (σ : ℝ) {L m n : ℕ} (ω : MotzkinPath L m n) :
    motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) ω =
      ω.weight (fun _ ↦ σ) (fun _ ↦ 1) := by
  induction ω with
  | nil _ => rfl | cons _ _ _ ih =>
    rw [motzkinPathWeight₃_cons, MotzkinPath.weight_cons, motzkinStepWeight₃_const_eq, ih]

/-- Total 3-sequence weight over all length-`L` Motzkin paths from height `m` to `n`. -/
def motzkinWeightSum₃ (a b c : ℕ → ℝ) (L m n : ℕ) : ℝ :=
  ∑ ω : MotzkinPath L m n, motzkinPathWeight₃ a b c ω
theorem motzkinWeightSum₃_def (a b c : ℕ → ℝ) (L m n : ℕ) :
    motzkinWeightSum₃ a b c L m n = ∑ ω : MotzkinPath L m n, motzkinPathWeight₃ a b c ω := rfl
@[simp, grind =] theorem motzkinWeightSum₃_zero (a b c : ℕ → ℝ) (m n : ℕ) :
    motzkinWeightSum₃ a b c 0 m n = if m = n then 1 else 0 := by
  rw [motzkinWeightSum₃_def]; by_cases h : m = n
  · subst h; have : Unique (MotzkinPath 0 m m) := ⟨⟨.nil m⟩, fun ω ↦ by cases ω; rfl⟩
    rw [Fintype.sum_unique, show (default : MotzkinPath 0 m m) = .nil m from by
      cases (default : MotzkinPath 0 m m); rfl]; simp
  · have : IsEmpty (MotzkinPath 0 m n) := ⟨fun ω ↦ by cases ω; exact h rfl⟩
    simp [h]
private lemma sum_weight₃_cons (a b c : ℕ → ℝ) {L m k n : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? m = some k) (f : MotzkinPath L k n → MotzkinPath (L + 1) m n)
    (hf : ∀ ω, f ω = .cons s hs ω) : (∑ ω, motzkinPathWeight₃ a b c (f ω)) =
      motzkinStepWeight₃ a b c m s * motzkinWeightSum₃ a b c L k n := by
  rw [motzkinWeightSum₃_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [hf ω, motzkinPathWeight₃_cons]
private lemma sum_weight₃_snoc (a b c : ℕ → ℝ) {L m k n : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? k = some n) (f : MotzkinPath L m k → MotzkinPath (L + 1) m n)
    (hf : ∀ ω, f ω = ω.snoc s hs) : (∑ ω, motzkinPathWeight₃ a b c (f ω)) =
      motzkinStepWeight₃ a b c k s * motzkinWeightSum₃ a b c L m k := by
  rw [motzkinWeightSum₃_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [hf ω, motzkinPathWeight₃_snoc, mul_comm]

/-- First-step decomposition of `motzkinWeightSum₃` at length `L + 1`. -/
theorem motzkinWeightSum₃_succ_left (a b c : ℕ → ℝ) (L m n : ℕ) :
    motzkinWeightSum₃ a b c (L + 1) m n =
      a m * motzkinWeightSum₃ a b c L (m + 1) n + b m * motzkinWeightSum₃ a b c L m n +
        (match m with | 0 => 0 | m' + 1 => c (m' + 1) * motzkinWeightSum₃ a b c L m' n) := by
  rw [motzkinWeightSum₃_def]; cases m with
  | zero =>
    let _ : Fintype (MotzkinPath L 1 n ⊕ MotzkinPath L 0 n ⊕ Empty) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccLeft L 0 n).symm _ _ (fun _ ↦ rfl)]
    simp only [Fintype.sum_sum_type, Fintype.sum_empty, add_zero]
    exact congrArg₂ (· + ·) (sum_weight₃_cons a b c .up (m := 0) rfl _ fun _ ↦ rfl)
      (sum_weight₃_cons a b c .level (m := 0) rfl _ fun _ ↦ rfl)
  | succ m' =>
    let _ : Fintype (MotzkinPath L (m' + 2) n ⊕
        MotzkinPath L (m' + 1) n ⊕ MotzkinPath L m' n) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccLeft L (m' + 1) n).symm _ _
        (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (sum_weight₃_cons a b c .up (m := m' + 1) rfl _ fun _ ↦ rfl)
        (sum_weight₃_cons a b c .level (m := m' + 1) rfl _ fun _ ↦ rfl))
      (sum_weight₃_cons a b c .down (m := m' + 1) rfl _ fun _ ↦ rfl)

/-- Last-step decomposition of `motzkinWeightSum₃` at length `L + 1`. -/
theorem motzkinWeightSum₃_succ_right (a b c : ℕ → ℝ) (L m n : ℕ) :
    motzkinWeightSum₃ a b c (L + 1) m n =
      (match n with | 0 => 0 | n' + 1 => a n' * motzkinWeightSum₃ a b c L m n') +
        b n * motzkinWeightSum₃ a b c L m n + c (n + 1) * motzkinWeightSum₃ a b c L m (n + 1) := by
  rw [motzkinWeightSum₃_def]; cases n with
  | zero =>
    let _ : Fintype (Empty ⊕ MotzkinPath L m 0 ⊕ MotzkinPath L m 1) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccRight L m 0).symm _ _ (fun _ ↦ rfl)]
    simp only [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
    exact congrArg₂ (· + ·) (sum_weight₃_snoc a b c .level (k := 0) rfl _ fun _ ↦ rfl)
      (sum_weight₃_snoc a b c .down (k := 1) rfl _ fun _ ↦ rfl)
  | succ n' =>
    let _ : Fintype (MotzkinPath L m n' ⊕ MotzkinPath L m (n' + 1) ⊕ MotzkinPath L m (n' + 2)) :=
      inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccRight L m (n' + 1)).symm _ _
        (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (sum_weight₃_snoc a b c .up (k := n') rfl _ fun _ ↦ rfl)
        (sum_weight₃_snoc a b c .level (k := n' + 1) rfl _ fun _ ↦ rfl))
      (sum_weight₃_snoc a b c .down (k := n' + 2) rfl _ fun _ ↦ rfl)

/-- Specialization of `motzkinWeightSum₃` to constant step weights `(1, σ, 1)`. -/
theorem motzkinWeightSum₃_const_eq (σ : ℝ) (L m n : ℕ) :
    motzkinWeightSum₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) L m n =
      motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n := by
  rw [motzkinWeightSum₃_def, motzkinWeightSum_def]
  exact Finset.sum_congr rfl fun ω _ ↦ motzkinPathWeight₃_const_eq σ ω

/-- Endpoint altitude difference along any Motzkin path is bounded by the path length. -/
theorem natAbs_sub_le_length {L m n : ℕ} (ω : MotzkinPath L m n) :
    Int.natAbs ((m : ℤ) - n) ≤ L := by
  induction ω with
  | nil _ => simp
  | @cons L m k n s hs tail ih => cases s with
    | up => obtain rfl : m + 1 = k := Option.some.inj hs; omega
    | level => obtain rfl : m = k := Option.some.inj hs; omega
    | down => cases m with
      | zero => simp at hs | succ m' => obtain rfl : m' = k := Option.some.inj hs; omega

/-- Nonnegativity of constant-weight Motzkin path sums when `0 ≤ σ`. -/
theorem motzkinWeightSum_const_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (L m n : ℕ) :
    0 ≤ motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n := by
  rw [← motzkinWeightSum₃_const_eq, motzkinWeightSum₃_def]
  exact Finset.sum_nonneg fun ω _ ↦
    motzkinPathWeight₃_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ) (fun _ ↦ zero_le_one) ω

/-- Vanishing of `motzkinWeightSum` whenever `|m - n|` exceeds the path length `L`. -/
theorem motzkinWeightSum_const_eq_zero_of_lt (σ : ℝ) {L m n : ℕ}
    (hlt : L < Int.natAbs ((m : ℤ) - n)) :
    motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n = 0 := by
  have : IsEmpty (MotzkinPath L m n) := ⟨fun ω ↦ absurd (natAbs_sub_le_length ω) (not_le_of_gt hlt)⟩
  rw [motzkinWeightSum_def]; simp

/-- Strict positivity of constant-weight Motzkin path sums whenever `0 < σ` and `|m - n| ≤ L`. -/
theorem motzkinWeightSum_const_pos {σ : ℝ} (hσ : 0 < σ) {L m n : ℕ}
    (hle : Int.natAbs ((m : ℤ) - n) ≤ L) :
    0 < motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n := by
  induction L generalizing m n with
  | zero => obtain rfl : m = n := (by omega); simp
  | succ L ih =>
    rw [motzkinWeightSum_succ_left]
    have hnn := fun x ↦ motzkinWeightSum_const_nonneg hσ.le L x n
    have hnn2 := mul_nonneg hσ.le (hnn m)
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have := ih (m := m + 1) (n := n) (by omega)
      cases m with | zero => dsimp; linarith | succ m' => have := hnn m'; dsimp; linarith
    · have := mul_pos hσ (ih (m := m) (n := m) (by simp)); have := hnn (m + 1)
      cases m with | zero => dsimp; linarith | succ m' => have := hnn m'; dsimp; linarith
    · cases m with | zero => omega | succ m' =>
        have := ih (m := m') (n := n) (by omega); have := hnn (m' + 2); dsimp; linarith

/-- Finite-range geometric upper bound for constant-weight Motzkin path sums. -/
theorem sum_motzkinWeightSum_const_mul_pow_le {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 < ρ) (L m N : ℕ) :
    ∑ n ∈ Finset.range N, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n * ρ ^ n ≤
      (ρ + ρ⁻¹ + σ) ^ L * ρ ^ m := by
  induction L generalizing m with
  | zero =>
    simp only [motzkinWeightSum_zero, pow_zero, one_mul]; by_cases hm : m < N
    · rw [Finset.sum_eq_single m (fun _ _ hn ↦ by simp [Ne.symm hn])
        (fun hm' ↦ absurd (Finset.mem_range.mpr hm) hm')]; simp
    · rw [Finset.sum_eq_zero fun n hn ↦ by
        have := Finset.mem_range.mp hn; simp [show m ≠ n by omega]]; positivity
  | succ L ih =>
    have hcoeff : 0 ≤ ρ + ρ⁻¹ + σ := by positivity
    simp_rw [motzkinWeightSum_succ_left]; cases m with
    | zero =>
      simp_rw [add_zero, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hinv : 0 ≤ ρ⁻¹ * (ρ + ρ⁻¹ + σ) ^ L := by positivity
      have := add_le_add (ih 1) (mul_le_mul_of_nonneg_left (ih 0) hσ)
      rw [pow_succ (ρ + ρ⁻¹ + σ), pow_one, pow_zero] at *; linarith
    | succ m' =>
      simp_rw [one_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc _ ≤ (ρ + ρ⁻¹ + σ) ^ L * ρ ^ (m' + 2) + σ * ((ρ + ρ⁻¹ + σ) ^ L * ρ ^ (m' + 1)) +
              (ρ + ρ⁻¹ + σ) ^ L * ρ ^ m' :=
            add_le_add (add_le_add (ih (m' + 2)) (mul_le_mul_of_nonneg_left (ih (m' + 1)) hσ))
              (ih m')
        _ = (ρ + ρ⁻¹ + σ) ^ (L + 1) * ρ ^ (m' + 1) := by
            rw [pow_succ (ρ + ρ⁻¹ + σ), pow_succ ρ (m' + 1), pow_succ ρ m']
            field_simp [hρ.ne']; ring

/-- Infinite-sum geometric upper bound for constant-weight Motzkin path sums. -/
theorem motzkinWeightSum_const_mul_pow_le {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 < ρ) (L m : ℕ) :
    ∑' n : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n * ρ ^ n ≤
      (ρ + ρ⁻¹ + σ) ^ L * ρ ^ m := by
  rw [tsum_eq_sum (s := Finset.range (m + L + 1))]
  · exact sum_motzkinWeightSum_const_mul_pow_le hσ hρ L m (m + L + 1)
  · intro n hn; rw [Finset.mem_range, not_lt] at hn
    rw [motzkinWeightSum_const_eq_zero_of_lt σ (by omega), zero_mul]

/-- Finite-range total mass bound `∑ n < N, W^{(L)}_{m,n} ≤ (2 + σ)^L`. -/
theorem sum_motzkinWeightSum_const_le_pow {σ : ℝ} (hσ : 0 ≤ σ) (L m N : ℕ) :
    ∑ n ∈ Finset.range N, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n ≤
      (2 + σ) ^ L := by
  rw [show (2 + σ) = 1 + 1⁻¹ + σ by norm_num]
  simpa using sum_motzkinWeightSum_const_mul_pow_le hσ one_pos L m N

/-! ### Normalizing constants and probability measure on path space -/

/-- The countable discrete space of length-`L` Motzkin paths with free nonnegative endpoints. -/
def MotzkinPathSpace (L : ℕ) : Type := Σ m n : ℕ, MotzkinPath L m n
instance instCountableMotzkinPathSpace (L : ℕ) : Countable (MotzkinPathSpace L) := by
  dsimp [MotzkinPathSpace]; infer_instance
instance instTopologicalSpaceMotzkinPathSpace (L : ℕ) :
    TopologicalSpace (MotzkinPathSpace L) := ⊥
instance instDiscreteTopologyMotzkinPathSpace (L : ℕ) :
    DiscreteTopology (MotzkinPathSpace L) := ⟨rfl⟩
instance instMeasurableSpaceMotzkinPathSpace (L : ℕ) : MeasurableSpace (MotzkinPathSpace L) := ⊤
instance instMeasurableSingletonClassMotzkinPathSpace (L : ℕ) :
    MeasurableSingletonClass (MotzkinPathSpace L) := ⟨fun _ ↦ trivial⟩
instance instBorelSpaceMotzkinPathSpace (L : ℕ) : BorelSpace (MotzkinPathSpace L) :=
  DiscreteMeasurableSpace.toBorelSpace
instance instNonemptyMotzkinPathSpace (L : ℕ) : Nonempty (MotzkinPathSpace L) :=
  ⟨⟨0, 0, Nat.rec (.nil 0) (fun _ p ↦ .cons .level rfl p) L⟩⟩

/-- Equivalence between `MotzkinPathSpace L` and the fibered sigma type over `ℕ × ℕ`. -/
def motzkinPathSpaceEquivSigma (L : ℕ) :
    MotzkinPathSpace L ≃ Σ p : ℕ × ℕ, MotzkinPath L p.1 p.2 where
  toFun γ := ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl; right_inv _ := rfl
@[simp] theorem motzkinPathSpaceEquivSigma_apply (L : ℕ) (γ : MotzkinPathSpace L) :
    motzkinPathSpaceEquivSigma L γ = ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩ := rfl
@[simp] theorem motzkinPathSpaceEquivSigma_symm_apply (L : ℕ)
    (x : Σ p : ℕ × ℕ, MotzkinPath L p.1 p.2) :
    (motzkinPathSpaceEquivSigma L).symm x = ⟨x.1.1, x.1.2, x.2⟩ := rfl

/-- Partition function `C_{α,β,L}` for weighted length-`L` Motzkin paths. -/
def motzkinNormConst (a b c α β : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ, α p.1 * motzkinWeightSum₃ a b c L p.1 p.2 * β p.2
theorem motzkinNormConst_def (a b c α β : ℕ → ℝ) (L : ℕ) : motzkinNormConst a b c α β L =
    ∑' p : ℕ × ℕ, α p.1 * motzkinWeightSum₃ a b c L p.1 p.2 * β p.2 := rfl

/-- Specialization of `motzkinNormConst` to constant step weights `(1, σ, 1)`. -/
abbrev motzkinConstNormConst (α β : ℕ → ℝ) (σ : ℝ) (L : ℕ) : ℝ :=
  motzkinNormConst (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L
theorem motzkinConstNormConst_def (α β : ℕ → ℝ) (σ : ℝ) (L : ℕ) : motzkinConstNormConst α β σ L =
    ∑' p : ℕ × ℕ, α p.1 * motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L p.1 p.2 * β p.2 := by
  simp only [motzkinConstNormConst, motzkinNormConst_def, motzkinWeightSum₃_const_eq]

/-- Summability of the normalizing series when both endpoint weight sequences are summable. -/
theorem summable_motzkinNormConst_of_const {σ : ℝ} (hσ : 0 ≤ σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n) (hsα : Summable α) (hsβ : Summable β) (L : ℕ) :
    Summable (fun p : ℕ × ℕ ↦
      α p.1 * motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L p.1 p.2 * β p.2) := by
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (mul_nonneg (hα p.1)
    (motzkinWeightSum_const_nonneg hσ L p.1 p.2)) (hβ p.2)) (fun p ↦ ?_)
    ((hsα.mul_of_nonneg hsβ hα hβ).mul_left ((2 + σ) ^ L))
  have hW := (Finset.single_le_sum (fun k _ ↦ motzkinWeightSum_const_nonneg hσ L p.1 k)
    (Finset.mem_range.mpr (Nat.lt_succ_self p.2))).trans
    (sum_motzkinWeightSum_const_le_pow hσ L p.1 (p.2 + 1))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (hα p.1)) (hβ p.2)).trans
    (le_of_eq (by ring))

/-- Summability of the normalizing series for geometric right endpoint weights `β_n = ρ^n`. -/
theorem summable_motzkinNormConst_of_geom {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 < ρ) {α : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hs : Summable (fun m ↦ α m * ρ ^ m)) (L : ℕ) :
    Summable (fun p : ℕ × ℕ ↦
      α p.1 * motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L p.1 p.2 * ρ ^ p.2) := by
  let f : ℕ → ℕ → ℝ := fun m n ↦ α m * motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n * ρ ^ n
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ f p.1 p.2 := fun p ↦ mul_nonneg (mul_nonneg (hα p.1)
    (motzkinWeightSum_const_nonneg hσ L p.1 p.2)) (pow_nonneg hρ.le p.2)
  have hf_row : ∀ m, Summable (f m) := fun m ↦
    summable_of_ne_finset_zero (s := Finset.range (m + L + 1)) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; dsimp [f]
      rw [motzkinWeightSum_const_eq_zero_of_lt σ (by omega), mul_zero, zero_mul]
  refine (summable_prod_of_nonneg hf_nn).2 ⟨hf_row, Summable.of_nonneg_of_le
    (fun m ↦ tsum_nonneg fun n ↦ hf_nn (m, n)) (fun m ↦ ?_) (hs.mul_left ((ρ + ρ⁻¹ + σ) ^ L))⟩
  rw [show ∑' n, f m n = α m * ∑' n, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n *
    ρ ^ n from by simp_rw [f, mul_assoc]; exact tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (motzkinWeightSum_const_mul_pow_le hσ hρ L m) (hα m)).trans
    (le_of_eq (by ring))

/-- Strict positivity of `motzkinConstNormConst` when a reachable endpoint pair is positive. -/
theorem motzkinConstNormConst_pos_of_pos {σ : ℝ} (hσ : 0 < σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n) {L m₀ n₀ : ℕ}
    (hs : Summable (fun p : ℕ × ℕ ↦
      α p.1 * motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L p.1 p.2 * β p.2))
    (hα0 : 0 < α m₀) (hβ0 : 0 < β n₀) (hle : Int.natAbs ((m₀ : ℤ) - n₀) ≤ L) :
    0 < motzkinConstNormConst α β σ L := by
  rw [motzkinConstNormConst_def]
  exact lt_of_lt_of_le (mul_pos (mul_pos hα0 (motzkinWeightSum_const_pos hσ hle)) hβ0)
    (Summable.le_tsum hs (m₀, n₀) fun p _ ↦
      mul_nonneg (mul_nonneg (hα p.1) (motzkinWeightSum_const_nonneg hσ.le L p.1 p.2)) (hβ p.2))

/-- Eventually strict positivity of `motzkinConstNormConst` as `L → ∞`. -/
theorem eventually_motzkinConstNormConst_pos {σ : ℝ} (hσ : 0 < σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n) (hsα : Summable α) (hsβ : Summable β)
    (hm₀ : ∃ m₀, 0 < α m₀) (hn₀ : ∃ n₀, 0 < β n₀) :
    ∀ᶠ L in atTop, 0 < motzkinConstNormConst α β σ L := by
  rcases hm₀, hn₀ with ⟨⟨m₀, hαm₀⟩, ⟨n₀, hβn₀⟩⟩
  exact eventually_atTop.mpr ⟨Int.natAbs ((m₀ : ℤ) - n₀), fun L hL ↦
    motzkinConstNormConst_pos_of_pos hσ hα hβ
      (summable_motzkinNormConst_of_const hσ.le hα hβ hsα hsβ L) hαm₀ hβn₀ hL⟩

/-- Strict positivity of `motzkinConstNormConst` for all `L` under geometric right weights. -/
theorem motzkinConstNormConst_pos_of_geom {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {α : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hs : Summable (fun m ↦ α m * ρ ^ m)) (hm₀ : ∃ m₀, 0 < α m₀) (L : ℕ) :
    0 < motzkinConstNormConst α (fun n ↦ ρ ^ n) σ L := by
  rcases hm₀ with ⟨m₀, hαm₀⟩
  exact motzkinConstNormConst_pos_of_pos hσ hα (fun n ↦ pow_nonneg hρ.le n)
    (summable_motzkinNormConst_of_geom hσ.le hρ hα hs L) hαm₀ (pow_pos hρ m₀) (by simp)

/-- Summability equivalence between `MotzkinPathSpace L` and `ℕ × ℕ` for nonnegative functions. -/
theorem summable_motzkinPathSpace_iff_of_nonneg {L : ℕ} {f : MotzkinPathSpace L → ℝ}
    (hf : ∀ γ, 0 ≤ f γ) : Summable f ↔
      Summable (fun p : ℕ × ℕ ↦ ∑ ω : MotzkinPath L p.1 p.2, f ⟨p.1, p.2, ω⟩) := by
  rw [← (motzkinPathSpaceEquivSigma L).symm.summable_iff]
  refine ⟨fun hs ↦ by simpa [tsum_fintype] using hs.sigma, fun hs ↦
    (summable_sigma_of_nonneg fun x : Σ p : ℕ × ℕ, MotzkinPath L p.1 p.2 ↦
      hf ⟨x.1.1, x.1.2, x.2⟩).2 ⟨fun _ ↦ .of_finite, by simpa [tsum_fintype] using hs⟩⟩

/-- Bridge between sums over `MotzkinPathSpace L` and double sums over `(m, n)` and paths. -/
theorem tsum_motzkinPathSpace_eq_tsum_prod {L : ℕ} {f : MotzkinPathSpace L → ℝ} (hf : Summable f) :
    ∑' γ : MotzkinPathSpace L, f γ =
      ∑' p : ℕ × ℕ, ∑ ω : MotzkinPath L p.1 p.2, f ⟨p.1, p.2, ω⟩ := by
  have hs := (motzkinPathSpaceEquivSigma L).symm.summable_iff.mpr hf
  calc ∑' γ : MotzkinPathSpace L, f γ
      = ∑' x : Σ p : ℕ × ℕ, MotzkinPath L p.1 p.2, f ((motzkinPathSpaceEquivSigma L).symm x) :=
        ((motzkinPathSpaceEquivSigma L).symm.tsum_eq f).symm
    _ = ∑' p : ℕ × ℕ, ∑ ω : MotzkinPath L p.1 p.2, f ⟨p.1, p.2, ω⟩ := by
        simpa [tsum_fintype] using hs.tsum_sigma' (fun _ ↦ .of_finite)

/-- Summability of path weights over `MotzkinPathSpace L` from endpoint-pair summability. -/
theorem summable_motzkinPathSpace_weight_of_nonneg {a b c α β : ℕ → ℝ}
    (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) (hc : ∀ y, 0 ≤ c y)
    (hα : ∀ m, 0 ≤ α m) (hβ : ∀ n, 0 ≤ β n) {L : ℕ}
    (hs : Summable (fun p : ℕ × ℕ ↦ α p.1 * motzkinWeightSum₃ a b c L p.1 p.2 * β p.2)) :
    Summable (fun γ : MotzkinPathSpace L ↦ α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1) := by
  refine (summable_motzkinPathSpace_iff_of_nonneg fun γ ↦ mul_nonneg (mul_nonneg (hα γ.1)
    (motzkinPathWeight₃_nonneg ha hb hc γ.2.2)) (hβ γ.2.1)).mpr ?_
  convert hs using 2 with p; simp_rw [← Finset.sum_mul, ← Finset.mul_sum, motzkinWeightSum₃_def]

/-- Discrete probability measure `Pr_L` on length-`L` Motzkin paths. -/
def motzkinPathMeasure (a b c α β : ℕ → ℝ) (L : ℕ) : Measure (MotzkinPathSpace L) := by
  classical
  exact if 0 < motzkinNormConst a b c α β L ∧
      Summable (fun γ : MotzkinPathSpace L ↦ α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1)
  then Measure.sum fun γ : MotzkinPathSpace L ↦ ENNReal.ofReal
      (α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1 / motzkinNormConst a b c α β L) •
    Measure.dirac γ
  else 0

/-- Expansion of `motzkinPathMeasure` as a discrete sum of weighted Dirac masses. -/
theorem motzkinPathMeasure_eq_sum {a b c α β : ℕ → ℝ} {L : ℕ}
    (hpos : 0 < motzkinNormConst a b c α β L)
    (hs : Summable (fun γ : MotzkinPathSpace L ↦
      α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1)) :
    motzkinPathMeasure a b c α β L = Measure.sum fun γ : MotzkinPathSpace L ↦ ENNReal.ofReal
      (α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1 / motzkinNormConst a b c α β L) •
      Measure.dirac γ := by
  classical
  rw [motzkinPathMeasure]; split_ifs with h <;> [rfl; exact absurd ⟨hpos, hs⟩ h]
private lemma tsum_motzkinPathSpace_weight_eq_normConst {a b c α β : ℕ → ℝ} {L : ℕ}
    (hs : Summable (fun γ : MotzkinPathSpace L ↦
      α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1)) :
    (∑' γ : MotzkinPathSpace L, α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1) =
      motzkinNormConst a b c α β L := by
  rw [tsum_motzkinPathSpace_eq_tsum_prod hs, motzkinNormConst_def]
  congr 1 with p; simp_rw [← Finset.sum_mul, ← Finset.mul_sum, motzkinWeightSum₃_def]

/-- `motzkinPathMeasure` is a probability measure when path weights are nonnegative, summable,
and have positive normalizing constant. -/
theorem isProbabilityMeasure_motzkinPathMeasure {a b c α β : ℕ → ℝ} {L : ℕ}
    (hnn : ∀ γ : MotzkinPathSpace L, 0 ≤ α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1)
    (hpos : 0 < motzkinNormConst a b c α β L)
    (hs : Summable (fun γ : MotzkinPathSpace L ↦
      α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1)) :
    IsProbabilityMeasure (motzkinPathMeasure a b c α β L) := by
  constructor; rw [motzkinPathMeasure_eq_sum hpos hs, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun γ ↦ div_nonneg (hnn γ) hpos.le) (hs.div_const _),
    tsum_div_const, tsum_motzkinPathSpace_weight_eq_normConst hs, div_self hpos.ne',
    ENNReal.ofReal_one]

/-- Singleton probability mass under `motzkinPathMeasure`. -/
theorem motzkinPathMeasure_real_singleton {a b c α β : ℕ → ℝ} {L : ℕ}
    (hnn : ∀ γ : MotzkinPathSpace L, 0 ≤ α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1)
    (hpos : 0 < motzkinNormConst a b c α β L)
    (hs : Summable (fun γ : MotzkinPathSpace L ↦ α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1))
    (γ : MotzkinPathSpace L) : (motzkinPathMeasure a b c α β L).real {γ} =
      α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1 / motzkinNormConst a b c α β L := by
  rw [motzkinPathMeasure_eq_sum hpos hs, measureReal_def,
    Measure.sum_apply _ (measurableSet_singleton γ), tsum_eq_single γ]
  · simp [ENNReal.toReal_ofReal (div_nonneg (hnn γ) hpos.le)]
  · intro γ' hne; simp [Measure.dirac_apply' _ (measurableSet_singleton γ), hne]
/-- Bounded functions are integrable with respect to `motzkinPathMeasure`. -/
theorem integrable_motzkinPathMeasure_of_bdd {a b c α β : ℕ → ℝ} {L : ℕ}
    (hnn : ∀ γ : MotzkinPathSpace L, 0 ≤ α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1)
    (hpos : 0 < motzkinNormConst a b c α β L)
    (hs : Summable (fun γ : MotzkinPathSpace L ↦ α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1))
    {f : MotzkinPathSpace L → ℝ} {B : ℝ} (hf : ∀ γ, |f γ| ≤ B) :
    Integrable f (motzkinPathMeasure a b c α β L) := by
  have _ := isProbabilityMeasure_motzkinPathMeasure hnn hpos hs
  exact Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable B
    (ae_of_all _ fun γ ↦ by simpa [Real.norm_eq_abs] using hf γ)

/-- Expectation formula against `motzkinPathMeasure`. -/
theorem integral_motzkinPathMeasure {a b c α β : ℕ → ℝ} {L : ℕ}
    (hnn : ∀ γ : MotzkinPathSpace L, 0 ≤ α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1)
    (hpos : 0 < motzkinNormConst a b c α β L)
    (hs : Summable (fun γ : MotzkinPathSpace L ↦ α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1))
    {f : MotzkinPathSpace L → ℝ} (hf : Integrable f (motzkinPathMeasure a b c α β L)) :
    ∫ γ, f γ ∂(motzkinPathMeasure a b c α β L) =
      (∑' γ : MotzkinPathSpace L, α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1 * f γ) /
        motzkinNormConst a b c α β L := by
  rw [integral_countable hf, ← tsum_div_const]
  exact tsum_congr fun γ ↦ by
    rw [smul_eq_mul, motzkinPathMeasure_real_singleton hnn hpos hs γ, div_mul_eq_mul_div]

/-! ### Boundary processes and step increments -/

/-- Forward boundary process `γ^{(L)}_k`, equal to the path altitude at `k ≤ L` and `0` beyond. -/
def motzkinForwardPath (L : ℕ) (γ : MotzkinPathSpace L) (k : ℕ) : ℕ :=
  if hk : k ≤ L then γ.2.2.height ⟨k, Nat.lt_succ_of_le hk⟩ else 0
theorem motzkinForwardPath_def (L : ℕ) (γ : MotzkinPathSpace L) (k : ℕ) :
    motzkinForwardPath L γ k =
      if hk : k ≤ L then γ.2.2.height ⟨k, Nat.lt_succ_of_le hk⟩ else 0 := rfl
theorem motzkinForwardPath_of_le {L k : ℕ} (hk : k ≤ L) (γ : MotzkinPathSpace L) :
    motzkinForwardPath L γ k = γ.2.2.height ⟨k, Nat.lt_succ_of_le hk⟩ := dite_eq_left hk
@[simp] theorem motzkinForwardPath_zero (L : ℕ) (γ : MotzkinPathSpace L) :
    motzkinForwardPath L γ 0 = γ.1 := by
  rw [motzkinForwardPath_of_le (Nat.zero_le L)]; exact γ.2.2.height_zero
@[simp] theorem motzkinForwardPath_self (L : ℕ) (γ : MotzkinPathSpace L) :
    motzkinForwardPath L γ L = γ.2.1 := by
  rw [motzkinForwardPath_of_le le_rfl]; exact γ.2.2.height_last
@[simp] theorem motzkinForwardPath_of_gt {L k : ℕ} (hk : L < k) (γ : MotzkinPathSpace L) :
    motzkinForwardPath L γ k = 0 := dite_eq_right (not_le_of_gt hk)

/-- Unshifted reversed process `γ_{L-k}^{(L)}` for `k ≤ L`, extended by `0` for `k > L`. -/
def motzkinReversedPath (L : ℕ) (γ : MotzkinPathSpace L) (k : ℕ) : ℕ :=
  if _ : k ≤ L then γ.2.2.height ⟨L - k, Nat.lt_succ_of_le (Nat.sub_le L k)⟩ else 0
theorem motzkinReversedPath_def (L : ℕ) (γ : MotzkinPathSpace L) (k : ℕ) :
    motzkinReversedPath L γ k =
      if _ : k ≤ L then γ.2.2.height ⟨L - k, Nat.lt_succ_of_le (Nat.sub_le L k)⟩ else 0 := rfl
theorem motzkinReversedPath_of_le {L k : ℕ} (hk : k ≤ L) (γ : MotzkinPathSpace L) :
    motzkinReversedPath L γ k = motzkinForwardPath L γ (L - k) := by
  rw [motzkinReversedPath_def, dite_eq_left hk, motzkinForwardPath_of_le (Nat.sub_le L k)]
@[simp] theorem motzkinReversedPath_zero (L : ℕ) (γ : MotzkinPathSpace L) :
    motzkinReversedPath L γ 0 = γ.2.1 := by
  rw [motzkinReversedPath_of_le (Nat.zero_le L), Nat.sub_zero, motzkinForwardPath_self]
@[simp] theorem motzkinReversedPath_self (L : ℕ) (γ : MotzkinPathSpace L) :
    motzkinReversedPath L γ L = γ.1 := by
  rw [motzkinReversedPath_of_le le_rfl, Nat.sub_self, motzkinForwardPath_zero]
@[simp] theorem motzkinReversedPath_of_gt {L k : ℕ} (hk : L < k) (γ : MotzkinPathSpace L) :
    motzkinReversedPath L γ k = 0 := dite_eq_right (not_le_of_gt hk)

/-- Shifted reversed process `\tilde{γ}_k^{(L)} = γ_{L-k}^{(L)} - γ_L^{(L)}` for `k ≤ L`. -/
def motzkinShiftedReversedPath (L : ℕ) (γ : MotzkinPathSpace L) (k : ℕ) : ℤ := if _ : k ≤ L then
    (γ.2.2.height ⟨L - k, Nat.lt_succ_of_le (Nat.sub_le L k)⟩ : ℤ) - (γ.2.1 : ℤ) else 0
theorem motzkinShiftedReversedPath_def (L : ℕ) (γ : MotzkinPathSpace L) (k : ℕ) :
    motzkinShiftedReversedPath L γ k = if _ : k ≤ L then
      (γ.2.2.height ⟨L - k, Nat.lt_succ_of_le (Nat.sub_le L k)⟩ : ℤ) - (γ.2.1 : ℤ) else 0 := rfl
theorem motzkinShiftedReversedPath_of_le {L k : ℕ} (hk : k ≤ L) (γ : MotzkinPathSpace L) :
    motzkinShiftedReversedPath L γ k = (motzkinForwardPath L γ (L - k) : ℤ) - (γ.2.1 : ℤ) := by
  rw [motzkinShiftedReversedPath_def, dite_eq_left hk, motzkinForwardPath_of_le (Nat.sub_le L k)]
@[simp] theorem motzkinShiftedReversedPath_zero (L : ℕ) (γ : MotzkinPathSpace L) :
    motzkinShiftedReversedPath L γ 0 = 0 := by
  rw [motzkinShiftedReversedPath_of_le (Nat.zero_le L), Nat.sub_zero,
    motzkinForwardPath_self, sub_self]
@[simp] theorem motzkinShiftedReversedPath_self (L : ℕ) (γ : MotzkinPathSpace L) :
    motzkinShiftedReversedPath L γ L = (γ.1 : ℤ) - (γ.2.1 : ℤ) := by
  rw [motzkinShiftedReversedPath_of_le le_rfl, Nat.sub_self, motzkinForwardPath_zero]
@[simp] theorem motzkinShiftedReversedPath_of_gt {L k : ℕ} (hk : L < k) (γ : MotzkinPathSpace L) :
    motzkinShiftedReversedPath L γ k = 0 := dite_eq_right (not_le_of_gt hk)

/-- Step increment `\tilde{γ}_k^{(L)} - \tilde{γ}_{k-1}^{(L)}` for `k : ℕ+`. -/
def motzkinReversedStep (L : ℕ) (γ : MotzkinPathSpace L) (k : ℕ+) : ℤ :=
  motzkinShiftedReversedPath L γ k - motzkinShiftedReversedPath L γ ((k : ℕ) - 1)
theorem motzkinReversedStep_def (L : ℕ) (γ : MotzkinPathSpace L) (k : ℕ+) :
    motzkinReversedStep L γ k =
      motzkinShiftedReversedPath L γ k - motzkinShiftedReversedPath L γ ((k : ℕ) - 1) := rfl
private lemma abs_height_succ_sub_castSucc_le_one {L m n : ℕ}
    (ω : MotzkinPath L m n) (i : Fin L) :
    |(ω.height i.succ : ℤ) - (ω.height i.castSucc : ℤ)| ≤ 1 := by
  have hstep := ω.nextHeight?_height_castSucc i
  cases hs : ω.step i <;> rw [hs] at hstep
  · have h := Option.some.inj hstep; rw [← h]; norm_num
  · have h := Option.some.inj hstep; rw [h]; simp
  · cases h : ω.height i.castSucc with
    | zero => simp [h] at hstep
    | succ y => rw [h] at hstep; have h' := Option.some.inj hstep; rw [← h']; norm_num

/-- Single-step Motzkin increments satisfy `|γ_{k+1}^{(L)} - γ_k^{(L)}| ≤ 1` for `k < L`. -/
theorem abs_forward_step_le_one {L k : ℕ} (hk : k < L) (γ : MotzkinPathSpace L) :
    |(motzkinForwardPath L γ (k + 1) : ℤ) - (motzkinForwardPath L γ k : ℤ)| ≤ 1 := by
  rw [motzkinForwardPath_of_le (Nat.succ_le_of_lt hk), motzkinForwardPath_of_le hk.le]
  exact abs_height_succ_sub_castSucc_le_one γ.2.2 ⟨k, hk⟩

/-- For `k ≤ L`, the `k`-th reversed step equals `γ_{L-k}^{(L)} - γ_{L+1-k}^{(L)}`. -/
theorem motzkinReversedStep_eq_of_le {L : ℕ} {k : ℕ+} (hk : (k : ℕ) ≤ L) (γ : MotzkinPathSpace L) :
    motzkinReversedStep L γ k =
      (motzkinForwardPath L γ (L - k) : ℤ) - (motzkinForwardPath L γ (L + 1 - k) : ℤ) := by
  have hsub : L - ((k : ℕ) - 1) = L + 1 - k := by have := k.pos; omega
  rw [motzkinReversedStep_def, motzkinShiftedReversedPath_of_le hk,
    motzkinShiftedReversedPath_of_le ((Nat.sub_le _ _).trans hk), hsub]; ring
private lemma abs_motzkinReversedStep_le_one_of_le {L : ℕ} {k : ℕ+} (hk : (k : ℕ) ≤ L)
    (γ : MotzkinPathSpace L) : |motzkinReversedStep L γ k| ≤ 1 := by
  rw [motzkinReversedStep_eq_of_le hk]
  have habs := abs_forward_step_le_one (by have := k.pos; omega : L - (k : ℕ) < L) γ
  rwa [show L - (k : ℕ) + 1 = L + 1 - k by have := k.pos; omega, abs_sub_comm] at habs
theorem neg_one_le_motzkinReversedStep_of_le {L : ℕ} {k : ℕ+} (hk : (k : ℕ) ≤ L)
    (γ : MotzkinPathSpace L) : -1 ≤ motzkinReversedStep L γ k :=
  (abs_le.mp (abs_motzkinReversedStep_le_one_of_le hk γ)).1
theorem motzkinReversedStep_le_one_of_le {L : ℕ} {k : ℕ+} (hk : (k : ℕ) ≤ L)
    (γ : MotzkinPathSpace L) : motzkinReversedStep L γ k ≤ 1 :=
  (abs_le.mp (abs_motzkinReversedStep_le_one_of_le hk γ)).2

/-! ### Limit Markov kernels, initial laws, and path measures -/

/-- The `q`-integer `[n]_q = 1 + q + ⋯ + q^{n-1}` (with `[0]_q = 0`). -/
def qNat (q : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, q ^ k
theorem qNat_def (q : ℝ) (n : ℕ) : qNat q n = ∑ k ∈ Finset.range n, q ^ k := rfl
@[simp] theorem qNat_zero (q : ℝ) : qNat q 0 = 0 := by simp [qNat]
@[simp] theorem qNat_one (q : ℝ) : qNat q 1 = 1 := by simp [qNat]
theorem qNat_succ (q : ℝ) (n : ℕ) : qNat q (n + 1) = qNat q n + q ^ n := by
  simp [qNat, Finset.sum_range_succ]
theorem qNat_succ' (q : ℝ) (n : ℕ) : qNat q (n + 1) = 1 + q * qNat q n := by
  induction n with | zero => simp | succ n ih => nth_rw 1 [qNat_succ, ih]; rw [qNat_succ]; ring
@[simp] theorem qNat_one_left (n : ℕ) : qNat 1 n = n := by simp [qNat]
theorem qNat_pos {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 < qNat q (n + 1) := by
  have hnn : 0 ≤ qNat q n := Finset.sum_nonneg fun k _ ↦ pow_nonneg hq k; rw [qNat_succ']; nlinarith

/-- Closed-form relation between `Polynomial.Chebyshev.S ℝ n` at `ρ + ρ⁻¹` and `qNat`. -/
theorem chebyshev_S_eval_add_inv {ρ : ℝ} (hρ : ρ ≠ 0) (n : ℕ) :
    (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) = ρ⁻¹ ^ n * qNat (ρ ^ 2) (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X, pow_one, qNat_succ, qNat_one]
    field_simp [hρ]; ring
  | more n ih0 ih1 =>
    have hs := congrArg (fun p : Polynomial ℝ ↦ p.eval (ρ + ρ⁻¹))
      (Polynomial.Chebyshev.S_add_two ℝ (n : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hs
    rw [show ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) by omega,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega] at hs
    rw [hs, ih1, ih0, show n + 2 = n + 1 + 1 by rfl, qNat_succ (n := n + 1 + 1),
      qNat_succ (n := n + 1), pow_succ ρ⁻¹ (n + 1), pow_succ ρ⁻¹ n]; field_simp [hρ]; ring
private lemma sub_inv_ne_zero {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ^ 2 ≠ 1) : ρ - ρ⁻¹ ≠ 0 :=
  fun h ↦ hρ1 (by have h2 : ρ * (ρ - ρ⁻¹) = ρ ^ 2 - 1 := by field_simp [hρ0]
                  rw [h, mul_zero] at h2; linarith)

/-- Closed-form ratio formula `(ρ^{n+1} - ρ^{-(n+1)}) / (ρ - ρ⁻¹)` when `ρ ≠ 0` and `ρ^2 ≠ 1`. -/
theorem chebyshev_S_eval_add_inv_of_ne_one {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ^ 2 ≠ 1) (n : ℕ) :
    (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) =
      (ρ ^ (n + 1) - ρ⁻¹ ^ (n + 1)) / (ρ - ρ⁻¹) := by
  rw [chebyshev_S_eval_add_inv hρ0, eq_div_iff (sub_inv_ne_zero hρ0 hρ1)]
  have hgeom : (ρ ^ 2 - 1) * qNat (ρ ^ 2) (n + 1) = (ρ ^ 2) ^ (n + 1) - 1 := by
    rw [qNat_def]; simpa [mul_comm] using mul_geom_sum (ρ ^ 2) (n + 1)
  have hpow : ρ⁻¹ ^ n = ρ * ρ⁻¹ ^ (n + 1) := by
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hρ0, one_mul]
  calc ρ⁻¹ ^ n * qNat (ρ ^ 2) (n + 1) * (ρ - ρ⁻¹)
      = ρ⁻¹ ^ (n + 1) * ((ρ ^ 2 - 1) * qNat (ρ ^ 2) (n + 1)) := by nth_rw 1 [hpow]; field_simp [hρ0]
    _ = ρ⁻¹ ^ (n + 1) * ((ρ ^ 2) ^ (n + 1) - 1) := by rw [hgeom]
    _ = ρ ^ (n + 1) - ρ⁻¹ ^ (n + 1) := by
        rw [show (ρ ^ 2) ^ (n + 1) = ρ ^ (n + 1) * ρ ^ (n + 1) by ring, mul_sub, mul_one,
          ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ0, one_pow, one_mul]

/-- Transition probabilities `Q_{n,m}^{(ρ)}` of the limit `q`-Bessel Markov chain on `ℕ`. -/
def motzkinQWeight (σ ρ : ℝ) (n m : ℕ) : ℝ :=
  (1 / (ρ ^ 2 + 1 + ρ * σ)) * (qNat (ρ ^ 2) (m + 1) / qNat (ρ ^ 2) (n + 1)) *
    ((if m = n + 1 then 1 else 0) + (if m = n then ρ * σ else 0) + (if m + 1 = n then ρ ^ 2 else 0))
theorem motzkinQWeight_def (σ ρ : ℝ) (n m : ℕ) : motzkinQWeight σ ρ n m =
    (1 / (ρ ^ 2 + 1 + ρ * σ)) * (qNat (ρ ^ 2) (m + 1) / qNat (ρ ^ 2) (n + 1)) *
      ((if m = n + 1 then 1 else 0) + (if m = n then ρ * σ else 0) +
        (if m + 1 = n then ρ ^ 2 else 0)) := rfl

/-- Transition probabilities `P_{n,m}` of the discrete 3-dimensional Bessel Markov chain on `ℕ`. -/
def motzkinPWeight (σ : ℝ) (n m : ℕ) : ℝ :=
  if m = n + 1 then (1 / (2 + σ)) * (((n : ℝ) + 2) / ((n : ℝ) + 1))
  else if m = n then σ / (2 + σ)
  else if m + 1 = n then (1 / (2 + σ)) * ((n : ℝ) / ((n : ℝ) + 1)) else 0
theorem motzkinPWeight_def (σ : ℝ) (n m : ℕ) :
    motzkinPWeight σ n m = if m = n + 1 then (1 / (2 + σ)) * (((n : ℝ) + 2) / ((n : ℝ) + 1))
      else if m = n then σ / (2 + σ)
      else if m + 1 = n then (1 / (2 + σ)) * ((n : ℝ) / ((n : ℝ) + 1)) else 0 := rfl
/-- At `ρ = 1`, `motzkinQWeight` specializes to the Bessel transition weight `motzkinPWeight`. -/
theorem motzkinQWeight_one_eq_motzkinPWeight (σ : ℝ) (n m : ℕ) :
    motzkinQWeight σ 1 n m = motzkinPWeight σ n m := by
  rw [motzkinQWeight_def, motzkinPWeight_def]
  simp only [one_pow, one_mul, qNat_one_left, Nat.cast_add, Nat.cast_one]
  by_cases h1 : m = n + 1
  · subst h1; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [↓reduceIte, show n + 1 ≠ n by omega, show n + 1 + 1 ≠ n by omega, add_zero, mul_one]
    push_cast; field_simp [hne]; ring
  · by_cases h2 : m = n
    · subst h2; have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      simp only [h1, ↓reduceIte, show m + 1 ≠ m by omega, zero_add, add_zero, div_self hne, mul_one]
      ring
    · by_cases h3 : m + 1 = n
      · subst h3; have hne : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
        simp only [h1, h2, ↓reduceIte, zero_add, add_zero, mul_one]; push_cast; field_simp [hne]
        ring
      · simp only [h1, h2, h3, ↓reduceIte, add_zero, mul_zero]

/-- Piecewise formula for `motzkinQWeight` when `ρ ≠ 0` and `ρ^2 ≠ 1`. -/
theorem motzkinQWeight_eq_piecewise {σ ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ^ 2 ≠ 1) (n m : ℕ) :
    motzkinQWeight σ ρ n m = if m = n + 1 then
        (1 / (ρ + ρ⁻¹ + σ)) * ((ρ ^ (n + 2) - ρ⁻¹ ^ (n + 2)) / (ρ ^ (n + 1) - ρ⁻¹ ^ (n + 1)))
      else if m = n then σ / (ρ + ρ⁻¹ + σ)
      else if m + 1 = n then
        (1 / (ρ + ρ⁻¹ + σ)) * ((ρ ^ n - ρ⁻¹ ^ n) / (ρ ^ (n + 1) - ρ⁻¹ ^ (n + 1))) else 0 := by
  have hq : ∀ k : ℕ, qNat (ρ ^ 2) (k + 1) =
      ρ ^ k * ((ρ ^ (k + 1) - ρ⁻¹ ^ (k + 1)) / (ρ - ρ⁻¹)) := fun k ↦ by
    have h := (chebyshev_S_eval_add_inv hρ0 k).symm.trans
      (chebyshev_S_eval_add_inv_of_ne_one hρ0 hρ1 k)
    rw [← h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ0, one_pow, one_mul]
  have hdiff := sub_inv_ne_zero hρ0 hρ1
  have hden : ρ ^ (n + 1) - ρ⁻¹ ^ (n + 1) ≠ 0 := fun h ↦ hρ1 (by
    have h1 : (ρ ^ 2) ^ (n + 1) = 1 := by
      calc (ρ ^ 2) ^ (n + 1) = (ρ ^ (n + 1) - ρ⁻¹ ^ (n + 1)) * ρ ^ (n + 1) +
          (ρ⁻¹ * ρ) ^ (n + 1) := by rw [mul_pow]; ring
        _ = 1 := by rw [h, zero_mul, zero_add, inv_mul_cancel₀ hρ0, one_pow]
    exact (pow_eq_one_iff_of_nonneg (sq_nonneg ρ) (Nat.succ_ne_zero n)).mp h1)
  have hden2 : ρ ^ 2 + 1 + ρ * σ = ρ * (ρ + ρ⁻¹ + σ) := by field_simp [hρ0]
  rw [motzkinQWeight_def]; by_cases h1 : m = n + 1
  · subst h1; simp only [↓reduceIte, show n + 1 ≠ n by omega, show n + 1 + 1 ≠ n by omega,
      add_zero, mul_one, hq (n + 1), hq n, hden2]; rw [pow_succ ρ n]; field_simp [hρ0, hdiff, hden]
  · by_cases h2 : m = n
    · subst h2; have hq_ne : qNat (ρ ^ 2) (m + 1) ≠ 0 := (qNat_pos (sq_nonneg ρ) m).ne'
      simp only [h1, ↓reduceIte, show m + 1 ≠ m by omega, zero_add, add_zero, div_self hq_ne,
        mul_one, hden2]; field_simp [hρ0]
    · by_cases h3 : m + 1 = n
      · subst h3; simp only [h1, h2, ↓reduceIte, zero_add, hq m, hq (m + 1), hden2]
        rw [pow_succ ρ m]; field_simp [hρ0, hdiff, hden]
      · simp [h1, h2, h3]

/-- Nonnegativity of `motzkinQWeight` for `0 ≤ σ` and `0 ≤ ρ`. -/
theorem motzkinQWeight_nonneg {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (n m : ℕ) :
    0 ≤ motzkinQWeight σ ρ n m := by
  rw [motzkinQWeight_def]
  have hqn := qNat_pos (sq_nonneg ρ) n; have hqm := qNat_pos (sq_nonneg ρ) m; positivity

/-- Transition weights `motzkinQWeight σ ρ n` sum to `1` for `0 ≤ σ` and `0 ≤ ρ`. -/
theorem hasSum_motzkinQWeight_one {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (n : ℕ) :
    HasSum (motzkinQWeight σ ρ n) 1 := by
  have hsupp : ∀ m ∉ ({n - 1, n, n + 1} : Finset ℕ), motzkinQWeight σ ρ n m = 0 := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [motzkinQWeight_def]; simp [hm.2.2, hm.2.1, show m + 1 ≠ n from fun h ↦ hm.1 (by omega)]
  have hts : ∑' m, motzkinQWeight σ ρ n m = 1 := by
    rw [tsum_eq_sum hsupp]; have hden : ρ ^ 2 + 1 + ρ * σ ≠ 0 := by positivity
    have hqn : qNat (ρ ^ 2) (n + 1) ≠ 0 := (qNat_pos (sq_nonneg ρ) n).ne'
    cases n with
    | zero =>
      rw [show ({0 - 1, 0, 0 + 1} : Finset ℕ) = {0, 1} by ext x; simp,
        Finset.sum_pair (by omega), motzkinQWeight_def, motzkinQWeight_def]
      simp [qNat_succ]; field_simp [hden]; ring
    | succ n' =>
      rw [show ({n' + 1 - 1, n' + 1, n' + 1 + 1} : Finset ℕ) =
          insert n' (insert (n' + 1) {n' + 2}) by ext x; simp,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [motzkinQWeight_def, show n' ≠ n' + 2 by omega, show n' ≠ n' + 1 by omega,
        ↓reduceIte, show n' + 1 ≠ n' + 2 by omega, show n' + 1 + 1 ≠ n' + 1 by omega,
        show n' + 2 + 1 ≠ n' + 1 by omega, zero_add, add_zero]
      have hr1 := qNat_succ' (ρ ^ 2) (n' + 2); have hr0 := qNat_succ' (ρ ^ 2) (n' + 1)
      field_simp [hden, hqn]; linarith
  exact hts ▸ (summable_of_ne_finset_zero hsupp).hasSum

/-- Markov transition kernel `Q^{(ρ)}` on `ℕ` for the limit `q`-Bessel chain. -/
def motzkinQKernel (σ ρ : ℝ) : Kernel ℕ ℕ := Kernel.ofPMF fun n ↦ by
    classical
    exact if h : 0 ≤ σ ∧ 0 ≤ ρ then
      (⟨fun m ↦ ENNReal.ofReal (motzkinQWeight σ ρ n m), CompleteLattice.summable.hasSum_iff.mpr (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (motzkinQWeight_nonneg h.1 h.2 n)
          (hasSum_motzkinQWeight_one h.1 h.2 n).summable,
          (hasSum_motzkinQWeight_one h.1 h.2 n).tsum_eq, ENNReal.ofReal_one])⟩ : PMF ℕ)
    else PMF.pure n
instance instIsMarkovKernelMotzkinQKernel (σ ρ : ℝ) : IsMarkovKernel (motzkinQKernel σ ρ) := by
  dsimp [motzkinQKernel]; infer_instance
theorem motzkinQKernel_apply_singleton {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (n m : ℕ) :
    motzkinQKernel σ ρ n {m} = ENNReal.ofReal (motzkinQWeight σ ρ n m) := by
  classical
  rw [motzkinQKernel, Kernel.ofPMF_apply_singleton]
  exact DFunLike.congr_fun (dite_eq_left ⟨hσ, hρ⟩) m
theorem motzkinQKernel_real_singleton {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (n m : ℕ) :
    (motzkinQKernel σ ρ n).real {m} = motzkinQWeight σ ρ n m := by
  rw [measureReal_def, motzkinQKernel_apply_singleton hσ hρ n m,
    ENNReal.toReal_ofReal (motzkinQWeight_nonneg hσ hρ n m)]

/-- Markov transition kernel `P = Q^{(1)}` on `ℕ` for the discrete 3-dimensional Bessel chain. -/
def motzkinPKernel (σ : ℝ) : Kernel ℕ ℕ := motzkinQKernel σ 1
theorem motzkinPKernel_def (σ : ℝ) : motzkinPKernel σ = motzkinQKernel σ 1 := rfl
instance instIsMarkovKernelMotzkinPKernel (σ : ℝ) : IsMarkovKernel (motzkinPKernel σ) := by
  rw [motzkinPKernel_def]; infer_instance
theorem motzkinPKernel_apply_singleton {σ : ℝ} (hσ : 0 ≤ σ) (n m : ℕ) :
    motzkinPKernel σ n {m} = ENNReal.ofReal (motzkinPWeight σ n m) := by
  rw [motzkinPKernel_def, motzkinQKernel_apply_singleton hσ zero_le_one,
    motzkinQWeight_one_eq_motzkinPWeight]
theorem motzkinPKernel_real_singleton {σ : ℝ} (hσ : 0 ≤ σ) (n m : ℕ) :
    (motzkinPKernel σ n).real {m} = motzkinPWeight σ n m := by
  rw [motzkinPKernel_def, motzkinQKernel_real_singleton hσ zero_le_one,
    motzkinQWeight_one_eq_motzkinPWeight]

/-- Normalizing constant `C_{α,ρ} = ∑' n, α_n u_n(ρ + ρ⁻¹)` for the initial law of `Z_0`. -/
def motzkinInitAlphaRhoNormConst (α : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, α n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹)
theorem motzkinInitAlphaRhoNormConst_def (α : ℕ → ℝ) (ρ : ℝ) : motzkinInitAlphaRhoNormConst α ρ =
    ∑' n : ℕ, α n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) := rfl
theorem motzkinInitAlphaRhoNormConst_one (α : ℕ → ℝ) :
    motzkinInitAlphaRhoNormConst α 1 = ∑' n : ℕ, α n * ((n : ℝ) + 1) := by
  rw [motzkinInitAlphaRhoNormConst_def]; congr 1 with n; norm_num

/-- Summability of the initial normalizing series under `1 ≤ ρ` and finite `ρ`-weighted moment. -/
theorem summable_motzkinInitAlphaRhoNormConst {α : ℕ → ℝ} {ρ : ℝ}
    (hα : ∀ n, 0 ≤ α n) (hρ : 1 ≤ ρ) (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ ^ n)) :
    Summable (fun n : ℕ ↦ α n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹)) := by
  have hρpos : 0 < ρ := by linarith
  have hS_nn : ∀ n : ℕ, 0 ≤ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) := fun n ↦ by
    rw [chebyshev_S_eval_add_inv hρpos.ne']
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hρpos.le) n) (qNat_pos (sq_nonneg ρ) n).le
  have hbd : ∃ C ≥ 0, ∀ n ≥ 1,
      α n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) ≤ C * ((n : ℝ) * α n * ρ ^ n) := by
    rcases eq_or_lt_of_le hρ with rfl | hgt
    · exact ⟨2, by norm_num, fun n hn ↦ by
        have : (1 : ℝ) ≤ n := (by exact_mod_cast hn); norm_num; nlinarith [hα n]⟩
    · have hdiff : 0 < ρ - ρ⁻¹ := by have := inv_lt_one_of_one_lt₀ hgt; linarith
      refine ⟨ρ / (ρ - ρ⁻¹), div_nonneg hρpos.le hdiff.le, fun n hn ↦ ?_⟩
      have hSq : (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) ≤ (ρ / (ρ - ρ⁻¹)) * ρ ^ n := by
        rw [chebyshev_S_eval_add_inv_of_ne_one hρpos.ne' (by nlinarith)]
        have : 0 ≤ ρ⁻¹ ^ (n + 1) := by positivity
        calc (ρ ^ (n + 1) - ρ⁻¹ ^ (n + 1)) / (ρ - ρ⁻¹) ≤ ρ ^ (n + 1) / (ρ - ρ⁻¹) := by
              gcongr; linarith
          _ = (ρ / (ρ - ρ⁻¹)) * ρ ^ n := by rw [pow_succ']; ring
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnn : 0 ≤ (ρ / (ρ - ρ⁻¹)) * α n * ρ ^ n := by positivity [hα n]
      nlinarith [mul_le_mul_of_nonneg_left hSq (hα n)]
  rcases hbd with ⟨C, _, hC⟩; rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hα (n + 1)) (hS_nn (n + 1)))
    (fun n ↦ hC (n + 1) (Nat.le_add_left 1 n)) (((summable_nat_add_iff 1).mpr hs).mul_left C)

/-- Strict positivity of `motzkinInitAlphaRhoNormConst` when `α` is nonnegative and nontrivial. -/
theorem motzkinInitAlphaRhoNormConst_pos {α : ℕ → ℝ} {ρ : ℝ}
    (hα : ∀ n, 0 ≤ α n) (hm₀ : ∃ m₀, 0 < α m₀) (hρ : 0 < ρ)
    (hs : Summable (fun n : ℕ ↦ α n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹))) :
    0 < motzkinInitAlphaRhoNormConst α ρ := by
  rcases hm₀ with ⟨m₀, hαm₀⟩
  have hS_pos : ∀ n : ℕ, 0 < (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) := fun n ↦ by
    rw [chebyshev_S_eval_add_inv hρ.ne']
    exact mul_pos (pow_pos (inv_pos.mpr hρ) n) (qNat_pos (sq_nonneg ρ) n)
  rw [motzkinInitAlphaRhoNormConst_def]
  exact lt_of_lt_of_le (mul_pos hαm₀ (hS_pos m₀))
    (Summable.le_tsum hs m₀ fun n _ ↦ mul_nonneg (hα n) (hS_pos n).le)

/-- Initial law of the limit left boundary chain (`Z_0` under `Q^{(ρ)}`). -/
def motzkinInitAlphaRhoPMF (α : ℕ → ℝ) (ρ : ℝ) : PMF ℕ := by
  classical
  exact if h : (∀ n, 0 ≤ α n) ∧ (∃ m, 0 < α m) ∧ 0 < ρ ∧
      Summable (fun n : ℕ ↦ α n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹))
  then
    let C := motzkinInitAlphaRhoNormConst α ρ
    have hC : 0 < C := motzkinInitAlphaRhoNormConst_pos h.1 h.2.1 h.2.2.1 h.2.2.2
    (⟨fun n ↦ ENNReal.ofReal (α n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) / C),
      CompleteLattice.summable.hasSum_iff.mpr (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
            rw [chebyshev_S_eval_add_inv h.2.2.1.ne']
            exact div_nonneg (mul_nonneg (h.1 n) (mul_nonneg (pow_nonneg (inv_nonneg.mpr
              h.2.2.1.le) n) (qNat_pos (sq_nonneg ρ) n).le)) hC.le) (h.2.2.2.div_const C),
          tsum_div_const, ← motzkinInitAlphaRhoNormConst_def, div_self hC.ne',
          ENNReal.ofReal_one])⟩ : PMF ℕ)
  else PMF.pure 0
theorem motzkinInitAlphaRhoPMF_apply {α : ℕ → ℝ} {ρ : ℝ}
    (hα : ∀ n, 0 ≤ α n) (hm : ∃ m, 0 < α m) (hρ : 1 ≤ ρ)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ ^ n)) (n : ℕ) :
    motzkinInitAlphaRhoPMF α ρ n =
      ENNReal.ofReal (α n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (ρ + ρ⁻¹) /
        motzkinInitAlphaRhoNormConst α ρ) := by
  classical
  rw [motzkinInitAlphaRhoPMF]
  exact DFunLike.congr_fun
    (dite_eq_left ⟨hα, hm, by linarith, summable_motzkinInitAlphaRhoNormConst hα hρ hs⟩) n

/-- Initial law of the limit discrete 3-dimensional Bessel chain `X_0` (`ρ = 1`). -/
def motzkinInitAlphaPMF (α : ℕ → ℝ) : PMF ℕ := motzkinInitAlphaRhoPMF α 1
theorem motzkinInitAlphaPMF_def (α : ℕ → ℝ) :
    motzkinInitAlphaPMF α = motzkinInitAlphaRhoPMF α 1 := rfl
theorem motzkinInitAlphaPMF_apply {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hm : ∃ m, 0 < α m)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n)) (n : ℕ) : motzkinInitAlphaPMF α n =
      ENNReal.ofReal (α n * ((n : ℝ) + 1) / motzkinInitAlphaRhoNormConst α 1) := by
  have hs' : Summable (fun n : ℕ ↦ (n : ℝ) * α n * (1 : ℝ) ^ n) := by simpa using hs
  rw [motzkinInitAlphaPMF_def, motzkinInitAlphaRhoPMF_apply hα hm le_rfl hs' n]; norm_num

/-- Path law of the limit discrete 3-dimensional Bessel Markov chain. -/
def motzkinBesselChainLaw (σ : ℝ) (α : ℕ → ℝ) : Measure (ℕ → ℕ) :=
  TauCeti.Probability.markovChainLaw (motzkinInitAlphaPMF α).toMeasure (motzkinPKernel σ)
theorem motzkinBesselChainLaw_def (σ : ℝ) (α : ℕ → ℝ) : motzkinBesselChainLaw σ α =
    TauCeti.Probability.markovChainLaw (motzkinInitAlphaPMF α).toMeasure (motzkinPKernel σ) := rfl
instance instIsProbabilityMeasureMotzkinBesselChainLaw (σ : ℝ) (α : ℕ → ℝ) :
    IsProbabilityMeasure (motzkinBesselChainLaw σ α) := inferInstanceAs (IsProbabilityMeasure
    (TauCeti.Probability.markovChainLaw (motzkinInitAlphaPMF α).toMeasure (motzkinPKernel σ)))

/-- Path law of the limit `q`-Bessel Markov chain with initial weights `α` and parameters `σ, ρ`. -/
def motzkinQChainLaw (σ ρ : ℝ) (α : ℕ → ℝ) : Measure (ℕ → ℕ) :=
  TauCeti.Probability.markovChainLaw (motzkinInitAlphaRhoPMF α ρ).toMeasure (motzkinQKernel σ ρ)
theorem motzkinQChainLaw_def (σ ρ : ℝ) (α : ℕ → ℝ) : motzkinQChainLaw σ ρ α =
    TauCeti.Probability.markovChainLaw (motzkinInitAlphaRhoPMF α ρ).toMeasure
      (motzkinQKernel σ ρ) := rfl
instance instIsProbabilityMeasureMotzkinQChainLaw (σ ρ : ℝ) (α : ℕ → ℝ) :
    IsProbabilityMeasure (motzkinQChainLaw σ ρ α) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw
    (motzkinInitAlphaRhoPMF α ρ).toMeasure (motzkinQKernel σ ρ)))
theorem motzkinQChainLaw_one_eq_motzkinBesselChainLaw (σ : ℝ) (α : ℕ → ℝ) :
    motzkinQChainLaw σ 1 α = motzkinBesselChainLaw σ α := rfl
private lemma hasSum_motzkinXiWeight_one {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 < ρ) :
    HasSum (fun ε : ℤ ↦ (if ε = 1 then ρ⁻¹ else if ε = 0 then σ else if ε = -1 then ρ else 0) /
        (ρ + ρ⁻¹ + σ)) 1 := by
  have hsupp : ∀ ε ∉ ({(-1 : ℤ), 0, 1} : Finset ℤ),
      (if ε = 1 then ρ⁻¹ else if ε = 0 then σ else if ε = -1 then ρ else 0) /
        (ρ + ρ⁻¹ + σ) = 0 := fun ε hε ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hε; simp [hε.1, hε.2.1, hε.2.2]
  have hts : ∑' ε : ℤ, (if ε = 1 then ρ⁻¹ else if ε = 0 then σ else if ε = -1 then ρ else 0) /
      (ρ + ρ⁻¹ + σ) = 1 := by
    rw [tsum_eq_sum hsupp]; have hden : ρ + ρ⁻¹ + σ ≠ 0 := by positivity
    simp; field_simp [hden]; ring
  exact hts ▸ (summable_of_ne_finset_zero hsupp).hasSum

/-- Single-step increment PMF on `ℤ` for `ξ_k` in the geometric right-boundary limit. -/
def motzkinXiPMF (σ ρ : ℝ) : PMF ℤ := by
  classical
  exact if h : 0 ≤ σ ∧ 0 < ρ then
    (⟨fun ε : ℤ ↦ ENNReal.ofReal
      ((if ε = 1 then ρ⁻¹ else if ε = 0 then σ else if ε = -1 then ρ else 0) / (ρ + ρ⁻¹ + σ)),
      CompleteLattice.summable.hasSum_iff.mpr (by
        have hden : 0 < ρ + ρ⁻¹ + σ := by have := h.1; have := h.2; positivity
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun ε ↦ by split_ifs <;> positivity [h.1, h.2.le])
            (hasSum_motzkinXiWeight_one h.1 h.2).summable,
          (hasSum_motzkinXiWeight_one h.1 h.2).tsum_eq, ENNReal.ofReal_one])⟩ : PMF ℤ)
  else PMF.pure 0
theorem motzkinXiPMF_apply {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 < ρ) (ε : ℤ) :
    motzkinXiPMF σ ρ ε = ENNReal.ofReal
      ((if ε = 1 then ρ⁻¹ else if ε = 0 then σ else if ε = -1 then ρ else 0) /
        (ρ + ρ⁻¹ + σ)) := by
  classical
  rw [motzkinXiPMF]; exact DFunLike.congr_fun (dite_eq_left ⟨hσ, hρ⟩) ε
@[simp] theorem motzkinXiPMF_apply_one {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 < ρ) :
    motzkinXiPMF σ ρ 1 = ENNReal.ofReal (ρ⁻¹ / (ρ + ρ⁻¹ + σ)) := by simp [motzkinXiPMF_apply hσ hρ]
@[simp] theorem motzkinXiPMF_apply_zero {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 < ρ) :
    motzkinXiPMF σ ρ 0 = ENNReal.ofReal (σ / (ρ + ρ⁻¹ + σ)) := by simp [motzkinXiPMF_apply hσ hρ]
@[simp] theorem motzkinXiPMF_apply_neg_one {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 < ρ) :
    motzkinXiPMF σ ρ (-1) = ENNReal.ofReal (ρ / (ρ + ρ⁻¹ + σ)) := by simp [motzkinXiPMF_apply hσ hρ]
theorem motzkinXiPMF_apply_of_notMem {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 < ρ) {ε : ℤ}
    (h1 : ε ≠ 1) (h0 : ε ≠ 0) (hm1 : ε ≠ -1) : motzkinXiPMF σ ρ ε = 0 := by
  simp [motzkinXiPMF_apply hσ hρ, h1, h0, hm1]

/-- Product probability measure on `ℕ+ → ℤ` of i.i.d. increments `{ξ_k}_{k ≥ 1}`. -/
def motzkinXiSeqLaw (σ ρ : ℝ) : Measure (ℕ+ → ℤ) :=
  Measure.infinitePi (fun _ ↦ (motzkinXiPMF σ ρ).toMeasure)
theorem motzkinXiSeqLaw_def (σ ρ : ℝ) :
    motzkinXiSeqLaw σ ρ = Measure.infinitePi (fun _ ↦ (motzkinXiPMF σ ρ).toMeasure) := rfl
instance instIsProbabilityMeasureMotzkinXiSeqLaw (σ ρ : ℝ) :
    IsProbabilityMeasure (motzkinXiSeqLaw σ ρ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ ↦ (motzkinXiPMF σ ρ).toMeasure)))

/-- Coordinate increments under `motzkinXiSeqLaw` are mutually independent. -/
theorem iIndepFun_motzkinXiSeqLaw (σ ρ : ℝ) :
    iIndepFun (fun (k : ℕ+) (ω : ℕ+ → ℤ) ↦ ω k) (motzkinXiSeqLaw σ ρ) :=
  iIndepFun_infinitePi (X := fun (_ : ℕ+) (x : ℤ) ↦ x) (fun _ ↦ measurable_id)
theorem motzkinXiSeqLaw_map_eval (σ ρ : ℝ) (k : ℕ+) :
    (motzkinXiSeqLaw σ ρ).map (fun ω ↦ ω k) = (motzkinXiPMF σ ρ).toMeasure :=
  Measure.infinitePi_map_eval _ k

/-! ### Tridiagonal operator `M_t` and finite-prefix path-splitting factorization -/

/-- Infinite tridiagonal operator `M_t` on `ℕ → ℝ` with subdiagonal `t⁻¹`, diagonal `σ`,
superdiagonal `t`. -/
def tridiagOp (σ t : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun v n := (if n = 0 then 0 else t⁻¹ * v (n - 1)) + σ * v n + t * v (n + 1)
  map_add' _ _ := by ext n; cases n <;> simp <;> ring
  map_smul' _ _ := by ext n; cases n <;> simp <;> ring
@[simp] theorem tridiagOp_apply (σ t : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    tridiagOp σ t v n = (if n = 0 then 0 else t⁻¹ * v (n - 1)) + σ * v n + t * v (n + 1) := rfl
theorem tridiagOp_apply_zero (σ t : ℝ) (v : ℕ → ℝ) :
    tridiagOp σ t v 0 = σ * v 0 + t * v 1 := by simp
theorem tridiagOp_apply_succ (σ t : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    tridiagOp σ t v (n + 1) = t⁻¹ * v n + σ * v (n + 1) + t * v (n + 2) := by simp

/-- Eigenrelation `M_1 U(x) = (x + σ) U(x)` for the Chebyshev polynomials `S_n(x)`. -/
theorem tridiagOp_chebyshev (σ x : ℝ) :
    tridiagOp σ 1 (fun n : ℕ ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x) =
      (x + σ) • fun n : ℕ ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x := by
  ext n; cases n with
  | zero => simp; ring
  | succ n =>
    simp only [tridiagOp_apply_succ, inv_one, one_mul, Pi.smul_apply, smul_eq_mul]
    have hrec := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
      (Polynomial.Chebyshev.S_add_two ℝ (n : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hrec
    rw [show ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) by omega,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega] at hrec; linarith

/-- Iterated Chebyshev eigenrelation `M_1^L U(x) = (x + σ)^L U(x)`. -/
theorem tridiagOp_iterate_chebyshev (σ x : ℝ) (L : ℕ) :
    (tridiagOp σ 1)^[L] (fun n : ℕ ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x) =
      (x + σ) ^ L • fun n : ℕ ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x := by
  induction L with | zero => simp | succ L ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, tridiagOp_chebyshev, smul_smul, pow_succ]

/-- Action of `M_t` on a geometric sequence `n ↦ ρ^n`, producing a single-entry defect at `0`. -/
theorem tridiagOp_geom {σ t ρ : ℝ} (ht : t ≠ 0) (hρ : ρ ≠ 0) :
    tridiagOp σ t (fun n ↦ ρ ^ n) =
      ((t * ρ)⁻¹ + σ + ρ * t) • (fun n ↦ ρ ^ n) - Pi.single 0 (t * ρ)⁻¹ := by
  ext n; cases n with | zero => simp; ring | succ n =>
    simp only [tridiagOp_apply_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne (Nat.succ_ne_zero n), sub_zero, pow_succ]; field_simp [ht, hρ]
private lemma tridiagOp_listFoldl_geom_sub_list (σ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ∀ ls : List ℝ, (∀ r ∈ ls, r ≠ 0) → ∃ R : ℕ → ℝ, (∀ m ≥ ls.length, R m = 0) ∧
        ls.foldl (fun w r ↦ tridiagOp σ r⁻¹ w) (fun n ↦ ρ ^ n) =
          (ls.map (fun r ↦ r / ρ + σ + ρ / r)).prod • (fun n ↦ ρ ^ n) - R := by
  intro ls hls; induction ls using List.reverseRecOn with
  | nil => exact ⟨0, fun _ _ ↦ rfl, by simp⟩
  | append_singleton ls r ih =>
    have hr : r ≠ 0 := hls r (List.mem_append_right ls (List.mem_singleton.mpr rfl))
    rcases ih (fun x hx ↦ hls x (List.mem_append_left _ hx)) with ⟨R, hRs, hRe⟩
    refine ⟨(ls.map (fun x ↦ x / ρ + σ + ρ / x)).prod • Pi.single (0 : ℕ) (r / ρ) +
        tridiagOp σ r⁻¹ R, fun m hm ↦ ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton] at hm; have hm0 : m ≠ 0 := by omega
      simp [hm0, hRs (m - 1) (by omega), hRs m (by omega), hRs (m + 1) (by omega)]
    · rw [List.foldl_concat, hRe, map_sub, map_smul, tridiagOp_geom (inv_ne_zero hr) hρ,
        List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, smul_sub,
        smul_smul, show (r⁻¹ * ρ)⁻¹ + σ + ρ * r⁻¹ = r / ρ + σ + ρ / r by field_simp [hr, hρ],
        show (r⁻¹ * ρ)⁻¹ = r / ρ by field_simp [hr, hρ]]; ext m; simp; ring

/-- Action of `M_{1/s_K} ⋯ M_{1/s_1}` on `n ↦ ρ^n`. -/
theorem tridiagOp_listFoldl_geom_sub (σ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    {K : ℕ} (s : Fin K → ℝ) (hs : ∀ j, s j ≠ 0) :
    ∃ R : ℕ → ℝ, (∀ m ≥ K, R m = 0) ∧
      (List.ofFn s).foldl (fun w r ↦ tridiagOp σ r⁻¹ w) (fun n ↦ ρ ^ n) =
        (∏ j : Fin K, (s j / ρ + σ + ρ / s j)) • (fun n ↦ ρ ^ n) - R := by
  rcases tridiagOp_listFoldl_geom_sub_list σ hρ (List.ofFn s) fun r hr ↦ by
      rcases List.mem_ofFn.mp hr with ⟨j, rfl⟩; exact hs j with ⟨R, hRs, hRe⟩
  exact ⟨R, fun m hm ↦ hRs m (by simpa [List.length_ofFn] using hm),
    by rw [hRe, List.map_ofFn, List.prod_ofFn]; rfl⟩

/-- Entrywise triangle inequality bound for `tridiagOp`. -/
theorem abs_tridiagOp_apply_le (σ t : ℝ) (v : ℕ → ℝ) (n : ℕ) : |(tridiagOp σ t v) n| ≤
    (if n = 0 then 0 else |t⁻¹| * |v (n - 1)|) + |σ| * |v n| + |t| * |v (n + 1)| := by
  rw [tridiagOp_apply]; refine (abs_add_three _ _ _).trans ?_
  gcongr <;> simp [abs_mul]; split_ifs <;> simp [abs_mul]

/-- One-step `(k + 1) * ρ^k` weighted growth bound for `tridiagOp`. -/
theorem abs_tridiagOp_le_of_le_mul_pow {σ t ρ C : ℝ} (hC : 0 ≤ C) (hρ : 1 ≤ ρ) {v : ℕ → ℝ}
    (hv : ∀ k, |v k| ≤ C * ((k : ℝ) + 1) * ρ ^ k) (n : ℕ) :
    |(tridiagOp σ t v) n| ≤ ((|t⁻¹| + |σ| + 2 * |t| * ρ) * C) * ((n : ℝ) + 1) * ρ ^ n := by
  have h1 : (if n = 0 then 0 else |t⁻¹| * |v (n - 1)|) ≤ |t⁻¹| * C * ((n : ℝ) + 1) * ρ ^ n := by
    split_ifs with hn
    · positivity
    · have hsub : ((n - 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        linarith
      have hle : |v (n - 1)| ≤ C * ((n : ℝ) + 1) * ρ ^ n :=
        (hv (n - 1)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hsub hC)
          (pow_le_pow_right₀ hρ (Nat.sub_le n 1)) (by positivity) (by positivity))
      exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans (le_of_eq (by ring))
  have h2 : |σ| * |v n| ≤ |σ| * C * ((n : ℝ) + 1) * ρ ^ n :=
    (mul_le_mul_of_nonneg_left (hv n) (abs_nonneg _)).trans (le_of_eq (by ring))
  have h3 : |t| * |v (n + 1)| ≤ (2 * |t| * ρ) * C * ((n : ℝ) + 1) * ρ ^ n := by
    have h2n : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
    have hle : |v (n + 1)| ≤ (2 * ρ) * (C * ((n : ℝ) + 1) * ρ ^ n) :=
      calc |v (n + 1)| ≤ C * (((n + 1 : ℕ) : ℝ) + 1) * ρ ^ (n + 1) := hv (n + 1)
        _ ≤ C * (2 * ((n : ℝ) + 1)) * (ρ ^ n * ρ) := by rw [pow_succ]; gcongr
        _ = (2 * ρ) * (C * ((n : ℝ) + 1) * ρ ^ n) := by ring
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans (le_of_eq (by ring))
  exact (abs_tridiagOp_apply_le σ t v n).trans (by linarith [add_le_add (add_le_add h1 h2) h3])

/-- Iterated growth bound for `List.foldr (fun t w ↦ tridiagOp σ t w)`. -/
theorem abs_listFoldr_tridiagOp_le {σ ρ C : ℝ} (hC : 0 ≤ C) (hρ : 1 ≤ ρ) {v : ℕ → ℝ}
    (hv : ∀ k, |v k| ≤ C * ((k : ℝ) + 1) * ρ ^ k) (ts : List ℝ) (n : ℕ) :
    |(ts.foldr (fun t w ↦ tridiagOp σ t w) v) n| ≤
      ((ts.map (fun t ↦ |t⁻¹| + |σ| + 2 * |t| * ρ)).prod * C) * ((n : ℝ) + 1) * ρ ^ n := by
  induction ts generalizing n with | nil => simpa using hv n | cons t ts ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    have hnn : 0 ≤ (ts.map (fun r ↦ |r⁻¹| + |σ| + 2 * |r| * ρ)).prod * C := mul_nonneg
      (List.prod_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; positivity) hC
    simpa [mul_assoc] using abs_tridiagOp_le_of_le_mul_pow (t := t) hnn hρ ih n

/-- Formal adjointness identity `∑' m, u m * (M_t v) m = ∑' n, (M_{1/t} u) n * v n`. -/
theorem tridiagOp_adjoint_tsum (σ t : ℝ) (u v : ℕ → ℝ)
    (h1 : Summable (fun n ↦ |u n| * |v (n + 1)|)) (h2 : Summable (fun n ↦ |u (n + 1)| * |v n|))
    (h0 : Summable (fun n ↦ |u n| * |v n|)) :
    ∑' m : ℕ, u m * tridiagOp σ t v m = ∑' n : ℕ, tridiagOp σ t⁻¹ u n * v n := by
  have hs0 := (Summable.of_abs (by simpa only [← abs_mul] using h0)).mul_left σ
  have hs1 := (Summable.of_abs (by simpa only [← abs_mul] using h1)).mul_left t
  have hs2 := (Summable.of_abs (by simpa only [← abs_mul] using h2)).mul_left t⁻¹
  have hs1s : Summable (fun n ↦ if n = 0 then 0 else t * (u (n - 1) * v n)) :=
    (summable_nat_add_iff 1).mp (by simpa using hs1)
  have hs2s : Summable (fun n ↦ if n = 0 then 0 else t⁻¹ * (u n * v (n - 1))) :=
    (summable_nat_add_iff 1).mp (by simpa using hs2)
  rw [show (fun m : ℕ ↦ u m * tridiagOp σ t v m) = fun m ↦ (if m = 0 then 0 else
        t⁻¹ * (u m * v (m - 1))) + σ * (u m * v m) + t * (u m * v (m + 1)) from
      funext fun m ↦ by cases m <;> simp <;> ring,
    show (fun n : ℕ ↦ tridiagOp σ t⁻¹ u n * v n) = fun n ↦ (if n = 0 then 0 else
        t * (u (n - 1) * v n)) + σ * (u n * v n) + t⁻¹ * (u (n + 1) * v n) from
      funext fun n ↦ by cases n <;> simp <;> ring, (hs2s.add hs0).tsum_add hs1, hs2s.tsum_add hs0,
    (hs1s.add hs0).tsum_add hs2, hs1s.tsum_add hs0, hs1s.tsum_eq_zero_add, hs2s.tsum_eq_zero_add]
  simp; ring
private def leftStepProd {L m n : ℕ} (K₁ : ℕ) (t : Fin K₁ → ℝ) (ω : MotzkinPath L m n) : ℝ :=
  ∏ j : Fin K₁, t j ^ ((ω.height ⟨min (j.1 + 1) L, Nat.lt_succ_of_le (min_le_right _ _)⟩ : ℤ) -
    (ω.height ⟨min j.1 L, Nat.lt_succ_of_le (min_le_right _ _)⟩ : ℤ))
private def rightStepProd {L m n : ℕ} (K₂ : ℕ) (s : Fin K₂ → ℝ) (ω : MotzkinPath L m n) : ℝ :=
  ∏ j : Fin K₂, s j ^ ((ω.height ⟨L - (j.1 + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : ℤ) -
    (ω.height ⟨L - j.1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : ℤ))
private def splitWeight (σ : ℝ) (L K₁ K₂ : ℕ) (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ) (m n : ℕ) : ℝ :=
  ∑ ω : MotzkinPath L m n,
    ω.weight (fun _ ↦ σ) (fun _ ↦ 1) * leftStepProd K₁ t ω * rightStepProd K₂ s ω
private lemma splitWeight_eq_zero_of_gt (σ : ℝ) (L K₁ K₂ : ℕ) (t : Fin K₁ → ℝ)
    (s : Fin K₂ → ℝ) {m n : ℕ} (hn : m + L < n) : splitWeight σ L K₁ K₂ t s m n = 0 := by
  have : IsEmpty (MotzkinPath L m n) := ⟨fun ω ↦ by have := natAbs_sub_le_length ω; omega⟩
  simp [splitWeight]
private lemma height_snoc_castSucc {L m k n : ℕ} (ω : MotzkinPath L m k) (step : MotzkinStep)
    (hs : step.nextHeight? k = some n) (i : Fin (L + 1)) :
    (ω.snoc step hs).height i.castSucc = ω.height i := by
  induction ω with
  | nil _ => rw [Fin.fin_one_eq_zero i]; rfl
  | cons _ _ _ ih => exact Fin.cases rfl (fun j ↦ ih hs j) i
private lemma summable_mul_of_zero_ge (W : ℕ → ℝ) (N : ℕ) (hW : ∀ n ≥ N, W n = 0)
    (v : ℕ → ℝ) : Summable (fun n : ℕ ↦ W n * v n) :=
  summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; rw [hW n hn, zero_mul]
private lemma tsum_split_right_step {σ : ℝ} (r : ℝ) (W : ℕ → ℝ)
    (hW : ∃ N, ∀ n ≥ N, W n = 0) (v : ℕ → ℝ) :
    (∑' n : ℕ, (match n with | 0 => 0 | n' + 1 => r⁻¹ * W n') * v n) +
      (∑' n : ℕ, (σ * W n) * v n) + (∑' n : ℕ, (r * W (n + 1)) * v n) =
    ∑' c : ℕ, W c * tridiagOp σ r⁻¹ v c := by
  rcases hW with ⟨N, hWN⟩
  have hu := summable_mul_of_zero_ge (fun n ↦ match n with | 0 => 0 | n' + 1 => r⁻¹ * W n')
    (N + 1) (fun n hn ↦ by cases n with | zero => rfl | succ n' => simp [hWN n' (by omega)]) v
  have hd := summable_mul_of_zero_ge (fun n ↦ r * W (n + 1)) N
    (fun n hn ↦ by simp [hWN (n + 1) (by omega)]) v
  have hds : Summable (fun c : ℕ ↦ W c * (if c = 0 then 0 else r * v (c - 1))) :=
    (summable_nat_add_iff 1).mp (by simpa [mul_assoc, mul_left_comm, mul_comm] using hd)
  have hr1 := summable_mul_of_zero_ge W N hWN (fun c ↦ r⁻¹ * v (c + 1))
  have hr2 := summable_mul_of_zero_ge W N hWN (fun c ↦ σ * v c)
  rw [show (∑' n, (match n with | 0 => 0 | n' + 1 => r⁻¹ * W n') * v n) =
      ∑' c, W c * (r⁻¹ * v (c + 1)) from by
      rw [hu.tsum_eq_zero_add]; simp only [zero_mul, zero_add]; exact tsum_congr fun _ ↦ by ring,
    show (∑' n, (σ * W n) * v n) = ∑' c, W c * (σ * v c) from tsum_congr fun _ ↦ by ring,
    show (∑' n, (r * W (n + 1)) * v n) = ∑' c, W c * (if c = 0 then 0 else r * v (c - 1)) from by
      rw [hds.tsum_eq_zero_add]
      simp only [↓reduceIte, mul_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        add_tsub_cancel_right, zero_add]
      exact tsum_congr fun _ ↦ by ring,
    ← hr1.tsum_add hr2, ← (hr1.add hr2).tsum_add hds]
  exact tsum_congr fun c ↦ by simp only [tridiagOp_apply, inv_inv]; ring
private lemma height_snoc_nat {L m k n : ℕ} (ω : MotzkinPath L m k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some n) {i : Fin (L + 2)} (b : ℕ) (hb : b ≤ L) (h : i.1 = b) :
    (ω.snoc s hs).height i = ω.height ⟨b, Nat.lt_succ_of_le hb⟩ := by
  rw [show i = (⟨b, Nat.lt_succ_of_le hb⟩ : Fin (L + 1)).castSucc from Fin.ext h,
    height_snoc_castSucc]
private lemma height_cons_nat {L m k n : ℕ} (s : MotzkinStep) (hs : s.nextHeight? m = some k)
    (tail : MotzkinPath L k n) {i : Fin (L + 2)} (b : ℕ) (hb : b ≤ L) (h : i.1 = b + 1) :
    (MotzkinPath.cons s hs tail).height i = tail.height ⟨b, Nat.lt_succ_of_le hb⟩ := by
  rw [show i = (⟨b, Nat.lt_succ_of_le hb⟩ : Fin (L + 1)).succ from Fin.ext h,
    MotzkinPath.height_cons_succ]
private lemma rightStepProd_snoc {L' K₂ m n c : ℕ} (s : Fin (K₂ + 1) → ℝ)
    (ω₀ : MotzkinPath L' m c) (step : MotzkinStep) (hs : step.nextHeight? c = some n) :
    rightStepProd (K₂ + 1) s (ω₀.snoc step hs) =
      s 0 ^ ((c : ℤ) - (n : ℤ)) * rightStepProd K₂ (s ∘ Fin.succ) ω₀ := by
  rw [rightStepProd, Fin.prod_univ_succ, rightStepProd]; simp only [Fin.val_zero, zero_add]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ ↦ ?_)
  · rw [height_snoc_nat ω₀ step hs L' le_rfl (by simp),
      show (⟨L' + 1 - 0, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (L' + 2)) =
        Fin.last (L' + 1) from Fin.ext (by simp),
      show (⟨L', Nat.lt_succ_of_le le_rfl⟩ : Fin (L' + 1)) = Fin.last L' from rfl,
      MotzkinPath.height_last, MotzkinPath.height_last]
  · rw [height_snoc_nat ω₀ step hs (L' - (j.1 + 1)) (Nat.sub_le _ _) (by simp [Fin.val_succ]),
      height_snoc_nat ω₀ step hs (L' - j.1) (Nat.sub_le _ _) (by simp [Fin.val_succ])]; rfl
private lemma leftStepProd_cons {L' K₁ m k n : ℕ} (t : Fin (K₁ + 1) → ℝ)
    (step : MotzkinStep) (hs : step.nextHeight? m = some k) (tail : MotzkinPath L' k n) :
    leftStepProd (K₁ + 1) t (.cons step hs tail) =
      t 0 ^ ((k : ℤ) - (m : ℤ)) * leftStepProd K₁ (t ∘ Fin.succ) tail := by
  rw [leftStepProd, Fin.prod_univ_succ, leftStepProd]; simp only [Fin.val_zero, zero_add]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ ↦ ?_)
  · rw [height_cons_nat step hs tail 0 (Nat.zero_le _) (by simp),
      show (⟨min 0 (L' + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (L' + 2)) = 0 from
        Fin.ext (by simp), show (⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin (L' + 1)) = 0 from
        rfl, MotzkinPath.height_zero, MotzkinPath.height_cons_zero]
  · rw [height_cons_nat step hs tail (min (j.1 + 1) L') (min_le_right _ _) (by simp [Fin.val_succ]),
      height_cons_nat step hs tail (min j.1 L') (min_le_right _ _) (by simp [Fin.val_succ])]; rfl
private lemma rightStepProd_cons {L' K₂ m k n : ℕ} (hK : K₂ ≤ L') (s : Fin K₂ → ℝ)
    (step : MotzkinStep) (hs : step.nextHeight? m = some k) (tail : MotzkinPath L' k n) :
    rightStepProd K₂ s (.cons step hs tail) = rightStepProd K₂ s tail :=
  Finset.prod_congr rfl fun j _ ↦ by
    have := j.2
    rw [height_cons_nat step hs tail (L' - (j.1 + 1)) (Nat.sub_le _ _) (by simp; omega),
      height_cons_nat step hs tail (L' - j.1) (Nat.sub_le _ _) (by simp; omega)]
private lemma sum_splitWeight_snoc (σ : ℝ) {L' K₂ m c n : ℕ} (s : Fin (K₂ + 1) → ℝ)
    (step : MotzkinStep) (hs : step.nextHeight? c = some n) (t : Fin 0 → ℝ)
    (f : MotzkinPath L' m c → MotzkinPath (L' + 1) m n) (hf : ∀ ω₀, f ω₀ = ω₀.snoc step hs) :
    (∑ ω₀, (f ω₀).weight (fun _ ↦ σ) (fun _ ↦ 1) *
        leftStepProd 0 t (f ω₀) * rightStepProd (K₂ + 1) s (f ω₀)) =
      (step.weight (fun _ ↦ σ) (fun _ ↦ 1) c * s 0 ^ ((c : ℤ) - (n : ℤ))) *
        splitWeight σ L' 0 K₂ t (s ∘ Fin.succ) m c := by
  rw [splitWeight, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
  simp only [hf ω₀, leftStepProd, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [MotzkinPath.weight_snoc, rightStepProd_snoc s ω₀ step hs]; ring
private lemma sum_splitWeight_cons (σ : ℝ) {L' K₁ K₂ m k n : ℕ} (hK : K₂ ≤ L')
    (t : Fin (K₁ + 1) → ℝ) (s : Fin K₂ → ℝ) (step : MotzkinStep) (hs : step.nextHeight? m = some k)
    (f : MotzkinPath L' k n → MotzkinPath (L' + 1) m n) (hf : ∀ tail, f tail = .cons step hs tail) :
    (∑ tail, (f tail).weight (fun _ ↦ σ) (fun _ ↦ 1) *
        leftStepProd (K₁ + 1) t (f tail) * rightStepProd K₂ s (f tail)) =
      (step.weight (fun _ ↦ σ) (fun _ ↦ 1) m * t 0 ^ ((k : ℤ) - (m : ℤ))) *
        splitWeight σ L' K₁ K₂ (t ∘ Fin.succ) s k n := by
  rw [splitWeight, Finset.mul_sum]; refine Finset.sum_congr rfl fun tail _ ↦ ?_
  rw [hf tail, MotzkinPath.weight_cons, leftStepProd_cons, rightStepProd_cons hK]; ring
private lemma splitWeight_step_right (σ : ℝ) (L' K₂ : ℕ) (t : Fin 0 → ℝ)
    (s : Fin (K₂ + 1) → ℝ) (m n : ℕ) : splitWeight σ (L' + 1) 0 (K₂ + 1) t s m n =
      (match n with | 0 => 0 | n' + 1 => (s 0)⁻¹ * splitWeight σ L' 0 K₂ t (s ∘ Fin.succ) m n') +
        σ * splitWeight σ L' 0 K₂ t (s ∘ Fin.succ) m n +
        s 0 * splitWeight σ L' 0 K₂ t (s ∘ Fin.succ) m (n + 1) := by
  rw [splitWeight]; cases n with
  | zero =>
    let _ : Fintype (Empty ⊕ MotzkinPath L' m 0 ⊕ MotzkinPath L' m 1) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccRight L' m 0).symm _ _ (fun _ ↦ rfl)]
    simp only [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]; refine congrArg₂ (· + ·) ?_ ?_
    · refine (sum_splitWeight_snoc σ s .level (c := 0) rfl t _ fun _ ↦ rfl).trans ?_; simp
    · refine (sum_splitWeight_snoc σ s .down (c := 1) rfl t _ fun _ ↦ rfl).trans ?_; simp
  | succ n' =>
    let _ : Fintype (MotzkinPath L' m n' ⊕ MotzkinPath L' m (n' + 1) ⊕
        MotzkinPath L' m (n' + 2)) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccRight L' m (n' + 1)).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine (sum_splitWeight_snoc σ s .up (c := n') rfl t _ fun _ ↦ rfl).trans ?_; simp
    · refine (sum_splitWeight_snoc σ s .level (c := n' + 1) rfl t _ fun _ ↦ rfl).trans ?_; simp
    · refine (sum_splitWeight_snoc σ s .down (c := n' + 2) rfl t _ fun _ ↦ rfl).trans ?_; simp
private lemma splitWeight_step_left (σ : ℝ) (K₁ L' K₂ : ℕ) (hK : K₂ ≤ L')
    (t : Fin (K₁ + 1) → ℝ) (s : Fin K₂ → ℝ) (m n : ℕ) : splitWeight σ (L' + 1) (K₁ + 1) K₂ t s m n =
      t 0 * splitWeight σ L' K₁ K₂ (t ∘ Fin.succ) s (m + 1) n +
        σ * splitWeight σ L' K₁ K₂ (t ∘ Fin.succ) s m n + (match m with
          | 0 => 0 | m' + 1 => (t 0)⁻¹ * splitWeight σ L' K₁ K₂ (t ∘ Fin.succ) s m' n) := by
  rw [splitWeight]; cases m with
  | zero =>
    let _ : Fintype (MotzkinPath L' 1 n ⊕ MotzkinPath L' 0 n ⊕ Empty) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccLeft L' 0 n).symm _ _ (fun _ ↦ rfl)]
    simp only [Fintype.sum_sum_type, Fintype.sum_empty, add_zero]; refine congrArg₂ (· + ·) ?_ ?_
    · refine (sum_splitWeight_cons σ hK t s .up (k := 1) rfl _ fun _ ↦ rfl).trans ?_; simp
    · refine (sum_splitWeight_cons σ hK t s .level (k := 0) rfl _ fun _ ↦ rfl).trans ?_; simp
  | succ m' =>
    let _ : Fintype (MotzkinPath L' (m' + 2) n ⊕ MotzkinPath L' (m' + 1) n ⊕ MotzkinPath L' m' n) :=
      inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccLeft L' (m' + 1) n).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine (sum_splitWeight_cons σ hK t s .up (k := m' + 2) rfl _ fun _ ↦ rfl).trans ?_; simp
    · refine (sum_splitWeight_cons σ hK t s .level (k := m' + 1) rfl _ fun _ ↦ rfl).trans ?_; simp
    · refine (sum_splitWeight_cons σ (m := m' + 1) hK t s .down (k := m') rfl _
        fun _ ↦ rfl).trans ?_; simp
private lemma motzkinSplitWeight_right_tsum (σ : ℝ) :
    ∀ (K₂ L : ℕ), K₂ ≤ L → ∀ (t : Fin 0 → ℝ) (s : Fin K₂ → ℝ) (v : ℕ → ℝ) (m : ℕ),
      ∑' n : ℕ, splitWeight σ L 0 K₂ t s m n * v n =
        ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₂) m b *
          ((List.ofFn s).foldl (fun w r ↦ tridiagOp σ r⁻¹ w) v b)
  | 0, L, _, _, _, v, m => by
    simp only [Nat.sub_zero, List.ofFn_zero, List.foldl_nil]
    exact tsum_congr fun _ ↦ by
      simp [splitWeight, leftStepProd, rightStepProd, motzkinWeightSum_def]
  | K₂ + 1, 0, hK, _, _, _, _ => by omega
  | K₂ + 1, L' + 1, hK, t, s, v, m => by
    let W := splitWeight σ L' 0 K₂ t (s ∘ Fin.succ) m
    have hz : ∀ n ≥ m + L' + 1, W n = 0 :=
      fun n hn ↦ splitWeight_eq_zero_of_gt σ L' 0 K₂ t _ (by omega)
    have hf1 := summable_mul_of_zero_ge (fun n ↦ match n with | 0 => 0 | n' + 1 => (s 0)⁻¹ * W n')
      (m + L' + 2) (fun n hn ↦ by cases n with | zero => rfl | succ n' => simp [hz n' (by omega)]) v
    have hf2 := summable_mul_of_zero_ge (fun n ↦ σ * W n) (m + L' + 1)
      (fun n hn ↦ by rw [hz n hn, mul_zero]) v
    have hf3 := summable_mul_of_zero_ge (fun n ↦ s 0 * W (n + 1)) (m + L' + 1)
      (fun n hn ↦ by rw [hz (n + 1) (by omega), mul_zero]) v
    simp_rw [splitWeight_step_right, add_mul]
    rw [(hf1.add hf2).tsum_add hf3, hf1.tsum_add hf2, tsum_split_right_step (s 0) W ⟨_, hz⟩ v,
      motzkinSplitWeight_right_tsum σ K₂ L' (Nat.le_of_succ_le_succ hK) t (s ∘ Fin.succ)
        (tridiagOp σ (s 0)⁻¹ v) m]
    simp only [List.ofFn_succ, List.foldl_cons, Nat.add_sub_add_right]; rfl
private lemma motzkinSplitWeight_both_tsum (σ : ℝ) :
    ∀ (K₁ L K₂ : ℕ), K₁ + K₂ ≤ L → ∀ (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ) (v : ℕ → ℝ) (m : ℕ),
      ∑' n : ℕ, splitWeight σ L K₁ K₂ t s m n * v n =
        ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
          (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
              ((List.ofFn s).foldl (fun w r ↦ tridiagOp σ r⁻¹ w) v b))) m
  | 0, L, K₂, hK, t, s, v, m => by
    simp only [Nat.sub_zero, List.ofFn_zero, List.foldr_nil]
    exact motzkinSplitWeight_right_tsum σ K₂ L (by omega) t s v m
  | K₁ + 1, 0, K₂, hK, _, _, _, _ => by omega
  | K₁ + 1, L' + 1, K₂, hK, t, s, v, m => by
    have hK' : K₁ + K₂ ≤ L' := by omega
    have hsum (k : ℕ) (r : ℝ) :
        Summable (fun n ↦ (r * splitWeight σ L' K₁ K₂ (t ∘ Fin.succ) s k n) * v n) :=
      summable_mul_of_zero_ge _ (k + L' + 1)
        (fun n hn ↦ by rw [splitWeight_eq_zero_of_gt σ L' K₁ K₂ _ s hn, mul_zero]) v
    have ih (k : ℕ) := motzkinSplitWeight_both_tsum σ K₁ L' K₂ hK' (t ∘ Fin.succ) s v k
    have hsub : L' + 1 - (K₁ + 1) - K₂ = L' - K₁ - K₂ := by omega
    simp_rw [splitWeight_step_left σ K₁ L' K₂ (by omega), add_mul]
    cases m with
    | zero =>
      simp only [zero_mul, add_zero]; rw [(hsum 1 (t 0)).tsum_add (hsum 0 σ)]
      simp_rw [mul_assoc, tsum_mul_left, ih 1, ih 0, hsub]
      simp only [List.ofFn_succ, List.foldr_cons, tridiagOp_apply_zero, Function.comp_def]; ring
    | succ m' =>
      rw [((hsum (m' + 2) (t 0)).add (hsum (m' + 1) σ)).tsum_add (hsum m' (t 0)⁻¹),
        (hsum (m' + 2) (t 0)).tsum_add (hsum (m' + 1) σ)]
      simp_rw [mul_assoc, tsum_mul_left, ih (m' + 2), ih (m' + 1), ih m', hsub]
      simp only [List.ofFn_succ, List.foldr_cons, tridiagOp_apply_succ, Function.comp_def]; ring
private lemma splitWeight_eq_of_le {L K₁ K₂ : ℕ} (hK : K₁ + K₂ ≤ L) (σ : ℝ)
    (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ) (m n : ℕ) :
    splitWeight σ L K₁ K₂ t s m n = ∑ ω : MotzkinPath L m n, ω.weight (fun _ ↦ σ) (fun _ ↦ 1) *
        (∏ j : Fin K₁, t j ^
          ((ω.height ⟨j.1 + 1, by omega⟩ : ℤ) - (ω.height ⟨j.1, by omega⟩ : ℤ))) *
        (∏ j : Fin K₂, s j ^
          ((ω.height ⟨L - (j.1 + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : ℤ) -
            (ω.height ⟨L - j.1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : ℤ))) :=
  Finset.sum_congr rfl fun _ _ ↦ by
    congr 2; exact Finset.prod_congr rfl fun j _ ↦ by
      have h1 : (⟨min (j.1 + 1) L, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (L + 1)) =
          ⟨j.1 + 1, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
      have h2 : (⟨min j.1 L, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (L + 1)) =
          ⟨j.1, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
      rw [h1, h2]

/-- Iterated path-splitting factorization (`\eqref{*}`): for `K₁ + K₂ ≤ L`, weighting the first
`K₁` steps by `t` and the last `K₂` reversed steps by `s` reduces the double series over `(m, n)`
to `(M_{t_1} ⋯ M_{t_{K₁}}) M_1^{L-K₁-K₂} (M_{1/s_{K₂}} ⋯ M_{1/s_1})`. -/
theorem motzkinSplitWeight_tsum_eq {L K₁ K₂ : ℕ} (hK : K₁ + K₂ ≤ L) (σ : ℝ)
    (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ) (u v : ℕ → ℝ) :
    ∑' (m : ℕ) (n : ℕ), u m * (∑ ω : MotzkinPath L m n, ω.weight (fun _ ↦ σ) (fun _ ↦ 1) *
          (∏ j : Fin K₁, t j ^
            ((ω.height ⟨j.1 + 1, by omega⟩ : ℤ) - (ω.height ⟨j.1, by omega⟩ : ℤ))) *
          (∏ j : Fin K₂, s j ^
            ((ω.height ⟨L - (j.1 + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : ℤ) -
              (ω.height ⟨L - j.1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : ℤ)))) * v n =
      ∑' m : ℕ, u m * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
        (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
            ((List.ofFn s).foldl (fun w r ↦ tridiagOp σ r⁻¹ w) v b))) m := by
  simp_rw [← splitWeight_eq_of_le hK]; refine tsum_congr fun m ↦ ?_
  rw [show (∑' n, u m * splitWeight σ L K₁ K₂ t s m n * v n) =
      u m * ∑' n, splitWeight σ L K₁ K₂ t s m n * v n by simp_rw [mul_assoc, tsum_mul_left],
    motzkinSplitWeight_both_tsum σ K₁ L K₂ hK t s v m]
private lemma weight_const_nonneg {σ : ℝ} (hσ : 0 ≤ σ) {L m n : ℕ} (ω : MotzkinPath L m n) :
    0 ≤ ω.weight (fun _ ↦ σ) (fun _ ↦ 1) := by
  rw [← motzkinPathWeight₃_const_eq]
  exact motzkinPathWeight₃_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ) (fun _ ↦ zero_le_one) ω
private lemma abs_zpow_step_le (r : ℝ) {k : ℤ} (hk : |k| ≤ 1) :
    |r ^ k| ≤ max 1 (max |r| |r⁻¹|) := by
  rcases abs_le.mp hk with ⟨_, _⟩; interval_cases k <;> simp [le_max_of_le_right]
private lemma abs_splitPath_le {L K₁ K₂ : ℕ} (hK : K₁ + K₂ ≤ L) {σ : ℝ} (hσ : 0 ≤ σ)
    (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ) {m n : ℕ} (ω : MotzkinPath L m n) :
    |ω.weight (fun _ ↦ σ) (fun _ ↦ 1) * leftStepProd K₁ t ω * rightStepProd K₂ s ω| ≤
      ((∏ j : Fin K₁, max 1 (max |t j| |(t j)⁻¹|)) *
        (∏ j : Fin K₂, max 1 (max |s j| |(s j)⁻¹|))) * ω.weight (fun _ ↦ σ) (fun _ ↦ 1) := by
  have hw := weight_const_nonneg hσ ω
  have ht : |leftStepProd K₁ t ω| ≤ ∏ j : Fin K₁, max 1 (max |t j| |(t j)⁻¹|) := by
    rw [leftStepProd, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
    have hi := abs_height_succ_sub_castSucc_le_one ω ⟨j.1, by omega⟩
    rw [show (⟨min (j.1 + 1) L, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (L + 1)) =
        (⟨j.1, by omega⟩ : Fin L).succ from Fin.ext (Nat.min_eq_left (by omega)),
      show (⟨min j.1 L, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (L + 1)) =
        (⟨j.1, by omega⟩ : Fin L).castSucc from Fin.ext (Nat.min_eq_left (by omega))]
    exact abs_zpow_step_le (t j) hi
  have hs : |rightStepProd K₂ s ω| ≤ ∏ j : Fin K₂, max 1 (max |s j| |(s j)⁻¹|) := by
    rw [rightStepProd, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
    have hi := abs_height_succ_sub_castSucc_le_one ω ⟨L - (j.1 + 1), by omega⟩
    rw [show (⟨L - (j.1 + 1), by omega⟩ : Fin L).succ =
        ⟨L - j.1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ from Fin.ext (by simp; omega),
      abs_sub_comm] at hi; exact abs_zpow_step_le (s j) hi
  rw [abs_mul, abs_mul, abs_of_nonneg hw]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ht hw) hs (abs_nonneg _)
    (mul_nonneg hw (Finset.prod_nonneg fun _ _ ↦ by positivity))).trans (le_of_eq (by ring))

/-- Product summability over `ℕ × ℕ` for the split-weight path functional. -/
theorem summable_motzkinSplitWeight {L K₁ K₂ : ℕ} (hK : K₁ + K₂ ≤ L) {σ ρ : ℝ}
    (hσ : 0 ≤ σ) (hρ : 0 < ρ) (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ) {u v : ℕ → ℝ}
    {C : ℝ} (hv : ∀ n, |v n| ≤ C * ρ ^ n) (hu : Summable (fun m ↦ |u m| * ρ ^ m)) :
    Summable (fun p : ℕ × ℕ ↦ u p.1 * (∑ ω : MotzkinPath L p.1 p.2,
        ω.weight (fun _ ↦ σ) (fun _ ↦ 1) * (∏ j : Fin K₁, t j ^
            ((ω.height ⟨j.1 + 1, by omega⟩ : ℤ) - (ω.height ⟨j.1, by omega⟩ : ℤ))) *
          (∏ j : Fin K₂, s j ^
            ((ω.height ⟨L - (j.1 + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : ℤ) -
              (ω.height ⟨L - j.1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : ℤ)))) * v p.2) := by
  simp_rw [← splitWeight_eq_of_le hK]
  let Mt := ∏ j : Fin K₁, max 1 (max |t j| |(t j)⁻¹|)
  let Ms := ∏ j : Fin K₂, max 1 (max |s j| |(s j)⁻¹|)
  have hMt : 0 ≤ Mt := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hMs : 0 ≤ Ms := Finset.prod_nonneg fun _ _ ↦ by positivity
  refine Summable.of_norm_bounded ((summable_motzkinNormConst_of_geom hσ hρ
    (fun m ↦ abs_nonneg (u m)) hu L).mul_left (Mt * Ms * C)) fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hsum : |splitWeight σ L K₁ K₂ t s p.1 p.2| ≤
      (Mt * Ms) * motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L p.1 p.2 := by
    rw [splitWeight, motzkinWeightSum_def, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun ω _ ↦ abs_splitPath_le hK hσ t s ω)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hsum (abs_nonneg (u p.1))) (hv p.2)
    (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hMt hMs)
      (motzkinWeightSum_const_nonneg hσ L p.1 p.2)))).trans (le_of_eq (by ring))

/-- Double-sum over `ℕ × ℕ` version of the path-splitting factorization `\eqref{*}`. -/
theorem motzkinSplitWeight_tsum_prod_eq {L K₁ K₂ : ℕ} (hK : K₁ + K₂ ≤ L) {σ ρ : ℝ}
    (hσ : 0 ≤ σ) (hρ : 0 < ρ) (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ) {u v : ℕ → ℝ}
    {C : ℝ} (hv : ∀ n, |v n| ≤ C * ρ ^ n) (hu : Summable (fun m ↦ |u m| * ρ ^ m)) :
    ∑' p : ℕ × ℕ, u p.1 * (∑ ω : MotzkinPath L p.1 p.2, ω.weight (fun _ ↦ σ) (fun _ ↦ 1) *
          (∏ j : Fin K₁, t j ^
            ((ω.height ⟨j.1 + 1, by omega⟩ : ℤ) - (ω.height ⟨j.1, by omega⟩ : ℤ))) *
          (∏ j : Fin K₂, s j ^
            ((ω.height ⟨L - (j.1 + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : ℤ) -
              (ω.height ⟨L - j.1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : ℤ)))) * v p.2 =
      ∑' m : ℕ, u m * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
        (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
            ((List.ofFn s).foldl (fun w r ↦ tridiagOp σ r⁻¹ w) v b))) m := by
  have hs := summable_motzkinSplitWeight hK hσ hρ t s hv hu
  have hrow : ∀ m : ℕ, Summable (fun n : ℕ ↦ u m * splitWeight σ L K₁ K₂ t s m n * v n) :=
    fun m ↦ summable_mul_of_zero_ge _ (m + L + 1)
      (fun n hn ↦ by rw [splitWeight_eq_zero_of_gt σ L K₁ K₂ t s hn, mul_zero]) v
  simp_rw [← splitWeight_eq_of_le hK] at hs ⊢; rw [hs.tsum_prod' hrow]
  simp_rw [splitWeight_eq_of_le hK]; exact motzkinSplitWeight_tsum_eq hK σ t s u v
private lemma splitPath_observable_eq {L K₁ K₂ : ℕ} (hK : K₁ + K₂ ≤ L)
    (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ) (γ : MotzkinPathSpace L) :
    (∏ j : Fin K₁, t j ^
        ((motzkinForwardPath L γ (j.1 + 1) : ℤ) - (motzkinForwardPath L γ j.1 : ℤ))) *
      (∏ j : Fin K₂, s j ^ motzkinReversedStep L γ ⟨j.1 + 1, Nat.succ_pos j.1⟩) =
      leftStepProd K₁ t γ.2.2 * rightStepProd K₂ s γ.2.2 := by
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_) (Finset.prod_congr rfl fun j _ ↦ ?_)
  · rw [motzkinForwardPath_of_le (by omega), motzkinForwardPath_of_le (by omega),
      show (⟨min (j.1 + 1) L, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (L + 1)) =
        ⟨j.1 + 1, by omega⟩ from Fin.ext (Nat.min_eq_left (by omega)),
      show (⟨min j.1 L, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (L + 1)) =
        ⟨j.1, by omega⟩ from Fin.ext (Nat.min_eq_left (by omega))]
  · let k : ℕ+ := ⟨j.1 + 1, Nat.succ_pos j.1⟩; have hk : (k : ℕ) = j.1 + 1 := rfl
    change s j ^ motzkinReversedStep L γ k = _
    rw [motzkinReversedStep_eq_of_le (by rw [hk]; omega), hk,
      motzkinForwardPath_of_le (Nat.sub_le _ _), motzkinForwardPath_of_le (by omega)]
    congr 2; congr 2; exact Fin.ext (by simp)
private lemma splitIntegrand_mul_eq {L K₁ K₂ : ℕ} (σ : ℝ) (α β : ℕ → ℝ) (z₀ z₁ : ℝ)
    (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ) {m n : ℕ} (ω : MotzkinPath L m n) :
    α m * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) ω * β n *
        (z₀ ^ m * (leftStepProd K₁ t ω * rightStepProd K₂ s ω) * z₁ ^ n) = (z₀ ^ m * α m) *
        (ω.weight (fun _ ↦ σ) (fun _ ↦ 1) * leftStepProd K₁ t ω * rightStepProd K₂ s ω) *
        (z₁ ^ n * β n) := by rw [motzkinPathWeight₃_const_eq]; ring
private lemma summable_splitIntegrand {L K₁ K₂ : ℕ} (hK : K₁ + K₂ ≤ L) {σ ρ : ℝ}
    (hσ : 0 ≤ σ) (hρ : 0 < ρ) {α β : ℕ → ℝ} {z₀ z₁ : ℝ} (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ)
    {C : ℝ} (hv : ∀ n, |z₁ ^ n * β n| ≤ C * ρ ^ n)
    (hu : Summable (fun m ↦ |z₀ ^ m * α m| * ρ ^ m)) :
    Summable (fun γ : MotzkinPathSpace L ↦
      α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) γ.2.2 * β γ.2.1 *
        (z₀ ^ γ.1 * (leftStepProd K₁ t γ.2.2 * rightStepProd K₂ s γ.2.2) * z₁ ^ γ.2.1)) := by
  have habs := summable_motzkinSplitWeight hK hσ hρ (fun j ↦ |t j|) (fun j ↦ |s j|)
    (u := fun m ↦ |z₀ ^ m * α m|) (v := fun n ↦ |z₁ ^ n * β n|)
    (fun n ↦ by rw [abs_abs]; exact hv n) (by simpa only [abs_abs] using hu)
  simp_rw [← splitWeight_eq_of_le hK] at habs
  refine Summable.of_abs ((summable_motzkinPathSpace_iff_of_nonneg fun _ ↦ abs_nonneg _).mpr
    (Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (fun p ↦ ?_) habs))
  have hsub : ∀ ω : MotzkinPath L p.1 p.2,
      |α p.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) ω * β p.2 *
          (z₀ ^ p.1 * (leftStepProd K₁ t ω * rightStepProd K₂ s ω) * z₁ ^ p.2)| =
        |z₀ ^ p.1 * α p.1| * (ω.weight (fun _ ↦ σ) (fun _ ↦ 1) *
          leftStepProd K₁ (fun j ↦ |t j|) ω * rightStepProd K₂ (fun j ↦ |s j|) ω) *
          |z₁ ^ p.2 * β p.2| := fun ω ↦ by
    rw [splitIntegrand_mul_eq]; simp only [leftStepProd, rightStepProd, abs_mul,
      abs_of_nonneg (weight_const_nonneg hσ ω), Finset.abs_prod, abs_zpow]
  simp_rw [hsub, ← Finset.sum_mul, ← Finset.mul_sum]; exact le_rfl

/-- Expectation of the finite-prefix PGF observable on `MotzkinPathSpace L` under constant-weight
`motzkinPathMeasure`, factored via `tridiagOp`. -/
theorem integral_motzkinPathMeasure_split_eq {L K₁ K₂ : ℕ} (hK : K₁ + K₂ ≤ L) {σ ρ : ℝ}
    (hσ : 0 ≤ σ) (hρ : 0 < ρ) {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hpos : 0 < motzkinConstNormConst α β σ L)
    (hs_norm : Summable (fun p : ℕ × ℕ ↦
      α p.1 * motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L p.1 p.2 * β p.2))
    (z₀ z₁ : ℝ) (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ)
    {C : ℝ} (hv : ∀ n, |z₁ ^ n * β n| ≤ C * ρ ^ n)
    (hu : Summable (fun m ↦ |z₀ ^ m * α m| * ρ ^ m)) :
    ∫ γ, z₀ ^ γ.1 * (∏ j : Fin K₁, t j ^
          ((motzkinForwardPath L γ (j.1 + 1) : ℤ) - (motzkinForwardPath L γ j.1 : ℤ))) *
        (∏ j : Fin K₂, s j ^ motzkinReversedStep L γ ⟨j.1 + 1, Nat.succ_pos j.1⟩) * z₁ ^ γ.2.1
      ∂(motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L) =
      (∑' m : ℕ, (z₀ ^ m * α m) * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
        (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
            ((List.ofFn s).foldl (fun w r ↦ tridiagOp σ r⁻¹ w) (fun n ↦ z₁ ^ n * β n) b))) m) /
        motzkinConstNormConst α β σ L := by
  have hnn (γ : MotzkinPathSpace L) :
      0 ≤ α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) γ.2.2 * β γ.2.1 :=
    mul_nonneg (mul_nonneg (hα γ.1) (motzkinPathWeight₃_nonneg (fun _ ↦ zero_le_one)
      (fun _ ↦ hσ) (fun _ ↦ zero_le_one) γ.2.2)) (hβ γ.2.1)
  have hs_w := summable_motzkinPathSpace_weight_of_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ)
    (fun _ ↦ zero_le_one) hα hβ (by simpa [motzkinWeightSum₃_const_eq] using hs_norm)
  have hs_f := summable_splitIntegrand hK hσ hρ t s hv hu
  have hobs (γ : MotzkinPathSpace L) : z₀ ^ γ.1 * (∏ j : Fin K₁, t j ^
          ((motzkinForwardPath L γ (j.1 + 1) : ℤ) - (motzkinForwardPath L γ j.1 : ℤ))) *
        (∏ j : Fin K₂, s j ^ motzkinReversedStep L γ ⟨j.1 + 1, Nat.succ_pos j.1⟩) * z₁ ^ γ.2.1 =
      z₀ ^ γ.1 * (leftStepProd K₁ t γ.2.2 * rightStepProd K₂ s γ.2.2) * z₁ ^ γ.2.1 := by
    rw [mul_assoc (z₀ ^ γ.1), splitPath_observable_eq hK t s γ, ← mul_assoc]
  simp_rw [hobs]; rw [motzkinPathMeasure_eq_sum hpos hs_w,
    integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top)]
  · simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (hnn _) hpos.le),
      div_mul_eq_mul_div, tsum_div_const, tsum_motzkinPathSpace_eq_tsum_prod hs_f]
    congr 1; have hm_eq := motzkinSplitWeight_tsum_prod_eq hK hσ hρ t s hv hu
    simp_rw [← splitWeight_eq_of_le hK] at hm_eq; rw [← hm_eq]
    refine tsum_congr fun p ↦ ?_
    simp_rw [splitIntegrand_mul_eq, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
  · refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      (fun γ ↦ ?_) (hs_f.abs.div_const (motzkinConstNormConst α β σ L))
    rw [ENNReal.toReal_ofReal (div_nonneg (hnn γ) hpos.le), Real.norm_eq_abs,
      div_mul_eq_mul_div, ← abs_of_nonneg (hnn γ), ← abs_mul, abs_of_nonneg (hnn γ)]

end Papers.arxiv_2304_00924
end
