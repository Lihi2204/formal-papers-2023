module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prayaag Venkat, "Efficient Algorithms for
   Certifying Lower Bounds on the Discrepancy of Random Matrices", lipics-itcs-2023-98, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.98. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# Core Definitions for Average-Case Discrepancy Certification

Core mathematical objects for `lipics-itcs-2023-98` ("Efficient Algorithms for Certifying Lower
Bounds on the Discrepancy of Random Matrices", LIPIcs ITCS 2023):

* Matrix discrepancy `disc(A) = min_{x ∈ {±1}^n} ‖Ax‖_∞` (Equation 1.1).
* Perfect partitions for the integer partitioning problem and their equivalence with discrepancy
  of the rescaled row vector.
* Entrywise `b`-bit truncations (fixed-point floor truncation and floating-point significant-bit
  truncation) and the abstract truncation interface used in Lemmas 9 and 10.
* Centrally symmetric polytopes `P_M = {x : ‖M x‖_∞ ≤ 1}`, the discrepancy polytope
  `S_δ = {x : ∀ i, |⟨A_i, x⟩| ≤ δ} ∩ [-1, 1]^n`, exact John's theorem via `TauCeti`, and the
  explicit Gram-matrix square-root transform satisfying `B(0, 1) ⊆ T(S_δ) ⊆ B(0, 2√n)` for
  `m ≤ n`.
-/

public section

namespace Papers.lipics_itcs_2023_98

open scoped BigOperators RealInnerProductSpace

/-! ### Discrepancy and Signings -/

/-- Convert a Boolean vector `s : Fin n → Bool` to a `{±1}^n` signing vector in `ℝ^n`. -/
def signing {n : ℕ} (s : Fin n → Bool) : Fin n → ℝ :=
  fun j ↦ if s j then (1 : ℝ) else -1

/-- Every entry of `signing s` has absolute value `1`. -/
@[simp]
theorem abs_signing {n : ℕ} (s : Fin n → Bool) (j : Fin n) :
    |signing s j| = 1 := by
  unfold signing
  cases s j <;> simp

/-- Every entry of `signing s` is either `1` or `-1`. -/
theorem signing_eq_one_or_neg_one {n : ℕ} (s : Fin n → Bool) (j : Fin n) :
    signing s j = 1 ∨ signing s j = -1 := by
  unfold signing
  cases s j <;> simp

/-- The `{±1}`-signing vector `signing s` has integer coordinates. -/
def signingInt {n : ℕ} (s : Fin n → Bool) : Fin n → ℤ :=
  fun j ↦ if s j then (1 : ℤ) else -1

/-- Casting `signingInt s` to `ℝ` yields `signing s`. -/
@[simp]
theorem intCast_signingInt {n : ℕ} (s : Fin n → Bool) (j : Fin n) :
    (signingInt s j : ℝ) = signing s j := by
  unfold signingInt signing
  cases s j <;> simp

/-- For `n > 0`, every signing vector `signing s` is nonzero. -/
theorem signing_ne_zero {n : ℕ} (hn : 0 < n) (s : Fin n → Bool) : signing s ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : Fin n → ℝ ↦ |f ⟨0, hn⟩|) h
  simp only [abs_signing, Pi.zero_apply, abs_zero] at h0
  norm_num at h0

/-- The discrepancy of a matrix `A ∈ ℝ^{m × n}` (Equation 1.1):
`disc(A) = min_{x ∈ {±1}^n} ‖A x‖_∞`. -/
def matrixDiscrepancy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s : Fin n → Bool ↦ ‖A.mulVec (signing s)‖)

/-- The discrepancy of any matrix is nonnegative. -/
theorem matrixDiscrepancy_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixDiscrepancy A := by
  unfold matrixDiscrepancy
  exact (Finset.le_inf'_iff _ _).2 fun s _ ↦ norm_nonneg _

/-- For every signing `s`, `matrixDiscrepancy A ≤ ‖A *ᵥ signing s‖`. -/
theorem matrixDiscrepancy_le_norm_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : Fin n → Bool) : matrixDiscrepancy A ≤ ‖A.mulVec (signing s)‖ :=
  Finset.inf'_le (f := fun s : Fin n → Bool ↦ ‖A.mulVec (signing s)‖) (Finset.mem_univ s)

/-- There exists a signing attaining `matrixDiscrepancy A`. -/
theorem exists_signing_norm_mulVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ s : Fin n → Bool, ‖A.mulVec (signing s)‖ = matrixDiscrepancy A := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun s : Fin n → Bool ↦ ‖A.mulVec (signing s)‖)
  exact ⟨s, hs.symm⟩

/-- Perturbation bound for discrepancy: if `|A i j - B i j| ≤ ε` for all `i, j`, then
`matrixDiscrepancy B - n * ε ≤ matrixDiscrepancy A`. -/
theorem matrixDiscrepancy_sub_le_of_entry_dist {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hAB : ∀ i j, |A i j - B i j| ≤ ε) :
    matrixDiscrepancy B - (n : ℝ) * ε ≤ matrixDiscrepancy A := by
  obtain ⟨s, hs⟩ := exists_signing_norm_mulVec_eq A
  have hB : matrixDiscrepancy B ≤ ‖B.mulVec (signing s)‖ :=
    matrixDiscrepancy_le_norm_mulVec B s
  have hdiff : ‖B.mulVec (signing s) - A.mulVec (signing s)‖ ≤ (n : ℝ) * ε := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Pi.sub_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      ← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin n, (B i j * signing s j - A i j * signing s j)‖
        ≤ ∑ j : Fin n, ‖B i j * signing s j - A i j * signing s j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, |A i j - B i j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_signing, mul_one, abs_sub_comm]
      _ ≤ ∑ _j : Fin n, ε := Finset.sum_le_sum fun j _ ↦ hAB i j
      _ = (n : ℝ) * ε := by simp
  have htri : ‖B.mulVec (signing s)‖ ≤ ‖A.mulVec (signing s)‖ +
      ‖B.mulVec (signing s) - A.mulVec (signing s)‖ := by
    have := norm_add_le (A.mulVec (signing s))
      (B.mulVec (signing s) - A.mulVec (signing s))
    simpa only [add_sub_cancel] using this
  linarith

/-! ### Perfect Partitions and Integer Partitioning -/

/-- A sequence of integers `a : Fin n → ℕ` admits a *perfect partition* if there is a subset
`S ⊆ Fin n` with `|∑_{i ∈ S} a_i - ∑_{i ∉ S} a_i| ≤ 1`. -/
def HasPerfectPartition {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∃ S : Finset (Fin n),
    |(∑ i ∈ S, (a i : ℤ)) - ∑ i ∈ Sᶜ, (a i : ℤ)| ≤ 1

/-- Row matrix formed by a single vector `v : Fin n → ℝ`. -/
def rowMatrix {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.of fun _ j ↦ v j

/-- Explicit matrix formula for `rowMatrix`. -/
theorem rowMatrix_eq {n : ℕ} (v : Fin n → ℝ) :
    rowMatrix v = Matrix.of fun _ j ↦ v j := by
  rfl

/-- Equivalence between `HasPerfectPartition a` and `disc(a / 2^b) ≤ 2^{-b}` (Section 1). -/
theorem hasPerfectPartition_iff_discrepancy_le {n : ℕ} (b : ℕ) (a : Fin n → ℕ) :
    HasPerfectPartition a ↔
      matrixDiscrepancy (rowMatrix (fun j ↦ (a j : ℝ) / (2 : ℝ) ^ b)) ≤ 1 / (2 : ℝ) ^ b := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  let diffInt : (Fin n → Bool) → ℤ := fun s ↦
    let S := Finset.univ.filter (fun j ↦ s j = true)
    (∑ i ∈ S, (a i : ℤ)) - ∑ i ∈ Sᶜ, (a i : ℤ)
  have hsum : ∀ s : Fin n → Bool,
      ‖(rowMatrix (fun j ↦ (a j : ℝ) / (2 : ℝ) ^ b)).mulVec (signing s)‖ =
        |(diffInt s : ℝ)| / (2 : ℝ) ^ b := by
    intro s
    have hnorm : ‖(rowMatrix (fun j ↦ (a j : ℝ) / (2 : ℝ) ^ b)).mulVec (signing s)‖ =
        |∑ j : Fin n, ((a j : ℝ) / (2 : ℝ) ^ b) * signing s j| := by
      rw [Pi.norm_def]
      simp [rowMatrix, Matrix.mulVec, dotProduct, Finset.univ_unique]
    rw [hnorm]
    let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ s j = true)
    have hsplit : ∑ j : Fin n, ((a j : ℝ) / (2 : ℝ) ^ b) * signing s j =
        (diffInt s : ℝ) / (2 : ℝ) ^ b := by
      rw [← Finset.sum_add_sum_compl S]
      have h1 : ∑ j ∈ S, ((a j : ℝ) / (2 : ℝ) ^ b) * signing s j =
          (∑ j ∈ S, (a j : ℝ)) / (2 : ℝ) ^ b := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hst : s j = true := (Finset.mem_filter.1 hj).2
        simp [signing, hst]
      have h2 : ∑ j ∈ Sᶜ, ((a j : ℝ) / (2 : ℝ) ^ b) * signing s j =
          -(∑ j ∈ Sᶜ, (a j : ℝ)) / (2 : ℝ) ^ b := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hsf : s j = false := by
          have hnot : ¬ s j = true := by simpa [S] using hj
          cases h : s j <;> simp_all
        simp [signing, hsf, neg_div]
      rw [h1, h2, ← add_div, ← sub_eq_add_neg]
      simp [diffInt, S, Int.cast_sub, Int.cast_sum]
    rw [hsplit, abs_div, abs_of_pos h2pos]
  constructor
  · rintro ⟨S, hS⟩
    classical
    let s : Fin n → Bool := fun j ↦ decide (j ∈ S)
    have hSf : Finset.univ.filter (fun j ↦ s j = true) = S := by
      ext j
      simp [s]
    refine (matrixDiscrepancy_le_norm_mulVec _ s).trans ?_
    rw [hsum s]
    have hdiff : diffInt s = (∑ i ∈ S, (a i : ℤ)) - ∑ i ∈ Sᶜ, (a i : ℤ) := by
      simp only [diffInt, hSf]
    rw [hdiff]
    have hSreal : |(((∑ i ∈ S, (a i : ℤ)) - ∑ i ∈ Sᶜ, (a i : ℤ) : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast hS
    exact div_le_div_of_nonneg_right hSreal h2pos.le
  · intro hdisc
    obtain ⟨s, hs⟩ := exists_signing_norm_mulVec_eq
      (rowMatrix (fun j ↦ (a j : ℝ) / (2 : ℝ) ^ b))
    rw [hsum s] at hs
    have hle : |(diffInt s : ℝ)| / (2 : ℝ) ^ b ≤ 1 / (2 : ℝ) ^ b := hs.le.trans hdisc
    have hle' : |(diffInt s : ℝ)| ≤ 1 := (div_le_div_iff_of_pos_right h2pos).1 hle
    have hleInt : |diffInt s| ≤ 1 := by exact_mod_cast hle'
    exact ⟨Finset.univ.filter (fun j ↦ s j = true), hleInt⟩

/-- Negated form of `hasPerfectPartition_iff_discrepancy_le`: no perfect partition exists iff
`disc(a / 2^b) > 2^{-b}` (Section 3.1, proof of Theorem 3). -/
theorem not_hasPerfectPartition_iff_discrepancy_gt {n : ℕ} (b : ℕ) (a : Fin n → ℕ) :
    ¬ HasPerfectPartition a ↔
      1 / (2 : ℝ) ^ b < matrixDiscrepancy (rowMatrix (fun j ↦ (a j : ℝ) / (2 : ℝ) ^ b)) := by
  rw [hasPerfectPartition_iff_discrepancy_le b a, not_le]

/-! ### Bit Truncation -/

/-- Fixed-point `b`-bit floor truncation `x ↦ ⌊2^b x⌋ / 2^b`. -/
noncomputable def truncFixed (b : ℕ) (x : ℝ) : ℝ :=
  (⌊(2 : ℝ) ^ b * x⌋ : ℝ) / (2 : ℝ) ^ b

/-- Formula for `truncFixed b x`. -/
theorem truncFixed_eq (b : ℕ) (x : ℝ) :
    truncFixed b x = (⌊(2 : ℝ) ^ b * x⌋ : ℝ) / (2 : ℝ) ^ b := by
  rfl

/-- Rational-valued fixed-point `b`-bit floor truncation. -/
noncomputable def truncFixedQ (b : ℕ) (x : ℝ) : ℚ :=
  (⌊(2 : ℝ) ^ b * x⌋ : ℚ) / (2 : ℚ) ^ b

/-- Casting `truncFixedQ b x` to `ℝ` equals `truncFixed b x`. -/
@[simp]
theorem ratCast_truncFixedQ (b : ℕ) (x : ℝ) :
    (truncFixedQ b x : ℝ) = truncFixed b x := by
  simp [truncFixedQ, truncFixed]

/-- Fixed-point `b`-bit truncation is measurable. -/
@[fun_prop]
theorem measurable_truncFixed (b : ℕ) : Measurable (truncFixed b) := by
  unfold truncFixed
  exact ((measurable_from_top (f := fun z : ℤ ↦ (z : ℝ))).comp
    (Int.floor_mono.measurable.comp (measurable_const.mul measurable_id))).div_const _

/-- Fixed-point `b`-bit truncation has error in `[0, 2^{-b})`. -/
theorem abs_sub_truncFixed_lt (b : ℕ) (x : ℝ) :
    |x - truncFixed b x| < 1 / (2 : ℝ) ^ b := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hfl : (⌊(2 : ℝ) ^ b * x⌋ : ℝ) ≤ (2 : ℝ) ^ b * x := Int.floor_le _
  have hlt : (2 : ℝ) ^ b * x < (⌊(2 : ℝ) ^ b * x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hnonneg : 0 ≤ x - truncFixed b x := by
    unfold truncFixed
    rw [sub_nonneg, div_le_iff₀ h2pos]
    exact hfl.trans_eq (mul_comm _ _)
  rw [abs_of_nonneg hnonneg]
  unfold truncFixed
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2pos]
  linarith

/-- Fixed-point `b`-bit truncation has error at most `2^{-b}`. -/
theorem abs_sub_truncFixed_le (b : ℕ) (x : ℝ) :
    |x - truncFixed b x| ≤ 1 / (2 : ℝ) ^ b :=
  (abs_sub_truncFixed_lt b x).le

/-- Abstract `b`-bit truncation property at magnitude `M`: a measurable map `trunc : ℝ → ℝ`
approximating every `x ∈ [-M, M]` within additive error `M / 2^b`. -/
structure IsBitTruncation (b : ℕ) (M : ℝ) (trunc : ℝ → ℝ) : Prop where
  /-- The truncation map is measurable. -/
  measurable : Measurable trunc
  /-- Entrywise approximation bound `|x - trunc x| ≤ M / 2^b` on `[-M, M]`. -/
  approx : ∀ x : ℝ, |x| ≤ M → |x - trunc x| ≤ M / (2 : ℝ) ^ b

/-- For `M ≥ 1`, fixed-point `b`-bit truncation satisfies `IsBitTruncation b M`. -/
theorem isBitTruncation_truncFixed {b : ℕ} {M : ℝ} (hM : 1 ≤ M) :
    IsBitTruncation b M (truncFixed b) where
  measurable := measurable_truncFixed b
  approx x _ := (abs_sub_truncFixed_le b x).trans (div_le_div_of_nonneg_right hM (by positivity))

/-- Entrywise application of a truncation function to a matrix. -/
def truncMatrix {m n : ℕ} (trunc : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ trunc (A i j)

/-- Entry formula for `truncMatrix`. -/
@[simp]
theorem truncMatrix_apply {m n : ℕ} (trunc : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : truncMatrix trunc A i j = trunc (A i j) := by
  rfl

/-! ### Centrally Symmetric Polytopes, John Ellipsoid, and Gram Ellipsoid Transform -/

/-- The centrally symmetric polytope `P_M = {x ∈ ℝ^n : ‖M x‖_∞ ≤ 1}` in `EuclideanSpace ℝ (Fin n)`
(Section 2.3). -/
def symmPolytope {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖M.mulVec x.ofLp‖ ≤ 1}

/-- The discrepancy polytope `S_δ = {x ∈ ℝ^n : ∀ i, |⟨A_i, x⟩| ≤ δ} ∩ [-1, 1]^n` (Algorithm 1). -/
def discPolytope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin m, |dotProduct (A i) x.ofLp| ≤ δ) ∧ ∀ j : Fin n, |x.ofLp j| ≤ 1}

/-- Membership characterization for `discPolytope A δ`. -/
theorem mem_discPolytope_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ discPolytope A δ ↔
      (∀ i : Fin m, |dotProduct (A i) x.ofLp| ≤ δ) ∧ ∀ j : Fin n, |x.ofLp j| ≤ 1 :=
  Iff.rfl

/-- The stacked constraint matrix `M_{A, δ} = [δ⁻¹ A; I_n] ∈ ℝ^{(m + n) × n}` whose symmetric
polytope equals `discPolytope A δ`. -/
noncomputable def stackedMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun r j ↦
    match r with
    | Sum.inl i => A i j / δ
    | Sum.inr k => if k = j then 1 else 0

/-- Top block of `(stackedMatrix A δ) *ᵥ x`: row `i` equals `⟨A_i, x⟩ / δ`. -/
theorem stackedMatrix_mulVec_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (x : Fin n → ℝ) (i : Fin m) :
    (stackedMatrix A δ).mulVec x (Sum.inl i) = dotProduct (A i) x / δ := by
  simp [stackedMatrix, Matrix.mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]

/-- Bottom block of `(stackedMatrix A δ) *ᵥ x`: row `k` equals `x k`. -/
theorem stackedMatrix_mulVec_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (x : Fin n → ℝ) (k : Fin n) :
    (stackedMatrix A δ).mulVec x (Sum.inr k) = x k := by
  simp [stackedMatrix, Matrix.mulVec, dotProduct]

/-- For `δ > 0`, `x ∈ discPolytope A δ` iff `‖(stackedMatrix A δ) *ᵥ x‖_∞ ≤ 1`. -/
theorem mem_discPolytope_iff_norm_stackedMatrix_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ discPolytope A δ ↔ ‖(stackedMatrix A δ).mulVec x.ofLp‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  constructor
  · rintro ⟨hA, hx⟩ (i | k)
    · have hmul : ((stackedMatrix A δ).mulVec x.ofLp) (Sum.inl i) =
          dotProduct (A i) x.ofLp / δ := by
        simp [stackedMatrix, Matrix.mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
      rw [hmul, Real.norm_eq_abs, abs_div, abs_of_pos hδ, div_le_one hδ]
      exact hA i
    · have hmul : ((stackedMatrix A δ).mulVec x.ofLp) (Sum.inr k) = x.ofLp k := by
        simp [stackedMatrix, Matrix.mulVec, dotProduct]
      rw [hmul, Real.norm_eq_abs]
      exact hx k
  · intro h
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · have hi := h (Sum.inl i)
      have hmul : ((stackedMatrix A δ).mulVec x.ofLp) (Sum.inl i) =
          dotProduct (A i) x.ofLp / δ := by
        simp [stackedMatrix, Matrix.mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
      rw [hmul, Real.norm_eq_abs, abs_div, abs_of_pos hδ, div_le_one hδ] at hi
      exact hi
    · have hk := h (Sum.inr k)
      have hmul : ((stackedMatrix A δ).mulVec x.ofLp) (Sum.inr k) = x.ofLp k := by
        simp [stackedMatrix, Matrix.mulVec, dotProduct]
      rw [hmul, Real.norm_eq_abs] at hk
      exact hk

/-- An invertible linear map `T : ℝ^n ≃L[ℝ] ℝ^n` is an approximate John ellipsoid transform for
`S` (Equation 2.1) if `B(0, 1) ⊆ T(S) ⊆ B(0, 2√n)`. -/
structure IsApproxJohnTransform {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The unit Euclidean ball is contained in `T(S)`. -/
  unitBall_subset : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ T '' S
  /-- The image `T(S)` is contained in the ball of radius `2√n`. -/
  image_subset : T '' S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * Real.sqrt n)

/-- **John's Theorem** for a bounded centrally symmetric polytope `P_M = {x : ‖M x‖_∞ ≤ 1}`
(Section 2.3): whenever `M` has trivial kernel, there exists an invertible linear map `T` with
`B(0, 1) ⊆ T(P_M) ⊆ B(0, √n)`. Proved directly from `TauCeti.exists_isMaxVolumeEllipsoid`. -/
theorem exists_johnTransform_symmPolytope {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hker : ∀ x : Fin n → ℝ, M.mulVec x = 0 → x = 0) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ T '' symmPolytope M ∧
        T '' symmPolytope M ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hMinj : Function.Injective (Matrix.mulVecLin M) := fun x y hxy ↦
    sub_eq_zero.1 (hker _ (by
      have h0 : Matrix.mulVecLin M (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      simpa [Matrix.mulVecLin_apply] using h0))
  let F := LinearMap.range (Matrix.mulVecLin M)
  let eqF : (Fin n → ℝ) ≃ₗ[ℝ] F := LinearEquiv.ofInjective (Matrix.mulVecLin M) hMinj
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F := by
    rw [finrank_euclideanSpace_fin, ← eqF.finrank_eq, Module.finrank_fin_fun]
  obtain ⟨S, hS⟩ := TauCeti.exists_isMaxVolumeEllipsoid
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := F) hdim
  let Tlin : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (e.trans eqF).trans S.symm.toLinearEquiv
  let T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Tlin.toContinuousLinearEquiv
  refine ⟨T, ?_, ?_⟩
  · intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    refine ⟨e.symm (eqF.symm (S y)), ?_, ?_⟩
    · change ‖M.mulVec (e.symm (eqF.symm (S y))).ofLp‖ ≤ 1
      have hval : M.mulVec (e.symm (eqF.symm (S y))).ofLp = (S y : Fin m → ℝ) :=
        congrArg Subtype.val (eqF.apply_symm_apply (S y))
      rw [hval]
      have hnorm : ‖S y‖ ≤ 1 := by
        have := (S : EuclideanSpace ℝ (Fin n) →L[ℝ] F).le_of_opNorm_le hS.norm_le_one y
        exact this.trans (by simpa using hy)
      exact hnorm
    · change Tlin (e.symm (eqF.symm (S y))) = y
      simp [Tlin]
  · rintro y ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnormx : ‖eqF x.ofLp‖ ≤ 1 := by
      change ‖M.mulVec x.ofLp‖ ≤ 1
      exact hx
    have hsymm := hS.norm_symm_le_sqrt_finrank
    rw [finrank_euclideanSpace_fin] at hsymm
    have hTx : ‖T x‖ ≤ Real.sqrt n * ‖eqF x.ofLp‖ := by
      have := (S.symm : F →L[ℝ] EuclideanSpace ℝ (Fin n)).le_of_opNorm_le hsymm (eqF x.ofLp)
      simpa [T, Tlin, e] using this
    exact hTx.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hnormx)

/-- The positive definite Gram matrix `G = M^T M = I_n + δ⁻² A^T A` of `stackedMatrix A δ`. -/
noncomputable def gramMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (stackedMatrix A δ).transpose * stackedMatrix A δ

/-- Quadratic form of `gramMatrix A δ`: `x ⬝ᵥ G x = ∑_r ((M x)_r)^2 = ‖M x‖₂^2`. -/
theorem dotProduct_gramMatrix_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (x : Fin n → ℝ) :
    dotProduct x ((gramMatrix A δ).mulVec x) =
      ∑ r : Fin m ⊕ Fin n, ((stackedMatrix A δ).mulVec x r) ^ 2 := by
  unfold gramMatrix
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

/-- Explicit decomposition of `x ⬝ᵥ gramMatrix A δ x` into `‖x‖₂^2 + δ⁻² ‖A x‖₂^2`. -/
theorem dotProduct_gramMatrix_mulVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (x : Fin n → ℝ) :
    dotProduct x ((gramMatrix A δ).mulVec x) =
      (∑ i : Fin m, (dotProduct (A i) x / δ) ^ 2) + ∑ j : Fin n, (x j) ^ 2 := by
  rw [dotProduct_gramMatrix_mulVec, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : (stackedMatrix A δ).mulVec x (Sum.inl i) = dotProduct (A i) x / δ := by
      simp [stackedMatrix, Matrix.mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
    rw [this]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : (stackedMatrix A δ).mulVec x (Sum.inr j) = x j := by
      simp [stackedMatrix, Matrix.mulVec, dotProduct]
    rw [this]

/-- `gramMatrix A δ` is Hermitian (symmetric). -/
theorem isHermitian_gramMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    (gramMatrix A δ).IsHermitian := by
  unfold gramMatrix
  exact Matrix.isHermitian_conjTranspose_mul_self (stackedMatrix A δ)

/-- `gramMatrix A δ` is positive definite (in fact `G ⪰ I_n`). -/
theorem posDef_gramMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    (gramMatrix A δ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_gramMatrix A δ, fun x hx ↦ ?_⟩
  have hge : ∑ j : Fin n, (x j) ^ 2 ≤ dotProduct x ((gramMatrix A δ).mulVec x) := by
    rw [dotProduct_gramMatrix_mulVec_eq]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun i : Fin m ↦ (dotProduct (A i) x / δ) ^ 2) (fun _ _ ↦ sq_nonneg _)]
  have hpos : 0 < ∑ j : Fin n, (x j) ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  simpa using hpos.trans_le hge

/-- The positive square root linear equivalence `T = (M^T M)^{1/2}` on `EuclideanSpace ℝ (Fin n)`,
constructed via the orthonormal eigenbasis of `gramMatrix A δ`. -/
noncomputable def gramSqrtTransform {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := by
  let hH := isHermitian_gramMatrix A δ
  let b := hH.eigenvectorBasis
  have heig : ∀ i : Fin n, 0 < hH.eigenvalues i :=
    (hH.posDef_iff_eigenvalues_pos).1 (posDef_gramMatrix A δ)
  let diagEquiv : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun i ↦ Real.sqrt (hH.eigenvalues i) * y.ofLp i)
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹ * y.ofLp i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp; ring
      left_inv := fun y ↦ by
        ext i
        have hne : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.2 (heig i)).ne'
        simp [inv_mul_cancel_left₀ hne]
      right_inv := fun y ↦ by
        ext i
        have hne : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.2 (heig i)).ne'
        simp [mul_inv_cancel_left₀ hne] }
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    b.repr.toLinearEquiv.trans diagEquiv
  exact L.toContinuousLinearEquiv

/-- Isometry property of `gramSqrtTransform`: `‖T x‖₂^2 = ‖stackedMatrix A δ *ᵥ x‖₂^2`. -/
theorem norm_sq_gramSqrtTransform {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖gramSqrtTransform A δ x‖ ^ 2 =
      ∑ r : Fin m ⊕ Fin n, ((stackedMatrix A δ).mulVec x.ofLp r) ^ 2 := by
  rw [← dotProduct_gramMatrix_mulVec]
  let hH := isHermitian_gramMatrix A δ
  let b := hH.eigenvectorBasis
  have heig : ∀ i : Fin n, 0 < hH.eigenvalues i :=
    (hH.posDef_iff_eigenvalues_pos).1 (posDef_gramMatrix A δ)
  have hnorm : ‖gramSqrtTransform A δ x‖ ^ 2 =
      ∑ i : Fin n, hH.eigenvalues i * (inner ℝ (b i) x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hval : (gramSqrtTransform A δ x).ofLp i =
        Real.sqrt (hH.eigenvalues i) * (b.repr x).ofLp i := rfl
    rw [hval, b.repr_apply_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (heig i).le]
  rw [hnorm]
  have hspec : dotProduct x.ofLp ((gramMatrix A δ).mulVec x.ofLp) =
      inner ℝ x (Matrix.toEuclideanLin (gramMatrix A δ) x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hto : (Matrix.toEuclideanLin (gramMatrix A δ) x).ofLp =
        (gramMatrix A δ).mulVec x.ofLp := by
      simp [Matrix.toEuclideanLin, Matrix.toLin'_apply]
    rw [hto, star_trivial, dotProduct_comm]
  rw [hspec]
  have hdecomp : x = ∑ i : Fin n, (inner ℝ (b i) x) • b i := (b.sum_repr' x).symm
  have happly : Matrix.toEuclideanLin (gramMatrix A δ) x =
      ∑ i : Fin n, (hH.eigenvalues i * inner ℝ (b i) x) • b i := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : Matrix.toEuclideanLin (gramMatrix A δ) (b i) = (hH.eigenvalues i) • b i := by
      ext j
      have h1 : (Matrix.toEuclideanLin (gramMatrix A δ) (b i)).ofLp j =
          ((gramMatrix A δ).mulVec (b i).ofLp) j := by
        simp [Matrix.toEuclideanLin, Matrix.toLin'_apply]
      rw [h1, hH.mulVec_eigenvectorBasis i]
      rfl
    rw [map_smul, hev, smul_smul, mul_comm]
  rw [happly, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, real_inner_comm (b i) x]
  ring

/-- For `m ≤ n` and `δ > 0`, `gramSqrtTransform A δ` satisfies the approximate John ellipsoid
condition (Equation 2.1): `B(0, 1) ⊆ T(S_δ) ⊆ B(0, 2√n)`. -/
theorem isApproxJohnTransform_gramSqrtTransform {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsApproxJohnTransform (discPolytope A δ) (gramSqrtTransform A δ) := by
  let T := gramSqrtTransform A δ
  constructor
  · intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
    rw [mem_discPolytope_iff_norm_stackedMatrix_le A hδ, pi_norm_le_iff_of_nonneg zero_le_one]
    intro r
    have hsq : ((stackedMatrix A δ).mulVec (T.symm y).ofLp r) ^ 2 ≤ 1 := by
      calc ((stackedMatrix A δ).mulVec (T.symm y).ofLp r) ^ 2
          ≤ ∑ r' : Fin m ⊕ Fin n, ((stackedMatrix A δ).mulVec (T.symm y).ofLp r') ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
        _ = ‖T (T.symm y)‖ ^ 2 := (norm_sq_gramSqrtTransform A δ (T.symm y)).symm
        _ = ‖y‖ ^ 2 := by rw [T.apply_symm_apply]
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
        _ = 1 := one_pow 2
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs ((stackedMatrix A δ).mulVec (T.symm y).ofLp r),
      abs_nonneg ((stackedMatrix A δ).mulVec (T.symm y).ofLp r)]
  · rintro y ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [mem_discPolytope_iff_norm_stackedMatrix_le A hδ, pi_norm_le_iff_of_nonneg zero_le_one] at hx
    have hsq : ‖T x‖ ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := by
      calc ‖T x‖ ^ 2
          = ∑ r : Fin m ⊕ Fin n, ((stackedMatrix A δ).mulVec x.ofLp r) ^ 2 :=
            norm_sq_gramSqrtTransform A δ x
        _ ≤ ∑ _r : Fin m ⊕ Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hr : |((stackedMatrix A δ).mulVec x.ofLp r)| ≤ 1 := by
              simpa [Real.norm_eq_abs] using hx r
            nlinarith [sq_abs ((stackedMatrix A δ).mulVec x.ofLp r),
              abs_nonneg ((stackedMatrix A δ).mulVec x.ofLp r)]
        _ = (m : ℝ) + (n : ℝ) := by simp
        _ ≤ (n : ℝ) + (n : ℝ) := by gcongr
        _ ≤ 4 * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        _ = (2 * Real.sqrt n) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    have hnonneg : 0 ≤ 2 * Real.sqrt n := by positivity
    nlinarith [norm_nonneg (T x)]

end Papers.lipics_itcs_2023_98
