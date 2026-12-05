module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Walter, "The Binary Linearization
   Complexity of Pseudo-Boolean Functions", arXiv:2301.06207 (v3),
   https://arxiv.org/abs/2301.06207v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06207.Defs

/-!
# Generalized `(N, R)` Bernasconi / LABS Model and Standard IP Formulation

This module formalizes Sections 3.1–3.2 (up to `\eqref{ip_bernasconi_standard}` and the
multilinear degree-$4$ monomial characterization) of Matthias Walter,
*The Binary Linearization Complexity of Pseudo-Boolean Functions* (`arXiv:2301.06207v3`),
verified under standard Lean axioms:

1. **Spin encoding and pairwise correlations**: `boolToSpin`, `pairCorrFn`, and `IsSpinVector`.
2. **Generalized `(N, R)` Bernasconi / LABS models (`\eqref{model_bernasconi}`,
   `\eqref{minlp_bernasconi}`)**: `domainID`, index bounds `add_lt_of_mem_Ico` and
   `add_lt_of_mem_domainID`, `bernasconiSpinLagSum`, `bernasconiSpinObj`, `bernasconiFnInt`,
   `bernasconiFn`, `bernasconiSpinObj_image_eq_range_bernasconiFn`, and the $R = N$ specialization
   `bernasconiFn_self_eq`.
3. **Multilinear degree bound, degree-$4$ characterization, and standard IP
   `\eqref{ip_bernasconi_standard}`**: `mobiusCoeff_pairCorrFn_mul_of_four_le`,
   `mobiusCoeff_pairCorrFn_mul_subset`, `polyDegree_bernasconiFn_le_four`,
   `mobiusCoeff_bernasconiFn_charVec_four_ne_zero_iff` ($p + s = q + r \land s - p < R$),
   `mobiusCoeff_bernasconiFn_charVec_four_pos`, `mobiusCoeff_bernasconiFn_charVec_four_self_eq`,
   and the standard IP (`StandardBernasconiIPFeasible`, `standardBernasconiIPObj`,
   `standardBernasconiIPNumVars`, `standardBernasconiIPNumConstraints`).
-/

@[expose] public section

namespace Papers.arxiv_2301_06207

open scoped BigOperators
open Optimization.PseudoBoolean

/-! ### Section 3.1: Spin Encoding and Pairwise Correlations -/

section SpinEncoding

/-- The affine spin encoding $b \mapsto 2b - 1 \in \{-1, +1\}$ (Section 3.1). -/
def boolToSpin (b : Bool) : ℝ := 2 * b.toReal - 1

/-- Definitional unfolding of `boolToSpin`. -/
lemma boolToSpin_def (b : Bool) : boolToSpin b = 2 * b.toReal - 1 := rfl

@[simp] lemma boolToSpin_false : boolToSpin false = -1 := by unfold boolToSpin; norm_num
@[simp] lemma boolToSpin_true : boolToSpin true = 1 := by unfold boolToSpin; norm_num

lemma boolToSpin_eq_neg_one_or_one (b : Bool) : boolToSpin b = -1 ∨ boolToSpin b = 1 := by
  cases b <;> simp

lemma boolToSpin_injective : Function.Injective boolToSpin := by
  intro a b h; cases a <;> cases b <;> (try rfl) <;> norm_num at h

@[simp] lemma boolToSpin_sq (b : Bool) : (boolToSpin b) ^ 2 = 1 := by cases b <;> norm_num

lemma boolToSpin_mul_boolToSpin (b₁ b₂ : Bool) :
    boolToSpin b₁ * boolToSpin b₂ =
      4 * b₁.toReal * b₂.toReal - 2 * b₁.toReal - 2 * b₂.toReal + 1 := by
  unfold boolToSpin; ring

lemma boolToSpin_mul_eq_ite (b₁ b₂ : Bool) :
    boolToSpin b₁ * boolToSpin b₂ = if b₁ = b₂ then 1 else -1 := by
  cases b₁ <;> cases b₂ <;> norm_num

/-- Pairwise binary correlation term $4 x_i x_j - 2 x_i - 2 x_j + 1 = (2 x_i - 1)(2 x_j - 1)$
appearing in `\eqref{minlp_bernasconi}`. -/
def pairCorrFn {N : ℕ} (i j : Fin N) (x : Fin N → Bool) : ℝ :=
  4 * (x i).toReal * (x j).toReal - 2 * (x i).toReal - 2 * (x j).toReal + 1

/-- Definitional unfolding of `pairCorrFn`. -/
lemma pairCorrFn_def {N : ℕ} (i j : Fin N) (x : Fin N → Bool) :
    pairCorrFn i j x =
      4 * (x i).toReal * (x j).toReal - 2 * (x i).toReal - 2 * (x j).toReal + 1 := rfl

lemma pairCorrFn_eq_boolToSpin_mul {N : ℕ} (i j : Fin N) (x : Fin N → Bool) :
    pairCorrFn i j x = boolToSpin (x i) * boolToSpin (x j) :=
  (boolToSpin_mul_boolToSpin (x i) (x j)).symm

lemma pairCorrFn_eq_ite {N : ℕ} (i j : Fin N) (x : Fin N → Bool) :
    pairCorrFn i j x = if x i = x j then 1 else -1 := by
  rw [pairCorrFn_eq_boolToSpin_mul, boolToSpin_mul_eq_ite]

/-- Spin constraint $s \in \{-1, +1\}^N$ of `\eqref{model_bernasconi}`. -/
def IsSpinVector (N : ℕ) (s : Fin N → ℝ) : Prop := ∀ i : Fin N, s i = -1 ∨ s i = 1

lemma isSpinVector_boolToSpin (N : ℕ) (x : Fin N → Bool) :
    IsSpinVector N (fun i ↦ boolToSpin (x i)) :=
  fun i ↦ boolToSpin_eq_neg_one_or_one (x i)

lemma exists_boolToSpin_of_isSpinVector {N : ℕ} {s : Fin N → ℝ} (hs : IsSpinVector N s) :
    ∃ x : Fin N → Bool, s = fun i ↦ boolToSpin (x i) := by
  refine ⟨fun i ↦ decide (s i = 1), funext fun i ↦ ?_⟩
  dsimp only; rcases hs i with hi | hi <;> { rw [hi]; norm_num }

end SpinEncoding

/-! ### Generalized `(N, R)` Bernasconi / LABS Spin and Binary Models -/

section BernasconiNRModel

/-- Guarded pairwise binary correlation term at 0-based start `j` and lag `d`. -/
def bernasconiPairAt (N j d : ℕ) (x : Fin N → Bool) : ℝ :=
  if h : j + d < N then pairCorrFn ⟨j, by omega⟩ ⟨j + d, h⟩ x else 0

/-- Guarded pairwise spin product at 0-based start `j` and lag `d`. -/
def bernasconiSpinPairAt (N j d : ℕ) (s : Fin N → ℝ) : ℝ :=
  if h : j + d < N then s ⟨j, by omega⟩ * s ⟨j + d, h⟩ else 0

/-- Guarded integer-valued pairwise binary correlation term at 0-based start `j` and lag `d`. -/
def bernasconiPairIntAt (N j d : ℕ) (x : Fin N → Bool) : ℤ :=
  if h : j + d < N then (if x ⟨j, by omega⟩ == x ⟨j + d, h⟩ then (1 : ℤ) else -1) else 0

/-- Windowed index-lag domain $\mathcal{ID} = \{0, \dots, N - R\} \times \{1, \dots, R - 1\}$
matching `\eqref{model_bernasconi}`, `\eqref{minlp_bernasconi}`, and `\eqref{ip_indicators}`
(avoiding the `d = 0` typographical slip in the informal prose of Section 3.2). -/
def domainID (N R : ℕ) : Finset (ℕ × ℕ) := Finset.Ico 0 (N + 1 - R) ×ˢ Finset.Ico 1 R

/-- Definitional unfolding of `domainID`. -/
lemma domainID_def (N R : ℕ) :
    domainID N R = Finset.Ico 0 (N + 1 - R) ×ˢ Finset.Ico 1 R := rfl

lemma mem_domainID_iff {N R i d : ℕ} :
    (i, d) ∈ domainID N R ↔ i < N + 1 - R ∧ 1 ≤ d ∧ d < R := by simp [domainID]

lemma add_lt_of_mem_Ico {N R i d j : ℕ} (hR : R ≤ N) (hi : i ≤ N - R)
    (hj : j ∈ Finset.Ico i (i + (R - d))) : j + d < N := by
  rw [Finset.mem_Ico] at hj; omega

lemma add_lt_of_mem_domainID {N R i d j : ℕ}
    (hid : (i, d) ∈ domainID N R) (hj : j ∈ Finset.Ico i (i + (R - d))) : j + d < N := by
  rw [mem_domainID_iff] at hid; rw [Finset.mem_Ico] at hj; omega

@[simp]
lemma bernasconiPairAt_of_lt {N j d : ℕ} (h : j + d < N) (x : Fin N → Bool) :
    bernasconiPairAt N j d x = pairCorrFn ⟨j, by omega⟩ ⟨j + d, h⟩ x := by
  simp [bernasconiPairAt, h]

@[simp]
lemma bernasconiSpinPairAt_of_lt {N j d : ℕ} (h : j + d < N) (s : Fin N → ℝ) :
    bernasconiSpinPairAt N j d s = s ⟨j, by omega⟩ * s ⟨j + d, h⟩ := by
  simp [bernasconiSpinPairAt, h]

@[simp]
lemma bernasconiPairIntAt_of_lt {N j d : ℕ} (h : j + d < N) (x : Fin N → Bool) :
    bernasconiPairIntAt N j d x =
      if x ⟨j, by omega⟩ == x ⟨j + d, h⟩ then (1 : ℤ) else -1 := by
  simp [bernasconiPairIntAt, h]

/-- Inner spin autocorrelation sum $\sum_{j=i+1}^{i+R-d} s_j s_{j+d}$ in 0-based coordinates
(`j ∈ Ico i (i + (R - d))`) for `\eqref{model_bernasconi}`. -/
def bernasconiSpinLagSum (N R i d : ℕ) (s : Fin N → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i (i + (R - d)), bernasconiSpinPairAt N j d s

/-- Generalized `(N, R)` Bernasconi / LABS spin objective `\eqref{model_bernasconi}`. -/
def bernasconiSpinObj (N R : ℕ) (s : Fin N → ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico 0 (N + 1 - R), ∑ d ∈ Finset.Ico 1 R, (bernasconiSpinLagSum N R i d s) ^ 2

/-- Integer-valued binary lag correlation sum in 0-based coordinates. -/
def bernasconiLagInt (N R i d : ℕ) (x : Fin N → Bool) : ℤ :=
  ∑ j ∈ Finset.Ico i (i + (R - d)), bernasconiPairIntAt N j d x

/-- Definitional unfolding of `bernasconiLagInt`. -/
lemma bernasconiLagInt_def (N R i d : ℕ) (x : Fin N → Bool) :
    bernasconiLagInt N R i d x =
      ∑ j ∈ Finset.Ico i (i + (R - d)), bernasconiPairIntAt N j d x := rfl

/-- Integer-valued generalized `(N, R)` Bernasconi / LABS binary objective. -/
def bernasconiFnInt (N R : ℕ) (x : Fin N → Bool) : ℤ :=
  ∑ i ∈ Finset.Ico 0 (N + 1 - R), ∑ d ∈ Finset.Ico 1 R, (bernasconiLagInt N R i d x) ^ 2

/-- Real-valued binary lag correlation sum in `\eqref{minlp_bernasconi}`. -/
def bernasconiLagSum (N R i d : ℕ) (x : Fin N → Bool) : ℝ :=
  ∑ j ∈ Finset.Ico i (i + (R - d)), bernasconiPairAt N j d x

/-- Definitional unfolding of `bernasconiLagSum`. -/
lemma bernasconiLagSum_def (N R i d : ℕ) (x : Fin N → Bool) :
    bernasconiLagSum N R i d x =
      ∑ j ∈ Finset.Ico i (i + (R - d)), bernasconiPairAt N j d x := rfl

/-- Generalized `(N, R)` Bernasconi / LABS binary objective $f^{\text{bern}}_{N,R}$ of
`\eqref{minlp_bernasconi}`. -/
def bernasconiFn (N R : ℕ) (x : Fin N → Bool) : ℝ :=
  ∑ i ∈ Finset.Ico 0 (N + 1 - R), ∑ d ∈ Finset.Ico 1 R, (bernasconiLagSum N R i d x) ^ 2

/-- Definitional unfolding of `bernasconiFn`. -/
lemma bernasconiFn_def (N R : ℕ) (x : Fin N → Bool) :
    bernasconiFn N R x =
      ∑ i ∈ Finset.Ico 0 (N + 1 - R), ∑ d ∈ Finset.Ico 1 R, (bernasconiLagSum N R i d x) ^ 2 := rfl

lemma coe_bernasconiPairIntAt (N j d : ℕ) (x : Fin N → Bool) :
    (bernasconiPairIntAt N j d x : ℝ) = bernasconiPairAt N j d x := by
  unfold bernasconiPairIntAt bernasconiPairAt
  by_cases h : j + d < N
  · simp only [h, ↓reduceDIte]
    rw [pairCorrFn_eq_ite]
    cases hx1 : x ⟨j, by omega⟩ <;> cases hx2 : x ⟨j + d, h⟩ <;> simp
  · simp [h]

@[simp]
lemma coe_bernasconiLagInt (N R i d : ℕ) (x : Fin N → Bool) :
    (bernasconiLagInt N R i d x : ℝ) = bernasconiLagSum N R i d x := by
  unfold bernasconiLagInt bernasconiLagSum; push_cast
  exact Finset.sum_congr rfl fun j _ ↦ coe_bernasconiPairIntAt N j d x

@[simp]
lemma coe_bernasconiFnInt (N R : ℕ) (x : Fin N → Bool) :
    (bernasconiFnInt N R x : ℝ) = bernasconiFn N R x := by
  unfold bernasconiFnInt bernasconiFn; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦ by
    rw [coe_bernasconiLagInt]

lemma bernasconiSpinPairAt_boolToSpin (N j d : ℕ) (x : Fin N → Bool) :
    bernasconiSpinPairAt N j d (fun i ↦ boolToSpin (x i)) = bernasconiPairAt N j d x := by
  unfold bernasconiSpinPairAt bernasconiPairAt
  split_ifs with h
  · exact (pairCorrFn_eq_boolToSpin_mul _ _ x).symm
  · rfl

@[simp]
lemma bernasconiSpinLagSum_boolToSpin (N R i d : ℕ) (x : Fin N → Bool) :
    bernasconiSpinLagSum N R i d (fun k ↦ boolToSpin (x k)) = bernasconiLagSum N R i d x := by
  unfold bernasconiSpinLagSum bernasconiLagSum
  exact Finset.sum_congr rfl fun j _ ↦ bernasconiSpinPairAt_boolToSpin N j d x

@[simp]
lemma bernasconiSpinObj_boolToSpin (N R : ℕ) (x : Fin N → Bool) :
    bernasconiSpinObj N R (fun k ↦ boolToSpin (x k)) = bernasconiFn N R x := by
  unfold bernasconiSpinObj bernasconiFn
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦ by
    rw [bernasconiSpinLagSum_boolToSpin]

/-- Exact equivalence of objective values between `\eqref{model_bernasconi}` and
`\eqref{minlp_bernasconi}` for general `(N, R)`. -/
theorem bernasconiSpinObj_image_eq_range_bernasconiFn (N R : ℕ) :
    {v : ℝ | ∃ s : Fin N → ℝ, IsSpinVector N s ∧ bernasconiSpinObj N R s = v} =
      Set.range (bernasconiFn N R) := by
  ext v
  simp only [Set.mem_ofPred, Set.mem_range]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨x, rfl⟩ := exists_boolToSpin_of_isSpinVector hs
    exact ⟨x, (bernasconiSpinObj_boolToSpin N R x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fun i ↦ boolToSpin (x i), isSpinVector_boolToSpin N x,
      bernasconiSpinObj_boolToSpin N R x⟩

/-- Specialization of $f^{\text{bern}}_{N,R}$ to the classical Bernasconi model $R = N$. -/
lemma bernasconiFn_self_eq (N : ℕ) (x : Fin N → Bool) :
    bernasconiFn N N x =
      ∑ d ∈ Finset.Ico 1 N, (∑ j ∈ Finset.Ico 0 (N - d), bernasconiPairAt N j d x) ^ 2 := by
  unfold bernasconiFn bernasconiLagSum
  have hico : Finset.Ico 0 (N + 1 - N) = {0} := by
    rw [show N + 1 - N = 1 by omega]
    ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hico, Finset.sum_singleton]; simp

end BernasconiNRModel

/-! ### Section 3.2: Multilinear Expansion, Degree-4 Characterization, and Standard IP -/

section MonomialsAndStandardIP

/-- Product of two multilinear monomials on $\{0, 1\}^\iota$ is the monomial of their union. -/
lemma monomialFn_mul {ι : Type*} [DecidableEq ι] (I₁ I₂ : Finset ι) (x : ι → Bool) :
    monomialFn I₁ x * monomialFn I₂ x = monomialFn (I₁ ∪ I₂) x := by
  rw [monomialFn_eq_ite, monomialFn_eq_ite, monomialFn_eq_ite]
  simp only [Finset.forall_mem_union]
  split_ifs <;> norm_num <;> tauto

/-- The Möbius coefficient of a single monomial $g_{I,\varnothing}$ at exponent $\alpha$ is $1$ if
$\mathrm{supp}(\alpha) = I$ and $0$ otherwise. -/
lemma mobiusCoeff_monomialFn_boolSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (α : ι → Bool) :
    mobiusCoeff (monomialFn I) α = if BooleanFunction.boolSupport α = I then 1 else 0 := by
  let c : (ι → Bool) → ℝ := fun β ↦ if BooleanFunction.boolSupport β = I then 1 else 0
  have heval : evalCube c = monomialFn I := by
    ext x
    rw [evalCube_eq_sum, Finset.sum_filter, monomialFn_eq_ite, Finset.sum_eq_single (charVec I)]
    · simp only [c, boolSupport_charVec, ↓reduceIte]
      have hle : charVec I ≤ x ↔ ∀ i ∈ I, x i = true := by
        refine ⟨fun h i hi ↦ ?_, fun h i ↦ by by_cases hi : i ∈ I <;> simp [charVec_apply, hi, h i]⟩
        have hi' := h i
        simp only [charVec_apply, hi, decide_true] at hi'
        cases hxi : x i
        · rw [hxi] at hi'; exact False.elim ((by decide : ¬ (true ≤ false)) hi')
        · rfl
      by_cases hx : ∀ i ∈ I, x i = true <;> simp [hle, hx]
    · intro β _ hne
      have hsupp : BooleanFunction.boolSupport β ≠ I := fun hEq ↦
        hne (by rw [← hEq, charVec_boolSupport])
      simp [c, hsupp]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [← heval, mobiusCoeff_evalCube]

private lemma mobiusCoeff_monomialFn_mul_of_card_add_lt {ι : Type*} [Fintype ι]
    {I₁ I₂ : Finset ι} {α : ι → Bool} (h : I₁.card + I₂.card < monomialDeg α) :
    mobiusCoeff (fun x ↦ monomialFn I₁ x * monomialFn I₂ x) α = 0 := by
  classical
  simp_rw [monomialFn_mul, mobiusCoeff_monomialFn_boolSupport]
  have hne : BooleanFunction.boolSupport α ≠ I₁ ∪ I₂ := by
    intro hEq
    have hlt := (Finset.card_union_le I₁ I₂).trans_lt h
    rw [← hEq, ← monomialDeg_def] at hlt; exact lt_irrefl _ hlt
  simp [hne]

private lemma mobiusCoeff_monomialFn_mul_of_not_subset {N : ℕ}
    {I₁ I₂ S : Finset (Fin N)} {α : Fin N → Bool}
    (h₁ : I₁ ⊆ S) (h₂ : I₂ ⊆ S) (hnot : ¬ BooleanFunction.boolSupport α ⊆ S) :
    mobiusCoeff (fun x ↦ monomialFn I₁ x * monomialFn I₂ x) α = 0 := by
  classical
  simp_rw [monomialFn_mul, mobiusCoeff_monomialFn_boolSupport]
  have hne : BooleanFunction.boolSupport α ≠ I₁ ∪ I₂ :=
    fun hEq ↦ hnot (hEq ▸ Finset.union_subset h₁ h₂)
  simp [hne]

private lemma toReal_mul_toReal_eq_monomialFn {ι : Type*} [DecidableEq ι]
    (i j : ι) (x : ι → Bool) : (x i).toReal * (x j).toReal = monomialFn {i, j} x := by
  rw [monomialFn_eq_ite]; cases hxi : x i <;> cases hxj : x j <;> simp [hxi, hxj]

/-- Decomposition of `pairCorrFn i j` as a linear combination of monomials in $\mathcal{M}$. -/
lemma pairCorrFn_eq_monomialFn {N : ℕ} (i j : Fin N) :
    pairCorrFn i j =
      (4 : ℝ) • monomialFn {i, j} - (2 : ℝ) • monomialFn {i} -
        (2 : ℝ) • monomialFn {j} + monomialFn ∅ := by
  ext x; simp only [pairCorrFn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← toReal_mul_toReal_eq_monomialFn, monomialFn_def, Finset.prod_singleton,
    monomialFn_def, Finset.prod_singleton, monomialFn_def, Finset.prod_empty]; ring

private def pairCorrLow {N : ℕ} (i j : Fin N) (x : Fin N → Bool) : ℝ :=
  -2 * monomialFn {i} x - 2 * monomialFn {j} x + monomialFn ∅ x

private lemma pairCorrFn_eq_four_monomialFn_add_low {N : ℕ} (i j : Fin N) (x : Fin N → Bool) :
    pairCorrFn i j x = 4 * monomialFn {i, j} x + pairCorrLow i j x := by
  have h := congr_fun (pairCorrFn_eq_monomialFn i j) x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [h, pairCorrLow]; ring

private lemma mobiusCoeff_add {ι : Type*} [Fintype ι] (f g : (ι → Bool) → ℝ) (α : ι → Bool) :
    mobiusCoeff (f + g) α = mobiusCoeff f α + mobiusCoeff g α :=
  congr_fun (evalCubeLinearEquiv.symm.map_add f g) α

private lemma mobiusCoeff_sub {ι : Type*} [Fintype ι] (f g : (ι → Bool) → ℝ) (α : ι → Bool) :
    mobiusCoeff (f - g) α = mobiusCoeff f α - mobiusCoeff g α :=
  congr_fun (evalCubeLinearEquiv.symm.map_sub f g) α

private lemma mobiusCoeff_smul {ι : Type*} [Fintype ι] (c : ℝ) (f : (ι → Bool) → ℝ)
    (α : ι → Bool) : mobiusCoeff (c • f) α = c * mobiusCoeff f α :=
  congr_fun (evalCubeLinearEquiv.symm.map_smul c f) α

private lemma mobiusCoeff_finset_sum {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (F : κ → (ι → Bool) → ℝ) (α : ι → Bool) :
    mobiusCoeff (fun x ↦ ∑ k ∈ s, F k x) α = ∑ k ∈ s, mobiusCoeff (F k) α := by
  have hEq : (fun x ↦ ∑ k ∈ s, F k x) = ∑ k ∈ s, F k := by ext x; simp
  rw [hEq, ← evalCubeLinearEquiv_symm_apply, map_sum, Finset.sum_apply]; rfl

private lemma mobiusCoeff_mul_pairCorrLow_eq_zero {N : ℕ}
    (g : (Fin N → Bool) → ℝ) (i j : Fin N) (α : Fin N → Bool)
    (hi : mobiusCoeff (fun x ↦ g x * monomialFn {i} x) α = 0)
    (hj : mobiusCoeff (fun x ↦ g x * monomialFn {j} x) α = 0)
    (h0 : mobiusCoeff (fun x ↦ g x * monomialFn ∅ x) α = 0) :
    mobiusCoeff (fun x ↦ g x * pairCorrLow i j x) α = 0 := by
  have hfun : (fun x ↦ g x * pairCorrLow i j x) = (-2 : ℝ) • (fun x ↦ g x * monomialFn {i} x) -
      (2 : ℝ) • (fun x ↦ g x * monomialFn {j} x) + (fun x ↦ g x * monomialFn ∅ x) := by
    ext x; simp only [pairCorrLow, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun, mobiusCoeff_add, mobiusCoeff_sub, mobiusCoeff_smul, mobiusCoeff_smul, hi, hj, h0]; ring

private lemma mobiusCoeff_pairCorrLow_mul_eq_zero {N : ℕ}
    (i j : Fin N) (g : (Fin N → Bool) → ℝ) (α : Fin N → Bool)
    (hi : mobiusCoeff (fun x ↦ monomialFn {i} x * g x) α = 0)
    (hj : mobiusCoeff (fun x ↦ monomialFn {j} x * g x) α = 0)
    (h0 : mobiusCoeff (fun x ↦ monomialFn ∅ x * g x) α = 0) :
    mobiusCoeff (fun x ↦ pairCorrLow i j x * g x) α = 0 := by
  rw [show (fun x ↦ pairCorrLow i j x * g x) = fun x ↦ g x * pairCorrLow i j x from
    funext fun x ↦ mul_comm _ _]
  exact mobiusCoeff_mul_pairCorrLow_eq_zero g i j α
    (by simpa [mul_comm] using hi) (by simpa [mul_comm] using hj) (by simpa [mul_comm] using h0)

private lemma mobiusCoeff_monomialFn_mul_pairCorrLow_of_four_le {N : ℕ}
    {I : Finset (Fin N)} (hI : I.card ≤ 2) (i j : Fin N)
    {α : Fin N → Bool} (hα : 4 ≤ monomialDeg α) :
    mobiusCoeff (fun x ↦ monomialFn I x * pairCorrLow i j x) α = 0 :=
  mobiusCoeff_mul_pairCorrLow_eq_zero (monomialFn I) i j α
    (mobiusCoeff_monomialFn_mul_of_card_add_lt (by simp; omega))
    (mobiusCoeff_monomialFn_mul_of_card_add_lt (by simp; omega))
    (mobiusCoeff_monomialFn_mul_of_card_add_lt (by simp; omega))

private lemma mobiusCoeff_monomialFn_mul_pairCorrLow_of_not_subset {N : ℕ}
    {I S : Finset (Fin N)} (hI : I ⊆ S) {i j : Fin N} (hi : i ∈ S) (hj : j ∈ S)
    {α : Fin N → Bool} (hnot : ¬ BooleanFunction.boolSupport α ⊆ S) :
    mobiusCoeff (fun x ↦ monomialFn I x * pairCorrLow i j x) α = 0 :=
  mobiusCoeff_mul_pairCorrLow_eq_zero (monomialFn I) i j α
    (mobiusCoeff_monomialFn_mul_of_not_subset hI (Finset.singleton_subset_iff.mpr hi) hnot)
    (mobiusCoeff_monomialFn_mul_of_not_subset hI (Finset.singleton_subset_iff.mpr hj) hnot)
    (mobiusCoeff_monomialFn_mul_of_not_subset hI (Finset.empty_subset S) hnot)

private lemma pairCorrFn_mul_eq {N : ℕ} (a b c d : Fin N) :
    (fun x ↦ pairCorrFn a b x * pairCorrFn c d x) =
      (16 : ℝ) • (fun x ↦ monomialFn {a, b} x * monomialFn {c, d} x) +
        (4 : ℝ) • (fun x ↦ monomialFn {a, b} x * pairCorrLow c d x) +
        (4 : ℝ) • (fun x ↦ monomialFn {c, d} x * pairCorrLow a b x) +
        (fun x ↦ pairCorrLow a b x * pairCorrLow c d x) := by
  ext x
  rw [pairCorrFn_eq_four_monomialFn_add_low a b x, pairCorrFn_eq_four_monomialFn_add_low c d x]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- For any exponent $\alpha$ of degree at least $4$, the Möbius coefficient of
$x \mapsto \mathrm{pairCorrFn}_{i,j}(x) \cdot \mathrm{pairCorrFn}_{i',j'}(x)$ at $\alpha$ is
$16$ if $\mathrm{supp}(\alpha) = \{i, j, i', j'\}$ and $0$ otherwise. -/
lemma mobiusCoeff_pairCorrFn_mul_of_four_le {N : ℕ} (i j i' j' : Fin N)
    {α : Fin N → Bool} (hα : 4 ≤ monomialDeg α) :
    mobiusCoeff (fun x ↦ pairCorrFn i j x * pairCorrFn i' j' x) α =
      if BooleanFunction.boolSupport α = {i, j, i', j'} then 16 else 0 := by
  have hlow : mobiusCoeff (fun x ↦ pairCorrLow i j x * pairCorrLow i' j' x) α = 0 :=
    mobiusCoeff_pairCorrLow_mul_eq_zero i j (pairCorrLow i' j') α
      (mobiusCoeff_monomialFn_mul_pairCorrLow_of_four_le (by simp) i' j' hα)
      (mobiusCoeff_monomialFn_mul_pairCorrLow_of_four_le (by simp) i' j' hα)
      (mobiusCoeff_monomialFn_mul_pairCorrLow_of_four_le (by simp) i' j' hα)
  rw [pairCorrFn_mul_eq, mobiusCoeff_add, mobiusCoeff_add, mobiusCoeff_add,
    mobiusCoeff_smul, mobiusCoeff_smul, mobiusCoeff_smul,
    mobiusCoeff_monomialFn_mul_pairCorrLow_of_four_le Finset.card_le_two i' j' hα,
    mobiusCoeff_monomialFn_mul_pairCorrLow_of_four_le Finset.card_le_two i j hα, hlow]
  simp only [mul_zero, add_zero]
  have hmul : (fun x ↦ monomialFn {i, j} x * monomialFn {i', j'} x) =
      monomialFn {i, j, i', j'} := by
    ext x; rw [monomialFn_mul]; congr 1; ext k
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hmul, mobiusCoeff_monomialFn_boolSupport]
  split_ifs <;> ring

lemma mobiusCoeff_pairCorrFn_mul_of_four_lt {N : ℕ} (i j i' j' : Fin N)
    {α : Fin N → Bool} (hα : 4 < monomialDeg α) :
    mobiusCoeff (fun x ↦ pairCorrFn i j x * pairCorrFn i' j' x) α = 0 := by
  rw [mobiusCoeff_pairCorrFn_mul_of_four_le i j i' j' hα.le]
  have hne : BooleanFunction.boolSupport α ≠ {i, j, i', j'} := by
    intro hEq
    have hle : ({i, j, i', j'} : Finset (Fin N)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
    rw [monomialDeg_def, hEq] at hα; omega
  simp [hne]

/-- Any nonzero Möbius coefficient of $x \mapsto \mathrm{pairCorrFn}_{a,b}(x) \cdot
\mathrm{pairCorrFn}_{c,d}(x)$ has support contained in $\{a, b, c, d\}$. -/
lemma mobiusCoeff_pairCorrFn_mul_subset {N : ℕ} {a b c d : Fin N} {α : Fin N → Bool}
    (h : mobiusCoeff (fun x ↦ pairCorrFn a b x * pairCorrFn c d x) α ≠ 0) :
    BooleanFunction.boolSupport α ⊆ {a, b, c, d} := by
  by_contra hnot; apply h
  have hab : ({a, b} : Finset (Fin N)) ⊆ {a, b, c, d} :=
    Finset.insert_subset (by simp) (Finset.singleton_subset_iff.mpr (by simp))
  have hcd : ({c, d} : Finset (Fin N)) ⊆ {a, b, c, d} :=
    Finset.insert_subset (by simp) (Finset.singleton_subset_iff.mpr (by simp))
  have hlow : mobiusCoeff (fun x ↦ pairCorrLow a b x * pairCorrLow c d x) α = 0 :=
    mobiusCoeff_pairCorrLow_mul_eq_zero a b (pairCorrLow c d) α
      (mobiusCoeff_monomialFn_mul_pairCorrLow_of_not_subset (S := {a, b, c, d})
        (Finset.singleton_subset_iff.mpr (by simp)) (by simp) (by simp) hnot)
      (mobiusCoeff_monomialFn_mul_pairCorrLow_of_not_subset (S := {a, b, c, d})
        (Finset.singleton_subset_iff.mpr (by simp)) (by simp) (by simp) hnot)
      (mobiusCoeff_monomialFn_mul_pairCorrLow_of_not_subset (S := {a, b, c, d})
        (Finset.empty_subset _) (by simp) (by simp) hnot)
  rw [pairCorrFn_mul_eq, mobiusCoeff_add, mobiusCoeff_add, mobiusCoeff_add, mobiusCoeff_smul,
    mobiusCoeff_smul, mobiusCoeff_smul, mobiusCoeff_monomialFn_mul_of_not_subset hab hcd hnot,
    mobiusCoeff_monomialFn_mul_pairCorrLow_of_not_subset hab (by simp) (by simp) hnot,
    mobiusCoeff_monomialFn_mul_pairCorrLow_of_not_subset hcd (by simp) (by simp) hnot, hlow]
  ring

private lemma finset_fin_eq_iff_image_val_eq {N : ℕ} (S : Finset (Fin N)) (a b c d : Fin N) :
    S = {a, b, c, d} ↔ S.image Fin.val = {a.1, b.1, c.1, d.1} := by
  constructor
  · rintro rfl; simp [Finset.image_insert]
  · intro h; ext x; simpa [Finset.mem_image, Fin.val_inj] using Finset.ext_iff.mp h x.1

/-- Expansion of `mobiusCoeff (bernasconiFn N R) α` for any exponent $\alpha$ of degree
$\ge 4$. -/
lemma mobiusCoeff_bernasconiFn_of_four_le {N R : ℕ} {α : Fin N → Bool}
    (hα : 4 ≤ monomialDeg α) :
    mobiusCoeff (bernasconiFn N R) α =
      ∑ p ∈ domainID N R,
        ∑ j ∈ Finset.Ico p.1 (p.1 + (R - p.2)),
          ∑ j' ∈ Finset.Ico p.1 (p.1 + (R - p.2)),
            if (BooleanFunction.boolSupport α).image Fin.val = {j, j + p.2, j', j' + p.2}
            then (16 : ℝ) else 0 := by
  have hfn :
      bernasconiFn N R = fun x ↦ ∑ p ∈ domainID N R,
        ∑ j ∈ Finset.Ico p.1 (p.1 + (R - p.2)), ∑ j' ∈ Finset.Ico p.1 (p.1 + (R - p.2)),
          bernasconiPairAt N j p.2 x * bernasconiPairAt N j' p.2 x := by
    ext x; unfold bernasconiFn bernasconiLagSum domainID
    rw [← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by rw [sq, Finset.sum_mul_sum]
  rw [hfn, mobiusCoeff_finset_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [mobiusCoeff_finset_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mobiusCoeff_finset_sum]
  refine Finset.sum_congr rfl fun j' hj' ↦ ?_
  have h1 : j + p.2 < N := add_lt_of_mem_domainID hp hj
  have h2 : j' + p.2 < N := add_lt_of_mem_domainID hp hj'
  have hprod : (fun x ↦ bernasconiPairAt N j p.2 x * bernasconiPairAt N j' p.2 x) =
      fun x ↦ pairCorrFn ⟨j, by omega⟩ ⟨j + p.2, h1⟩ x *
        pairCorrFn ⟨j', by omega⟩ ⟨j' + p.2, h2⟩ x := by
    ext x; rw [bernasconiPairAt_of_lt h1, bernasconiPairAt_of_lt h2]
  rw [hprod, mobiusCoeff_pairCorrFn_mul_of_four_le _ _ _ _ hα]
  simp only [finset_fin_eq_iff_image_val_eq]

/-- The polynomial $f^{\text{bern}}_{N,R}$ has multilinear degree at most $4$. -/
theorem polyDegree_bernasconiFn_le_four (N R : ℕ) :
    polyDegree (mobiusCoeff (bernasconiFn N R)) ≤ 4 := by
  rw [polyDegree_le_iff]
  intro α hα
  rw [mobiusCoeff_bernasconiFn_of_four_le hα.le]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun j' _ ↦ ?_
  have hne : (BooleanFunction.boolSupport α).image Fin.val ≠ {j, j + p.2, j', j' + p.2} := by
    intro hEq
    have hcard : ((BooleanFunction.boolSupport α).image Fin.val).card = monomialDeg α := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, monomialDeg_def]
    have hle : ({j, j + p.2, j', j' + p.2} : Finset ℕ).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
    rw [hEq] at hcard; omega
  simp [hne]

/-- Every degree-$4$ multilinear coefficient of $f^{\text{bern}}_{N,R}$ is nonnegative. -/
theorem mobiusCoeff_bernasconiFn_nonneg_of_deg_four {N R : ℕ} {α : Fin N → Bool}
    (hα : monomialDeg α = 4) :
    0 ≤ mobiusCoeff (bernasconiFn N R) α := by
  rw [mobiusCoeff_bernasconiFn_of_four_le hα.ge]
  refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun j' _ ↦ ?_
  split_ifs <;> norm_num

/-- A degree-$4$ exponent $\alpha$ has a nonzero coefficient in $f^{\text{bern}}_{N,R}$ iff its
support image in $\mathbb{N}$ is $\{j, j + p_2, j', j' + p_2\}$ for some $p \in \mathcal{ID}$
and $j, j' \in [p_1, p_1 + R - p_2)$. -/
theorem mobiusCoeff_bernasconiFn_ne_zero_iff_of_deg_four {N R : ℕ} {α : Fin N → Bool}
    (hα : monomialDeg α = 4) :
    mobiusCoeff (bernasconiFn N R) α ≠ 0 ↔
      ∃ p ∈ domainID N R,
        ∃ j ∈ Finset.Ico p.1 (p.1 + (R - p.2)),
          ∃ j' ∈ Finset.Ico p.1 (p.1 + (R - p.2)),
            (BooleanFunction.boolSupport α).image Fin.val = {j, j + p.2, j', j' + p.2} := by
  rw [mobiusCoeff_bernasconiFn_of_four_le hα.ge]
  let term (p : ℕ × ℕ) (j j' : ℕ) : ℝ :=
    if (BooleanFunction.boolSupport α).image Fin.val = {j, j + p.2, j', j' + p.2}
    then 16 else 0
  have hnn : ∀ p j j', 0 ≤ term p j j' := fun _ _ _ ↦ by dsimp [term]; split_ifs <;> norm_num
  change (∑ p ∈ domainID N R, ∑ j ∈ Finset.Ico p.1 (p.1 + (R - p.2)),
      ∑ j' ∈ Finset.Ico p.1 (p.1 + (R - p.2)), term p j j') ≠ 0 ↔ _
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦ hnn p j j']
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦ hnn _ j j']
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnn _ _ j']
  push Not
  simp [term]

private lemma nat_four_finset_eq_iff {p q r s a b d : ℕ}
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hd : 1 ≤ d) :
    ({p, q, r, s} : Finset ℕ) = {a, a + d, b, b + d} ↔
      p + s = q + r ∧
        ((d = q - p ∧ ((a = p ∧ b = r) ∨ (a = r ∧ b = p))) ∨
         (d = r - p ∧ ((a = p ∧ b = q) ∨ (a = q ∧ b = p)))) := by
  have hmem_iff : ({p, q, r, s} : Finset ℕ) = {a, a + d, b, b + d} ↔
      ((a = p ∨ a = q ∨ a = r ∨ a = s) ∧ (a + d = p ∨ a + d = q ∨ a + d = r ∨ a + d = s) ∧
       (b = p ∨ b = q ∨ b = r ∨ b = s) ∧ (b + d = p ∨ b + d = q ∨ b + d = r ∨ b + d = s) ∧
       (p = a ∨ p = a + d ∨ p = b ∨ p = b + d) ∧ (q = a ∨ q = a + d ∨ q = b ∨ q = b + d) ∧
       (r = a ∨ r = a + d ∨ r = b ∨ r = b + d) ∧ (s = a ∨ s = a + d ∨ s = b ∨ s = b + d)) := by
    constructor
    · intro hEq
      have hm (x : ℕ) : x ∈ ({p, q, r, s} : Finset ℕ) ↔
          x ∈ ({a, a + d, b, b + d} : Finset ℕ) := by rw [hEq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact ⟨(hm a).mpr (by simp), (hm (a + d)).mpr (by simp), (hm b).mpr (by simp),
        (hm (b + d)).mpr (by simp), (hm p).mp (by simp), (hm q).mp (by simp),
        (hm r).mp (by simp), (hm s).mp (by simp)⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hmem_iff]; omega

lemma monomialDeg_charVec_four {N : ℕ} {p q r s : Fin N}
    (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    monomialDeg (charVec ({p, q, r, s} : Finset (Fin N))) = 4 := by
  rw [monomialDeg_def, boolSupport_charVec]
  have hpq' : p.1 < q.1 := hpq; have hqr' : q.1 < r.1 := hqr; have hrs' : r.1 < s.1 := hrs
  rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega), Finset.card_singleton]

/-- Exact characterization of degree-$4$ monomials $x_p x_q x_r x_s$ ($p < q < r < s$) occurring
with nonzero coefficient in $f^{\text{bern}}_{N,R}$: for $R \le N$, the coefficient is nonzero
if and only if $p + s = q + r$ and $s - p < R$. -/
theorem mobiusCoeff_bernasconiFn_charVec_four_ne_zero_iff {N R : ℕ} (hRN : R ≤ N)
    {p q r s : Fin N} (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    mobiusCoeff (bernasconiFn N R) (charVec {p, q, r, s}) ≠ 0 ↔
      p.1 + s.1 = q.1 + r.1 ∧ s.1 - p.1 < R := by
  have hdeg := monomialDeg_charVec_four hpq hqr hrs
  rw [mobiusCoeff_bernasconiFn_ne_zero_iff_of_deg_four hdeg, boolSupport_charVec]
  have himg : ({p, q, r, s} : Finset (Fin N)).image Fin.val = {p.1, q.1, r.1, s.1} := by
    simp [Finset.image_insert]
  simp_rw [himg]
  have hpq' : p.1 < q.1 := hpq; have hqr' : q.1 < r.1 := hqr; have hrs' : r.1 < s.1 := hrs
  constructor
  · rintro ⟨⟨i, d⟩, hid, j, hj, j', hj', hEq⟩
    rw [mem_domainID_iff] at hid; rw [Finset.mem_Ico] at hj hj'
    rw [nat_four_finset_eq_iff hpq' hqr' hrs' hid.2.1] at hEq
    refine ⟨hEq.1, ?_⟩
    rcases hEq.2 with ⟨rfl, hjj'⟩ | ⟨rfl, hjj'⟩ <;> rcases hjj' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      omega
  · rintro ⟨hsum, hR⟩; have hsN : s.1 < N := s.2
    refine ⟨(s.1 + 1 - R, q.1 - p.1), mem_domainID_iff.mpr ⟨by omega, by omega, by omega⟩,
      p.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      r.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [nat_four_finset_eq_iff hpq' hqr' hrs' (by omega)]
    exact ⟨hsum, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- Every active degree-$4$ monomial $x_p x_q x_r x_s$ ($p < q < r < s$, $p + s = q + r$,
$s - p < R$) of $f^{\text{bern}}_{N,R}$ has strictly positive Möbius coefficient. -/
theorem mobiusCoeff_bernasconiFn_charVec_four_pos {N R : ℕ} (hRN : R ≤ N) {p q r s : Fin N}
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hsum : p.1 + s.1 = q.1 + r.1) (hR : s.1 - p.1 < R) :
    0 < mobiusCoeff (bernasconiFn N R) (charVec {p, q, r, s}) :=
  lt_of_le_of_ne'
    (mobiusCoeff_bernasconiFn_nonneg_of_deg_four (monomialDeg_charVec_four hpq hqr hrs))
    ((mobiusCoeff_bernasconiFn_charVec_four_ne_zero_iff hRN hpq hqr hrs).mpr ⟨hsum, hR⟩)

private lemma sum_pair_symm_ite_finset {α : Type*}
    (S : Finset α) {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (P : α → α → Prop) [∀ x y, Decidable (P x y)]
    (hP : ∀ x y : α, P x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    (∑ x ∈ S, ∑ y ∈ S, if P x y then (16 : ℝ) else 0) = 32 := by
  classical
  rw [← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hflt : (S ×ˢ S).filter (fun p : α × α ↦ P p.1 p.2) = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff, hP]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
      ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hb], h⟩⟩
  rw [hflt, Finset.card_pair (fun h ↦ hab (congr_arg Prod.fst h))]; norm_num

/-- In the Bernasconi specialization $R = N$, every active degree-$4$ monomial $x_p x_q x_r x_s$
($p < q < r < s$, $p + s = q + r$) has Möbius coefficient $64$. -/
theorem mobiusCoeff_bernasconiFn_charVec_four_self_eq {N : ℕ} {p q r s : Fin N}
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsum : p.1 + s.1 = q.1 + r.1) :
    mobiusCoeff (bernasconiFn N N) (charVec {p, q, r, s}) = 64 := by
  classical
  rw [mobiusCoeff_bernasconiFn_of_four_le (monomialDeg_charVec_four hpq hqr hrs).ge,
    boolSupport_charVec]
  have himg : ({p, q, r, s} : Finset (Fin N)).image Fin.val = {p.1, q.1, r.1, s.1} := by
    simp [Finset.image_insert]
  have hdom : domainID N N = {0} ×ˢ Finset.Ico 1 N := by
    unfold domainID; rw [show N + 1 - N = 1 by omega]; rfl
  rw [himg, hdom, Finset.sum_product, Finset.sum_singleton]
  simp only [Nat.zero_add]
  have hpq' : p.1 < q.1 := hpq; have hqr' : q.1 < r.1 := hqr
  have hrs' : r.1 < s.1 := hrs; have hsN : s.1 < N := s.2
  let d₁ : ℕ := q.1 - p.1; let d₂ : ℕ := r.1 - p.1
  have hd_term : ∀ d ∈ Finset.Ico 1 N,
      (∑ j ∈ Finset.Ico 0 (N - d), ∑ j' ∈ Finset.Ico 0 (N - d),
        if ({p.1, q.1, r.1, s.1} : Finset ℕ) = {j, j + d, j', j' + d}
        then (16 : ℝ) else 0) = if d = d₁ ∨ d = d₂ then 32 else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    by_cases h1 : d = d₁
    · simp only [h1, true_or, ↓reduceIte]; subst h1
      refine sum_pair_symm_ite_finset (Finset.Ico 0 (N - d₁)) (a := p.1) (b := r.1)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (by omega) _ fun j j' ↦ ?_
      rw [nat_four_finset_eq_iff hpq' hqr' hrs' hd1]; dsimp [d₁] at *; omega
    · by_cases h2 : d = d₂
      · simp only [h2, or_true, ↓reduceIte]; subst h2
        refine sum_pair_symm_ite_finset (Finset.Ico 0 (N - d₂)) (a := p.1) (b := q.1)
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (by omega) _ fun j j' ↦ ?_
        rw [nat_four_finset_eq_iff hpq' hqr' hrs' hd1]; dsimp [d₂] at *; omega
      · simp only [h1, h2, or_self, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
        have hnot : ({p.1, q.1, r.1, s.1} : Finset ℕ) ≠ {j, j + d, j', j' + d} := by
          rw [Ne, nat_four_finset_eq_iff hpq' hqr' hrs' hd1]; dsimp [d₁, d₂] at h1 h2; omega
        simp [hnot]
  rw [Finset.sum_congr rfl hd_term, ← Finset.sum_filter]
  have hflt : (Finset.Ico 1 N).filter (fun d ↦ d = d₁ ∨ d = d₂) = {d₁, d₂} := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_singleton, d₁, d₂]; omega
  rw [hflt, Finset.sum_pair (by dsimp [d₁, d₂]; omega)]; norm_num

/-- Finite set of nonzero degree-$4$ monomial exponents of $f^{\text{bern}}_{N,R}$. -/
noncomputable def bernasconiDeg4Monomials (N R : ℕ) : Finset (Fin N → Bool) := by
  classical exact Finset.univ.filter fun α : Fin N → Bool ↦
    monomialDeg α = 4 ∧ mobiusCoeff (bernasconiFn N R) α ≠ 0

/-- Finite set of all nonzero multilinear monomial exponents of $f^{\text{bern}}_{N,R}$. -/
noncomputable def bernasconiAllMonomials (N R : ℕ) : Finset (Fin N → Bool) := by
  classical exact Finset.univ.filter fun α : Fin N → Bool ↦ mobiusCoeff (bernasconiFn N R) α ≠ 0

lemma mem_bernasconiDeg4Monomials_iff {N R : ℕ} {α : Fin N → Bool} :
    α ∈ bernasconiDeg4Monomials N R ↔
      monomialDeg α = 4 ∧ mobiusCoeff (bernasconiFn N R) α ≠ 0 := by
  classical simp [bernasconiDeg4Monomials]

lemma mem_bernasconiAllMonomials_iff {N R : ℕ} {α : Fin N → Bool} :
    α ∈ bernasconiAllMonomials N R ↔ mobiusCoeff (bernasconiFn N R) α ≠ 0 := by
  classical simp [bernasconiAllMonomials]

lemma bernasconiDeg4Monomials_subset_all (N R : ℕ) :
    bernasconiDeg4Monomials N R ⊆ bernasconiAllMonomials N R := fun _ hα ↦
  mem_bernasconiAllMonomials_iff.mpr (mem_bernasconiDeg4Monomials_iff.mp hα).2

lemma monomialDeg_le_four_of_mem_bernasconiAllMonomials {N R : ℕ} {α : Fin N → Bool}
    (hα : α ∈ bernasconiAllMonomials N R) : monomialDeg α ≤ 4 :=
  (monomialDeg_le_polyDegree_of_ne_zero (mem_bernasconiAllMonomials_iff.mp hα)).trans
    (polyDegree_bernasconiFn_le_four N R)

/-- Monomial decomposition $f^{\text{bern}}_{N,R}(x) = \sum_{m=1}^t a_m g_{I_m,\varnothing}(x)$
over all nonzero multilinear monomials of $f^{\text{bern}}_{N,R}$. -/
theorem bernasconiFn_eq_sum_bernasconiAllMonomials (N R : ℕ) (x : Fin N → Bool) :
    bernasconiFn N R x =
      ∑ α ∈ bernasconiAllMonomials N R,
        mobiusCoeff (bernasconiFn N R) α * monomialFn (BooleanFunction.boolSupport α) x := by
  classical
  rw [show bernasconiFn N R x = evalCube (mobiusCoeff (bernasconiFn N R)) x from by
    rw [evalCube_mobiusCoeff], ← evalReal_toReal, evalReal_eq_sum]
  simp_rw [monomialFn_def]; symm
  refine Finset.sum_subset (Finset.subset_univ (bernasconiAllMonomials N R)) fun α _ hnot ↦ ?_
  rw [mem_bernasconiAllMonomials_iff, not_not] at hnot; rw [hnot, zero_mul]

/-- Objective function $\sum_{m=1}^t a_m z_{I_m}$ of `\eqref{ip_bernasconi_standard}`. -/
noncomputable def standardBernasconiIPObj (N R : ℕ) (z : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ α ∈ bernasconiAllMonomials N R, mobiusCoeff (bernasconiFn N R) α * z α

/-- Feasibility predicate for `\eqref{ip_bernasconi_standard}` for general `(N, R)`. -/
def StandardBernasconiIPFeasible (N R : ℕ) (x : Fin N → Bool) (z : (Fin N → Bool) → ℝ) : Prop :=
  (∀ α ∈ bernasconiAllMonomials N R, ∀ i ∈ BooleanFunction.boolSupport α, z α ≤ (x i).toReal) ∧
  (∀ α ∈ bernasconiAllMonomials N R,
    1 - z α ≤ ∑ i ∈ BooleanFunction.boolSupport α, (1 - (x i).toReal)) ∧
  (∀ α ∈ bernasconiAllMonomials N R, z α = 0 ∨ z α = 1)

/-- Exactness of `\eqref{ip_bernasconi_standard}`: $(x, z)$ is feasible iff
$z_\alpha = g_{\mathrm{supp}(\alpha), \varnothing}(x)$ for every
$\alpha \in \mathrm{bernasconiAllMonomials}\,N\,R$. -/
theorem standardBernasconiIPFeasible_iff (N R : ℕ) (x : Fin N → Bool)
    (z : (Fin N → Bool) → ℝ) :
    StandardBernasconiIPFeasible N R x z ↔
      ∀ α ∈ bernasconiAllMonomials N R, z α = monomialFn (BooleanFunction.boolSupport α) x := by
  unfold StandardBernasconiIPFeasible
  have hm1 : ∀ α : Fin N → Bool, monomialFn (BooleanFunction.boolSupport α) x ≤ 1 := fun _ ↦ by
    rw [monomialFn_eq_ite]; split_ifs <;> norm_num
  constructor
  · rintro ⟨hle, hge, hbin⟩ α hα
    have hz0 : 0 ≤ z α := by rcases hbin α hα with h | h <;> linarith
    have hz1 : z α ≤ 1 := by rcases hbin α hα with h | h <;> linarith
    exact (satisfiesFortet_toReal_iff _ ∅ x hz1).mp
      ⟨hle α hα, fun _ hj ↦ False.elim (Finset.notMem_empty _ hj), by simpa using hge α hα, hz0⟩
  · intro heq
    refine ⟨fun α hα i hi ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
    · rw [heq α hα]; exact ((satisfiesFortet_toReal_iff _ ∅ x (hm1 α)).mpr rfl).1 i hi
    · rw [heq α hα]; simpa using ((satisfiesFortet_toReal_iff _ ∅ x (hm1 α)).mpr rfl).2.2.1
    · rw [heq α hα, monomialFn_eq_ite]; split_ifs <;> simp

/-- For every feasible point $(x, z)$ of `\eqref{ip_bernasconi_standard}`, the IP objective
equals $f^{\text{bern}}_{N,R}(x)$. -/
theorem standardBernasconiIPObj_eq_bernasconiFn_of_feasible {N R : ℕ}
    {x : Fin N → Bool} {z : (Fin N → Bool) → ℝ} (h : StandardBernasconiIPFeasible N R x z) :
    standardBernasconiIPObj N R z = bernasconiFn N R x := by
  have heq := (standardBernasconiIPFeasible_iff N R x z).mp h
  unfold standardBernasconiIPObj; rw [bernasconiFn_eq_sum_bernasconiAllMonomials]
  exact Finset.sum_congr rfl fun α hα ↦ by rw [heq α hα]

/-- Every binary vector $x \in \{0, 1\}^N$ lifts canonically to a feasible solution of
`\eqref{ip_bernasconi_standard}`. -/
theorem standardBernasconiIPFeasible_canonical (N R : ℕ) (x : Fin N → Bool) :
    StandardBernasconiIPFeasible N R x
      (fun α ↦ monomialFn (BooleanFunction.boolSupport α) x) :=
  (standardBernasconiIPFeasible_iff N R x _).mpr fun _ _ ↦ rfl

/-- Exact equivalence of objective value sets between `\eqref{ip_bernasconi_standard}` and
`\eqref{minlp_bernasconi}` for general `(N, R)`. -/
theorem standardBernasconiIPObj_image_eq_range_bernasconiFn (N R : ℕ) :
    {v : ℝ | ∃ (x : Fin N → Bool) (z : (Fin N → Bool) → ℝ),
      StandardBernasconiIPFeasible N R x z ∧ standardBernasconiIPObj N R z = v} =
      Set.range (bernasconiFn N R) := by
  ext v; simp only [Set.mem_ofPred, Set.mem_range]
  refine ⟨fun ⟨x, z, hz, hv⟩ ↦ ⟨x,
    hv ▸ (standardBernasconiIPObj_eq_bernasconiFn_of_feasible hz).symm⟩,
    fun ⟨x, hv⟩ ↦ ⟨x, _, standardBernasconiIPFeasible_canonical N R x,
      hv ▸ standardBernasconiIPObj_eq_bernasconiFn_of_feasible
        (standardBernasconiIPFeasible_canonical N R x)⟩⟩

/-- Exact equivalence of objective value sets between `\eqref{ip_bernasconi_standard}` and the
spin problem `\eqref{model_bernasconi}` for general `(N, R)`. -/
theorem standardBernasconiIPObj_image_eq_spinObj (N R : ℕ) :
    {v : ℝ | ∃ (x : Fin N → Bool) (z : (Fin N → Bool) → ℝ),
      StandardBernasconiIPFeasible N R x z ∧ standardBernasconiIPObj N R z = v} =
      {v : ℝ | ∃ s : Fin N → ℝ, IsSpinVector N s ∧ bernasconiSpinObj N R s = v} :=
  (standardBernasconiIPObj_image_eq_range_bernasconiFn N R).trans
    (bernasconiSpinObj_image_eq_range_bernasconiFn N R).symm

/-- Number of binary variables $N + t$ in `\eqref{ip_bernasconi_standard}`. -/
noncomputable def standardBernasconiIPNumVars (N R : ℕ) : ℕ :=
  N + (bernasconiAllMonomials N R).card

/-- Number of linear inequality constraints $\sum_{m=1}^t (|I_m| + 1)$ in the standard monomial
IP `\eqref{ip_bernasconi_standard}`. -/
noncomputable def standardBernasconiIPNumConstraints (N R : ℕ) : ℕ :=
  ∑ α ∈ bernasconiAllMonomials N R, (monomialDeg α + 1)

end MonomialsAndStandardIP

end Papers.arxiv_2301_06207
