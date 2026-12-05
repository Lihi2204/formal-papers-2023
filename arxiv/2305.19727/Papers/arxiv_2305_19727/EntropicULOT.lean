module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.StrongDuality

/-!
# Entropic Double Regularization and Algorithm 7 Outer Proximal Step

Formalizes Appendix C.4 (`appendix.tex` lines 358–404) entropic double regularization, KL–entropy
absorption identities, unconditional attainment and uniqueness for the entropic proximal
subproblem, the Algorithm 7 outer proximal step operator
`ulotEntropicProxStep`, and Case-1 counterexamples for *Unbalanced Low-rank Optimal Transport
Solvers* (`arXiv:2305.19727v1`). Uses standard Lean axioms; see `Papers/arxiv_2305_19727/README.md`
and `README.md#formalization-notes`.

## Source correspondence

- `sections/appendix.tex`:
  - Double-regularized ULOT problem, KL–entropy absorption, and Algorithm 7 `\label{alg-prox-uelot}`
    (lines 358–404): `entropyAtom`, `entropicStepSize`, `klAtom_sub_entropyAtom_eq`,
    `entropicKernelMat`, `entropicKernelVec`, `entropyVec`, `entropyMat`, `entropyTuple`,
    `ulotEntropicFactoredObj`, `ulotEntropic`, `bddBelow_ulotEntropic`,
    `klDivMat_sub_entropyMat_eq`, `klDivVec_sub_entropyVec_eq`, `entropicAbsorptionConst`,
    `klDivTuple_sub_entropyTuple_eq`, `barycenterEntropicObj`,
    `barycenterEntropicObj_eq_barycenterPrimalObj_add_const`, `isMinOn_barycenterEntropicObj_iff`,
    `barycenterEntropic_attained_and_unique`, `IsUlotEntropicProxStep`, `ulotEntropicProxStep`,
    `ulotEntropicProxStep_spec`, `exists_ulotEntropicProxStep_nonvacuous`.

## Formalization Notes

- In `sections/appendix.tex` (lines 370, 380), `+ \varepsilon H(\bm{\zeta})` is printed with `+`
  instead of `- \varepsilon H(\bm{\zeta})` (`exists_counterexample_plus_eps_entropy`), and on line
  397 Algorithm 7 overwrites `γ ← 1 / (1 / γ + ε)` before computing `exp(-γ ∇)` and `ξ^{γ_ε / γ}`
  (`exists_counterexample_alg_prox_uelot_overwrite`).
-/

public section

noncomputable section

open Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_19727

/-! ### 1. Double Regularization: Low-Rank Structure and Entropy -/

section EntropicRegularization

/-- Scalar Boltzmann–Shannon entropy integrand `-p (log p - 1)` (`0 * (log 0 - 1) = 0`). -/
def entropyAtom (p : ℝ) : ℝ := -p * (Real.log p - 1)
theorem entropyAtom_def (p : ℝ) : entropyAtom p = -p * (Real.log p - 1) := (rfl)
@[simp, grind =] theorem entropyAtom_zero : entropyAtom 0 = 0 := by simp [entropyAtom]
@[simp, grind =] theorem entropyAtom_one : entropyAtom 1 = 1 := by simp [entropyAtom]

/-- Exact relation `-entropyAtom p = klAtom p 1 - 1` expressing scalar entropy via KL to `1`. -/
theorem neg_entropyAtom_eq_klAtom_sub_one (p : ℝ) : -entropyAtom p = klAtom p 1 - 1 := by
  rw [entropyAtom_def, klAtom_def, div_one]; ring

/-- Upper bound `entropyAtom p ≤ 1` for every `p ≥ 0` via nonnegativity of `klAtom p 1`. -/
theorem entropyAtom_le_one {p : ℝ} (hp : 0 ≤ p) : entropyAtom p ≤ 1 := by
  linarith [neg_entropyAtom_eq_klAtom_sub_one p, klAtom_nonneg hp zero_lt_one]

/-- Effective entropic proximal step size `γ_ε = 1 / (1 / γ + ε)`. -/
def entropicStepSize (γ ε : ℝ) : ℝ := 1 / (1 / γ + ε)
theorem entropicStepSize_def (γ ε : ℝ) : entropicStepSize γ ε = 1 / (1 / γ + ε) := (rfl)

/-- Strict positivity of `entropicStepSize γ ε` when `γ > 0` and `ε ≥ 0`. -/
theorem entropicStepSize_pos {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) : 0 < entropicStepSize γ ε :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg (one_div_pos.mpr hγ) hε)

/-- Reciprocal identity `1 / γ_ε = 1 / γ + ε`. -/
theorem one_div_entropicStepSize (γ ε : ℝ) : 1 / entropicStepSize γ ε = 1 / γ + ε :=
  one_div_one_div (1 / γ + ε)

/-- **Scalar KL–Entropy Absorption Identity**. -/
theorem klAtom_sub_entropyAtom_eq {p ξ γ ε : ℝ} (hp : 0 ≤ p) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hε : 0 ≤ ε) :
    (1 / γ) * klAtom p ξ - ε * entropyAtom p =
      (1 / entropicStepSize γ ε) * klAtom p (ξ ^ (entropicStepSize γ ε / γ)) +
        ((1 / γ) * ξ - (1 / entropicStepSize γ ε) * ξ ^ (entropicStepSize γ ε / γ)) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp only [klAtom_zero_left, entropyAtom_zero, mul_zero, sub_zero]; ring
  · have hγε := entropicStepSize_pos hγ hε
    rw [klAtom_eq_mul_log_sub hp' hξ, klAtom_eq_mul_log_sub hp' (rpow_pos_of_pos hξ _),
      log_rpow hξ, entropyAtom_def, one_div_entropicStepSize]
    have hmul : (1 / γ + ε) * (entropicStepSize γ ε / γ) = 1 / γ := by
      rw [← one_div_entropicStepSize, ← mul_div_assoc, one_div_mul_cancel hγε.ne']
    linear_combination (p * log ξ) * hmul

/-- **Counterexample to `+ ε H` Absorption**: `+ ε * entropyAtom p` fails to absorb. -/
theorem exists_counterexample_plus_eps_entropy :
    ∃ (γ ε ξ p₁ p₂ : ℝ), 0 < γ ∧ 0 < ε ∧ 0 < ξ ∧ 0 < p₁ ∧ 0 < p₂ ∧
      ((1 / γ) * klAtom p₁ ξ + ε * entropyAtom p₁ -
          (1 / entropicStepSize γ ε) * klAtom p₁ (ξ ^ (entropicStepSize γ ε / γ))) ≠
        ((1 / γ) * klAtom p₂ ξ + ε * entropyAtom p₂ -
          (1 / entropicStepSize γ ε) * klAtom p₂ (ξ ^ (entropicStepSize γ ε / γ))) := by
  refine ⟨1, 1, 1, 1, exp 1, one_pos, one_pos, one_pos, one_pos, exp_pos 1, ?_⟩
  simp only [one_div_entropicStepSize, one_rpow, klAtom_self one_pos,
    klAtom_eq_mul_log_sub (exp_pos 1) one_pos, log_exp, log_one, entropyAtom_def]; norm_num

variable {ι κ ρ : Type*}

/-- Damped entropic proximal matrix kernel `Ξ_ε = Ξ^{γ_ε / γ}`. -/
def entropicKernelMat (γ ε : ℝ) (Ξ : Matrix ι ρ ℝ) : Matrix ι ρ ℝ :=
  Matrix.of fun i l ↦ (Ξ i l) ^ (entropicStepSize γ ε / γ)
theorem entropicKernelMat_def (γ ε : ℝ) (Ξ : Matrix ι ρ ℝ) :
    entropicKernelMat γ ε Ξ = Matrix.of fun i l ↦ (Ξ i l) ^ (entropicStepSize γ ε / γ) := (rfl)
@[simp, grind =] theorem entropicKernelMat_apply (γ ε : ℝ) (Ξ : Matrix ι ρ ℝ) (i : ι) (l : ρ) :
    entropicKernelMat γ ε Ξ i l = (Ξ i l) ^ (entropicStepSize γ ε / γ) := (rfl)

/-- Damped entropic proximal vector kernel `ξ_ε = ξ^{γ_ε / γ}`. -/
def entropicKernelVec (γ ε : ℝ) (ξ : ρ → ℝ) (l : ρ) : ℝ := (ξ l) ^ (entropicStepSize γ ε / γ)
theorem entropicKernelVec_def (γ ε : ℝ) (ξ : ρ → ℝ) :
    entropicKernelVec γ ε ξ = fun l ↦ (ξ l) ^ (entropicStepSize γ ε / γ) := (rfl)
@[simp, grind =] theorem entropicKernelVec_apply (γ ε : ℝ) (ξ : ρ → ℝ) (l : ρ) :
    entropicKernelVec γ ε ξ l = (ξ l) ^ (entropicStepSize γ ε / γ) := (rfl)

/-- Strict positivity of `entropicKernelMat γ ε Ξ` when `Ξ > 0`. -/
theorem isPosMat_entropicKernelMat (γ ε : ℝ) {Ξ : Matrix ι ρ ℝ} (hΞ : IsPosMat Ξ) :
    IsPosMat (entropicKernelMat γ ε Ξ) :=
  isPosMat_iff.mpr fun i l ↦ rpow_pos_of_pos (isPosMat_iff.mp hΞ i l) _

/-- Strict positivity of `entropicKernelVec γ ε ξ` when `ξ > 0`. -/
theorem isPosVec_entropicKernelVec (γ ε : ℝ) {ξ : ρ → ℝ} (hξ : IsPosVec ξ) :
    IsPosVec (entropicKernelVec γ ε ξ) :=
  isPosVec_iff.mpr fun l ↦ rpow_pos_of_pos (isPosVec_iff.mp hξ l) _

variable [Fintype ι] [Fintype κ]

/-- Vector entropy `H(p) = -∑ i, p_i (log p_i - 1)`. -/
def entropyVec (p : ι → ℝ) : ℝ := ∑ i, entropyAtom (p i)
theorem entropyVec_def (p : ι → ℝ) : entropyVec p = ∑ i, entropyAtom (p i) := (rfl)

/-- Matrix entropy `H(P) = -∑ i, ∑ j, P_{i, j} (log P_{i, j} - 1)`. -/
def entropyMat (P : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, entropyAtom (P i j)
theorem entropyMat_def (P : Matrix ι κ ℝ) : entropyMat P = ∑ i, ∑ j, entropyAtom (P i j) := (rfl)

private lemma entropyMat_le_card {α β : Type*} [Fintype α] [Fintype β] {P : Matrix α β ℝ}
    (hP : IsNonnegMat P) : entropyMat P ≤ (Fintype.card α : ℝ) * Fintype.card β := by
  have h1 : ∑ i : α, ∑ j : β, entropyAtom (P i j) ≤ ∑ _i : α, ∑ _j : β, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      entropyAtom_le_one (isNonnegMat_iff.mp hP i j)
  rw [entropyMat_def]; exact h1.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])

/-- Joint tuple entropy `H(Q, R, g) = H(Q) + H(R) + H(g)` on factor tuples `(Q, R, g) ∈ Π_r`. -/
def entropyTuple [Fintype ρ] (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : ℝ :=
  entropyMat Q + entropyMat R + entropyVec g
theorem entropyTuple_def [Fintype ρ] (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    entropyTuple Q R g = entropyMat Q + entropyMat R + entropyVec g := (rfl)

/-- Double-regularized factored ULOT objective on `Π_r`:
`ℒ_C(Q, R, g) + τ₁ KL(Q 1_r | a) + τ₂ KL(R 1_r | b) - ε H(Q, R, g)`. -/
def ulotEntropicFactoredObj [Fintype ρ] (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (τ₁ τ₂ ε : ℝ) (ζ : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)) : ℝ :=
  linearFactoredCost C ζ.1 ζ.2.1 ζ.2.2 + marginalPenalty τ₁ τ₂ a b ζ.1 ζ.2.1 -
    ε * entropyTuple ζ.1 ζ.2.1 ζ.2.2
theorem ulotEntropicFactoredObj_def [Fintype ρ] (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (τ₁ τ₂ ε : ℝ) (ζ : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)) :
    ulotEntropicFactoredObj C a b τ₁ τ₂ ε ζ = linearFactoredCost C ζ.1 ζ.2.1 ζ.2.2 +
      marginalPenalty τ₁ τ₂ a b ζ.1 ζ.2.1 - ε * entropyTuple ζ.1 ζ.2.1 ζ.2.2 := (rfl)

/-- Double-regularized ULOT value `ULOT_{r, ε}(μ, ν)` over `Π_r`. -/
def ulotEntropic (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ ε : ℝ)
    (ρ : Type*) [Fintype ρ] : ℝ :=
  sInf (ulotEntropicFactoredObj C a b τ₁ τ₂ ε '' lowRankFactorSet ι κ ρ)
theorem ulotEntropic_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ ε : ℝ)
    (ρ : Type*) [Fintype ρ] : ulotEntropic C a b τ₁ τ₂ ε ρ =
      sInf (ulotEntropicFactoredObj C a b τ₁ τ₂ ε '' lowRankFactorSet ι κ ρ) := (rfl)

/-- **Bounded-Below and Nonemptiness Guard for `ulotEntropic`**. -/
theorem bddBelow_ulotEntropic (ρ : Type*) [Fintype ρ] {C : Matrix ι κ ℝ} (hC : IsNonnegMat C)
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b)
    {τ₁ τ₂ ε : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hε : 0 ≤ ε) :
    let B := -(ε * ((Fintype.card ι * Fintype.card ρ : ℝ) +
      Fintype.card κ * Fintype.card ρ + Fintype.card ρ))
    (∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      B ≤ ulotEntropicFactoredObj C a b τ₁ τ₂ ε (Q, R, g)) ∧
      BddBelow (ulotEntropicFactoredObj C a b τ₁ τ₂ ε '' lowRankFactorSet ι κ ρ) ∧
      (ulotEntropicFactoredObj C a b τ₁ τ₂ ε '' lowRankFactorSet ι κ ρ).Nonempty ∧
      B ≤ ulotEntropic C a b τ₁ τ₂ ε ρ := by
  intro B
  have hpt : ∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      B ≤ ulotEntropicFactoredObj C a b τ₁ τ₂ ε (Q, R, g) := by
    intro Q R g hζ; rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩
    have hfact_nn : 0 ≤ ulotFactoredObj C a b τ₁ τ₂ (Q, R, g) := by
      rw [← uotObj_factoredCoupling_eq_ulotFactoredObj C a b τ₁ τ₂ hζ]
      exact (bddBelow_ulot ρ hC ha hb hτ₁ hτ₂).1 _ (isNonnegMat_factoredCoupling hQ hR hg)
    have hH : entropyTuple Q R g ≤ (Fintype.card ι * Fintype.card ρ : ℝ) +
        Fintype.card κ * Fintype.card ρ + Fintype.card ρ := by
      have hHg : entropyVec g ≤ Fintype.card ρ := by
        rw [entropyVec_def]
        exact (Finset.sum_le_sum fun l _ ↦ entropyAtom_le_one (isNonnegVec_iff.mp hg l) :
          _ ≤ ∑ _ : ρ, (1 : ℝ)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      rw [entropyTuple_def]; linarith [entropyMat_le_card hQ, entropyMat_le_card hR, hHg]
    rw [ulotEntropicFactoredObj_def]; rw [ulotFactoredObj_def] at hfact_nn
    dsimp only [B]; linarith [mul_le_mul_of_nonneg_left hH hε]
  have hne : (ulotEntropicFactoredObj C a b τ₁ τ₂ ε '' lowRankFactorSet ι κ ρ).Nonempty :=
    ⟨_, ⟨(0, 0, 0), mem_lowRankFactorSet_iff.mpr ⟨isNonnegMat_iff.mpr fun _ _ ↦ le_rfl,
      isNonnegMat_iff.mpr fun _ _ ↦ le_rfl, isNonnegVec_iff.mpr fun _ ↦ le_rfl,
      funext fun _ ↦ by simp [Matrix.colSum_apply],
      funext fun _ ↦ by simp [Matrix.colSum_apply]⟩, rfl⟩⟩
  have hbd : ∀ y ∈ ulotEntropicFactoredObj C a b τ₁ τ₂ ε '' lowRankFactorSet ι κ ρ, B ≤ y :=
    fun _ ⟨⟨Q, R, g⟩, hζ, h⟩ ↦ h ▸ hpt Q R g hζ
  exact ⟨hpt, ⟨B, hbd⟩, hne, by rw [ulotEntropic_def]; exact le_csInf hne hbd⟩

variable [Fintype ρ]

/-- **Matrix KL–Entropy Absorption Identity**. -/
theorem klDivMat_sub_entropyMat_eq {Q Ξ : Matrix ι ρ ℝ} {γ ε : ℝ}
    (hQ : IsNonnegMat Q) (hΞ : IsPosMat Ξ) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    (1 / γ) * klDivMat Q Ξ - ε * entropyMat Q =
      (1 / entropicStepSize γ ε) * klDivMat Q (entropicKernelMat γ ε Ξ) +
        ((1 / γ) * matMass Ξ -
          (1 / entropicStepSize γ ε) * matMass (entropicKernelMat γ ε Ξ)) := by
  simp only [klDivMat_def, entropyMat_def, matMass_def, entropicKernelMat_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
    klAtom_sub_entropyAtom_eq (isNonnegMat_iff.mp hQ i l) (isPosMat_iff.mp hΞ i l) hγ hε

/-- **Vector KL–Entropy Absorption Identity**. -/
theorem klDivVec_sub_entropyVec_eq {g ξ : ρ → ℝ} {γ ε : ℝ}
    (hg : IsNonnegVec g) (hξ : IsPosVec ξ) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    (1 / γ) * klDivVec g ξ - ε * entropyVec g =
      (1 / entropicStepSize γ ε) * klDivVec g (entropicKernelVec γ ε ξ) +
        ((1 / γ) * vecMass ξ -
          (1 / entropicStepSize γ ε) * vecMass (entropicKernelVec γ ε ξ)) := by
  simp only [klDivVec_def, entropyVec_def, vecMass_def, entropicKernelVec_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦
    klAtom_sub_entropyAtom_eq (isNonnegVec_iff.mp hg l) (isPosVec_iff.mp hξ l) hγ hε

/-- Constant absorbed when rewriting `(1 / γ) KL(ζ, ξ) - ε H(ζ)` into `(1 / γ_ε) KL(ζ, ξ_ε)`. -/
def entropicAbsorptionConst (γ ε : ℝ) (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ)
    (ξ₃ : ρ → ℝ) : ℝ :=
  ((1 / γ) * matMass Ξ₁ - (1 / entropicStepSize γ ε) * matMass (entropicKernelMat γ ε Ξ₁)) +
    ((1 / γ) * matMass Ξ₂ - (1 / entropicStepSize γ ε) * matMass (entropicKernelMat γ ε Ξ₂)) +
    ((1 / γ) * vecMass ξ₃ - (1 / entropicStepSize γ ε) * vecMass (entropicKernelVec γ ε ξ₃))
theorem entropicAbsorptionConst_def (γ ε : ℝ) (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ)
    (ξ₃ : ρ → ℝ) : entropicAbsorptionConst γ ε Ξ₁ Ξ₂ ξ₃ =
      ((1 / γ) * matMass Ξ₁ - (1 / entropicStepSize γ ε) * matMass (entropicKernelMat γ ε Ξ₁)) +
        ((1 / γ) * matMass Ξ₂ - (1 / entropicStepSize γ ε) * matMass (entropicKernelMat γ ε Ξ₂)) +
        ((1 / γ) * vecMass ξ₃ -
          (1 / entropicStepSize γ ε) * vecMass (entropicKernelVec γ ε ξ₃)) := (rfl)

/-- **Tuple KL–Entropy Absorption Identity**. -/
theorem klDivTuple_sub_entropyTuple_eq {Q Ξ₁ : Matrix ι ρ ℝ} {R Ξ₂ : Matrix κ ρ ℝ}
    {g ξ₃ : ρ → ℝ} {γ ε : ℝ} (hQ : IsNonnegMat Q) (hR : IsNonnegMat R) (hg : IsNonnegVec g)
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    (1 / γ) * klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ - ε * entropyTuple Q R g =
      (1 / entropicStepSize γ ε) * klDivTuple Q (entropicKernelMat γ ε Ξ₁)
          R (entropicKernelMat γ ε Ξ₂) g (entropicKernelVec γ ε ξ₃) +
        entropicAbsorptionConst γ ε Ξ₁ Ξ₂ ξ₃ := by
  simp only [klDivTuple_def, entropyTuple_def, entropicAbsorptionConst_def]
  linarith [klDivMat_sub_entropyMat_eq hQ hΞ₁ hγ hε, klDivMat_sub_entropyMat_eq hR hΞ₂ hγ hε,
    klDivVec_sub_entropyVec_eq hg hξ₃ hγ hε]

/-- Proximal KL barycenter objective with entropic regularization. -/
def barycenterEntropicObj (γ ε τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : ℝ :=
  (1 / γ) * klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ - ε * entropyTuple Q R g + marginalPenalty τ₁ τ₂ a b Q R
theorem barycenterEntropicObj_def (γ ε τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    barycenterEntropicObj γ ε τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g =
      (1 / γ) * klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ - ε * entropyTuple Q R g +
        marginalPenalty τ₁ τ₂ a b Q R := (rfl)

/-- **Reduction of Entropic Proximal Subproblem to Standard Proximal Subproblem**. -/
theorem barycenterEntropicObj_eq_barycenterPrimalObj_add_const {γ ε : ℝ} (τ₁ τ₂ : ℝ)
    (a : ι → ℝ) (b : κ → ℝ) {Ξ₁ : Matrix ι ρ ℝ} {Ξ₂ : Matrix κ ρ ℝ} {ξ₃ : ρ → ℝ}
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hQ : IsNonnegMat Q) (hR : IsNonnegMat R) (hg : IsNonnegVec g)
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    barycenterEntropicObj γ ε τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g =
      barycenterPrimalObj (entropicStepSize γ ε) τ₁ τ₂ a b (entropicKernelMat γ ε Ξ₁)
        (entropicKernelMat γ ε Ξ₂) (entropicKernelVec γ ε ξ₃) Q R g +
        entropicAbsorptionConst γ ε Ξ₁ Ξ₂ ξ₃ := by
  rw [barycenterEntropicObj_def, barycenterPrimalObj_def,
    klDivTuple_sub_entropyTuple_eq hQ hR hg hΞ₁ hΞ₂ hξ₃ hγ hε]; ring

/-- **Equivalence of Minimizers for the Entropic Proximal Subproblem**. -/
theorem isMinOn_barycenterEntropicObj_iff {γ ε : ℝ} (τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {Ξ₁ : Matrix ι ρ ℝ} {Ξ₂ : Matrix κ ρ ℝ} {ξ₃ : ρ → ℝ}
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃) (hγ : 0 < γ) (hε : 0 ≤ ε)
    {ζ₀ : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)} (hζ₀ : ζ₀ ∈ lowRankFactorSet ι κ ρ) :
    IsMinOn (fun ζ ↦ barycenterEntropicObj γ ε τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2)
        (lowRankFactorSet ι κ ρ) ζ₀ ↔
      IsMinOn (fun ζ ↦ barycenterPrimalObj (entropicStepSize γ ε) τ₁ τ₂ a b
          (entropicKernelMat γ ε Ξ₁) (entropicKernelMat γ ε Ξ₂) (entropicKernelVec γ ε ξ₃)
          ζ.1 ζ.2.1 ζ.2.2) (lowRankFactorSet ι κ ρ) ζ₀ := by
  rcases mem_lowRankFactorSet_iff.mp hζ₀ with ⟨hQ₀, hR₀, hg₀, _, _⟩
  refine forall_congr' fun ζ ↦ imp_congr_right fun hζ ↦ ?_
  rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩; simp only [Set.mem_ofPred_eq]
  rw [barycenterEntropicObj_eq_barycenterPrimalObj_add_const τ₁ τ₂ a b hQ₀ hR₀ hg₀ hΞ₁ hΞ₂ hξ₃ hγ
      hε, barycenterEntropicObj_eq_barycenterPrimalObj_add_const τ₁ τ₂ a b hQ hR hg hΞ₁ hΞ₂ hξ₃
      hγ hε, add_le_add_iff_right]

/-- **Unconditional Attainment, Positivity, KKT Characterization, Strong Duality, and Uniqueness
for the Entropic Proximal Subproblem**. -/
theorem barycenterEntropic_attained_and_unique [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ ε τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) :
    let γ_eps := entropicStepSize γ ε; let Ξ₁_eps := entropicKernelMat γ ε Ξ₁
    let Ξ₂_eps := entropicKernelMat γ ε Ξ₂; let ξ₃_eps := entropicKernelVec γ ε ξ₃
    ∃ (QStar : Matrix ι ρ ℝ) (RStar : Matrix κ ρ ℝ) (gStar : ρ → ℝ)
      (f₁Star : ι → ℝ) (h₁Star : ρ → ℝ) (f₂Star : κ → ℝ) (h₂Star : ρ → ℝ),
      (QStar, RStar, gStar) ∈ posLowRankFactorSet ι κ ρ ∧
      QStar = dualPrimalQ γ_eps Ξ₁_eps f₁Star h₁Star ∧
      RStar = dualPrimalR γ_eps Ξ₂_eps f₂Star h₂Star ∧
      gStar = dualPrimalG γ_eps ξ₃_eps h₁Star h₂Star ∧
      IsMinOn (fun ζ ↦ barycenterEntropicObj γ ε τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2)
        (lowRankFactorSet ι κ ρ) (QStar, RStar, gStar) ∧
      IsLeast ((fun ζ ↦ barycenterEntropicObj γ ε τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2) ''
          lowRankFactorSet ι κ ρ)
        (barycenterEntropicObj γ ε τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar) ∧
      barycenterEntropicObj γ ε τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar =
        barycenterDualObj γ_eps τ₁ τ₂ a b Ξ₁_eps Ξ₂_eps ξ₃_eps f₁Star h₁Star f₂Star h₂Star +
          entropicAbsorptionConst γ ε Ξ₁ Ξ₂ ξ₃ ∧
      (∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
        barycenterEntropicObj γ ε τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g =
          barycenterEntropicObj γ ε τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar →
        Q = QStar ∧ R = RStar ∧ g = gStar) ∧
      sInf ((fun ζ ↦ barycenterEntropicObj γ ε τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2) ''
          lowRankFactorSet ι κ ρ) =
        sSup (Set.range fun p : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) ↦
            barycenterDualObj γ_eps τ₁ τ₂ a b Ξ₁_eps Ξ₂_eps ξ₃_eps p.1 p.2.1 p.2.2.1 p.2.2.2) +
          entropicAbsorptionConst γ ε Ξ₁ Ξ₂ ξ₃ := by
  intro γ_eps Ξ₁_eps Ξ₂_eps ξ₃_eps
  obtain ⟨QStar, RStar, gStar, f₁Star, h₁Star, f₂Star, h₂Star,
      hpos, hQ, hR, hg, hleast, _, hgap, huniq, hsInf⟩ :=
    barycenterPrimal_attained_and_strongDuality (entropicStepSize_pos hγ hε) hτ₁ hτ₂ ha hb
      (isPosMat_entropicKernelMat γ ε hΞ₁) (isPosMat_entropicKernelMat γ ε hΞ₂)
      (isPosVec_entropicKernelVec γ ε hξ₃)
  have hmem := (mem_posLowRankFactorSet_iff.mp hpos).1
  rcases mem_lowRankFactorSet_iff.mp hmem with ⟨hQ_nn, hR_nn, hg_nn, _, _⟩
  have hmin_ent := (isMinOn_barycenterEntropicObj_iff τ₁ τ₂ a b hΞ₁ hΞ₂ hξ₃ hγ hε hmem).mpr
    fun ζ hζ ↦ hleast.2 ⟨ζ, hζ, rfl⟩
  have hleast_ent : IsLeast ((fun ζ ↦ barycenterEntropicObj γ ε τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
      ζ.1 ζ.2.1 ζ.2.2) '' lowRankFactorSet ι κ ρ) _ :=
    ⟨⟨(QStar, RStar, gStar), hmem, rfl⟩, fun _ ⟨ζ, hζ, h⟩ ↦ h ▸ hmin_ent hζ⟩
  have hshift := barycenterEntropicObj_eq_barycenterPrimalObj_add_const τ₁ τ₂ a b
    hQ_nn hR_nn hg_nn hΞ₁ hΞ₂ hξ₃ hγ hε
  refine ⟨QStar, RStar, gStar, f₁Star, h₁Star, f₂Star, h₂Star, hpos, hQ, hR, hg, hmin_ent,
    hleast_ent, by rw [hshift, hgap], fun Q R g hζ hEq ↦ ?_,
    by rw [hleast_ent.csInf_eq]; dsimp only; rw [hshift, ← hleast.csInf_eq, hsInf]⟩
  rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ', hR', hg', _, _⟩
  rw [barycenterEntropicObj_eq_barycenterPrimalObj_add_const τ₁ τ₂ a b
      hQ' hR' hg' hΞ₁ hΞ₂ hξ₃ hγ hε, hshift, add_right_cancel_iff] at hEq
  exact huniq Q R g hζ hEq

/-- Specification predicate for a single outer mirror-descent iteration of the entropic ULOT
proximal solver: given current iterate `(Q, R, g)` and adaptive step size
`γ = adaptiveStepSize γ₀ C Q R g`, the next iterate `(Q', R', g') ∈ Π_r` minimizes the entropic
proximal KL barycenter objective around `(ulotKernelQ γ ..., ulotKernelR γ ...,
ulotKernelG γ ...)`. -/
def IsUlotEntropicProxStep (γ₀ ε τ₁ τ₂ : ℝ) (C : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (Q' : Matrix ι ρ ℝ) (R' : Matrix κ ρ ℝ) (g' : ρ → ℝ) : Prop :=
  let γ := adaptiveStepSize γ₀ C Q R g
  (Q', R', g') ∈ lowRankFactorSet ι κ ρ ∧
    IsMinOn (fun ζ ↦ barycenterEntropicObj γ ε τ₁ τ₂ a b (ulotKernelQ γ C Q R g)
        (ulotKernelR γ C Q R g) (ulotKernelG γ C Q R g) ζ.1 ζ.2.1 ζ.2.2)
      (lowRankFactorSet ι κ ρ) (Q', R', g')

theorem isUlotEntropicProxStep_def (γ₀ ε τ₁ τ₂ : ℝ) (C : Matrix ι κ ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (Q' : Matrix ι ρ ℝ) (R' : Matrix κ ρ ℝ) (g' : ρ → ℝ) :
    IsUlotEntropicProxStep γ₀ ε τ₁ τ₂ C a b Q R g Q' R' g' =
      (let γ := adaptiveStepSize γ₀ C Q R g
       (Q', R', g') ∈ lowRankFactorSet ι κ ρ ∧
         IsMinOn (fun ζ ↦ barycenterEntropicObj γ ε τ₁ τ₂ a b (ulotKernelQ γ C Q R g)
             (ulotKernelR γ C Q R g) (ulotKernelG γ C Q R g) ζ.1 ζ.2.1 ζ.2.2)
           (lowRankFactorSet ι κ ρ) (Q', R', g')) := (rfl)

/-- Canonical exact outer proximal step operator for the entropic ULOT solver: given
`γ₀, τ₁, τ₂ > 0`, `ε ≥ 0`, strictly positive marginals `a, b > 0`, and strictly positive current
iterates `(Q, R, g)` with nonzero gradient norm, returns the unique global minimizer
`(Q', R', g') ∈ Π_r⁺` of the entropic proximal KL barycenter subproblem. -/
def ulotEntropicProxStep [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ₀ ε τ₁ τ₂ : ℝ} (hγ₀ : 0 < γ₀) (hε : 0 ≤ ε) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Q : Matrix ι ρ ℝ} (hQ : IsPosMat Q) {R : Matrix κ ρ ℝ} (hR : IsPosMat R)
    {g : ρ → ℝ} (hg : IsPosVec g)
    (hgrad : 0 < max (matInfNorm (ulotGradQ C R g) ^ 2)
      (max (matInfNorm (ulotGradR C Q g) ^ 2) (vecInfNorm (ulotGradG C Q R g) ^ 2))) :
    Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ) :=
  let γ := adaptiveStepSize γ₀ C Q R g
  let hγ : 0 < γ := adaptiveStepSize_pos hγ₀ C Q R g hgrad
  let ex := barycenterEntropic_attained_and_unique hγ hε hτ₁ hτ₂ ha hb
    (isPosMat_ulotKernelQ γ C hQ R g) (isPosMat_ulotKernelR γ C Q hR g)
    (isPosVec_ulotKernelG γ C Q R hg)
  (ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose)

/-- The canonical entropic proximal step `ulotEntropicProxStep` lies in `Π_r⁺`, satisfies
`IsUlotEntropicProxStep`, and minimizes the absorbed `barycenterPrimalObj` with effective step
size `entropicStepSize γ ε` and damped kernels. -/
theorem ulotEntropicProxStep_spec [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ₀ ε τ₁ τ₂ : ℝ} (hγ₀ : 0 < γ₀) (hε : 0 ≤ ε) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Q : Matrix ι ρ ℝ} (hQ : IsPosMat Q) {R : Matrix κ ρ ℝ} (hR : IsPosMat R)
    {g : ρ → ℝ} (hg : IsPosVec g)
    (hgrad : 0 < max (matInfNorm (ulotGradQ C R g) ^ 2)
      (max (matInfNorm (ulotGradR C Q g) ^ 2) (vecInfNorm (ulotGradG C Q R g) ^ 2))) :
    let next := ulotEntropicProxStep hγ₀ hε hτ₁ hτ₂ C ha hb hQ hR hg hgrad
    let γ := adaptiveStepSize γ₀ C Q R g
    next ∈ posLowRankFactorSet ι κ ρ ∧
      IsUlotEntropicProxStep γ₀ ε τ₁ τ₂ C a b Q R g next.1 next.2.1 next.2.2 ∧
      IsMinOn (fun ζ ↦ barycenterPrimalObj (entropicStepSize γ ε) τ₁ τ₂ a b
          (entropicKernelMat γ ε (ulotKernelQ γ C Q R g))
          (entropicKernelMat γ ε (ulotKernelR γ C Q R g))
          (entropicKernelVec γ ε (ulotKernelG γ C Q R g)) ζ.1 ζ.2.1 ζ.2.2)
        (lowRankFactorSet ι κ ρ) next := by
  dsimp only [ulotEntropicProxStep]
  set γ := adaptiveStepSize γ₀ C Q R g
  have hγ : 0 < γ := adaptiveStepSize_pos hγ₀ C Q R g hgrad
  have hK₁ := isPosMat_ulotKernelQ γ C hQ R g
  have hK₂ := isPosMat_ulotKernelR γ C Q hR g
  have hK₃ := isPosVec_ulotKernelG γ C Q R hg
  have hex := barycenterEntropic_attained_and_unique hγ hε hτ₁ hτ₂ ha hb hK₁ hK₂ hK₃
  obtain ⟨f₁Star, h₁Star, f₂Star, h₂Star, hpos, _, _, _, hmin_ent, _⟩ :=
    hex.choose_spec.choose_spec.choose_spec
  have hmem := (mem_posLowRankFactorSet_iff.mp hpos).1
  refine ⟨hpos, ?_, ?_⟩
  · rw [isUlotEntropicProxStep_def]
    exact ⟨hmem, hmin_ent⟩
  · exact (isMinOn_barycenterEntropicObj_iff τ₁ τ₂ a b hK₁ hK₂ hK₃ hγ hε hmem).mp hmin_ent

/-- Non-vacuity witness for `ulotEntropicProxStep` and `ulotEntropicProxStep_spec`: there exist
non-degenerate `Fin 2` data `C ≥ 0`, `a, b ∈ Δ₂⁺`, `(Q, R, g) ∈ Π_2⁺`, and `ε > 0` with nonzero
gradient norm such that `ulotEntropicProxStep` yields `(Q', R', g') ∈ Π_2⁺` satisfying both
`IsUlotEntropicProxStep` and absorbed `barycenterPrimalObj` optimality. -/
theorem exists_ulotEntropicProxStep_nonvacuous :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ)
      (Q R : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (ε : ℝ)
      (Q' R' : Matrix (Fin 2) (Fin 2) ℝ) (g' : Fin 2 → ℝ),
      0 < ε ∧ IsNonnegMat C ∧ IsPosSimplexVec a ∧ IsPosSimplexVec b ∧
      (Q, R, g) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      0 < max (matInfNorm (ulotGradQ C R g) ^ 2)
        (max (matInfNorm (ulotGradR C Q g) ^ 2) (vecInfNorm (ulotGradG C Q R g) ^ 2)) ∧
      (Q', R', g') ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      IsUlotEntropicProxStep 1 ε 1 1 C a b Q R g Q' R' g' ∧
      let γ := adaptiveStepSize 1 C Q R g
      IsMinOn (fun ζ ↦ barycenterPrimalObj (entropicStepSize γ ε) 1 1 a b
          (entropicKernelMat γ ε (ulotKernelQ γ C Q R g))
          (entropicKernelMat γ ε (ulotKernelR γ C Q R g))
          (entropicKernelVec γ ε (ulotKernelG γ C Q R g)) ζ.1 ζ.2.1 ζ.2.2)
        (lowRankFactorSet (Fin 2) (Fin 2) (Fin 2)) (Q', R', g') := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (1 : ℝ) + i.val + 2 * j.val
  let a : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  have hC : IsNonnegMat C :=
    isNonnegMat_iff.mpr fun i j ↦ by simp only [C, Matrix.of_apply]; positivity
  have ha_pos : IsPosVec a := isPosVec_iff.mpr fun _ ↦ by norm_num [a]
  have ha_simp : IsPosSimplexVec a :=
    isPosSimplexVec_iff.mpr ⟨ha_pos, by simp [a]⟩
  have hQ_pos : IsPosMat Q := isPosMat_iff.mpr fun _ _ ↦ by norm_num [Q]
  have hcol : Q.colSum = a := funext fun _ ↦ by simp [Matrix.colSum_apply, Q, a]; norm_num
  have hmem : (Q, Q, a) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) :=
    mem_posLowRankFactorSet_iff.mpr ⟨mem_lowRankFactorSet_iff.mpr
      ⟨hQ_pos.isNonnegMat, hQ_pos.isNonnegMat, ha_pos.isNonnegVec, hcol, hcol⟩,
      hQ_pos, hQ_pos, ha_pos⟩
  have h00 : 0 < ulotGradQ C Q a 0 0 := by
    simp [ulotGradQ_apply, C, Q, a]; norm_num
  have hgrad : 0 < max (matInfNorm (ulotGradQ C Q a) ^ 2)
      (max (matInfNorm (ulotGradR C Q a) ^ 2) (vecInfNorm (ulotGradG C Q Q a) ^ 2)) :=
    lt_max_of_lt_left (sq_pos_of_pos (lt_of_lt_of_le (abs_pos.mpr h00.ne')
      (abs_le_matInfNorm (ulotGradQ C Q a) 0 0)))
  obtain ⟨hnext_pos, hnext_step, hnext_abs⟩ :=
    ulotEntropicProxStep_spec one_pos zero_le_one one_pos one_pos
      C ha_pos ha_pos hQ_pos hQ_pos ha_pos hgrad
  exact ⟨C, a, a, Q, Q, a, 1, _, _, _, one_pos, hC, ha_simp, ha_simp, hmem, hgrad,
    hnext_pos, hnext_step, hnext_abs⟩

end EntropicRegularization

/-! ### 2. Case-1 Counterexample to Step-Size Overwrite in Algorithm 7 -/

section AlgProxUelotErratum

private lemma exists_ne_minimizer_of_kernel_prod_ne
    {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ Ξ₁' : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) (hΞ₁' : IsPosMat Ξ₁')
    {Ξ₂ Ξ₂' : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂) (hΞ₂' : IsPosMat Ξ₂')
    {ξ₃ ξ₃' : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) (hξ₃' : IsPosVec ξ₃') {i : ι} {j : κ} {l : ρ}
    (hprod : Ξ₁ i l * Ξ₂ j l * ξ₃ l ≠ Ξ₁' i l * Ξ₂' j l * ξ₃' l) :
    ∃ (ζ ζ' : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)),
      IsMinOn (fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2)
        (lowRankFactorSet ι κ ρ) ζ ∧
      IsMinOn (fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁' Ξ₂' ξ₃' ζ.1 ζ.2.1 ζ.2.2)
        (lowRankFactorSet ι κ ρ) ζ' ∧ ζ ≠ ζ' := by
  obtain ⟨Q, R, g, f₁, h₁, f₂, h₂, hpos, _, _, _, hleast, _, hgap, _, _⟩ :=
    barycenterPrimal_attained_and_strongDuality hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃
  obtain ⟨Q', R', g', f₁', h₁', f₂', h₂', hpos', _, _, _, hleast', _, hgap', _, _⟩ :=
    barycenterPrimal_attained_and_strongDuality hγ hτ₁ hτ₂ ha hb hΞ₁' hΞ₂' hξ₃'
  refine ⟨(Q, R, g), (Q', R', g'), fun ζ hζ ↦ hleast.2 ⟨ζ, hζ, rfl⟩,
    fun ζ hζ ↦ hleast'.2 ⟨ζ, hζ, rfl⟩, fun heq ↦ ?_⟩
  rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
  obtain ⟨hQ, hR, hg, hrowQ, hrowR⟩ := (barycenterPrimalObj_eq_barycenterDualObj_iff hγ hτ₁ hτ₂
    ha hb hΞ₁ hΞ₂ hξ₃ (mem_posLowRankFactorSet_iff.mp hpos).1 f₁ h₁ f₂ h₂).mp hgap
  obtain ⟨hQ', hR', hg', hrowQ', hrowR'⟩ := (barycenterPrimalObj_eq_barycenterDualObj_iff hγ hτ₁
    hτ₂ ha hb hΞ₁' hΞ₂' hξ₃' (mem_posLowRankFactorSet_iff.mp hpos').1 f₁' h₁' f₂' h₂').mp hgap'
  have hf₁ : f₁ i = f₁' i := by linarith [(div_left_inj₀ hτ₁.ne').mp (exp_injective
    (mul_left_cancel₀ (isPosVec_iff.mp ha i).ne' (congr_fun (hrowQ.symm.trans hrowQ') i)))]
  have hf₂ : f₂ j = f₂' j := by linarith [(div_left_inj₀ hτ₂.ne').mp (exp_injective
    (mul_left_cancel₀ (isPosVec_iff.mp hb j).ne' (congr_fun (hrowR.symm.trans hrowR') j)))]
  have hprod_eq {Ξa Ξb ξc fa ha' fb hb'}
      (h1 : Q = dualPrimalQ γ Ξa fa ha') (h2 : R = dualPrimalR γ Ξb fb hb')
      (h3 : g = dualPrimalG γ ξc ha' hb') :
      Q i l * R j l * g l = (Ξa i l * Ξb j l * ξc l) * (rexp (γ * fa i) * rexp (γ * fb j)) := by
    rw [h1, h2, h3, dualPrimalQ_apply, dualPrimalR_apply, dualPrimalG_apply]
    have hc : rexp (γ * ha' l) * rexp (γ * hb' l) * rexp (-γ * (ha' l + hb' l)) = 1 := by
      rw [← exp_add, ← exp_add, show γ * ha' l + γ * hb' l + -γ * (ha' l + hb' l) = 0 by ring,
        exp_zero]
    linear_combination (Ξa i l * Ξb j l * ξc l * rexp (γ * fa i) * rexp (γ * fb j)) * hc
  have hlhs := hprod_eq hQ hR hg; have hrhs := hprod_eq hQ' hR' hg'
  rw [← hf₁, ← hf₂] at hrhs
  exact hprod (mul_right_cancel₀ (mul_pos (exp_pos _) (exp_pos _)).ne' (hlhs.symm.trans hrhs))

/-- **Counterexample to Premature Step-Size Overwrite in the Entropic Proximal Step**:
overwriting `γ ← γ_ε` before computing `exp(-γ ∇)` and `ξ^{γ_ε / γ}` distorts both the damped
proximal kernels and the resulting subproblem minimizer. -/
theorem exists_counterexample_alg_prox_uelot_overwrite :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ)
      (Q R : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (γ₀ τ₁ τ₂ ε : ℝ),
      0 < γ₀ ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ 0 < ε ∧
      IsNonnegMat C ∧ IsPosSimplexVec a ∧ IsPosSimplexVec b ∧
      (Q, R, g) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      let γ := adaptiveStepSize γ₀ C Q R g; let γ_eps := entropicStepSize γ ε
      let Ξ₁_correct := entropicKernelMat γ ε (ulotKernelQ γ C Q R g)
      let Ξ₂_correct := entropicKernelMat γ ε (ulotKernelR γ C Q R g)
      let ξ₃_correct := entropicKernelVec γ ε (ulotKernelG γ C Q R g)
      let Ξ₁_full := Matrix.of fun i l ↦ (ulotKernelQ γ_eps C Q R g i l) ^ (γ_eps / γ_eps)
      let Ξ₂_full := Matrix.of fun j l ↦ (ulotKernelR γ_eps C Q R g j l) ^ (γ_eps / γ_eps)
      let ξ₃_full := fun l ↦ (ulotKernelG γ_eps C Q R g l) ^ (γ_eps / γ_eps)
      let Ξ₁_part := entropicKernelMat γ ε (ulotKernelQ γ_eps C Q R g)
      let Ξ₂_part := entropicKernelMat γ ε (ulotKernelR γ_eps C Q R g)
      let ξ₃_part := entropicKernelVec γ ε (ulotKernelG γ_eps C Q R g)
      0 < γ ∧ 0 < γ_eps ∧ Ξ₁_full ≠ Ξ₁_correct ∧ Ξ₁_part ≠ Ξ₁_correct ∧
      (∃ ζ_c ζ_f,
        IsMinOn (fun ζ ↦ barycenterPrimalObj γ_eps τ₁ τ₂ a b Ξ₁_correct Ξ₂_correct ξ₃_correct
          ζ.1 ζ.2.1 ζ.2.2) (lowRankFactorSet (Fin 2) (Fin 2) (Fin 2)) ζ_c ∧
        IsMinOn (fun ζ ↦ barycenterPrimalObj γ_eps τ₁ τ₂ a b Ξ₁_full Ξ₂_full ξ₃_full
          ζ.1 ζ.2.1 ζ.2.2) (lowRankFactorSet (Fin 2) (Fin 2) (Fin 2)) ζ_f ∧ ζ_c ≠ ζ_f) ∧
      (∃ ζ_c ζ_p,
        IsMinOn (fun ζ ↦ barycenterPrimalObj γ_eps τ₁ τ₂ a b Ξ₁_correct Ξ₂_correct ξ₃_correct
          ζ.1 ζ.2.1 ζ.2.2) (lowRankFactorSet (Fin 2) (Fin 2) (Fin 2)) ζ_c ∧
        IsMinOn (fun ζ ↦ barycenterPrimalObj γ_eps τ₁ τ₂ a b Ξ₁_part Ξ₂_part ξ₃_part
          ζ.1 ζ.2.1 ζ.2.2) (lowRankFactorSet (Fin 2) (Fin 2) (Fin 2)) ζ_p ∧ ζ_c ≠ ζ_p) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let a : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 4
  have hC : IsNonnegMat C := isNonnegMat_iff.mpr fun _ _ ↦ zero_le_one
  have ha : IsPosVec a := isPosVec_iff.mpr fun _ ↦ by norm_num [a]
  have ha_simp : IsPosSimplexVec a := isPosSimplexVec_iff.mpr ⟨ha, by simp [a]⟩
  have hQ_pos : IsPosMat Q := isPosMat_iff.mpr fun _ _ ↦ by norm_num [Q]
  have hcol : Q.colSum = a := funext fun _ ↦ by simp [Matrix.colSum_apply, Q, a]; norm_num
  have hmem_pos : (Q, Q, a) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) :=
    mem_posLowRankFactorSet_iff.mpr ⟨mem_lowRankFactorSet_iff.mpr ⟨hQ_pos.isNonnegMat,
      hQ_pos.isNonnegMat, ha.isNonnegVec, hcol, hcol⟩, hQ_pos, hQ_pos, ha⟩
  have hgradQ (i l) : ulotGradQ C Q a i l = 1 := by simp [ulotGradQ_apply, C, Q, a]; norm_num
  have hgradR_eq : ulotGradR C Q a = ulotGradQ C Q a := by
    ext _ _; simp [ulotGradQ_apply, ulotGradR_apply, C]
  have hgradG (l) : ulotGradG C Q Q a l = -1 := by
    simp [ulotGradG_apply, ulotOmega_apply, C, Q, a]; norm_num
  have hKQR (t : ℝ) : ulotKernelR t C Q Q a = ulotKernelQ t C Q Q a := by
    ext _ _; simp only [ulotKernelQ_apply, ulotKernelR_apply, hgradR_eq]
  have hnQ : matInfNorm (ulotGradQ C Q a) = 1 := le_antisymm
    ((matInfNorm_le_iff zero_le_one).mpr fun i l ↦ by rw [hgradQ]; norm_num)
    (by simpa only [hgradQ, abs_one] using abs_le_matInfNorm (ulotGradQ C Q a) 0 0)
  have hnG : vecInfNorm (ulotGradG C Q Q a) = 1 := le_antisymm
    ((vecInfNorm_le_iff zero_le_one).mpr fun l ↦ by rw [hgradG]; norm_num)
    (by simpa only [hgradG, abs_neg, abs_one] using abs_le_vecInfNorm (ulotGradG C Q Q a) 0)
  have hγ_val : adaptiveStepSize 1 C Q Q a = 1 := by
    simp [adaptiveStepSize_def, hgradR_eq, hnQ, hnG]
  have hγε_val : entropicStepSize (adaptiveStepSize 1 C Q Q a) 1 = (1 : ℝ) / 2 := by
    rw [hγ_val, entropicStepSize_def]; norm_num
  refine ⟨C, a, a, Q, Q, a, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos,
    hC, ha_simp, ha_simp, hmem_pos, ?_⟩
  dsimp only; set γ := adaptiveStepSize 1 C Q Q a; set γ_eps := entropicStepSize γ 1
  have hγ : 0 < γ := hγ_val ▸ one_pos; have hγ_eps := entropicStepSize_pos hγ zero_le_one
  have hexp_ratio : γ_eps / γ = 1 / 2 := by rw [hγ_val, hγε_val]; norm_num
  have hdiv_self : γ_eps / γ_eps = 1 := div_self hγ_eps.ne'
  have hqrt_rpow : ((1 : ℝ) / 4) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [← sqrt_eq_rpow, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hentQ (t : ℝ) : entropicKernelMat γ 1 (ulotKernelQ t C Q Q a) 0 0 =
      (1 / 2 : ℝ) * rexp (-t / 2) := by
    rw [entropicKernelMat_apply, hexp_ratio, ulotKernelQ_apply, hgradQ]
    simp only [Q, Matrix.of_apply]
    rw [mul_rpow (by norm_num) (exp_pos _).le, hqrt_rpow, ← exp_mul]; congr 2; ring
  have hentG (t : ℝ) : entropicKernelVec γ 1 (ulotKernelG t C Q Q a) 0 =
      ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * rexp (t / 2) := by
    rw [entropicKernelVec_apply, hexp_ratio, ulotKernelG_apply, hgradG]
    simp only [a]; rw [mul_rpow (by norm_num) (exp_pos _).le, ← exp_mul]; congr 2; ring
  have hf1 : (ulotKernelQ γ_eps C Q Q a 0 0) ^ (γ_eps / γ_eps) = (1 / 4 : ℝ) * rexp (-1 / 2) := by
    rw [hdiv_self, rpow_one, ulotKernelQ_apply, hγε_val, hgradQ]; simp only [Q, Matrix.of_apply]
    ring_nf
  have hf3 : (ulotKernelG γ_eps C Q Q a 0) ^ (γ_eps / γ_eps) = (1 / 2 : ℝ) * rexp (1 / 2) := by
    rw [hdiv_self, rpow_one, ulotKernelG_apply, hγε_val, hgradG]; simp only [a]; ring_nf
  have hne_full : (Matrix.of fun i l ↦ (ulotKernelQ γ_eps C Q Q a i l) ^ (γ_eps / γ_eps)) ≠
      entropicKernelMat γ 1 (ulotKernelQ γ C Q Q a) := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; rw [Matrix.of_apply, hf1, hentQ γ, hγ_val] at h00
    have := mul_right_cancel₀ (exp_pos _).ne' h00; norm_num at this
  have hne_part : entropicKernelMat γ 1 (ulotKernelQ γ_eps C Q Q a) ≠
      entropicKernelMat γ 1 (ulotKernelQ γ C Q Q a) := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; rw [hentQ γ_eps, hentQ γ, hγ_val, hγε_val] at h00
    have := exp_injective (mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) h00); norm_num at this
  have hprod_val (t : ℝ) : entropicKernelMat γ 1 (ulotKernelQ t C Q Q a) 0 0 *
      entropicKernelMat γ 1 (ulotKernelR t C Q Q a) 0 0 *
      entropicKernelVec γ 1 (ulotKernelG t C Q Q a) 0 =
      ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 2)) * rexp (-t / 2) := by
    rw [hKQR, hentQ t, hentG t]
    calc _ = ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 2)) *
          (rexp (-t / 2) * rexp (-t / 2) * rexp (t / 2)) := by ring
      _ = _ := by rw [← exp_add, ← exp_add, show -t / 2 + -t / 2 + t / 2 = -t / 2 by ring]
  have hprod_f : entropicKernelMat γ 1 (ulotKernelQ γ C Q Q a) 0 0 *
        entropicKernelMat γ 1 (ulotKernelR γ C Q Q a) 0 0 *
        entropicKernelVec γ 1 (ulotKernelG γ C Q Q a) 0 ≠
      (Matrix.of fun i l ↦ (ulotKernelQ γ_eps C Q Q a i l) ^ (γ_eps / γ_eps)) 0 0 *
        (Matrix.of fun j l ↦ (ulotKernelR γ_eps C Q Q a j l) ^ (γ_eps / γ_eps)) 0 0 *
        (ulotKernelG γ_eps C Q Q a 0) ^ (γ_eps / γ_eps) := by
    rw [hprod_val γ, hγ_val, Matrix.of_apply, Matrix.of_apply, hKQR, hf1, hf3]; intro heq
    rw [show (1 / 4 * rexp (-1 / 2)) * (1 / 4 * rexp (-1 / 2)) * (1 / 2 * rexp (1 / 2)) =
        (1 / 32 : ℝ) * (rexp (-1 / 2) * rexp (-1 / 2) * rexp (1 / 2)) by ring, ← exp_add,
      ← exp_add, show (-1 / 2 : ℝ) + -1 / 2 + 1 / 2 = -1 / 2 by ring] at heq
    have hsq := congrArg (· ^ (2 : ℕ)) (show (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 8 by
      linarith [mul_right_cancel₀ (exp_ne_zero _) heq])
    rw [← rpow_natCast _ 2, ← rpow_mul (by norm_num)] at hsq; norm_num at hsq
  have hprod_p : entropicKernelMat γ 1 (ulotKernelQ γ C Q Q a) 0 0 *
        entropicKernelMat γ 1 (ulotKernelR γ C Q Q a) 0 0 *
        entropicKernelVec γ 1 (ulotKernelG γ C Q Q a) 0 ≠
      entropicKernelMat γ 1 (ulotKernelQ γ_eps C Q Q a) 0 0 *
        entropicKernelMat γ 1 (ulotKernelR γ_eps C Q Q a) 0 0 *
        entropicKernelVec γ 1 (ulotKernelG γ_eps C Q Q a) 0 := by
    rw [hprod_val γ, hprod_val γ_eps, hγ_val, hγε_val]; intro heq
    have := exp_injective (mul_left_cancel₀ (by positivity :
      0 < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 2)).ne' heq); norm_num at this
  have hQ_ent (t : ℝ) := isPosMat_entropicKernelMat γ 1 (isPosMat_ulotKernelQ t C hQ_pos Q a)
  have hR_ent (t : ℝ) := isPosMat_entropicKernelMat γ 1 (isPosMat_ulotKernelR t C Q hQ_pos a)
  have hg_ent (t : ℝ) := isPosVec_entropicKernelVec γ 1 (isPosVec_ulotKernelG t C Q Q ha)
  have hrp_mat {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsPosMat M) :
      IsPosMat (Matrix.of fun i l ↦ (M i l) ^ (γ_eps / γ_eps)) :=
    isPosMat_iff.mpr fun i l ↦ rpow_pos_of_pos (isPosMat_iff.mp hM i l) _
  exact ⟨hγ, hγ_eps, hne_full, hne_part,
    exists_ne_minimizer_of_kernel_prod_ne hγ_eps one_pos one_pos ha ha (hQ_ent γ)
      (hrp_mat (isPosMat_ulotKernelQ γ_eps C hQ_pos Q a)) (hR_ent γ)
      (hrp_mat (isPosMat_ulotKernelR γ_eps C Q hQ_pos a)) (hg_ent γ)
      (isPosVec_iff.mpr fun l ↦ rpow_pos_of_pos
        (isPosVec_iff.mp (isPosVec_ulotKernelG γ_eps C Q Q ha) l) _) hprod_f,
    exists_ne_minimizer_of_kernel_prod_ne hγ_eps one_pos one_pos ha ha (hQ_ent γ) (hQ_ent γ_eps)
      (hR_ent γ) (hR_ent γ_eps) (hg_ent γ) (hg_ent γ_eps) hprod_p⟩

end AlgProxUelotErratum

end Papers.arxiv_2305_19727
