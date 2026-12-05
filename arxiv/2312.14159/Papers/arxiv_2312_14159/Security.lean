module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjia Quan, "Enhancing Ethereum's Security
   with LUMEN, a Novel Zero-Knowledge Protocol Generating Transparent and Efficient zk-SNARKs",
   arXiv:2312.14159 (v1), https://arxiv.org/abs/2312.14159. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Field.Finite.SubgroupLagrange
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2312_14159.PolynomialCommitment
public import Papers.arxiv_2312_14159.Protocol

/-!
# LUMEN Security Analysis: Completeness and Soundness

This module formalizes Sections 6.1 (`\subsection{Completeness}`, lines 492–530) and 6.2
(`\subsection{Soundness}`, lines 532–626) of `arXiv:2312.14159v1` (Section 6.3 zero-knowledge
discrepancy bounds live in `Papers.arxiv_2312_14159.ZeroKnowledge`):

1. **Completeness (Section 6.1, Theorem 6.1, lines 492–530)**:
   - Modular reduction `modPoly`, `eval_modPoly`, setup parameter recovery
     (`completeness_y1_of_maskedEval`, `completeness_y2_of_maskedEval`, `completenessQ`), folding
     (`evalFold`, `completeness_group_pow_fold`, `completeness_bound_identity`, grounded
     `completeness_coeff_bound`), `eval_completeness_pPrime_mod`,
     `completeness_final_round_accepts`.
   - Refutation `theorem6_1_unconditional_completeness_counterexample` over `ZMod 5` and
     standing-hypothesis non-vacuity witness `lumen_completeness_algebra_nonempty`.
2. **Soundness (Section 6.2, Theorem 6.2, lines 532–626)**:
   - First-round extractor polynomial `soundnessExtractorPoly`, modular multilinear
     Schwartz–Zippel bound `modular_schwartz_zippel_bound`, and 2-challenge extractor
     `two_challenge_lumen_extractor`.
   - Parameter identities (`soundnessChi`, `soundnessPsi`, `soundnessOmega`,
     `soundness_log_alpha1_eq_iff`), 2-challenge matrix extraction (`soundnessDiagQ`,
     `soundnessVandermonde`, `soundnessAdjugate`, `soundnessPrintedMatrix`,
     `soundnessAdjugate_mul_diag_mul_vandermonde`, `two_challenge_matrix_extraction`,
     `two_challenge_unique_witness_recovery`, `soundnessPrintedMatrix_counterexample`), Case 1/2
     bounds (`soundnessCase1Bound`, grounded `soundness_case2_val_le`, grounded
     `soundness_case2_log_chain`), compiled-argument refutation
     `theorem6_2_compiled_argument_not_sound`, and non-vacuity `soundness_two_challenge_nonempty`.

## Formalization notes

- Section 6.1–6.2 (`main.tex:494-626`): Unconditional completeness of `lumenPIOPProtocol` fails on
  non-degenerate finite-field instances (`ZMod 5`, `1 < |H|`, `2 ≤ |MSub|`), and LUMEN's PCS
  constructions fail `IsCorrect`, `IsEvalComplete`, and `IsEvalSound`
  (`theorem6_1_unconditional_completeness_counterexample`,
  `theorem6_2_compiled_argument_not_sound`), while all sound algebraic sub-lemmas
  (`completeness_coeff_bound`, `completeness_final_round_accepts`, `modular_schwartz_zippel_bound`,
  `two_challenge_lumen_extractor`, `soundness_case2_log_chain`) are proved.
- Section 6.2 (`main.tex:588-591`): The printed adjugate matrix has $-\alpha_2 q_1$ in entry
  $(0, 1)$ instead of $-\alpha_1 q_1$ (`soundnessPrintedMatrix_counterexample`), repaired in
  `soundnessAdjugate`, `soundnessAdjugate_mul_diag_mul_vandermonde`, and
  `two_challenge_lumen_extractor`.
-/

public section

namespace Papers.arxiv_2312_14159

open Field.SubgroupLagrange Finset Matrix Polynomial

/-! ### Section 6.1: Completeness Proof Algebra and Coupled Completeness -/

section Completeness

/-- Coefficient reduction $P \bmod p$ of $P \in \mathbb{Z}[X_1, \dots, X_\mu]$ into
$(\mathbb{Z}/p\mathbb{Z})[X_1, \dots, X_\mu]$ (Section 6.1, lines 506–508). -/
noncomputable def modPoly {μ : ℕ} (p : ℕ) (P : MvPolynomial (Fin μ) ℤ) :
    MvPolynomial (Fin μ) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) P

/-- Evaluating $P \bmod p$ at $(x_1, \dots, x_\mu) \bmod p$ coincides with reducing
$P(x_1, \dots, x_\mu)$ modulo $p$ (Section 6.1, lines 507–508). -/
theorem eval_modPoly {μ : ℕ} (p : ℕ) (P : MvPolynomial (Fin μ) ℤ) (x : Fin μ → ℤ) :
    MvPolynomial.eval (fun i ↦ (x i : ZMod p)) (modPoly p P) =
      (MvPolynomial.eval x P : ZMod p) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [modPoly]
  | add f g hf hg =>
    rw [modPoly, map_add, map_add, map_add, Int.cast_add, ← modPoly, ← modPoly, hf, hg]
  | mul_X f i hf =>
    rw [modPoly, map_mul, MvPolynomial.map_X, map_mul, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_X, Int.cast_mul, ← modPoly, hf]

/-- Parameter recovery $y_1 = \frac{u' - h_1(x)}{\alpha}$ from $u' = h_1(x) + \alpha y_1$
(Section 6.1, line 511). -/
theorem completeness_y1_of_maskedEval {F : Type*} [Field F]
    (h₁ : F[X]) {α x y₁ uPrime : F} (hα : α ≠ 0) (hu : uPrime = maskedEval h₁ α y₁)
    (hx : x = y₁) :
    (uPrime - h₁.eval x) / α = y₁ := by
  rw [hu, maskedEval_apply, hx, add_sub_cancel_left, mul_div_cancel_left₀ y₁ hα]

/-- Parameter recovery $y_2 = \frac{v' - h_2(x)}{\alpha}$ from $v' = h_2(x) + \alpha y_2$
(Section 6.1, line 511). -/
theorem completeness_y2_of_maskedEval {F : Type*} [Field F]
    (h₂ : F[X]) {α x y₂ vPrime : F} (hα : α ≠ 0) (hv : vPrime = maskedEval h₂ α y₂)
    (hx : x = y₂) :
    (vPrime - h₂.eval x) / α = y₂ := by
  rw [hv, maskedEval_apply, hx, add_sub_cancel_left, mul_div_cancel_left₀ y₂ hα]

/-- Combined parameter $q(x) = y_1 + \sqrt{\sum_{v_i \in v'} v_i^2} \, y_2$ during setup
(Section 6.1, line 511). -/
noncomputable def completenessQ {m : ℕ} (y₁ y₂ : ℝ) (vPrime : Fin m → ℝ) : ℝ :=
  y₁ + Real.sqrt (∑ i : Fin m, (vPrime i) ^ 2) * y₂

/-- Round-$k$ evaluation folding $f(X_1, \dots, X_k) = H_1 + X_k \cdot H_2$
(Section 6.1, line 515). -/
@[expose] def evalFold {R : Type*} [CommSemiring R] (H₁ H₂ xk : R) : R := H₁ + xk * H₂

/-- Group exponent folding $(v')^{H_1} \cdot (v')^{m \cdot H_2} = (v')^{H_1 + m \cdot H_2}$
(Section 6.1, line 519). -/
theorem completeness_group_pow_fold {G : Type*} [Group G] (vPrime : G) (H₁ m H₂ : ℤ) :
    vPrime ^ H₁ * vPrime ^ (m * H₂) = vPrime ^ (H₁ + m * H₂) :=
  (zpow_add vPrime H₁ (m * H₂)).symm

/-- Coefficient bound identity $(2^d - 1) \cdot b + b = 2^d \cdot b$ (Section 6.1, line 521). -/
theorem completeness_bound_identity {R : Type*} [CommRing R] (d : ℕ) (b : R) :
    ((2 : R) ^ d - 1) * b + b = (2 : R) ^ d * b := by ring

/-- Triangle-inequality coefficient bound for $p' = H_1 + |v'| \cdot H_2 \in
\mathbb{R}[X_1, \dots, X_\mu]$ (Section 6.1, line 521): if $|H_1.\mathrm{coeff}\ m| \le b$,
$|H_2.\mathrm{coeff}\ m| \le b$, and $|w| \le 2^d - 1$, then
$|(H_1 + w H_2).\mathrm{coeff}\ m| \le 2^d \cdot b$. -/
theorem completeness_coeff_bound {μ : ℕ} (H₁ H₂ : MvPolynomial (Fin μ) ℝ) (w b : ℝ) (d : ℕ)
    (hH₁ : ∀ m, |H₁.coeff m| ≤ b) (hH₂ : ∀ m, |H₂.coeff m| ≤ b)
    (hw : |w| ≤ (2 : ℝ) ^ d - 1) :
    ∀ m, |(H₁ + MvPolynomial.C w * H₂).coeff m| ≤ (2 : ℝ) ^ d * b := by
  intro m
  have hadd : (H₁ + MvPolynomial.C w * H₂).coeff m = H₁.coeff m + w * H₂.coeff m := by
    simp [MvPolynomial.coeff_C_mul]
  rw [hadd]
  have hb : 0 ≤ b := (abs_nonneg (H₁.coeff m)).trans (hH₁ m)
  have hmul : |w * H₂.coeff m| ≤ ((2 : ℝ) ^ d - 1) * b := by
    rw [abs_mul]
    exact mul_le_mul hw (hH₂ m) (abs_nonneg (H₂.coeff m)) ((abs_nonneg w).trans hw)
  calc
    |H₁.coeff m + w * H₂.coeff m| ≤ |H₁.coeff m| + |w * H₂.coeff m| := abs_add_le _ _
    _ ≤ b + ((2 : ℝ) ^ d - 1) * b := add_le_add (hH₁ m) hmul
    _ = (2 : ℝ) ^ d * b := by ring

/-- Modular linearity of $p'(x) = H_1(x) + |v'| \cdot H_2(x)$ modulo $p$
(Section 6.1, lines 523–525). -/
theorem eval_completeness_pPrime_mod {μ : ℕ} (p : ℕ)
    (H₁ H₂ : MvPolynomial (Fin μ) ℤ) (w : ℤ) (x : Fin μ → ℤ) {y₁ y₂ : ZMod p}
    (hH₁ : (MvPolynomial.eval x H₁ : ZMod p) = y₁)
    (hH₂ : (MvPolynomial.eval x H₂ : ZMod p) = y₂) :
    (MvPolynomial.eval x (H₁ + MvPolynomial.C w * H₂) : ZMod p) =
      y₁ + (w : ZMod p) * y₂ := by
  simp only [map_add, map_mul, MvPolynomial.eval_C, Int.cast_add, Int.cast_mul, hH₁, hH₂]

/-- Final-round completeness check (Section 6.1, line 528): if `IsCommittedPoly u f p₁ ε q c` and
$X^\alpha - 1 \mid f(X)$, then $\epsilon \cdot q(X) \cdot c(X) \equiv p_1(X) \pmod{X^\alpha - 1}$.
-/
theorem completeness_final_round_accepts {R : Type*} [CommRing R]
    {α : ℕ} (u : Fin α → R) (f p₁ q c : R[X]) (ε : R)
    (hCommit : IsCommittedPoly u f p₁ ε q c) (hMod : cyclotomicModulus α ∣ f) :
    PolyModEq α (C ε * q * c) p₁ := by
  rcases hMod with ⟨k, rfl⟩
  refine ⟨C (∑ i : Fin α, u i) * k, ?_⟩
  rw [isCommittedPoly_iff, commitNumeratorPoly_def] at hCommit
  rw [hCommit, add_sub_cancel_right]; ring

private lemma eval_onlineR3QuotientR2_zero_aux {F : Type*} [Field F]
    (H MSub : Subgroup Fˣ) [Fintype H] [Fintype MSub] (cardM n α x₀ y : F) :
    (onlineR3QuotientR2 MSub
      (onlineR3AuxPolyT H 0 0 0 0 0 0 cardM n α x₀ y)).eval x₀ = 0 := by
  have hT : onlineR3AuxPolyT H 0 0 0 0 0 0 cardM n α x₀ y = C (cardM * n ^ 4 * x₀ ^ 4) := by
    change C (cardM * n ^ 4) * (C (x₀ ^ 4) + 0 - C (x₀ ^ 3) * 0 - C (x₀ ^ 2) * 0) -
        (0 + C α * 0) * C ((vanishingPoly H).eval x₀ * (vanishingPoly H).eval y) +
        0 * C (n ^ 2) * (C (x₀ * y) * X + (0 : F[X]).derivative -
          C (x₀ ^ 3) * (0 : F[X]).derivative - C (x₀ ^ 2) * (0 : F[X]).derivative) = _
    simp only [mul_zero, add_zero, sub_zero, zero_mul, ← C_mul]
  rw [hT]
  have hpos : 0 < Fintype.card MSub := Fintype.card_pos
  have hmonic : (vanishingPoly MSub).Monic := by
    rw [vanishingPoly_def MSub]; exact Polynomial.monic_X_pow_sub_C (1 : F) hpos.ne'
  have hdeg : (C (cardM * n ^ 4 * x₀ ^ 4) : F[X]).degree < (vanishingPoly MSub).degree := by
    rw [vanishingPoly_def MSub, ← C_1, degree_X_pow_sub_C hpos (1 : F)]
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hpos)
  have hdiv : (C (cardM * n ^ 4 * x₀ ^ 4) : F[X]) / vanishingPoly MSub = 0 := by
    rw [Polynomial.div_def, hmonic.leadingCoeff, inv_one, map_one, mul_one, one_mul,
      (Polynomial.divByMonic_eq_zero_iff hmonic).mpr hdeg]
  change ((C (cardM * n ^ 4 * x₀ ^ 4) : F[X]) / vanishingPoly MSub).eval x₀ = 0
  rw [hdiv, eval_zero]

private lemma decisionCheck1_zero_of_zero_terms {F : Type*} [Field F]
    (H : Subgroup Fˣ) [Fintype H] {Q Q₃Prime hatP : F → F}
    {hatS hatA hatR hatB hatT : F} {h₀ : Fˣ} {α : ℕ} {σ τ ε x : F}
    (hs : hatS = 0) (ha : hatA = -(x ^ α)) (hr : hatR = 1) (hb : hatB = 0)
    (hq3 : Q₃Prime x = 0) (hbiv : subgroupBivariateLagrange H τ ε = 0) :
    decisionCheck1 H (fun _ ↦ hatS) (fun _ ↦ hatA) (fun _ ↦ hatR)
      (fun _ ↦ hatB) (fun _ ↦ hatT) Q Q₃Prime hatP h₀ α σ τ ε x = 0 := by
  subst hs ha hb; rw [decisionCheck1_simplify_sum]; simp [hr, hq3, hbiv]

private lemma decisionCheck2_eq_of_zero_terms {F : Type*} [Field F]
    (H : Subgroup Fˣ) [Fintype H] {Q₁ Q₂ Q₃ Q₄ Q₂Prime Q₃Prime Q₄Prime : F → F}
    {row col : Fˣ → Fˣ} {m : Fˣ} {n σ τ ε x y r₂ r₃ : F}
    (hq1 : Q₁ x = 0) (hr2 : r₂ = 0) (hr3 : r₃ = 0) :
    decisionCheck2 H Q₁ Q₂ Q₃ Q₄ Q₂Prime Q₃Prime Q₄Prime
      (fun _ ↦ r₂) (fun _ ↦ r₃) row col m n σ τ ε x y =
      σ * (τ ^ 2 + 3 * ε + 2) * (x ^ 3 * y + Q₂ x + x ^ 3 * Q₃ x + x * Q₄ x) := by
  subst hr2 hr3
  change σ * (τ ^ 2 + 3 * ε + 2) * (x ^ 3 * y + Q₂ x + x ^ 3 * Q₃ x + x * Q₄ x) -
      0 * n ^ 2 * (x ^ 2 * Q₂Prime x + x * Q₃Prime x + y * Q₄Prime x) -
      (Q₁ x - ε * Q₁ x) * (vanishingPoly H).eval x * (subgroupLagrangeBasis H (row m)).eval x +
      0 * (subgroupLagrangeBasis H (col m)).eval x = _
  rw [hq1]; ring

local instance instFactPrimeFiveCompleteness : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Local canonical integer-representative norm `x ↦ (x.val : ℝ)` on `ZMod p` for finite-field
counterexamples and non-vacuity witnesses. -/
local instance instNormZModSec (p : ℕ) : Norm (ZMod p) := ⟨fun x ↦ (x.val : ℝ)⟩

/-- **Refutation of Theorem 6.1** (Section 6.1, lines 494–530):
under all standing finite-field and subgroup hypotheses (`ZMod 5`, `α = m = n = 2`, nontrivial
order-2 subgroup `H = MSub = {1, -1} ≤ (ZMod 5)ˣ`, `2 ≤ Fintype.card MSub`,
`(Fintype.card H : ZMod 5) ≠ 0`, nonzero matrices `M₁, M₂`, nonzero polynomials `h, hPrime,
hDoublePrime`, `τ ≠ ε`, `x₀ ∉ H`), `inst` satisfies `IsUniversalRelationWitness inst`, yet the
honest Section 5 PIOP transcript is rejected by `(lumenPIOPProtocol (ZMod 5) 2 2 2).verifier`
(`¬ (lumenPIOPProtocol (ZMod 5) 2 2 2).IsComplete`), while LUMEN's PCS constructions fail
`IsCorrect` and `IsEvalComplete` on non-degenerate finite-field `ZMod 5` parameters (`g = 2 ≠ 0, 1`,
`1 < d`, `lumenCommitQ ≠ 0`). -/
theorem theorem6_1_unconditional_completeness_counterexample :
    (∃ (inst : LumenPIOPPublicInstance (ZMod 5) 2 2 2)
       (sec : LumenPIOPProverSecrets (ZMod 5)) (x₀ : ZMod 5),
       let _ := inst.fintypeH; let _ := inst.fintypeMSub
       1 < Fintype.card inst.H ∧ 2 ≤ Fintype.card inst.MSub ∧
         (Fintype.card inst.H : ZMod 5) ≠ 0 ∧
         inst.M₁ ≠ 0 ∧ inst.M₂ ≠ 0 ∧
         inst.h ≠ 0 ∧ inst.hPrime ≠ 0 ∧ inst.hDoublePrime ≠ 0 ∧
         inst.τ ≠ inst.ε ∧ x₀ ^ Fintype.card inst.MSub - 1 ≠ 0 ∧
         IsUniversalRelationWitness inst ∧
         (lumenPIOPProtocol (ZMod 5) 2 2 2).verifier inst x₀
           ((lumenPIOPProtocol (ZMod 5) 2 2 2).prover inst sec x₀) ≠ true) ∧
      ¬ (lumenPIOPProtocol (ZMod 5) 2 2 2).IsComplete ∧
      ¬ (lumenCommitmentSchemeVerbatim (ZMod 5) 2).IsCorrect ∧
      ¬ (lumenPCSVerbatim (ZMod 5) 2).IsEvalComplete ∧
      ¬ (lumenPCSRepaired (ZMod 5) 2).IsEvalComplete := by
  let H : Subgroup (ZMod 5)ˣ :=
    { carrier := {1, -1}, mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      one_mem' := by simp, inv_mem' := by rintro a (rfl | rfl) <;> simp }
  have hneNeg : (-1 : (ZMod 5)ˣ) ≠ 1 := by decide
  let e : H ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 = 1)
      invFun := fun b ↦ if b then ⟨1, Or.inl rfl⟩ else ⟨-1, Or.inr rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hneNeg]
      right_inv := fun b ↦ by cases b <;> simp [hneNeg] }
  let instFintypeH : Fintype H := Fintype.ofEquiv Bool e.symm
  have hcardH : @Fintype.card H instFintypeH = 2 := by
    rw [Fintype.card_congr e, Fintype.card_bool]
  let M₁ : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 4; 0, 1]
  let M₂ : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 2; 0, 1]
  let inst : LumenPIOPPublicInstance (ZMod 5) 2 2 2 :=
    { H := H, fintypeH := instFintypeH, MSub := H, fintypeMSub := instFintypeH
      M₁ := M₁, M₂ := M₂, k := 4, h := C 1, hPrime := C 1, hDoublePrime := C 3
      P₁ := fun z ↦ z, P₂ := fun _ ↦ 0
      Q₁ := 0, Q₂ := 0, Q₃ := 0, Q₄ := 0, Cs := 0
      A := fun _ ↦ 0, B := fun _ ↦ 0, p₁ := fun _ ↦ 0, p₂ := fun _ ↦ 0, q := fun _ ↦ 0
      row := fun _ ↦ 1, col := fun _ ↦ 1, h₀ := 1, m₀ := 1, KSet := {(0 : ZMod 5), 1}
      σ := 1, τ := 1, ε := 2, y := 1 }
  let sec : LumenPIOPProverSecrets (ZMod 5) :=
    { r₃ := 0, a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₅ := 0, a₆ := 0
      b₁ := fun _ ↦ 0, b₂ := fun _ ↦ 0, hatA := fun _ ↦ 0, hatB := fun _ ↦ 0
      P₁₃ := fun _ _ _ ↦ 0 }
  have h01 : (0 : ZMod 5) ∉ ({(1 : ZMod 5)} : Finset (ZMod 5)) := by decide
  have hM₁ : inst.M₁ ≠ 0 := fun h0 ↦ by
    have h00 : M₁ 0 0 = 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ M 0 0) h0
    dsimp [M₁] at h00; revert h00; decide
  have hM₂ : inst.M₂ ≠ 0 := fun h0 ↦ by
    have h00 : M₂ 0 0 = 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ M 0 0) h0
    dsimp [M₂] at h00; revert h00; decide
  have hVal4 : ∀ x : ZMod 5, (x.val : ℝ) ≤ 4 := fun x ↦ by
    exact_mod_cast Nat.le_of_lt_succ (ZMod.val_lt x)
  have hRel : IsUniversalRelationWitness inst := by
    refine ⟨(2 : (ZMod 5)[X]), (4 : ℕ), by decide, by norm_num [inst], ?_, ?_, ?_,
      by simp [inst], by simp [inst], by simp [inst], fun i j ↦ ⟨hVal4 _, hVal4 _⟩⟩
    · intro x
      change (C (2 : ZMod 5)).eval x =
        ∏ k ∈ ({(0 : ZMod 5), 1} : Finset (ZMod 5)), (inst.P₁ (k + 1) - inst.P₂ (k ^ 2 - x))
      rw [Finset.prod_insert h01, Finset.prod_singleton, eval_C]
      dsimp [inst]; ring
    · change (C (3 : ZMod 5) : (ZMod 5)[X]) = 1 - C (2 : ZMod 5) * C 1 + C ((4 : ℕ) : ZMod 5) * C 1
      simp only [← C_1, ← C_mul, ← C_sub, ← C_add]
      exact congrArg C (by decide)
    · intro x₀; ext i j
      change (C (1 : ZMod 5)).eval x₀ * M₁ i j -
          ((C (1 : ZMod 5)).eval x₀ * (C (3 : ZMod 5)).eval x₀) *
            (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j +
          ∑ k ∈ ({(0 : ZMod 5), 1} : Finset (ZMod 5)), (C (1 : ZMod 5)).eval k *
            ((C (2 : ZMod 5)).eval x₀ * (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j -
              (C (1 : ZMod 5)).eval k * M₂ i j) = 0
      rw [Finset.sum_insert h01, Finset.sum_singleton]
      simp only [eval_C, map_one, eval_one, one_mul]
      fin_cases i <;> fin_cases j <;> simp [M₁, M₂] <;> ring
  have hRej :
      (lumenPIOPProtocol (ZMod 5) 2 2 2).verifier inst 2
        ((lumenPIOPProtocol (ZMod 5) 2 2 2).prover inst sec 2) ≠ true := by
    intro hAcc
    let _ := instFintypeH
    have hDec := ((lumenPIOPVerifier_eq_true_iff inst 2 _).mp hAcc).2
    have htr : (lumenPIOPProtocol (ZMod 5) 2 2 2).prover inst sec 2 =
        lumenPIOPHonestTranscript inst sec 2 := rfl
    rw [htr] at hDec
    have hq0 : (lumenPIOPHonestTranscript inst sec 2).response.2 = 0 :=
      eval_onlineR3QuotientR2_zero_aux H H (Fintype.card H : ZMod 5) 2 2 2 1
    have hr3 : (lumenPIOPHonestTranscript inst sec 2).r₃Val = 0 := Polynomial.eval_zero
    rw [decisionCheck2_eq_of_zero_terms inst.H (by simp [inst]) hq0 hr3] at hDec
    change (1 : ZMod 5) * (1 ^ 2 + 3 * 2 + 2) *
        (2 ^ 3 * 1 + (0 : (ZMod 5)[X]).eval 2 + 2 ^ 3 * (0 : (ZMod 5)[X]).eval 2 +
          2 * (0 : (ZMod 5)[X]).eval 2) = 0 at hDec
    simp only [eval_zero, mul_zero, add_zero] at hDec
    exact (by decide : (1 : ZMod 5) * (1 ^ 2 + 3 * 2 + 2) * (2 ^ 3 * 1) = 0 → False) hDec
  have hNotComp : ¬ (lumenPIOPProtocol (ZMod 5) 2 2 2).IsComplete := by
    rw [InteractiveOracleProof.isComplete_iff]
    exact fun hComp ↦ hRej (hComp inst sec 2 hRel)
  have hNotCorr : ¬ (lumenCommitmentSchemeVerbatim (ZMod 5) 2).IsCorrect := by
    classical
    intro hCorr
    let pp : LumenPCSSetup (ZMod 5) 2 :=
      { g := 2, v := ![1, 2], d := 3, hd := by decide, p₂ := X + 1, hp₂ := by compute_degree! }
    let w : LumenPCSWitness (ZMod 5) pp.d :=
      { f := 1, hf := by simp [pp], p₁ := X ^ 2 + 1,
        hp₁_monic := monic_X_pow_add (by compute_degree!),
        hp₁_deg := by dsimp only [pp]; compute_degree!, gExp := 1 }
    let r : LumenOpening (ZMod 5) := ⟨w.p₁, w.hp₁_monic, 1, one_ne_zero, w.gExp⟩
    have hOpen := of_decide_eq_true (hCorr pp w.f r)
    rcases hOpen with ⟨prod, hProd, hMod⟩
    have hq : commitAuxPoly (fun i ↦ (pp.v i : ZMod 5)) r.p₁ pp.p₂ r.gExp ≠ 0 := fun h0 ↦ by
      have he := congrArg (Polynomial.eval (0 : ZMod 5)) h0
      rw [eval_commitAuxPoly] at he
      dsimp [pp, r, w] at he
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        pow_one, eval_add, eval_pow, eval_X, eval_one, eval_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at he
      exact (by decide : ((1 : ZMod 5) + 2) * 1 + 1 = 0 → False) he
    have hden : algebraMap (ZMod 5)[X] (RatFunc (ZMod 5))
        (C r.ε * commitAuxPoly (fun i ↦ (pp.v i : ZMod 5)) r.p₁ pp.p₂ r.gExp) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 5)[X] (RatFunc (ZMod 5)))).mpr
        (mul_ne_zero (C_ne_zero.mpr r.hε) hq)
    change algebraMap (ZMod 5)[X] (RatFunc (ZMod 5))
        (C r.ε * commitAuxPoly (fun i ↦ (pp.v i : ZMod 5)) r.p₁ pp.p₂ r.gExp) *
        (algebraMap (ZMod 5)[X] (RatFunc (ZMod 5))
          (commitNumeratorPoly (generatorPowers pp.g 2) w.f r.p₁) /
          algebraMap (ZMod 5)[X] (RatFunc (ZMod 5))
            (C r.ε * commitAuxPoly (fun i ↦ (pp.v i : ZMod 5)) r.p₁ pp.p₂ r.gExp)) =
      algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) prod at hProd
    rw [mul_div_cancel₀ _ hden] at hProd
    have hEq := IsFractionRing.injective (ZMod 5)[X] (RatFunc (ZMod 5)) hProd
    rw [← hEq] at hMod
    rcases hMod with ⟨k, hk⟩
    have hev := congrArg (Polynomial.eval (1 : ZMod 5)) hk
    rw [eval_sub, eval_commitNumeratorPoly, eval_mul, eval_cyclotomicModulus] at hev
    dsimp [pp, r, w] at hev
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, zero_add,
      pow_one, Fin.val_one, Nat.reduceAdd, eval_one, eval_add, eval_pow, eval_X, one_pow,
      mul_one] at hev
    have h0 : (1 : ZMod 5) - 1 = 0 := by decide
    rw [h0, zero_mul] at hev
    exact (by decide : ((2 : ZMod 5) + 2 ^ 2 + (1 + 1) - (1 + 1) = 0 → False)) hev
  have hNotEval : ¬ (lumenPCSVerbatim (ZMod 5) 2).IsEvalComplete ∧
      ¬ (lumenPCSRepaired (ZMod 5) 2).IsEvalComplete := by
    classical
    let pp : LumenPCSSetup (ZMod 5) 2 :=
      { g := 2, v := ![1, 2], d := 3, hd := by decide, p₂ := X + 1, hp₂ := by compute_degree! }
    let w : LumenPCSWitness (ZMod 5) pp.d :=
      { f := 1, hf := by simp [pp], p₁ := X ^ 2 + 1,
        hp₁_monic := monic_X_pow_add (by compute_degree!),
        hp₁_deg := by dsimp only [pp]; compute_degree!, gExp := 1 }
    let r : LumenOpening (ZMod 5) := ⟨w.p₁, w.hp₁_monic, 1, one_ne_zero, w.gExp⟩
    have hFail :
        ¬ lumenVerifyEval pp.d 2 (w.f.eval 0) 1
            ((lumenPCSVerbatim (ZMod 5) 2).evalProver pp w.f r 0 1) := by
      intro hV
      rw [lumenPCSVerbatim_evalProver, lumenVerifyEval_iff, challengeMod_apply, maskedEval_apply,
        maskedEval_apply] at hV
      rcases hV with ⟨_, hEq⟩
      dsimp [pp, r, w] at hEq
      simp only [eval_one, eval_add, eval_pow, eval_X] at hEq
      exact (by decide : (1 : ZMod 5) = ((1 % 3 : ℕ) : ZMod 5) * (0 ^ 2 + 1 + 2 * 0) -
          (2 + 1 + 2 * 2) * 2 → False) hEq
    constructor <;> intro hComp
    · have hAcc := hComp pp w.f r 0 1
      dsimp only at hAcc
      rw [lumenPCSVerbatim_evalVerifier_eq_true] at hAcc
      exact hFail hAcc
    · have hAcc := hComp pp w.f r 0 1
      dsimp only at hAcc
      rw [lumenPCSRepaired_evalVerifier_eq_true] at hAcc
      exact hFail hAcc
  refine ⟨⟨inst, sec, 2, by change 1 < @Fintype.card H instFintypeH; omega,
    by change 2 ≤ @Fintype.card H instFintypeH; omega, ?_, hM₁, hM₂,
    C_ne_zero.mpr (by decide), C_ne_zero.mpr (by decide), C_ne_zero.mpr (by decide),
    ?_, ?_, hRel, hRej⟩,
    hNotComp, hNotCorr, hNotEval.1, hNotEval.2⟩
  · change ((@Fintype.card H instFintypeH : ℕ) : ZMod 5) ≠ 0; rw [hcardH]; decide
  · change (1 : ZMod 5) ≠ 2; decide
  · change (2 : ZMod 5) ^ @Fintype.card H instFintypeH - 1 ≠ 0; rw [hcardH]; decide

/-- Standing-hypothesis non-vacuity witness for Section 6.1 completeness algebra over a genuine
finite field `ZMod 5` (`α = 2, d = 3, g = 2 ≠ 0, 1`, nontrivial `f, p₁, p₂`, `lumenCommitQ ≠ 0`,
`evalDecompose`, `verifyEvalCheck_honest_steps`, `completenessQ`, and `evalFold`). -/
theorem lumen_completeness_algebra_nonempty :
    ∃ (setup : LumenPCSSetup (ZMod 5) 2) (w : LumenPCSWitness (ZMod 5) setup.d)
      (fEval h₁ h₂ : (ZMod 5)[X]) (v vPrime uPrime cardV : ZMod 5) (b : ℕ),
      setup.g ≠ 0 ∧ setup.g ≠ 1 ∧ 1 < setup.d ∧
        w.f ≠ 0 ∧ w.p₁ ≠ 0 ∧ setup.p₂ ≠ 0 ∧ lumenCommitQ setup w ≠ 0 ∧
        b < setup.d ∧ fEval = C (b : ZMod 5) * h₁ - h₂ ∧
        h₁.eval v = vPrime ∧ h₂.eval v = uPrime * cardV ∧
        verifyEvalCheck fEval v ((challengeMod b setup.d : ℕ) : ZMod 5) vPrime uPrime cardV ∧
        completenessQ 1 2 ![3, 4] = 11 ∧ evalFold (2 : ZMod 5) 3 4 = 4 := by
  let setup : LumenPCSSetup (ZMod 5) 2 :=
    { g := 2, v := ![1, 2], d := 3, hd := by decide, p₂ := X + 1, hp₂ := by compute_degree! }
  let w : LumenPCSWitness (ZMod 5) setup.d :=
    { f := X ^ 2 + 1, hf := by dsimp only [setup]; compute_degree!
      p₁ := X ^ 2 + X + 1
      hp₁_monic := by rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
      hp₁_deg := by dsimp only [setup]; compute_degree!, gExp := 1 }
  refine ⟨setup, w, C (1 : ZMod 5) * X - (X - 1), X, X - 1, 1, 1, 0, 2, 1,
    by decide, by decide, by decide, ?_, ?_, ?_, ?_, by decide, rfl, by simp, by simp, ?_, ?_, ?_⟩
  · intro h; have he := congrArg (Polynomial.eval (0 : ZMod 5)) h; simp [w] at he
  · intro h; have he := congrArg (Polynomial.eval (0 : ZMod 5)) h; simp [w] at he
  · intro h; have he := congrArg (Polynomial.eval (0 : ZMod 5)) h; simp [setup] at he
  · intro h
    have he := congrArg (Polynomial.eval (0 : ZMod 5)) h
    rw [lumenCommitQ_apply, eval_commitAuxPoly] at he
    dsimp [setup, w] at he
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one,
      eval_add, eval_pow, eval_X, eval_one, eval_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, zero_add] at he
    exact (by decide : ((1 : ZMod 5) + 2) * 1 + 1 = 0 → False) he
  · exact verifyEvalCheck_honest_steps _ X (X - 1) 1 1 0 2 1 setup.d
      rfl (by decide) (by simp) (by simp)
  · have h25 : ∑ i : Fin 2, ((![3, 4] : Fin 2 → ℝ) i) ^ 2 = 5 ^ 2 := by norm_num [Fin.sum_univ_two]
    rw [completenessQ, h25, Real.sqrt_sq (by norm_num)]; norm_num
  · dsimp [evalFold]; decide

end Completeness

/-! ### Section 6.2: Soundness, Modular Schwartz–Zippel, and 2-Challenge Extraction -/

section Soundness

/-- First-round extractor polynomial $f(x)$ in the soundness proof (Section 6.2, line 548):
$$f(x) = \sum_{h \in \mathbb{H}} \left((\hat{r}(h) + M_1 \cdot \hat{s}(h)) \cdot
  \Lambda_{\mathbb{H}}(x, h) + \hat{r}(h) \cdot \hat{s}(h) \cdot P_3(x, h)\right).$$ -/
noncomputable def soundnessExtractorPoly {F : Type*} [Field F]
    (H : Subgroup Fˣ) [Fintype H] (hatR hatS : F → F) (P₃ : F → F → F) (M₁ x : F) : F :=
  ∑ h ∈ subgroupNodes H,
    ((hatR (h : F) + M₁ * hatS (h : F)) * subgroupBivariateLagrange H x (h : F) +
      hatR (h : F) * hatS (h : F) * P₃ x (h : F))

private lemma schwartz_zippel_transfer {μ : ℕ} {R : Type*}
    (S : Finset R) (p q : (Fin μ → R) → Prop) [DecidablePred p] [DecidablePred q] {B : ℚ≥0}
    (hB : (#{x ∈ Fintype.piFinset (fun _ : Fin μ ↦ S) | q x} : ℚ≥0) / ((#S : ℚ≥0) ^ μ) ≤ B)
    (hpq : ∀ x, p x ↔ q x) :
    (#{x ∈ Fintype.piFinset (fun _ : Fin μ ↦ S) | p x} : ℚ≥0) / ((#S : ℚ≥0) ^ μ) ≤ B := by
  have hfilt : #{x ∈ Fintype.piFinset (fun _ : Fin μ ↦ S) | p x} =
      #{x ∈ Fintype.piFinset (fun _ : Fin μ ↦ S) | q x} := by
    congr 1; exact Finset.filter_congr fun x _ ↦ hpq x
  rwa [hfilt]

private lemma totalDegree_modPoly_le {μ : ℕ} (p : ℕ) (P : MvPolynomial (Fin μ) ℤ) :
    (modPoly p P).totalDegree ≤ P.totalDegree := by
  rw [modPoly]
  exact Finset.sup_mono (MvPolynomial.support_map_subset (Int.castRingHom (ZMod p)) P)

/-- **Modular Multilinear Schwartz–Zippel Lemma** (Section 6.2, line 604): for a prime $p$,
an integer polynomial $P \in \mathbb{Z}[X_1, \dots, X_\mu]$ with $P \bmod p \neq 0$, and any
finite subset $S \subseteq \mathbb{Z}/p\mathbb{Z}$, the fraction of roots of $P \bmod p$ in
$S^\mu$ is bounded by $\deg(P \bmod p) / |S| \le \deg(P) / |S|$. -/
theorem modular_schwartz_zippel_bound {μ : ℕ} (p : ℕ) [Fact (Nat.Prime p)]
    (P : MvPolynomial (Fin μ) ℤ) (hP : modPoly p P ≠ 0) (S : Finset (ZMod p)) :
    (#{x ∈ Fintype.piFinset (fun _ : Fin μ ↦ S) |
        (MvPolynomial.eval (fun i ↦ (ZMod.cast (x i) : ℤ)) P : ZMod p) = 0} : ℚ≥0) /
        ((#S : ℚ≥0) ^ μ) ≤ (modPoly p P).totalDegree / (#S : ℚ≥0) ∧
      (#{x ∈ Fintype.piFinset (fun _ : Fin μ ↦ S) |
        (MvPolynomial.eval (fun i ↦ (ZMod.cast (x i) : ℤ)) P : ZMod p) = 0} : ℚ≥0) /
        ((#S : ℚ≥0) ^ μ) ≤ P.totalDegree / (#S : ℚ≥0) := by
  have hSZ :
      (#{x ∈ Fintype.piFinset (fun _ : Fin μ ↦ S) |
          (MvPolynomial.eval (fun i ↦ (ZMod.cast (x i) : ℤ)) P : ZMod p) = 0} : ℚ≥0) /
          ((#S : ℚ≥0) ^ μ) ≤ (modPoly p P).totalDegree / (#S : ℚ≥0) :=
    schwartz_zippel_transfer S _ _ (MvPolynomial.schwartz_zippel_totalDegree hP S) fun x ↦ by
      rw [← eval_modPoly p P (fun i ↦ (ZMod.cast (x i) : ℤ))]
      simp only [ZMod.intCast_zmod_cast]
  exact ⟨hSZ, hSZ.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (totalDegree_modPoly_le p P)) (by positivity))⟩

/-- Parameter $\Chi = \lambda \epsilon^2$ in the soundness proof (Section 6.2, line 553). -/
@[expose] def soundnessChi (lam eps : ℝ) : ℝ := lam * eps ^ 2

/-- Parameter $\Psi = \log \lambda + \epsilon$ in the soundness proof (Section 6.2, line 553). -/
@[expose] def soundnessPsi (logLam eps : ℝ) : ℝ := logLam + eps

/-- Parameter $\Omega = 2^\alpha \cdot (\epsilon - \lambda)$ in the soundness proof
(Section 6.2, line 553). -/
@[expose] def soundnessOmega (α : ℕ) (lam eps : ℝ) : ℝ := (2 : ℝ) ^ α * (eps - lam)

/-- Algebraic characterization of
$2(\lambda + 1) + \log \alpha_1 = 2(\lambda + \Chi + 1) + \Psi^2 + 2\Omega$
(Section 6.2, lines 555–556). -/
theorem soundness_log_alpha1_eq_iff (α : ℕ) (lam logLam eps logAlpha1 : ℝ) :
    let chi := soundnessChi lam eps
    let psi := soundnessPsi logLam eps
    let omega := soundnessOmega α lam eps
    2 * (lam + 1) + logAlpha1 = 2 * (lam + chi + 1) + psi ^ 2 + 2 * omega ↔
      logAlpha1 = 2 * chi + psi ^ 2 + 2 * omega := by
  dsimp only; constructor <;> intro h <;> linarith

section MatrixExtraction

variable {R : Type*} [CommRing R]

/-- The $2 \times 2$ diagonal opening matrix
$Q_{\mathrm{mat}} = \begin{bmatrix} q_1 & 0 \\ 0 & q_2 \end{bmatrix}$
(Section 6.2, lines 572–575). -/
@[expose]
def soundnessDiagQ (q₁ q₂ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then q₁ else if i = 1 ∧ j = 1 then q₂ else 0

/-- The $2 \times 2$ Vandermonde challenge matrix
$A_{\mathrm{mat}} = \begin{bmatrix} 1 & \alpha_1 \\ 1 & \alpha_2 \end{bmatrix}$
(Section 6.2, lines 575–578). -/
@[expose]
def soundnessVandermonde (α₁ α₂ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then α₁ else α₂

/-- The repaired $2 \times 2$ adjugate extraction matrix
$E_{\mathrm{mat}} = \begin{bmatrix} \alpha_2 q_2 & -\alpha_1 q_1 \\ -q_2 & q_1 \end{bmatrix}$
(Section 6.2, lines 588–591, with $-\alpha_1 q_1$ in entry $(0, 1)$). -/
@[expose]
def soundnessAdjugate (q₁ q₂ α₁ α₂ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then α₂ * q₂ else if i = 0 ∧ j = 1 then -(α₁ * q₁)
    else if i = 1 ∧ j = 0 then -q₂ else q₁

/-- The printed $2 \times 2$ matrix in Section 6.2, lines 588–591, with $-\alpha_2 q_1$ in
entry $(0, 1)$. -/
@[expose]
def soundnessPrintedMatrix (q₁ q₂ α₂ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then α₂ * q₂ else if i = 0 ∧ j = 1 then -(α₂ * q₁)
    else if i = 1 ∧ j = 0 then -q₂ else q₁

/-- **Matrix Adjugate Factorization for 2-Challenge Special Soundness**
(Section 6.2, lines 572–595):
$E_{\mathrm{mat}} Q_{\mathrm{mat}} A_{\mathrm{mat}} = (\alpha_2 - \alpha_1) q_1 q_2 \cdot I_2$. -/
theorem soundnessAdjugate_mul_diag_mul_vandermonde (q₁ q₂ α₁ α₂ : R) :
    soundnessAdjugate q₁ q₂ α₁ α₂ * soundnessDiagQ q₁ q₂ * soundnessVandermonde α₁ α₂ =
      ((α₂ - α₁) * q₁ * q₂) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [soundnessAdjugate, soundnessDiagQ, soundnessVandermonde, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- **2-Challenge Special-Soundness Extraction** (Section 6.2, lines 566–598): if
$q_1 (c_1 + \alpha_1 c_2) = f_1$ and $q_2 (c_1 + \alpha_2 c_2) = f_2$, then
$(\alpha_2 - \alpha_1) q_1 q_2 c_1 = \alpha_2 q_2 f_1 - \alpha_1 q_1 f_2$ and
$(\alpha_2 - \alpha_1) q_1 q_2 c_2 = -q_2 f_1 + q_1 f_2$. -/
theorem two_challenge_matrix_extraction {q₁ q₂ α₁ α₂ c₁ c₂ f₁ f₂ : R}
    (h₁ : q₁ * (c₁ + α₁ * c₂) = f₁) (h₂ : q₂ * (c₁ + α₂ * c₂) = f₂) :
    (α₂ - α₁) * q₁ * q₂ * c₁ = α₂ * q₂ * f₁ - α₁ * q₁ * f₂ ∧
      (α₂ - α₁) * q₁ * q₂ * c₂ = -q₂ * f₁ + q₁ * f₂ := by
  constructor <;> · rw [← h₁, ← h₂]; ring

/-- **Unique Witness Inversion under Distinct Challenges $\alpha_1 \neq \alpha_2$**
(Section 6.2, lines 566–598). -/
theorem two_challenge_unique_witness_recovery {F : Type*} [Field F]
    {q₁ q₂ α₁ α₂ c₁ c₂ f₁ f₂ : F}
    (hα : α₁ ≠ α₂) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (h₁ : q₁ * (c₁ + α₁ * c₂) = f₁) (h₂ : q₂ * (c₁ + α₂ * c₂) = f₂) :
    c₁ = (α₂ * q₂ * f₁ - α₁ * q₁ * f₂) / ((α₂ - α₁) * q₁ * q₂) ∧
      c₂ = (-q₂ * f₁ + q₁ * f₂) / ((α₂ - α₁) * q₁ * q₂) := by
  have hdet : (α₂ - α₁) * q₁ * q₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hα.symm) hq₁) hq₂
  obtain ⟨hc₁, hc₂⟩ := two_challenge_matrix_extraction h₁ h₂
  exact ⟨by rw [← hc₁, mul_div_cancel_left₀ c₁ hdet], by rw [← hc₂, mul_div_cancel_left₀ c₂ hdet]⟩

/-- **Counterexample to the Printed Entry $-\alpha_2 q_1$ in Line 589**
(Section 6.2, lines 585–595). -/
theorem soundnessPrintedMatrix_counterexample :
    soundnessPrintedMatrix (1 : ℤ) 1 2 * soundnessDiagQ 1 1 * soundnessVandermonde 1 2 ≠
      (((2 : ℤ) - 1) * 1 * 1) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
  simp [soundnessPrintedMatrix, soundnessDiagQ, soundnessVandermonde, Matrix.mul_apply,
    Fin.sum_univ_two] at h00

end MatrixExtraction

/-- **2-Challenge Special-Soundness Witness Extractor** (Section 6.2, lines 566–598):
given $\alpha_1 \neq \alpha_2$, $q_1 \neq 0$, $q_2 \neq 0$, and transcript evaluations $(f_1, f_2)$,
constructs the unique witness $(c_1, c_2) \in F \times F$ satisfying
$q_1 (c_1 + \alpha_1 c_2) = f_1$ and $q_2 (c_1 + \alpha_2 c_2) = f_2$. -/
theorem two_challenge_lumen_extractor {F : Type*} [Field F]
    (q₁ q₂ α₁ α₂ f₁ f₂ : F) (hα : α₁ ≠ α₂) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    let det := (α₂ - α₁) * q₁ * q₂
    let c₁ := (α₂ * q₂ * f₁ - α₁ * q₁ * f₂) / det
    let c₂ := (-q₂ * f₁ + q₁ * f₂) / det
    (q₁ * (c₁ + α₁ * c₂) = f₁ ∧ q₂ * (c₁ + α₂ * c₂) = f₂) ∧
      ∀ c₁' c₂' : F,
        q₁ * (c₁' + α₁ * c₂') = f₁ → q₂ * (c₁' + α₂ * c₂') = f₂ →
        c₁' = c₁ ∧ c₂' = c₂ := by
  have hdet : (α₂ - α₁) * q₁ * q₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hα.symm) hq₁) hq₂
  have hc1 : q₁ * ((α₂ * q₂ * f₁ - α₁ * q₁ * f₂) / ((α₂ - α₁) * q₁ * q₂) +
      α₁ * ((-q₂ * f₁ + q₁ * f₂) / ((α₂ - α₁) * q₁ * q₂))) = f₁ := by
    field_simp [hdet]; ring
  have hc2 : q₂ * ((α₂ * q₂ * f₁ - α₁ * q₁ * f₂) / ((α₂ - α₁) * q₁ * q₂) +
      α₂ * ((-q₂ * f₁ + q₁ * f₂) / ((α₂ - α₁) * q₁ * q₂))) = f₂ := by
    field_simp [hdet]; ring
  exact ⟨⟨hc1, hc2⟩, fun c₁' c₂' h₁ h₂ ↦ two_challenge_unique_witness_recovery hα hq₁ hq₂ h₁ h₂⟩

/-- Case 1 Schwartz–Zippel probability upper bound $\frac{\lambda - 2\alpha + 3}{2^\epsilon}$
(Section 6.2, line 606). -/
@[expose]
noncomputable def soundnessCase1Bound (lam α : ℝ) (eps : ℕ) : ℝ :=
  (lam - 2 * α + 3) / (2 : ℝ) ^ eps

/-- Case 2 value bound (Section 6.2, lines 600 and 612): for $f \in \mathbb{R}[X_1, \dots, X_\mu]$
with $f(x) = q \cdot h_\mu$, $|h_\mu| \le B_\mu$, and $0 \le q \le \Chi_{i-1} = \lambda \epsilon^2$,
we have $|f(x)| \le q \cdot B_\mu \le \Chi_{i-1} \cdot B_\mu$. -/
theorem soundness_case2_val_le {μ : ℕ} (f : MvPolynomial (Fin μ) ℝ) (x : Fin μ → ℝ)
    (hMu BMu q lam eps : ℝ)
    (hf : MvPolynomial.eval x f = q * hMu) (hh : |hMu| ≤ BMu)
    (hq0 : 0 ≤ q) (hq : q ≤ soundnessChi lam eps) :
    |MvPolynomial.eval x f| ≤ q * BMu ∧
      |MvPolynomial.eval x f| ≤ soundnessChi lam eps * BMu := by
  have hBMu : 0 ≤ BMu := (abs_nonneg hMu).trans hh
  have h1 : |MvPolynomial.eval x f| ≤ q * BMu := by
    rw [hf, abs_mul, abs_of_nonneg hq0]; exact mul_le_mul_of_nonneg_left hh hq0
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right hq hBMu)⟩

/-- Case 2 logarithmic inequality chain (Section 6.2, line 613), grounded on a nonzero-length
coefficient vector `coeffs : Fin m → ℝ` (`[NeZero m]`), $\Chi_{i-1} = \mathrm{soundnessChi}\
\lambda\ \epsilon$, and $\Omega_{i-1} = \mathrm{soundnessOmega}\ \alpha\ \lambda\ \epsilon$. -/
theorem soundness_case2_log_chain {m : ℕ} [NeZero m] (coeffs : Fin m → ℝ)
    (α : ℕ) (lam eps BMu Bi : ℝ)
    (hChi : 0 < soundnessChi lam eps) (hBMu : 0 < BMu) (hBi : 0 < Bi)
    (hLogBi : Real.log Bi =
      soundnessChi lam eps + soundnessOmega α lam eps + Real.log BMu)
    (hLt : Bi < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |coeffs i|)) :
    let chiPrev := soundnessChi lam eps
    let omegaPrev := soundnessOmega α lam eps
    let normF := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |coeffs i|)
    Real.log (chiPrev * BMu) = Real.log chiPrev + Real.log BMu ∧
      Real.log chiPrev + Real.log BMu ≤ Real.log Bi - omegaPrev ∧
      Real.log Bi - omegaPrev < Real.log normF - omegaPrev := by
  dsimp only
  have hlog_le := Real.log_le_sub_one_of_pos hChi
  have hlog_lt := Real.log_lt_log hBi hLt
  exact ⟨Real.log_mul hChi.ne' hBMu.ne', by linarith, by linarith⟩

local instance instFactPrimeFiveSec : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Refutation of Theorem 6.2** (Section 6.2, lines 534–540):
over `ZMod 5` with non-degenerate setup (`g = 2 ≠ 0, 1`, `d = 3 > 1`, nonzero `v`, nonzero `p₂`,
`lumenCommitQ ≠ 0`), two distinct valid `LumenPCSWitness` polynomials `w₀.f = 0` and `w₁.f = X`
yield identical commitments `(c, q)` and identical verifier-accepted `VerifyEval` transcripts
across all challenges `b : Fin 2`, so no witness-extended emulator can recover `w.f`; and
`lumenPCSRepaired (ZMod 5) 4` and `lumenPCSVerbatim (ZMod 5) 4` fail `IsEvalSound` on the same
finite-field `ZMod 5` setup while accepting false evaluation claims on committed polynomials. -/
theorem theorem6_2_compiled_argument_not_sound :
    (∃ (setup : LumenPCSSetup (ZMod 5) 4)
       (w₀ w₁ : LumenPCSWitness (ZMod 5) setup.d)
       (τ : Fin 2 → ℕ × ZMod 5 × ZMod 5 × ZMod 5),
       let u := generatorPowers setup.g 4
       setup.g ≠ 0 ∧ setup.g ≠ 1 ∧ 1 < setup.d ∧
         setup.p₂ ≠ 0 ∧ lumenCommitQ setup w₀ ≠ 0 ∧ lumenCommitQ setup w₁ ≠ 0 ∧
         w₀.p₁ ≠ 0 ∧ w₁.p₁ ≠ 0 ∧
         w₀.f ≠ w₁.f ∧ w₀.f.eval 1 ≠ w₁.f.eval 1 ∧
         lumenCommitC setup 1 w₀ = lumenCommitC setup 1 w₁ ∧
         lumenCommitQ setup w₀ = lumenCommitQ setup w₁ ∧
         (∀ ε q c, IsCommittedPoly u w₀.f w₀.p₁ ε q c ↔ IsCommittedPoly u w₁.f w₁.p₁ ε q c) ∧
         (∀ b : Fin 2, (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
           (lumenCommitC setup 1 w₀, lumenCommitQ setup w₀) 1 0 b (τ b) = true) ∧
         (∀ b : Fin 2, (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
           (lumenCommitC setup 1 w₁, lumenCommitQ setup w₁) 1 0 b (τ b) = true) ∧
         ¬ ∃ ext : (RatFunc (ZMod 5) × (ZMod 5)[X]) →
             (Fin 2 → ℕ × ZMod 5 × ZMod 5 × ZMod 5) → (ZMod 5)[X],
           ∀ w : LumenPCSWitness (ZMod 5) setup.d,
             (∀ b : Fin 2, (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
               (lumenCommitC setup 1 w, lumenCommitQ setup w) 1 0 b (τ b) = true) →
             ext (lumenCommitC setup 1 w, lumenCommitQ setup w) τ = w.f) ∧
      ¬ (lumenPCSRepaired (ZMod 5) 4).IsEvalSound ∧
      ¬ (lumenPCSVerbatim (ZMod 5) 4).IsEvalSound ∧
      ∃ (pp : LumenPCSSetup (ZMod 5) 4) (w : LumenPCSWitness (ZMod 5) pp.d)
        (r : LumenOpening (ZMod 5)) (π : Fin 2 → ℕ × ZMod 5 × ZMod 5 × ZMod 5),
        pp.g ≠ 0 ∧ pp.g ≠ 1 ∧ 1 < pp.d ∧ pp.p₂ ≠ 0 ∧ lumenCommitQ pp w ≠ 0 ∧
          (1 : ZMod 5) ≠ w.f.eval 0 ∧
          (∀ b : Fin 2, (lumenPCSVerbatim (ZMod 5) 4).evalVerifier pp
            ((lumenPCSRepaired (ZMod 5) 4).commit pp w.f r) 0 1 b (π b) = true) ∧
          (∀ b : Fin 2, (lumenPCSRepaired (ZMod 5) 4).evalVerifier pp
            ((lumenPCSRepaired (ZMod 5) 4).commit pp w.f r) 0 1 b (π b) = true) := by
  let setup : LumenPCSSetup (ZMod 5) 4 :=
    { g := 2, v := ![1, 1, 1, 1], d := 2, hd := by decide, p₂ := 1, hp₂ := by simp }
  let w₀ : LumenPCSWitness (ZMod 5) setup.d :=
    { f := 0, hf := by simp [setup], p₁ := X, hp₁_monic := monic_X,
      hp₁_deg := by dsimp only [setup]; compute_degree!, gExp := 1 }
  let w₁ : LumenPCSWitness (ZMod 5) setup.d :=
    { f := X, hf := by dsimp only [setup]; compute_degree!, p₁ := X, hp₁_monic := monic_X,
      hp₁_deg := by dsimp only [setup]; compute_degree!, gExp := 1 }
  let τ : Fin 2 → ℕ × ZMod 5 × ZMod 5 × ZMod 5 := fun b ↦ (challengeMod b.val setup.d, 0, 0, 0)
  have hsum : ∑ i : Fin 4, generatorPowers setup.g 4 i = 0 := by decide
  have hwf : w₀.f ≠ w₁.f := fun h ↦ by
    have he := congrArg (fun p : (ZMod 5)[X] ↦ p.eval 1) h; simp [w₀, w₁] at he
  have heval : w₀.f.eval 1 ≠ w₁.f.eval 1 := by simp [w₀, w₁]
  have hc : lumenCommitC setup 1 w₀ = lumenCommitC setup 1 w₁ := by
    rw [lumenCommitC_apply, lumenCommitC_apply, commitNumeratorPoly_def, commitNumeratorPoly_def,
      lumenCommitQ_apply, lumenCommitQ_apply, hsum]
    simp only [map_zero, zero_mul, zero_add, w₀, w₁]
  have hq : lumenCommitQ setup w₀ = lumenCommitQ setup w₁ := rfl
  have hq0 : lumenCommitQ setup w₀ ≠ 0 := fun h ↦ by
    have he := congrArg (Polynomial.eval (0 : ZMod 5)) h
    rw [lumenCommitQ_apply, eval_commitAuxPoly] at he
    dsimp [setup, w₀] at he
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, pow_one, eval_X, eval_one, eval_zero] at he
    exact (by decide : (((1 : ℤ) : ZMod 5) + ((1 : ℤ) : ZMod 5) +
      ((1 : ℤ) : ZMod 5) + ((1 : ℤ) : ZMod 5)) * 0 + 1 = 0 → False) he
  have hq1 : lumenCommitQ setup w₁ ≠ 0 := hq ▸ hq0
  have hAcc₀ : ∀ b : Fin 2,
      (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
        (lumenCommitC setup 1 w₀, lumenCommitQ setup w₀) 1 0 b (τ b) = true := fun b ↦ by
    rw [lumenPCSRepaired_evalVerifier_eq_true, lumenVerifyEval_iff]
    simp [τ]
  have hAcc₁ : ∀ b : Fin 2,
      (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
        (lumenCommitC setup 1 w₁, lumenCommitQ setup w₁) 1 0 b (τ b) = true := fun b ↦ by
    rw [lumenPCSRepaired_evalVerifier_eq_true, lumenVerifyEval_iff]
    simp [τ]
  have hCommIff : ∀ ε q c,
      IsCommittedPoly (generatorPowers setup.g 4) w₀.f w₀.p₁ ε q c ↔
        IsCommittedPoly (generatorPowers setup.g 4) w₁.f w₁.p₁ ε q c := by
    intro ε q c
    rw [isCommittedPoly_iff, isCommittedPoly_iff, commitNumeratorPoly_def,
      commitNumeratorPoly_def, hsum]
    simp only [map_zero, zero_mul, zero_add, w₀, w₁]
  have hNoExt : ¬ ∃ ext : (RatFunc (ZMod 5) × (ZMod 5)[X]) →
      (Fin 2 → ℕ × ZMod 5 × ZMod 5 × ZMod 5) → (ZMod 5)[X],
      ∀ w : LumenPCSWitness (ZMod 5) setup.d,
        (∀ b : Fin 2, (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
          (lumenCommitC setup 1 w, lumenCommitQ setup w) 1 0 b (τ b) = true) →
        ext (lumenCommitC setup 1 w, lumenCommitQ setup w) τ = w.f := by
    rintro ⟨ext, hext⟩
    have e₀ := hext w₀ hAcc₀
    have e₁ := hext w₁ hAcc₁
    rw [hc, hq] at e₀
    exact hwf (e₀.symm.trans e₁)
  let r : LumenOpening (ZMod 5) := ⟨w₀.p₁, w₀.hp₁_monic, 1, one_ne_zero, w₀.gExp⟩
  let π : Fin 2 → ℕ × ZMod 5 × ZMod 5 × ZMod 5 :=
    fun b ↦ (challengeMod b.val setup.d, 0, -((4 : ℕ) : ZMod 5)⁻¹, 0)
  have h40 : ((4 : ℕ) : ZMod 5) ≠ 0 := by decide
  have hVerbFalse : ∀ b : Fin 2, (lumenPCSVerbatim (ZMod 5) 4).evalVerifier setup
      ((lumenPCSRepaired (ZMod 5) 4).commit setup w₀.f r) 0 1 b (π b) = true := fun b ↦ by
    rw [lumenPCSVerbatim_evalVerifier_eq_true, lumenVerifyEval_iff]
    simp only [π, true_and, mul_zero, neg_mul, zero_sub, neg_neg]
    exact (inv_mul_cancel₀ h40).symm
  have hRepFalse : ∀ b : Fin 2, (lumenPCSRepaired (ZMod 5) 4).evalVerifier setup
      ((lumenPCSRepaired (ZMod 5) 4).commit setup w₀.f r) 0 1 b (π b) = true := fun b ↦ by
    rw [lumenPCSRepaired_evalVerifier_eq_true, lumenVerifyEval_iff]
    simp only [π, true_and, mul_zero, neg_mul, zero_sub, neg_neg]
    exact (inv_mul_cancel₀ h40).symm
  have hNotRep : ¬ (lumenPCSRepaired (ZMod 5) 4).IsEvalSound := by
    rw [PolynomialCommitmentScheme.isEvalSound_iff]
    intro hSound
    have hev := hSound setup w₀.f r 0 1 0 (π 0) (hRepFalse 0)
    simp only [w₀, eval_zero] at hev
    exact one_ne_zero hev
  have hNotVerb : ¬ (lumenPCSVerbatim (ZMod 5) 4).IsEvalSound := by
    rw [PolynomialCommitmentScheme.isEvalSound_iff]
    intro hSound
    have hEq : (lumenPCSVerbatim (ZMod 5) 4).commit setup w₀.f r =
        (lumenPCSRepaired (ZMod 5) 4).commit setup w₀.f r := rfl
    have hev := hSound setup w₀.f r 0 1 0 (π 0) (hEq ▸ hVerbFalse 0)
    simp only [w₀, eval_zero] at hev
    exact one_ne_zero hev
  refine ⟨⟨setup, w₀, w₁, τ, by decide, by decide, by decide, one_ne_zero, hq0, hq1,
    X_ne_zero, X_ne_zero, hwf, heval, hc, hq, hCommIff, hAcc₀, hAcc₁, hNoExt⟩,
    hNotRep, hNotVerb,
    ⟨setup, w₀, r, π, by decide, by decide, by decide, one_ne_zero, hq0,
      by simp [w₀], hVerbFalse, hRepFalse⟩⟩

/-- Standing-hypothesis non-vacuity witness for Section 6.2 soundness
(`modular_schwartz_zippel_bound`, `two_challenge_lumen_extractor`,
`soundnessAdjugate_mul_diag_mul_vandermonde`, `soundnessExtractorPoly`,
`soundnessCase1Bound`, `soundness_case2_val_le`, and `soundness_case2_log_chain`). -/
theorem soundness_two_challenge_nonempty :
    ∃ (P : MvPolynomial (Fin 2) ℤ) (S : Finset (ZMod 5))
      (q₁ q₂ α₁ α₂ c₁ c₂ f₁ f₂ : ℚ) (coeffs : Fin 2 → ℝ) (BMu Bi : ℝ),
      modPoly 5 P ≠ 0 ∧ 0 < #S ∧ α₁ ≠ α₂ ∧ q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
        q₁ * (c₁ + α₁ * c₂) = f₁ ∧ q₂ * (c₁ + α₂ * c₂) = f₂ ∧
        (α₂ - α₁) * q₁ * q₂ ≠ 0 ∧
        soundnessExtractorPoly (⊥ : Subgroup ℚˣ) (fun _ ↦ 2) (fun _ ↦ 3)
          (fun _ _ ↦ 1) 5 2 ≠ 0 ∧
        0 < soundnessChi 2 1 ∧ 0 < BMu ∧ 0 < Bi ∧
        Real.log Bi = soundnessChi 2 1 + soundnessOmega 1 2 1 + Real.log BMu ∧
        Bi < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |coeffs i|) ∧
        0 < soundnessCase1Bound 2 1 1 := by
  let P : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 + MvPolynomial.X 1
  have hP5 : modPoly 5 P ≠ 0 := fun h0 ↦ by
    have he := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ ((1 : ℤ) : ZMod 5))) h0
    rw [eval_modPoly] at he; simp only [P, map_add, MvPolynomial.eval_X] at he
    revert he; decide
  let coeffs : Fin 2 → ℝ := ![1, 3]
  have hSup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |coeffs i|) = 3 := by
    simp only [Fin.univ_succ, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      coeffs]; norm_num
  have hLog2 : Real.log 2 = soundnessChi 2 1 + soundnessOmega 1 2 1 + Real.log 2 := by
    norm_num [soundnessChi, soundnessOmega]
  have hLt : (2 : ℝ) < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |coeffs i|) := by
    rw [hSup]; norm_num
  refine ⟨P, Finset.univ, 2, 3, 1, 2, 5, 7, 24, 57, coeffs, 2, 2,
    hP5, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, by norm_num [soundnessChi], by norm_num, by norm_num,
    hLog2, hLt, by norm_num [soundnessCase1Bound]⟩
  have hsub : subgroupNodes (⊥ : Subgroup ℚˣ) = {1} := by ext x; simp [Subgroup.mem_bot]
  rw [soundnessExtractorPoly, hsub, Finset.sum_singleton, Units.val_one,
    subgroupBivariateLagrange_def,
    eval_vanishingPoly, eval_vanishingPoly]; norm_num

end Soundness

end Papers.arxiv_2312_14159
