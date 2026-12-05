module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Van Vu, Tomotaka Kuwahara, Keiji Saito,
   "Optimal light cone for macroscopic particle transport in long-range systems: A quantum speed
   limit approach", arXiv:2307.01059 (v1), https://arxiv.org/abs/2307.01059, DOI:
   https://doi.org/10.22331/q-2024-09-25-1483. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01059.Defs
public import Papers.arxiv_2307_01059.StateTransfer

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Large-$U$ Quantum Zeno Transfer, Optimal Linear Protocol, and Supersonic Bosonic Transport

Formalization of the block-gap Duhamel/Zeno perturbation lemma, Lemmas 2 and 4
(`lem:state.trans2` and `lem:state.trans4`), the 1D bond-subspace lifting lemma,
Theorem 1 Remark (iii) optimal $O(L)$ transport protocol, and Theorem 3 (`thm:inf.speed`)
establishing constant-time ($\tau < \pi / J$) supersonic bosonic transport under
interaction-induced tunneling from `main.tex`
(`arXiv:2307.01059v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `detuneDiag`, `zenoProj`, `zenoEffHam`, `zenoHam`, `norm_exp_zenoEffHam_eq_one`,
  `norm_exp_zenoHam_sub_zenoEffHam_le`, `tendsto_norm_exp_zenoHam`: quantitative $O(1/U)$
  block-gap Duhamel integration-by-parts perturbation bound for quantum Zeno transfer.
- `twoSiteDetunedTunneling`, `twoSiteDetunedHop`, `lemma2_state_transfer`,
  `lemma4_state_transfer`: Lemmas 2 and 4 (`lem:state.trans2`, `lem:state.trans4`) in the
  $U \to +\infty$ limit.
- `bondEmbed`, `exp_submatrix_of_blockPreserving`, `interactionTunnelingHam`: 1D chain embedding,
  block-preserving exponential lifting, and interaction-induced tunneling Hamiltonian.
- `remark_iii_optimal_linear_protocol`: Theorem 1 Remark (iii) optimal $O(L)$ linear-time
  protocol using standard Bose--Hubbard terms ($T_{ij} = 0$).
- `theorem3_total_time_lt_pi_div_J`, `theorem3_supersonic_transport`: Theorem 3 (`thm:inf.speed`)
  achieving $\tau < \pi / J$ macroscopic transport for any $L \ge 3$ and $\varepsilon > 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.01059v1`), Theorem 1
Remark (iii), Theorem 3 (`\label{thm:inf.speed}`, Eq. `\label{eq:tunneling.Hamiltonian.BH}`),
Lemma 2, and Lemma 4.

## Formalization Notes

See `README.md#formalization-notes` §2.2 regarding non-resonant detuning degeneracies in the
proof text of Lemma 2 (`main.tex:1163, 1171`), avoided here via block-gap Duhamel decoupling.
-/

public section
noncomputable section
namespace Papers.arxiv_2307_01059

open Complex Filter Set MeasureTheory
open scoped BigOperators ComplexOrder Matrix Topology

/-! ### 1. Quantitative Block-Gap Quantum Zeno / Duhamel Perturbation Lemma -/
section QuantumZeno

/-- Detuning diagonal eigenvalue `(M - m)(M + m - 2k + 1)` on `Fin (M + 1)`. -/
def detuneDiag (M k : ℕ) (m : Fin (M + 1)) : ℝ :=
  ((M : ℝ) - m.1) * ((M : ℝ) + m.1 - 2 * k + 1)
lemma detuneDiag_def (M k : ℕ) (m : Fin (M + 1)) :
    detuneDiag M k m = ((M : ℝ) - m.1) * ((M : ℝ) + m.1 - 2 * k + 1) := by rfl
@[simp, grind =] lemma detuneDiag_apply (M k : ℕ) (m : Fin (M + 1)) :
    detuneDiag M k m = ((M : ℝ) - m.1) * ((M : ℝ) + m.1 - 2 * k + 1) := by rfl
/-- The resonant pair `k - 1` and `k` is degenerate for `detuneDiag`. -/
lemma detuneDiag_pred_eq_detuneDiag {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    detuneDiag M k ⟨k - 1, by omega⟩ = detuneDiag M k ⟨k, by omega⟩ := by
  simp only [detuneDiag_apply, Nat.cast_sub hk1, Nat.cast_one]; ring
/-- Difference between `detuneDiag M k q` and the resonant value `detuneDiag M k ⟨k, _⟩`. -/
lemma detuneDiag_sub_eq {M k : ℕ} (hkM : k ≤ M) (q : Fin (M + 1)) :
    detuneDiag M k q - detuneDiag M k ⟨k, by omega⟩ =
      -((q.1 : ℝ) - k) * ((q.1 : ℝ) - (k - 1)) := by simp only [detuneDiag_apply]; ring
/-- Every non-resonant mode `q ∉ {k - 1, k}` is separated from the resonant block by gap `≥ 2`. -/
lemma two_le_abs_detuneDiag_sub {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) {q : Fin (M + 1)}
    (hq1 : q.1 ≠ k - 1) (hq2 : q.1 ≠ k) :
    (2 : ℝ) ≤ |detuneDiag M k q - detuneDiag M k ⟨k, by omega⟩| := by
  rw [detuneDiag_sub_eq hkM q, abs_mul, abs_neg]
  rcases (by omega : q.1 + 2 ≤ k ∨ k + 1 ≤ q.1) with hle | hge
  · have : (q.1 : ℝ) + 2 ≤ k := by exact_mod_cast hle
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; nlinarith
  · have : (k : ℝ) + 1 ≤ q.1 := by exact_mod_cast hge
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; nlinarith
/-- Resonant `2 × 2` block projector `P` onto `{k - 1, k}` in `Fin (M + 1)`. -/
def zenoProj (M k : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.diagonal fun m ↦ if m.1 = k - 1 ∨ m.1 = k then 1 else 0
lemma zenoProj_def (M k : ℕ) :
    zenoProj M k = Matrix.diagonal fun m ↦ if m.1 = k - 1 ∨ m.1 = k then 1 else 0 := by rfl
/-- Detuning diagonal matrix `D = diag(detuneDiag M k m)`. -/
def zenoDetuneMat (M k : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.diagonal fun m ↦ (detuneDiag M k m : ℂ)
lemma zenoDetuneMat_def (M k : ℕ) :
    zenoDetuneMat M k = Matrix.diagonal fun m ↦ (detuneDiag M k m : ℂ) := by rfl
/-- Scaled Sylvester coupling matrix `K = c • G`. -/
def zenoCoupling (M : ℕ) (c : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  (c : ℂ) • (sylvesterSymMatrix M).map Complex.ofReal
lemma zenoCoupling_def (M : ℕ) (c : ℝ) :
    zenoCoupling M c = (c : ℂ) • (sylvesterSymMatrix M).map Complex.ofReal := by rfl
/-- Block-projected effective Hamiltonian `H_eff(U) = U D + P K P + (1 - P) K (1 - P)`. -/
def zenoEffHam (M k : ℕ) (c U : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  (U : ℂ) • zenoDetuneMat M k + zenoProj M k * zenoCoupling M c * zenoProj M k +
    (1 - zenoProj M k) * zenoCoupling M c * (1 - zenoProj M k)
lemma zenoEffHam_def (M k : ℕ) (c U : ℝ) :
    zenoEffHam M k c U = (U : ℂ) • zenoDetuneMat M k + zenoProj M k * zenoCoupling M c *
      zenoProj M k + (1 - zenoProj M k) * zenoCoupling M c * (1 - zenoProj M k) := by rfl
/-- Full detuned Sylvester Hamiltonian `H(U) = U D + K`. -/
def zenoHam (M k : ℕ) (c U : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  (U : ℂ) • zenoDetuneMat M k + zenoCoupling M c
lemma zenoHam_def (M k : ℕ) (c U : ℝ) :
    zenoHam M k c U = (U : ℂ) • zenoDetuneMat M k + zenoCoupling M c := by rfl
lemma zenoDetuneMat_isHermitian (M k : ℕ) : (zenoDetuneMat M k).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _
lemma zenoProj_isHermitian (M k : ℕ) : (zenoProj M k).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.2 fun m ↦ by split_ifs <;> simp
lemma zenoCoupling_isHermitian (M : ℕ) (c : ℝ) : (zenoCoupling M c).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, zenoCoupling_def, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
    (sylvesterSymMatrix_isSymm M).apply j i]
lemma zenoEffHam_isHermitian (M k : ℕ) (c U : ℝ) : (zenoEffHam M k c U).IsHermitian := by
  have hP := zenoProj_isHermitian M k; have hK := zenoCoupling_isHermitian M c
  have hc (P : Matrix _ _ ℂ) (h : P.IsHermitian) : (P * zenoCoupling M c * P).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, h.eq, hK.eq, Matrix.mul_assoc]
  exact (((zenoDetuneMat_isHermitian M k).smul (Complex.conj_ofReal U)).add (hc _ hP)).add
    (hc _ (Matrix.isHermitian_one.sub hP))
lemma zenoHam_isHermitian (M k : ℕ) (c U : ℝ) : (zenoHam M k c U).IsHermitian :=
  ((zenoDetuneMat_isHermitian M k).smul (Complex.conj_ofReal U)).add
    (zenoCoupling_isHermitian M c)
private lemma one_sub_zenoProj_eq (M k : ℕ) : 1 - zenoProj M k =
    Matrix.diagonal fun m ↦ if m.1 = k - 1 ∨ m.1 = k then (0 : ℂ) else 1 := by
  ext x y; by_cases h : x = y <;> [ (subst h; simp [zenoProj_def]; split_ifs <;> simp);
    simp [zenoProj_def, h] ]
private lemma col_sq_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α] {W : Matrix α α ℂ}
    (hW : Wᴴ * W = 1) (j : α) : ∑ x : α, ‖W x j‖ ^ 2 = 1 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re] using congrArg Complex.re (congrFun₂ hW j j)
/-- Every entry of an isometric matrix (`Wᴴ * W = 1`) has norm at most `1`. -/
lemma norm_entry_le_one_of_conjTranspose_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : Wᴴ * W = 1) (i j : α) : ‖W i j‖ ≤ 1 := by
  nlinarith [norm_nonneg (W i j), (Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖W x j‖)
    (Finset.mem_univ i)).trans_eq (col_sq_sum_eq_one hW j)]
private lemma norm_entry_le_one_of_mul_conj {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W * Wᴴ = 1) (i j : α) : ‖W i j‖ ≤ 1 := by
  simpa using norm_entry_le_one_of_conjTranspose_mul_self (W := Wᴴ) (by simpa using hW) j i
private lemma norm_mul_mul_entry_le_of_isom {α : Type*} [Fintype α] [DecidableEq α]
    {W1 X W2 : Matrix α α ℂ} (hW1 : W1 * W1ᴴ = 1) (hW2 : W2ᴴ * W2 = 1) (i j : α) :
    ‖(W1 * X * W2) i j‖ ≤ ∑ a : α, ∑ b : α, ‖X a b‖ := by
  rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ ↦ ?_).trans
    Finset.sum_comm.le); rw [norm_mul, Matrix.mul_apply]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (norm_entry_le_one_of_conjTranspose_mul_self hW2 b j)).trans
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_))
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_entry_le_one_of_mul_conj hW1 i a)
private lemma matrix_tendsto_iff {α : Type*} {l : Filter ℝ} {f : ℝ → Matrix α α ℂ}
    {g : Matrix α α ℂ} : Tendsto f l (𝓝 g) ↔ ∀ i j, Tendsto (fun x ↦ f x i j) l (𝓝 (g i j)) :=
  ⟨fun h i j ↦ (continuous_id.matrix_elem i j).continuousAt.tendsto.comp h, fun h ↦
    (continuous_matrix fun i j ↦ continuous_apply_apply i j : Continuous (Matrix.of :
      (α → α → ℂ) → Matrix α α ℂ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ h i j)⟩
/-- Entrywise transfer amplitude tending to `1` for a family of unitaries implies ket and density
projection convergence. -/
theorem tendsto_unitary_state_transfer {α : Type*} [Fintype α] [DecidableEq α] {l : Filter ℝ}
    {U_op : ℝ → Matrix α α ℂ} (hU : ∀ᶠ x in l, (U_op x)ᴴ * U_op x = 1) {u v : α}
    (hnorm : Tendsto (fun x ↦ ‖U_op x v u‖) l (𝓝 1)) :
    Tendsto (fun x ↦ ‖(U_op x *ᵥ Pi.single u (1 : ℂ)) v‖) l (𝓝 1) ∧
      Tendsto (fun x ↦ U_op x * Matrix.diagonal (fun w ↦ if w = u then (1 : ℂ) else 0) *
        (U_op x)ᴴ) l (𝓝 (Matrix.diagonal fun w ↦ if w = v then (1 : ℂ) else 0)) := by
  refine ⟨by simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hnorm, ?_⟩
  rw [matrix_tendsto_iff]; intro a b
  have hentry (x) : (U_op x * Matrix.diagonal (fun w ↦ if w = u then (1 : ℂ) else 0) *
      (U_op x)ᴴ) a b = U_op x a u * star (U_op x b u) := by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    exact (Finset.sum_eq_single u (fun w _ hwu ↦ by simp [hwu]) (by simp)).trans (by simp)
  have hoff (w) (hwv : w ≠ v) : Tendsto (fun x ↦ U_op x w u) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero' (g := fun x ↦ Real.sqrt (1 - ‖U_op x v u‖ ^ 2))
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hU.mono fun x hx ↦ Real.le_sqrt_of_sq_le <| by
          linarith [col_sq_sum_eq_one hx u, Finset.add_sum_erase Finset.univ
            (fun y ↦ ‖U_op x y u‖ ^ 2) (Finset.mem_univ v),
            Finset.single_le_sum (fun y _ ↦ sq_nonneg ‖U_op x y u‖)
              (Finset.mem_erase.2 ⟨hwv, Finset.mem_univ w⟩)])
        (by
          simpa only [Function.comp_def, one_pow, sub_self, Real.sqrt_zero] using
            Real.continuous_sqrt.continuousAt.tendsto.comp
              ((tendsto_const_nhds (x := (1 : ℝ))).sub (hnorm.pow 2)))
  simp_rw [hentry, Matrix.diagonal_apply]; by_cases h : a = v ∧ b = v
  · simp only [h.1, h.2, ↓reduceIte]
    have h1 : Tendsto (fun x ↦ (((‖U_op x v u‖ ^ 2 : ℝ) : ℂ))) l (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, one_pow, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (hnorm.pow 2)
    exact h1.congr' (Eventually.of_forall fun x ↦ by
      simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
  · rw [show (if a = b then if a = v then (1 : ℂ) else 0 else 0) = 0 by split_ifs <;> simp_all,
      tendsto_zero_iff_norm_tendsto_zero]
    have hmul (x y) (hx : x ≠ v) : Tendsto (fun t ↦ ‖U_op t x u‖ * ‖U_op t y u‖) l (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) (hU.mono fun t ht ↦
        mul_le_of_le_one_right (norm_nonneg _) (norm_entry_le_one_of_conjTranspose_mul_self ht y u))
        (by simpa using tendsto_zero_iff_norm_tendsto_zero.1 (hoff x hx))
    rcases not_and_or.1 h with ha | hb <;> [simpa [norm_mul, norm_star] using hmul a b ha;
      simpa [norm_mul, norm_star, mul_comm] using hmul b a hb]
/-- Unitary conjugation transports convergence `ρ x → σ` along `V x * σ * (V x)ᴴ → τ`. -/
theorem tendsto_unitary_conj_comp {α : Type*} [Fintype α] [DecidableEq α] {l : Filter ℝ}
    {V : ℝ → Matrix α α ℂ} {ρ : ℝ → Matrix α α ℂ} {σ τ : Matrix α α ℂ}
    (hV : ∀ᶠ x in l, V x * (V x)ᴴ = 1)
    (hρ : Tendsto ρ l (𝓝 σ)) (hconj : Tendsto (fun x ↦ V x * σ * (V x)ᴴ) l (𝓝 τ)) :
    Tendsto (fun x ↦ V x * ρ x * (V x)ᴴ) l (𝓝 τ) := by
  have hdiff : Tendsto (fun x ↦ V x * (ρ x - σ) * (V x)ᴴ) l (𝓝 0) := by
    refine matrix_tendsto_iff.2 fun i j ↦ tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hV.mono fun x hx ↦
        norm_mul_mul_entry_le_of_isom hx (by simpa using hx) i j) ?_
    simpa using tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦
      ((matrix_tendsto_iff.1 hρ a b).sub_const (σ a b)).norm
  simpa [Matrix.mul_sub, Matrix.sub_mul] using hdiff.add hconj
/-- Continuity of quantum expectation `ρ ↦ quantumExp ρ A`. -/
theorem tendsto_quantumExp {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ} {l : Filter ℝ}
    {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    {σ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    (hρ : Tendsto ρ l (𝓝 σ)) (A : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) :
    Tendsto (fun x ↦ quantumExp (ρ x) A) l (𝓝 (quantumExp σ A)) :=
  (show Continuous fun M : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ ↦ quantumExp M A from by
    simp_rw [quantumExp_def]
    exact Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)
    ).continuousAt.tendsto.comp hρ
/-- Adding a scalar multiple of the identity multiplies the matrix exponential by `exp r`. -/
lemma exp_add_smul_one {α : Type*} [Fintype α] [DecidableEq α] (H : Matrix α α ℂ) (r : ℂ) :
    NormedSpace.exp (H + r • (1 : Matrix α α ℂ)) = Complex.exp r • NormedSpace.exp H := by
  rw [Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy]), show NormedSpace.exp (r •
      (1 : Matrix α α ℂ)) = Complex.exp r • 1 from by
    rw [show r • (1 : Matrix α α ℂ) = Matrix.diagonal fun _ ↦ r from by
      ext a b; by_cases h : a = b <;> simp [h], Matrix.exp_diagonal]
    ext a b; by_cases h : a = b <;> simp [h, Pi.coe_exp, Complex.exp_eq_exp_ℂ],
    Matrix.mul_smul, Matrix.mul_one]
/-- Exact closed-form resonant `2 × 2` block evolution for `zenoEffHam` at
`t = π / (2 c √(k(M - k + 1)))` for every `U : ℝ`. -/
theorem norm_exp_zenoEffHam_eq_one {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {c : ℝ} (hc : c ≠ 0) (U : ℝ) :
    let t := Real.pi / (2 * c * Real.sqrt ((k : ℝ) * ((M - k + 1 : ℕ) : ℝ)))
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • zenoEffHam M k c U)
        ⟨k, by omega⟩ ⟨k - 1, by omega⟩‖ = 1 ∧
      ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • zenoEffHam M k c U)
        ⟨k - 1, by omega⟩ ⟨k, by omega⟩‖ = 1 := by
  intro t; let d₀ := detuneDiag M k ⟨k, by omega⟩; let s : ℂ := -Complex.I * (t : ℂ)
  let emb : Fin 2 → Fin (M + 1) := fun a ↦ if a = 0 then ⟨k - 1, by omega⟩ else ⟨k, by omega⟩
  let ω := c * Real.sqrt ((k : ℝ) * ((M - k + 1 : ℕ) : ℝ))
  let σx := (sylvesterSymMatrix 1).map Complex.ofReal
  let B : Matrix (Fin 2) (Fin 2) ℂ := ((U * d₀ : ℝ) : ℂ) • 1 + (ω : ℂ) • σx
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hne : emb 0 ≠ emb 1 := fun h ↦ by have := congrArg Fin.val h; simp [emb, h10] at this; omega
  have hemb_inj : Function.Injective emb := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hne | exact absurd h.symm hne
  have hemb_in (a : Fin 2) : (emb a).1 = k - 1 ∨ (emb a).1 = k := by fin_cases a <;> simp [emb]
  have hzero (m : Fin (M + 1)) (hm : ¬(m.1 = k - 1 ∨ m.1 = k)) (b : Fin 2) :
      zenoEffHam M k c U m (emb b) = 0 := by
    rw [zenoEffHam_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      zenoDetuneMat_def, one_sub_zenoProj_eq, zenoProj_def, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [hm, show m ≠ emb b from fun h ↦ hm (h ▸ hemb_in b), hemb_in b]
  have hblock (a b : Fin 2) : zenoEffHam M k c U (emb a) (emb b) = B a b := by
    rw [zenoEffHam_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hD : zenoDetuneMat M k (emb a) (emb b) = if a = b then (d₀ : ℂ) else 0 := by
      rw [zenoDetuneMat_def, Matrix.diagonal_apply]; by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; fin_cases a <;>
          [exact congrArg Complex.ofReal (detuneDiag_pred_eq_detuneDiag hk1 hkM); rfl]
      · simp [hab, hemb_inj.ne hab]
    have hK : (zenoProj M k * zenoCoupling M c * zenoProj M k + (1 - zenoProj M k) *
        zenoCoupling M c * (1 - zenoProj M k)) (emb a) (emb b) = (ω : ℂ) * σx a b := by
      rw [Matrix.add_apply, one_sub_zenoProj_eq, zenoProj_def, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [hemb_in a, hemb_in b, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero,
        zenoCoupling_def, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, σx]
      fin_cases a <;> fin_cases b <;> simp [emb, h10, sylvesterSymMatrix_apply,
        Nat.sub_add_cancel hk1, show ¬k + 1 = k - 1 by omega, show k ≠ k - 1 by omega,
        show M - (k - 1) = M - k + 1 by omega, ω]
    rw [hD, add_assoc, ← Matrix.add_apply, hK]
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hab : a = b <;> simp [hab]
  have hpow (n : ℕ) (a b : Fin 2) :
      ((s • zenoEffHam M k c U) ^ n) (emb a) (emb b) = ((s • B) ^ n) a b := by
    rw [smul_pow, smul_pow, Matrix.smul_apply, Matrix.smul_apply]; congr 1
    induction n generalizing a b with
    | zero => simp [hemb_inj.eq_iff, Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply, ← Finset.sum_subset
        (Finset.subset_univ ({emb 0, emb 1} : Finset (Fin (M + 1)))) fun m _ hm ↦ by
          rw [hzero m (fun h ↦ hm (h.elim (fun h' ↦ by simp [show m = emb 0 from Fin.ext
            (by simp [emb, h'])]) fun h' ↦ by simp [show m = emb 1 from Fin.ext
            (by simp [emb, h10, h'])])) b, mul_zero],
        Finset.sum_insert (by simp [hne]), Finset.sum_singleton, Fin.sum_univ_two,
        ih a 0, ih a 1, hblock 0 b, hblock 1 b]
  have hsqrt_ne : Real.sqrt ((k : ℝ) * ((M - k + 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr (by omega)))).ne'
  have hst : s * (ω : ℂ) = -Complex.I * (Real.pi / 2 : ℂ) := by
    have hr : t * ω = Real.pi / 2 := by dsimp only [t, ω]; field_simp [hc, hsqrt_ne]
    dsimp [s]; rw [mul_assoc, ← Complex.ofReal_mul, hr]; push_cast; rfl
  have hexpB : NormedSpace.exp (s • B) = Complex.exp (s * ((U * d₀ : ℝ) : ℂ)) •
      NormedSpace.exp ((-Complex.I * (Real.pi / 2 : ℂ)) • σx) := by
    rw [show s • B = (s * (ω : ℂ)) • σx + (s * ((U * d₀ : ℝ) : ℂ)) • 1 by
      simp only [B, smul_add, smul_smul, add_comm], exp_add_smul_one, hst]
  obtain ⟨hs10, hs01⟩ := exp_sylvesterSymMatrix_pi_div_two (M := 1) le_rfl
  have hnorm_e (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
    rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  change ‖NormedSpace.exp (s • zenoEffHam M k c U) (emb 1) (emb 0)‖ = 1 ∧
    ‖NormedSpace.exp (s • zenoEffHam M k c U) (emb 0) (emb 1)‖ = 1
  rw [Matrix.exp_apply_eq_of_forall_pow_apply_eq _ _ (emb 1) (emb 0) 1 0 (fun n ↦ hpow n 1 0),
    Matrix.exp_apply_eq_of_forall_pow_apply_eq _ _ (emb 0) (emb 1) 0 1 (fun n ↦ hpow n 0 1),
    hexpB, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    show (1 : Fin 2) = ⟨1, by omega⟩ from rfl, show (0 : Fin 2) = ⟨1 - 1, by omega⟩ from rfl,
    hs10, hs01, norm_mul, show ‖Complex.exp (s * ((U * d₀ : ℝ) : ℂ))‖ = 1 by
      simpa [s, mul_assoc] using hnorm_e (t * (U * d₀)),
    show ‖Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * ((1 : ℕ) : ℂ))‖ = 1 by
      simpa [mul_assoc] using hnorm_e (Real.pi / 2), one_mul]; exact ⟨rfl, rfl⟩
open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_duhamel_entry {M : ℕ}
    (H1 H2 Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) (s : ℝ) (i j : Fin (M + 1)) :
    HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (r • (Complex.I • H1)) * Q *
        NormedSpace.exp (r • (-Complex.I • H2))) i j)
      ((Complex.I • (NormedSpace.exp (s • (Complex.I • H1)) * (H1 * Q - Q * H2) *
        NormedSpace.exp (s • (-Complex.I • H2)))) i j) s := by
  let F (r : ℝ) := NormedSpace.exp (r • (Complex.I • H1)) * Q *
    NormedSpace.exp (r • (-Complex.I • H2))
  let F' := Complex.I • (NormedSpace.exp (s • (Complex.I • H1)) * (H1 * Q - Q * H2) *
    NormedSpace.exp (s • (-Complex.I • H2)))
  have hop : HasDerivAt F F' s := ((((hasDerivAt_exp_smul_const (Complex.I • H1) s).mul_const
    Q).mul (hasDerivAt_exp_smul_const' (-Complex.I • H2) s)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
      simp only [F', neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, smul_sub]; abel)
  rw [hasDerivAt_iff_tendsto]; exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hasDerivAt_iff_tendsto.mp hop) (fun _ ↦ by positivity) fun r ↦ mul_le_mul_of_nonneg_left
      (Matrix.norm_apply_le_linfty_opNorm (F r - F s - (r - s) • F') i j) (by positivity)
/-- Explicit `O(1 / U)` Duhamel integration-by-parts norm bound between `exp(-i t H(U))` and
`exp(-i t H_eff(U))`. -/
theorem norm_exp_zenoHam_sub_zenoEffHam_le {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) (c t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 1 ≤ U → ∀ i j : Fin (M + 1),
      ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • zenoHam M k c U) i j -
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • zenoEffHam M k c U) i j‖ ≤ C / U := by
  let S (q : Fin (M + 1)) : Prop := q.1 = k - 1 ∨ q.1 = k
  let P := zenoProj M k; let D := zenoDetuneMat M k; let K := zenoCoupling M c
  let Kdiag := P * K * P + (1 - P) * K * (1 - P); let V := K - Kdiag
  let R1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := Matrix.of fun i j ↦
    if (S i ↔ ¬S j) then -K i j / ((detuneDiag M k i - detuneDiag M k j : ℝ) : ℂ) else 0
  let B0 := K * R1 - R1 * Kdiag; let sR := ∑ a, ∑ b, ‖R1 a b‖; let sB := ∑ p, ∑ q, ‖B0 p q‖
  refine ⟨2 * sR + ((M + 1 : ℕ) : ℝ) * |t| * sB, by positivity, fun U hU i j ↦ ?_⟩
  have hU_pos : 0 < U := by linarith
  have hU_ne : (U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU_pos.ne'
  let R := ((U⁻¹ : ℝ) : ℂ) • R1; let H := zenoHam M k c U; let He := zenoEffHam M k c U
  have hHh := zenoHam_isHermitian M k c U; have hHeh := zenoEffHam_isHermitian M k c U
  have hgap_ne {a b : Fin (M + 1)} (hc : S a ↔ ¬S b) :
      ((detuneDiag M k a - detuneDiag M k b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr fun h0 ↦ by
      have hdet {q} (h : S q) : detuneDiag M k q = detuneDiag M k ⟨k, by omega⟩ := h.elim
        (fun hq ↦ (Fin.ext hq : q = ⟨k - 1, by omega⟩) ▸ detuneDiag_pred_eq_detuneDiag hk1 hkM)
        fun hq ↦ congrArg _ (Fin.ext hq)
      have habs : (2 : ℝ) ≤ |detuneDiag M k a - detuneDiag M k b| := by
        by_cases ha : S a
        · rw [hdet ha, abs_sub_comm]; exact two_le_abs_detuneDiag_sub hk1 hkM
            (fun h ↦ hc.1 ha (.inl h)) (fun h ↦ hc.1 ha (.inr h))
        · rw [hdet (not_not.1 fun hn ↦ ha (hc.2 hn))]; exact two_le_abs_detuneDiag_sub hk1 hkM
            (fun h ↦ ha (.inl h)) (fun h ↦ ha (.inr h))
      rw [h0, abs_zero] at habs; linarith
  have hcomm_DR : ((U : ℂ) • D) * R - R * ((U : ℂ) • D) = -V := by
    ext a b
    have hVab : V a b = if (S a ↔ ¬S b) then K a b else 0 := by
      dsimp only [V, Kdiag]; rw [Matrix.sub_apply, Matrix.add_apply,
        show P = zenoProj M k from rfl, one_sub_zenoProj_eq, zenoProj_def, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases ha : S a <;> by_cases hb : S b <;> simp [S, ha, hb]
    simp only [Matrix.sub_apply, Matrix.neg_apply, hVab, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul, D, zenoDetuneMat_def, Matrix.diagonal_mul,
      Matrix.mul_diagonal, R, R1, Matrix.of_apply]
    by_cases hc : S a ↔ ¬S b
    · have hg := hgap_ne hc; rw [Complex.ofReal_sub] at hg ⊢
      simp only [hc, ↓reduceIte, Complex.ofReal_inv]; field_simp [hU_ne, hg]; ring
    · simp [hc]
  have hRHS_eq : H * (1 + R) - (1 + R) * He = ((U⁻¹ : ℝ) : ℂ) • B0 := by
    have h1 : H - He = V := by simp only [H, He, V, Kdiag, P, K, zenoHam_def, zenoEffHam_def]; abel
    rw [show H * (1 + R) - (1 + R) * He = (H - He) + (((U : ℂ) • D) * R - R * ((U : ℂ) • D)) +
        (K * R - R * Kdiag) by simp only [H, He, D, P, K, Kdiag, zenoHam_def, zenoEffHam_def,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]; abel,
      h1, hcomm_DR, add_neg_cancel, zero_add]; simp only [R, B0, Matrix.mul_smul, Matrix.smul_mul,
        smul_sub]
  let E1 (r : ℝ) := NormedSpace.exp (r • (Complex.I • H))
  let E2 (r : ℝ) := NormedSpace.exp (r • (-Complex.I • He))
  let F (r : ℝ) := E1 r * (1 + R) * E2 r
  let F' (r : ℝ) := Complex.I • (E1 r * (((U⁻¹ : ℝ) : ℂ) • B0) * E2 r)
  have hsmul (c0 : ℂ) (r : ℝ) (M' : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
      r • (c0 • M') = (c0 * (r : ℂ)) • M' := by ext a b; simp [Complex.real_smul]; ring
  let Wneg := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)
  let Weff := NormedSpace.exp ((-Complex.I * (t : ℂ)) • He)
  have hdiff_id : Wneg - Weff = R * Weff - Wneg * R - Wneg * (F t - F 0) := by
    have hW1 : Wneg * E1 t = 1 := by
      rw [show Wneg = NormedSpace.exp (-(t • (Complex.I • H))) from by
        dsimp [Wneg, E1]; rw [hsmul]; congr 1; ext; simp, Matrix.exp_neg_mul_exp]
    rw [show Wneg - Weff = Wneg * (1 + R) - (1 + R) * Weff + (R * Weff - Wneg * R) by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul]; abel,
      ← show Wneg * F 0 = Wneg * (1 + R) by simp [F, E1, E2],
      show (1 + R) * Weff = (Wneg * E1 t) * (1 + R) * E2 t by
        rw [hW1, Matrix.one_mul, show Weff = E2 t from by dsimp [Weff, E2]; rw [hsmul]]]
    simp only [F, Matrix.mul_assoc, Matrix.mul_sub]; abel
  have hWneg_unit := exp_neg_I_smul_isUnitary hHh t
  have hWeff_unit := exp_neg_I_smul_isUnitary hHeh t
  have hsmul_bound (W1 W2 X : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) (h1 : W1 * W1ᴴ = 1)
      (h2 : W2ᴴ * W2 = 1) (a b) :
      ‖(W1 * (((U⁻¹ : ℝ) : ℂ) • X) * W2) a b‖ ≤ U⁻¹ * ∑ p, ∑ q, ‖X p q‖ := by
    refine (norm_mul_mul_entry_le_of_isom h1 h2 a b).trans_eq ?_
    simp_rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hU_pos.le), ← Finset.mul_sum]
  have hF'bound (r : ℝ) (a b) : ‖F' r a b‖ ≤ U⁻¹ * sB := by
    simp only [F', Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
    exact hsmul_bound (E1 r) (E2 r) B0 (by dsimp [E1]; rw [hsmul, show Complex.I * (r : ℂ) =
      -Complex.I * ((-r : ℝ) : ℂ) by push_cast; ring]; exact (exp_neg_I_smul_isUnitary
        hHh (-r)).2) (by dsimp [E2]; rw [hsmul]; exact (exp_neg_I_smul_isUnitary hHeh r).1) a b
  have hFt0_bound (a b) : ‖(F t - F 0) a b‖ ≤ U⁻¹ * |t| * sB := by
    have hftc : F t a b - F 0 a b = ∫ r in (0 : ℝ)..t, F' r a b :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ by
        have h := hasDerivAt_duhamel_entry H He (1 + R) r a b; rwa [hRHS_eq] at h)
        ((continuous_iff_continuousAt.2 fun r ↦ (hasDerivAt_duhamel_entry H He
          (((U⁻¹ : ℝ) : ℂ) • B0) r a b).continuousAt.const_mul Complex.I).intervalIntegrable
          0 t)).symm
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := U⁻¹ * sB) fun r _ ↦ hF'bound r a b
    rw [Matrix.sub_apply, hftc]; rw [sub_zero] at hn; linarith
  have hWF : ‖(Wneg * (F t - F 0)) i j‖ ≤ ((M + 1 : ℕ) : ℝ) * (U⁻¹ * |t| * sB) := by
    rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ U⁻¹ * |t| * sB) fun x _ ↦ ?_).trans_eq (by simp))
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _)
      (norm_entry_le_one_of_mul_conj hWneg_unit.2 i x)).trans (hFt0_bound x j)
  rw [div_eq_mul_inv]; linarith [show ‖Wneg i j - Weff i j‖ ≤ ‖(R * Weff) i j‖ +
      ‖(Wneg * R) i j‖ + ‖(Wneg * (F t - F 0)) i j‖ from by
    rw [← Matrix.sub_apply, congrFun₂ hdiff_id i j]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl),
    show ‖(R * Weff) i j‖ ≤ U⁻¹ * sR by
      simpa [R] using hsmul_bound 1 Weff R1 (by simp) hWeff_unit.1 i j,
    show ‖(Wneg * R) i j‖ ≤ U⁻¹ * sR by
      simpa [R] using hsmul_bound Wneg 1 R1 hWneg_unit.2 (by simp) i j]
/-- In the `U → +∞` Zeno limit, `‖exp(-i t H(U)) k (k - 1)‖ → 1` and `(k - 1, k) → 1`. -/
theorem tendsto_norm_exp_zenoHam {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) {c : ℝ} (hc : c ≠ 0) :
    let t := Real.pi / (2 * c * Real.sqrt ((k : ℝ) * ((M - k + 1 : ℕ) : ℝ)))
    Tendsto (fun U ↦ ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • zenoHam M k c U)
        ⟨k, by omega⟩ ⟨k - 1, by omega⟩‖) atTop (𝓝 1) ∧
      Tendsto (fun U ↦ ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • zenoHam M k c U)
        ⟨k - 1, by omega⟩ ⟨k, by omega⟩‖) atTop (𝓝 1) := by
  intro t; obtain ⟨C, _, hbound⟩ := norm_exp_zenoHam_sub_zenoEffHam_le hk1 hkM c t
  have hpair (i j) (heff : ∀ U, ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) •
      zenoEffHam M k c U) i j‖ = 1) : Tendsto (fun U ↦ ‖NormedSpace.exp ((-Complex.I *
        (t : ℂ)) • zenoHam M k c U) i j‖) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun U ↦
        |‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • zenoHam M k c U) i j‖ - 1|)
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (eventually_atTop.2 ⟨1,
        fun U hU ↦ by rw [← heff U]; exact (abs_norm_sub_norm_le _ _).trans (hbound U hU i j)⟩)
        (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using ((tendsto_zero_iff_abs_tendsto_zero _).2 hdiff).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  exact ⟨hpair _ _ fun U ↦ (norm_exp_zenoEffHam_eq_one hk1 hkM hc U).1,
    hpair _ _ fun U ↦ (norm_exp_zenoEffHam_eq_one hk1 hkM hc U).2⟩

end QuantumZeno

/-! ### 2. Lemmas 2 and 4 (`lem:state.trans2` and `lem:state.trans4`) -/
section TwoSiteDetuned

/-- Two-site detuned density-induced tunneling Hamiltonian from Lemma 2 (`lem:state.trans2`). -/
def twoSiteDetunedTunneling (J U : ℝ) (M k : ℕ) :
    Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ :=
  twoSiteDensityTunneling J M - (U : ℂ) • (bosonNumber 1 * bosonNumber 1) +
    ((U * (2 * (M : ℝ) - 2 * k + 1) : ℝ) : ℂ) • bosonNumber 1
lemma twoSiteDetunedTunneling_def (J U : ℝ) (M k : ℕ) : twoSiteDetunedTunneling J U M k =
    twoSiteDensityTunneling J M - (U : ℂ) • (bosonNumber 1 * bosonNumber 1) +
      ((U * (2 * (M : ℝ) - 2 * k + 1) : ℝ) : ℂ) • bosonNumber 1 := by rfl
/-- Two-site detuned hopping Hamiltonian from Lemma 4 (`lem:state.trans4`). -/
def twoSiteDetunedHop (J U : ℝ) (M k : ℕ) :
    Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ :=
  twoSiteHop J M - (U : ℂ) • (bosonNumber 1 * bosonNumber 1) +
    ((U * (2 * (M : ℝ) - 2 * k + 1) : ℝ) : ℂ) • bosonNumber 1
lemma twoSiteDetunedHop_def (J U : ℝ) (M k : ℕ) : twoSiteDetunedHop J U M k =
    twoSiteHop J M - (U : ℂ) • (bosonNumber 1 * bosonNumber 1) +
      ((U * (2 * (M : ℝ) - 2 * k + 1) : ℝ) : ℂ) • bosonNumber 1 := by rfl
private lemma twoSiteDetuned_sub_add_diag {M : ℕ}
    (A : Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ) (U : ℝ) (k : ℕ) :
    A - (U : ℂ) • (bosonNumber 1 * bosonNumber 1) +
      ((U * (2 * (M : ℝ) - 2 * k + 1) : ℝ) : ℂ) • bosonNumber 1 =
      A + Matrix.diagonal fun w ↦
        (((-U * (w.occ 1 : ℝ) ^ 2 + U * (2 * (M : ℝ) - 2 * k + 1) * (w.occ 1 : ℝ)) : ℝ) : ℂ) := by
  rw [sub_eq_add_neg A, add_assoc A]; congr 1; ext u v
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    bosonNumber_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases huv : u = v <;> [ (subst huv; simp only [↓reduceIte]; push_cast; ring); simp [huv] ]
theorem twoSiteDetunedTunneling_isHermitian (J U : ℝ) (M k : ℕ) :
    (twoSiteDetunedTunneling J U M k).IsHermitian := by
  rw [twoSiteDetunedTunneling_def, twoSiteDetuned_sub_add_diag]
  exact (twoSiteDensityTunneling_isHermitian J M).add
    (Matrix.isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _)
theorem twoSiteDetunedHop_isHermitian (J U : ℝ) (M k : ℕ) :
    (twoSiteDetunedHop J U M k).IsHermitian := by
  rw [twoSiteDetunedHop_def, twoSiteDetuned_sub_add_diag]
  exact (twoSiteHop_isHermitian J M).add
    (Matrix.isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _)
private lemma twoSiteDetuned_submatrix_add {M : ℕ}
    (A : Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ) (c U : ℝ) (k : ℕ)
    (hA : A.submatrix (twoSiteEquiv M) (twoSiteEquiv M) = zenoCoupling M c) :
    (A - (U : ℂ) • (bosonNumber 1 * bosonNumber 1) +
      ((U * (2 * (M : ℝ) - 2 * k + 1) : ℝ) : ℂ) • bosonNumber 1).submatrix
      (twoSiteEquiv M) (twoSiteEquiv M) = zenoHam M k c U := by
  rw [twoSiteDetuned_sub_add_diag]; ext m n; have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h1 := congrFun₂ hA m n
  simp only [Matrix.submatrix_apply, Matrix.add_apply, zenoHam_def] at h1 ⊢
  rw [h1, add_comm]; congr 1; simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    zenoDetuneMat_def, twoSiteEquiv_apply, (twoSiteConfig_injective M).eq_iff]
  by_cases hmn : m = n
  · subst hmn; simp [h10, Nat.cast_sub (Nat.lt_succ_iff.mp m.isLt)]; ring
  · simp [hmn]
theorem twoSiteDetunedTunneling_submatrix_twoSiteEquiv (J U : ℝ) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    (twoSiteDetunedTunneling J U M k).submatrix (twoSiteEquiv M) (twoSiteEquiv M) =
      zenoHam M k (J * M) U :=
  twoSiteDetuned_submatrix_add _ (J * M) U k (twoSiteDensityTunneling_submatrix_twoSiteEquiv J hM)
theorem twoSiteDetunedHop_submatrix_twoSiteEquiv (J U : ℝ) (M k : ℕ) :
    (twoSiteDetunedHop J U M k).submatrix (twoSiteEquiv M) (twoSiteEquiv M) = zenoHam M k J U :=
  twoSiteDetuned_submatrix_add _ J U k (twoSiteHop_submatrix_twoSiteEquiv J M)
private lemma twoSiteDetuned_transfer_of_submatrix {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {c : ℝ} (hc : c ≠ 0) (H : ℝ → Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ)
    (hHerm : ∀ U, (H U).IsHermitian)
    (hsub : ∀ U, (H U).submatrix (twoSiteEquiv M) (twoSiteEquiv M) = zenoHam M k c U) :
    let u := twoSiteConfig M ⟨k, by omega⟩; let v := twoSiteConfig M ⟨k - 1, by omega⟩
    let t := Real.pi / (2 * c * Real.sqrt ((k : ℝ) * ((M : ℝ) - k + 1)))
    let U_op : ℝ → Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ :=
      fun U ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • H U)
    Tendsto (fun U ↦ ‖(U_op U *ᵥ mottKet u) v‖) atTop (𝓝 1) ∧
      Tendsto (fun U ↦ ‖(U_op U *ᵥ mottKet v) u‖) atTop (𝓝 1) ∧
      Tendsto (fun U ↦ U_op U * mottProj u * (U_op U)ᴴ) atTop (𝓝 (mottProj v)) ∧
      Tendsto (fun U ↦ U_op U * mottProj v * (U_op U)ᴴ) atTop (𝓝 (mottProj u)) := by
  intro u v t U_op; obtain ⟨ht1, ht2⟩ := tendsto_norm_exp_zenoHam hk1 hkM hc
  rw [← show t = Real.pi / (2 * c * Real.sqrt ((k : ℝ) * ((M - k + 1 : ℕ) : ℝ))) by
    dsimp [t]; rw [Nat.cast_add, Nat.cast_sub hkM, Nat.cast_one]] at ht1 ht2
  have hc_e (a b : Fin (M + 1)) (h : Tendsto (fun U ↦ ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) •
      zenoHam M k c U) a b‖) atTop (𝓝 1)) := h.congr' (Eventually.of_forall fun U ↦ by
    have hUe : (U_op U).submatrix (twoSiteEquiv M) (twoSiteEquiv M) =
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • zenoHam M k c U) := by
      dsimp [U_op]; rw [exp_submatrix_equiv]; congr 1; ext m n
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, ← hsub U]
    rw [← hUe, Matrix.submatrix_apply, twoSiteEquiv_apply, twoSiteEquiv_apply])
  have hunit : ∀ᶠ U in atTop, (U_op U)ᴴ * U_op U = 1 :=
    Eventually.of_forall fun U ↦ (exp_neg_I_smul_isUnitary (hHerm U) t).1
  have htr1 := tendsto_unitary_state_transfer hunit (hc_e _ _ ht2)
  have htr2 := tendsto_unitary_state_transfer hunit (hc_e _ _ ht1)
  simp only [← mottKet_def, ← mottProj_def] at htr1 htr2; exact ⟨htr1.1, htr2.1, htr1.2, htr2.2⟩
/-- **Lemma 2** (`lem:state.trans2`): for `M ≥ 3`, `1 ≤ k ≤ M`, `J ≠ 0`,
`|k, M - k⟩ ↔ |k - 1, M - k + 1⟩` at `t = π / (2 J M √(k(M - k + 1)))` as `U → +∞`. -/
theorem lemma2_state_transfer {J : ℝ} (hJ : J ≠ 0) {M k : ℕ} (hM : 3 ≤ M) (hk1 : 1 ≤ k)
    (hkM : k ≤ M) :
    let u : FockConfig (Fin 2) M := twoSiteConfig M ⟨k, by omega⟩
    let v : FockConfig (Fin 2) M := twoSiteConfig M ⟨k - 1, by omega⟩
    let t : ℝ := Real.pi / (2 * J * (M : ℝ) * Real.sqrt ((k : ℝ) * ((M : ℝ) - k + 1)))
    let U_op : ℝ → Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ := fun U ↦
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • twoSiteDetunedTunneling J U M k)
    Tendsto (fun U ↦ ‖(U_op U *ᵥ mottKet u) v‖) atTop (𝓝 1) ∧
      Tendsto (fun U ↦ ‖(U_op U *ᵥ mottKet v) u‖) atTop (𝓝 1) ∧
      Tendsto (fun U ↦ U_op U * mottProj u * (U_op U)ᴴ) atTop (𝓝 (mottProj v)) ∧
      Tendsto (fun U ↦ U_op U * mottProj v * (U_op U)ᴴ) atTop (𝓝 (mottProj u)) := by
  simpa [mul_assoc] using twoSiteDetuned_transfer_of_submatrix hk1 hkM
    (mul_ne_zero hJ (Nat.cast_ne_zero.mpr (by omega))) (twoSiteDetunedTunneling J · M k)
    (twoSiteDetunedTunneling_isHermitian J · M k)
    (twoSiteDetunedTunneling_submatrix_twoSiteEquiv J · (by omega) k)
/-- **Lemma 4** (`lem:state.trans4`): for `1 ≤ k ≤ M` (in particular `M ≥ 3`) and `J ≠ 0`,
`|k, M - k⟩ ↔ |k - 1, M - k + 1⟩` at `t = π / (2 J √(k(M - k + 1)))` as `U → +∞`. -/
theorem lemma4_state_transfer {J : ℝ} (hJ : J ≠ 0) {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    let u : FockConfig (Fin 2) M := twoSiteConfig M ⟨k, by omega⟩
    let v : FockConfig (Fin 2) M := twoSiteConfig M ⟨k - 1, by omega⟩
    let t : ℝ := Real.pi / (2 * J * Real.sqrt ((k : ℝ) * ((M : ℝ) - k + 1)))
    let U_op : ℝ → Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ := fun U ↦
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • twoSiteDetunedHop J U M k)
    Tendsto (fun U ↦ ‖(U_op U *ᵥ mottKet u) v‖) atTop (𝓝 1) ∧
      Tendsto (fun U ↦ ‖(U_op U *ᵥ mottKet v) u‖) atTop (𝓝 1) ∧
      Tendsto (fun U ↦ U_op U * mottProj u * (U_op U)ᴴ) atTop (𝓝 (mottProj v)) ∧
      Tendsto (fun U ↦ U_op U * mottProj v * (U_op U)ᴴ) atTop (𝓝 (mottProj u)) :=
  twoSiteDetuned_transfer_of_submatrix hk1 hkM hJ (twoSiteDetunedHop J · M k)
    (twoSiteDetunedHop_isHermitian J · M k) (twoSiteDetunedHop_submatrix_twoSiteEquiv J · M k)

end TwoSiteDetuned

/-! ### 3. Bond Subspace Lifting Lemma (1D Chain `Fin L` to 2-Site `Fin 2`) -/
section BondSubspace

private lemma sum_univ_two_support {L : ℕ} {M : Type*} [AddCommMonoid M] (a b : Fin L)
    (hab : a ≠ b) (f : Fin L → M) (hf : ∀ c, c ≠ a → c ≠ b → f c = 0) :
    ∑ c : Fin L, f c = f a + f b := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}) fun c _ hc ↦
    hf c (fun h ↦ hc (by simp [h])) (fun h ↦ hc (by simp [h])),
    Finset.sum_insert (by simp [hab]), Finset.sum_singleton]
/-- Embed a 2-site `N`-boson configuration `v` onto the bond `{a, b}` of `Fin L`. -/
def bondEmbed {L N : ℕ} (a b : Fin L) (hab : a ≠ b) (v : FockConfig (Fin 2) N) :
    FockConfig (Fin L) N where
  occ c := if c = a then v.occ 0 else if c = b then v.occ 1 else 0
  sum_eq := by
    let f : Fin L → ℕ := fun c ↦ if c = a then v.occ 0 else if c = b then v.occ 1 else 0
    change ∑ c : Fin L, f c = N
    rw [sum_univ_two_support a b hab f (fun c h1 h2 ↦ by simp [f, h1, h2])]
    simpa [f, hab.symm, Fin.sum_univ_two] using v.sum_eq
@[simp, grind =] lemma bondEmbed_occ {L N : ℕ} (a b : Fin L) (hab : a ≠ b)
    (v : FockConfig (Fin 2) N) (c : Fin L) : (bondEmbed a b hab v).occ c =
      if c = a then v.occ 0 else if c = b then v.occ 1 else 0 := by rfl
lemma bondEmbed_injective {L N : ℕ} (a b : Fin L) (hab : a ≠ b) :
    Function.Injective (bondEmbed a b hab : FockConfig (Fin 2) N → FockConfig (Fin L) N) := by
  intro u v h; ext i; fin_cases i
  · simpa using congrArg (fun w : FockConfig (Fin L) N ↦ w.occ a) h
  · simpa [hab.symm] using congrArg (fun w : FockConfig (Fin L) N ↦ w.occ b) h
lemma bondEmbed_singleSite_zero {L N : ℕ} (a b : Fin L) (hab : a ≠ b) :
    bondEmbed a b hab (twoSiteConfig N ⟨N, by omega⟩) = FockConfig.singleSite a N := by
  ext c; by_cases hca : c = a <;> [ (subst hca; simp); (by_cases hcb : c = b <;> simp [hca, hcb]) ]
lemma bondEmbed_singleSite_one {L N : ℕ} (a b : Fin L) (hab : a ≠ b) :
    bondEmbed a b hab (twoSiteConfig N ⟨0, by omega⟩) = FockConfig.singleSite b N := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext c; by_cases hca : c = a <;>
    [ (subst hca; simp [hab]); (by_cases hcb : c = b <;> simp [hca, hcb, h10, hab.symm]) ]
lemma mem_range_bondEmbed_iff {L N : ℕ} (a b : Fin L) (hab : a ≠ b) (x : FockConfig (Fin L) N) :
    x ∈ Set.range (bondEmbed a b hab) ↔ ∀ c : Fin L, c ≠ a → c ≠ b → x.occ c = 0 := by
  refine ⟨fun ⟨v, hv⟩ c hca hcb ↦ by subst hv; simp [hca, hcb], fun hz ↦ ?_⟩
  have hsum2 : x.occ a + x.occ b = N := by
    rw [← sum_univ_two_support a b hab x.occ hz]; exact x.sum_eq
  refine ⟨⟨fun i ↦ if i = 0 then x.occ a else x.occ b, by simp [Fin.sum_univ_two, hsum2]⟩, ?_⟩
  ext c; by_cases hca : c = a <;> [ (subst hca; simp); (by_cases hcb : c = b <;>
    [ (subst hcb; simp [hab.symm]); simp [hca, hcb, hz c hca hcb] ]) ]
/-- Block-preserving matrix exponential lifting along an injective embedding `ι : β → α`. -/
theorem exp_submatrix_of_blockPreserving {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ι : β → α) (hι : Function.Injective ι)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (hAB : ∀ u v, A (ι u) (ι v) = B u v)
    (hzeroL : ∀ u w, w ∉ Set.range ι → A (ι u) w = 0)
    (hzeroR : ∀ w u, w ∉ Set.range ι → A w (ι u) = 0) :
    (∀ u v, NormedSpace.exp A (ι u) (ι v) = NormedSpace.exp B u v) ∧
      (∀ u w, w ∉ Set.range ι → NormedSpace.exp A (ι u) w = 0) ∧
      (∀ w u, w ∉ Set.range ι → NormedSpace.exp A w (ι u) = 0) := by
  have hpow (n : ℕ) : (∀ u v, (A ^ n) (ι u) (ι v) = (B ^ n) u v) ∧
      (∀ u w, w ∉ Set.range ι → (A ^ n) (ι u) w = 0) ∧
      (∀ w u, w ∉ Set.range ι → (A ^ n) w (ι u) = 0) := by
    induction n with
    | zero =>
      simp only [pow_zero, Matrix.one_apply]
      exact ⟨fun u v ↦ by simp [hι.eq_iff], fun u w hw ↦ ite_eq_right_iff.mpr fun h ↦
        absurd ⟨u, h⟩ hw, fun w u hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨u, h.symm⟩ hw⟩
    | succ n ih =>
      refine ⟨fun u v ↦ ?_, fun u w hw ↦ ?_, fun w u hw ↦ ?_⟩
      · rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply, ← Finset.sum_subset
          (Finset.subset_univ (Finset.univ.image ι)) fun x _ hx ↦ by rw [hzeroR x v fun ⟨y, hy⟩ ↦
            hx (Finset.mem_image.2 ⟨y, Finset.mem_univ y, hy⟩), mul_zero],
          Finset.sum_image (fun x _ y _ h ↦ hι h)]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [ih.1 u y, hAB y v]
      · rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ by
          rcases em (x ∈ Set.range ι) with ⟨y, rfl⟩ | hx <;>
            [rw [hzeroL y w hw, mul_zero]; rw [ih.2.1 u x hx, zero_mul]]
      · rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ by
          rcases em (x ∈ Set.range ι) with ⟨y, rfl⟩ | hx <;>
            [rw [ih.2.2 w y hw, zero_mul]; rw [hzeroR x u hx, mul_zero]]
  exact ⟨fun u v ↦ Matrix.exp_apply_eq_of_forall_pow_apply_eq A B (ι u) (ι v) u v fun n ↦
      (hpow n).1 u v,
    fun u w hw ↦ by have h := Matrix.exp_series_hasSum_exp_apply A (ι u) w
                    simp_rw [(hpow _).2.1 u w hw, smul_zero] at h; exact h.unique hasSum_zero,
    fun w u hw ↦ by have h := Matrix.exp_series_hasSum_exp_apply A w (ι u)
                    simp_rw [(hpow _).2.2 w u hw, smul_zero] at h; exact h.unique hasSum_zero⟩
private lemma bosonHop_bondEmbed_apply {L N : ℕ} {a b : Fin L} (hab : a ≠ b)
    (u v : FockConfig (Fin 2) N) :
    bosonHop a b (bondEmbed a b hab u) (bondEmbed a b hab v) = bosonHop 0 1 u v ∧
      bosonHop b a (bondEmbed a b hab u) (bondEmbed a b hab v) = bosonHop 1 0 u v := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have haux {x y : Fin L} (hxy : x ≠ y) {p q : Fin 2} (hpq : p ≠ q)
      (hx : ∀ w : FockConfig (Fin 2) N, (bondEmbed a b hab w).occ x = w.occ p)
      (hy : ∀ w : FockConfig (Fin 2) N, (bondEmbed a b hab w).occ y = w.occ q)
      (hrest : ∀ c, c ≠ x → c ≠ y → c ≠ a ∧ c ≠ b) :
      bosonHop x y (bondEmbed a b hab u) (bondEmbed a b hab v) = bosonHop p q u v := by
    rw [bosonHop_apply_ne hxy, bosonHop_apply_ne hpq]; by_cases hv : 0 < v.occ q
    · have hv' : 0 < (bondEmbed a b hab v).occ y := by rw [hy]; exact hv
      rw [dite_eq_left hv, dite_eq_left hv', hx, hy,
        show FockConfig.hopConfig (bondEmbed a b hab v) x y hxy hv' =
          bondEmbed a b hab (FockConfig.hopConfig v p q hpq hv) by
        ext c; by_cases hcx : c = x
        · subst hcx; rw [FockConfig.hopConfig_occ, hx, hx, FockConfig.hopConfig_occ]; simp
        · by_cases hcy : c = y
          · subst hcy; rw [FockConfig.hopConfig_occ, hy, hy, FockConfig.hopConfig_occ]
            simp [hcx, hpq.symm]
          · rw [FockConfig.hopConfig_occ]
            simp [hcx, hcy, (hrest c hcx hcy).1, (hrest c hcx hcy).2]]
      simp [(bondEmbed_injective a b hab).eq_iff]
    · rw [dite_eq_right hv, dite_eq_right (by rw [hy]; exact hv)]
  exact ⟨haux hab h10.symm (fun _ ↦ by simp) (fun _ ↦ by simp [hab.symm]) (fun _ h1 h2 ↦ ⟨h1, h2⟩),
    haux hab.symm h10 (fun _ ↦ by simp [hab.symm]) (fun _ ↦ by simp) (fun _ h1 h2 ↦ ⟨h2, h1⟩)⟩
private lemma bosonHop_bondEmbed_cross_zero {L N : ℕ} {a b : Fin L} (hab : a ≠ b)
    {x y : FockConfig (Fin L) N}
    (hcross : (x ∈ Set.range (bondEmbed a b hab) ↔ ¬y ∈ Set.range (bondEmbed a b hab))) :
    bosonHop a b x y = 0 ∧ bosonHop b a x y = 0 := by
  have h_aux (p q : Fin L) (hpq : p ≠ q) (hpq_ab : p = a ∧ q = b ∨ p = b ∧ q = a) :
      bosonHop p q x y = 0 := by
    rw [bosonHop_apply_ne hpq]; split_ifs with hy hxy
    · exfalso; have hsame (c) (hca : c ≠ a) (hcb : c ≠ b) : x.occ c = y.occ c := by
        rw [hxy, FockConfig.hopConfig_occ]
        rcases hpq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hca, hcb]
      exact iff_not_self (((mem_range_bondEmbed_iff a b hab x).trans <| (forall₃_congr fun c hca
        hcb ↦ by rw [hsame c hca hcb]).trans (mem_range_bondEmbed_iff a b hab y).symm).symm.trans
        hcross)
    · rfl
    · rfl
  exact ⟨h_aux a b hab (.inl ⟨rfl, rfl⟩), h_aux b a hab.symm (.inr ⟨rfl, rfl⟩)⟩
private def bondDensityHop {L N : ℕ} (a b : Fin L) :
    Matrix (FockConfig (Fin L) N) (FockConfig (Fin L) N) ℂ :=
  bosonCreate a * (bosonNumber (Λ := Fin L) (N := N - 1) a + bosonNumber b) * bosonAnnihil b
private lemma bosonDensityHop_eq_smul_bosonHop {L N : ℕ} {a b : Fin L} (hab : a ≠ b)
    (x y : FockConfig (Fin L) N) :
    bondDensityHop a b x y = if 0 < y.occ b then
      (((y.occ a + (y.occ b - 1) : ℕ) : ℝ) : ℂ) * bosonHop a b x y else 0 := by
  let D : Matrix (FockConfig (Fin L) (N - 1)) (FockConfig (Fin L) (N - 1)) ℂ :=
    Matrix.diagonal fun z ↦ (((z.occ a + z.occ b : ℕ) : ℝ) : ℂ)
  have hnum_diag : bosonNumber (Λ := Fin L) (N := N - 1) a + bosonNumber b = D := by
    ext u v; dsimp only [D]; rw [Matrix.add_apply, bosonNumber_apply, bosonNumber_apply,
      Matrix.diagonal_apply]; by_cases huv : u = v <;> simp [huv, Nat.cast_add]
  rw [bondDensityHop, Matrix.mul_assoc, hnum_diag, Matrix.mul_apply]; by_cases hy : 0 < y.occ b
  · simp only [hy, ↓reduceIte]; let w₀ := FockConfig.annihilateConfig y b hy
    refine (Finset.sum_eq_single w₀ (fun w _ hw ↦ by
      rw [Matrix.diagonal_mul, bosonAnnihil_apply]; simp [hy, hw, w₀]) (by simp)).trans ?_
    dsimp only [D]; rw [Matrix.diagonal_mul, show w₀.occ a + w₀.occ b = y.occ a + (y.occ b - 1) by
      simp [w₀, hab], bosonHop_def, Matrix.mul_apply, Finset.sum_eq_single w₀
      (fun w _ hw ↦ by rw [bosonAnnihil_apply]; simp [hy, hw, w₀]) (by simp)]; ring
  · simp only [hy, ↓reduceIte]; exact Finset.sum_eq_zero fun w _ ↦ by
      dsimp only [D]; rw [Matrix.diagonal_mul, bosonAnnihil_apply, dite_eq_right hy]; simp
private lemma bosonDensityHop_bondEmbed_apply {L N : ℕ} {a b : Fin L} (hab : a ≠ b)
    (u v : FockConfig (Fin 2) N) :
    bondDensityHop a b (bondEmbed a b hab u) (bondEmbed a b hab v) =
      ((N - 1 : ℕ) : ℂ) * bosonHop (Λ := Fin 2) (N := N) 0 1 u v ∧
    bondDensityHop b a (bondEmbed a b hab u) (bondEmbed a b hab v) =
      ((N - 1 : ℕ) : ℂ) * bosonHop (Λ := Fin 2) (N := N) 1 0 u v := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hs : v.occ 0 + v.occ 1 = N := by simpa [Fin.sum_univ_two] using v.sum_eq
  have haux {x y : Fin L} (hxy : x ≠ y) {p q : Fin 2} (hpq : p ≠ q)
      (hx : (bondEmbed a b hab v).occ x = v.occ p) (hy : (bondEmbed a b hab v).occ y = v.occ q)
      (hsum : v.occ p + v.occ q = N)
      (hbh : bosonHop x y (bondEmbed a b hab u) (bondEmbed a b hab v) = bosonHop p q u v) :
      bondDensityHop x y (bondEmbed a b hab u) (bondEmbed a b hab v) =
        ((N - 1 : ℕ) : ℂ) * bosonHop (Λ := Fin 2) (N := N) p q u v := by
    rw [bosonDensityHop_eq_smul_bosonHop hxy]; by_cases hv : 0 < v.occ q
    · simp only [hy, hv, ↓reduceIte, hbh, hx]; rw [show v.occ p + (v.occ q - 1) = N - 1 by omega]
      push_cast; rfl
    · simp only [hy, hv, ↓reduceIte]; rw [bosonHop_apply_ne hpq, dite_eq_right hv]; simp
  exact ⟨haux hab h10.symm (by simp) (by simp [hab.symm]) hs (bosonHop_bondEmbed_apply hab u v).1,
    haux hab.symm h10 (by simp [hab.symm]) (by simp) (by linarith [hs])
      (bosonHop_bondEmbed_apply hab u v).2⟩

end BondSubspace

/-! ### 4. Interaction-Induced Tunneling Hamiltonian, Remark (iii), and Theorem 3 -/
section Protocols

/-- Bose--Hubbard Hamiltonian on a 1D chain `Fin L` with interaction-induced tunneling
(Eq. `eq:tunneling.Hamiltonian.BH`). -/
def interactionTunnelingHam {L N : ℕ} (J T : Fin L → Fin L → ℝ) (U μ : Fin L → ℝ) :
    Matrix (FockConfig (Fin L) N) (FockConfig (Fin L) N) ℂ :=
  (∑ i : Fin L, ∑ j : Fin L with i.1 + 1 = j.1 ∨ j.1 + 1 = i.1, (J i j : ℂ) • bosonHop i j) +
  (∑ i : Fin L, ∑ j : Fin L with i.1 + 1 = j.1 ∨ j.1 + 1 = i.1, (T i j : ℂ) • (bosonCreate i *
    (bosonNumber (Λ := Fin L) (N := N - 1) i + bosonNumber (Λ := Fin L) (N := N - 1) j) *
    bosonAnnihil j)) + ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin L, (U i : ℂ) •
      (bosonNumber i * (bosonNumber i - 1)) + ∑ i : Fin L, (μ i : ℂ) • bosonNumber i
lemma interactionTunnelingHam_def {L N : ℕ} (J T : Fin L → Fin L → ℝ) (U μ : Fin L → ℝ) :
    interactionTunnelingHam (N := N) J T U μ =
      (∑ i : Fin L, ∑ j : Fin L with i.1 + 1 = j.1 ∨ j.1 + 1 = i.1,
        (J i j : ℂ) • bosonHop i j) +
      (∑ i : Fin L, ∑ j : Fin L with i.1 + 1 = j.1 ∨ j.1 + 1 = i.1,
        (T i j : ℂ) • (bosonCreate i * (bosonNumber (Λ := Fin L) (N := N - 1) i +
          bosonNumber (Λ := Fin L) (N := N - 1) j) * bosonAnnihil j)) +
      ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin L, (U i : ℂ) • (bosonNumber i * (bosonNumber i - 1)) +
      ∑ i : Fin L, (μ i : ℂ) • bosonNumber i := by rfl
theorem interactionTunnelingHam_isHermitian {L N : ℕ} {J T : Fin L → Fin L → ℝ}
    (hJ : ∀ i j, J i j = J j i) (hT : ∀ i j, T i j = T j i) (U μ : Fin L → ℝ) :
    (interactionTunnelingHam (N := N) J T U μ).IsHermitian := by
  have hp (C : Fin L → Fin L → ℝ) (hC : ∀ i j, C i j = C j i) (F : Fin L → Fin L →
      Matrix (FockConfig (Fin L) N) (FockConfig (Fin L) N) ℂ) (hF : ∀ i j, (F i j)ᴴ = F j i) :
      (∑ i : Fin L, ∑ j : Fin L with i.1 + 1 = j.1 ∨ j.1 + 1 = i.1,
        (C i j : ℂ) • F i j).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]; simp_rw [Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Finset.sum_filter]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · simp [h, h.symm, hF i j, hC i j]
    · simp [h, show ¬(j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) from fun h' ↦ h h'.symm]
  have hs (c : Fin L → ℝ) (D : Fin L → Matrix (FockConfig (Fin L) N) (FockConfig (Fin L) N) ℂ)
      (hD : ∀ i, (D i).IsHermitian) : (∑ i : Fin L, (c i : ℂ) • D i).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hD i).eq]
  rw [interactionTunnelingHam_def]
  refine (((hp J hJ (bosonHop (Λ := Fin L) (N := N)) conjTranspose_bosonHop).add
    (hp T hT (bondDensityHop (N := N)) fun i j ↦ by
      have hN := (bosonNumber_isHermitian (Λ := Fin L) (N := N - 1) i).add
        (bosonNumber_isHermitian j)
      simp only [bondDensityHop, Matrix.mul_assoc, Matrix.conjTranspose_mul,
        conjTranspose_bosonAnnihil, conjTranspose_bosonCreate, hN.eq, add_comm])).add
    (Matrix.IsHermitian.smul (hs U _ fun i ↦ by
      simp [Matrix.IsHermitian, (bosonNumber_isHermitian i).eq, Matrix.mul_sub])
    (Complex.conj_ofReal _))).add (hs μ _ fun i ↦ bosonNumber_isHermitian i)
/-- Reindex a `FockConfig` along a site equivalence `e : α ≃ β`. -/
@[expose] def FockConfig.reindex {α β : Type*} [Fintype α] [Fintype β] {N : ℕ} (e : α ≃ β) :
    FockConfig α N ≃ FockConfig β N where
  toFun v := ⟨fun b ↦ v.occ (e.symm b), by simpa [Fintype.sum_equiv e.symm] using v.sum_eq⟩
  invFun w := ⟨fun a ↦ w.occ (e a), by simpa [Fintype.sum_equiv e] using w.sum_eq⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
@[simp] lemma FockConfig.reindex_apply_occ {α β : Type*} [Fintype α] [Fintype β] {N : ℕ}
    (e : α ≃ β) (v : FockConfig α N) (b : β) :
    (FockConfig.reindex e v).occ b = v.occ (e.symm b) := by rfl
@[simp] lemma FockConfig.reindex_singleSite {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N : ℕ} (e : α ≃ β) (a : α) :
    FockConfig.reindex e (FockConfig.singleSite a N) = FockConfig.singleSite (e a) N := by
  ext b; simp only [FockConfig.reindex_apply_occ, FockConfig.singleSite_occ]
  by_cases h : b = e a <;> [ (subst h; simp); simp [h, e.symm_apply_eq] ]
/-- Unit-spaced 1D chain point `k ↦ (k : ℝ)` in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def chainPoint (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (k : ℝ))
lemma chainPoint_injective : Function.Injective chainPoint := fun _ _ h ↦
  Nat.cast_injective (congr_fun ((EuclideanSpace.equiv (Fin 1) ℝ).symm.injective h) 0)
/-- Finite 1D unit chain `Λ_L = {0, 1, ..., L - 1} ⊆ ℝ`. -/
@[expose] def chainLattice (L : ℕ) : Finset (EuclideanSpace ℝ (Fin 1)) :=
  (Finset.range L).map ⟨chainPoint, chainPoint_injective⟩
lemma mem_chainLattice_iff {L : ℕ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ chainLattice L ↔ ∃ k : ℕ, k < L ∧ chainPoint k = x := by simp [chainLattice]
/-- Canonical site bijection `Fin L ≃ chainLattice L`. -/
@[expose] def chainSite (L : ℕ) : Fin L ≃ chainLattice L where
  toFun k := ⟨chainPoint k.1, mem_chainLattice_iff.2 ⟨k.1, k.isLt, rfl⟩⟩
  invFun x := ⟨(mem_chainLattice_iff.1 x.2).choose, (mem_chainLattice_iff.1 x.2).choose_spec.1⟩
  left_inv k := Fin.ext <| chainPoint_injective
    (mem_chainLattice_iff.1 (mem_chainLattice_iff.2 ⟨k.1, k.isLt, rfl⟩)).choose_spec.2
  right_inv x := Subtype.ext (mem_chainLattice_iff.1 x.2).choose_spec.2
lemma dist_chainSite {L : ℕ} (i j : Fin L) :
    dist (chainSite L i).1 (chainSite L j).1 = |(i.1 : ℝ) - (j.1 : ℝ)| :=
  (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 (by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_one]
    change dist (chainPoint i.1 0) (chainPoint j.1 0) ^ 2 = _; rw [Real.dist_eq]; rfl)
private lemma bosonHop_reindex_submatrix {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {N : ℕ} (e : α ≃ β) {a b : α} (hab : a ≠ b) :
    (bosonHop (Λ := β) (N := N) (e a) (e b)).submatrix
        (FockConfig.reindex e) (FockConfig.reindex e) = bosonHop (Λ := α) (N := N) a b := by
  ext u v; rw [Matrix.submatrix_apply, bosonHop_apply_ne (e.injective.ne hab),
    bosonHop_apply_ne hab]
  by_cases hv : 0 < v.occ b
  · have hv' : 0 < (FockConfig.reindex e v).occ (e b) := by simp [hv]
    rw [dite_eq_left hv, dite_eq_left hv']; simp only [FockConfig.reindex_apply_occ,
      e.symm_apply_apply, show FockConfig.hopConfig (FockConfig.reindex e v) (e a) (e b)
        (e.injective.ne hab) hv' = FockConfig.reindex e (FockConfig.hopConfig v a b hab hv) by
      ext y; by_cases hya : y = e a <;> [ (subst hya; simp); (by_cases hyb : y = e b <;>
        [ (subst hyb; simp [hya, hab.symm]); simp [hya, hyb, e.symm_apply_eq] ]) ],
      (FockConfig.reindex e).injective.eq_iff]
  · rw [dite_eq_right (by simp [hv]), dite_eq_right hv]
private def bondJ {L : ℕ} (a b : Fin L) (J : ℝ) (i j : Fin L) : ℝ :=
  if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then J else 0
private def stageU {L : ℕ} (idx : Fin L) (U : ℝ) (i : Fin L) : ℝ := if i = idx then -2 * U else 0
private def stageMu {L : ℕ} (N : ℕ) (idx : Fin L) (U : ℝ) (i : Fin L) : ℝ :=
  if i = idx then U * (2 * (N : ℝ) - 2) else 0
private lemma interactionTunnelingHam_on_bond {L N : ℕ} (a b : Fin L) (hab_succ : a.1 + 1 = b.1)
    (J₀ T₀ : ℝ) (U_vec μ_vec : Fin L → ℝ) :
    interactionTunnelingHam (N := N) (bondJ a b J₀) (bondJ a b T₀) U_vec μ_vec =
      (J₀ : ℂ) • (bosonHop a b + bosonHop b a) +
      (T₀ : ℂ) • (bondDensityHop a b + bondDensityHop b a) + ((1 / 2 : ℝ) : ℂ) •
      ∑ i : Fin L, (U_vec i : ℂ) • (bosonNumber i * (bosonNumber i - 1)) +
      ∑ i : Fin L, (μ_vec i : ℂ) • bosonNumber i := by
  have hab : a ≠ b := by omega
  have hsum (f : Fin L → Fin L → Matrix (FockConfig (Fin L) N) (FockConfig (Fin L) N) ℂ)
      (c : ℝ) : (∑ i : Fin L, ∑ j : Fin L with i.1 + 1 = j.1 ∨ j.1 + 1 = i.1,
        (bondJ a b c i j : ℂ) • f i j) = (c : ℂ) • (f a b + f b a) := by
    let g (i : Fin L) := if i = a then (c : ℂ) • f a b else if i = b then (c : ℂ) • f b a else 0
    have hgi (i : Fin L) : (∑ j : Fin L with i.1 + 1 = j.1 ∨ j.1 + 1 = i.1,
        (bondJ a b c i j : ℂ) • f i j) = g i := by
      rw [Finset.sum_filter]; by_cases hia : i = a
      · subst hia; simpa [g] using (Finset.sum_eq_single b (fun j _ hjb ↦ by
          simp [bondJ, hjb, hab]) (by simp)).trans (by simp [bondJ, hab_succ])
      · by_cases hib : i = b
        · subst hib; simpa [g, hia] using (Finset.sum_eq_single a (fun j _ hja ↦ by
            simp [bondJ, hja, hab.symm]) (by simp)).trans (by simp [bondJ, hab_succ, hab.symm])
        · simpa [g, hia, hib] using Finset.sum_eq_zero fun j _ ↦ by simp [bondJ, hia, hib]
    simp_rw [hgi]; rw [sum_univ_two_support a b hab g (fun _ h1 h2 ↦ by simp [g, h1, h2])]
    simp [g, hab.symm, smul_add]
  rw [interactionTunnelingHam_def]; exact congrArg (· + _ + _) (congrArg₂ (· + ·)
    (hsum _ J₀) (hsum bondDensityHop T₀))
private lemma interaction_site_diag_eq {L N : ℕ} (idx : Fin L) (U : ℝ) :
    ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin L, (stageU idx U i : ℂ) •
        (bosonNumber (Λ := Fin L) (N := N) i * (bosonNumber i - 1)) +
      ∑ i : Fin L, (stageMu N idx U i : ℂ) • bosonNumber (Λ := Fin L) (N := N) i =
      Matrix.diagonal fun v : FockConfig (Fin L) N ↦ (((-U * (v.occ idx : ℝ) ^ 2 +
        U * (2 * (N : ℝ) - 1) * (v.occ idx : ℝ)) : ℝ) : ℂ) := by
  rw [Finset.sum_eq_single idx (fun _ _ h ↦ by simp [stageU, h]) (by simp),
    Finset.sum_eq_single idx (fun _ _ h ↦ by simp [stageMu, h]) (by simp)]
  ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, stageU, stageMu,
    ↓reduceIte, bosonNumber_eq_diagonal, Matrix.diagonal_mul, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases huv : u = v <;> [ (subst huv; simp; push_cast; ring); simp [huv] ]
private def protoJ {L : ℕ} (J : ℝ) (s : Fin (3 * (L - 1))) : Fin L → Fin L → ℝ :=
  bondJ ⟨s.1 / 3, by have := s.isLt; omega⟩ ⟨s.1 / 3 + 1, by have := s.isLt; omega⟩ J
private def protoT {L : ℕ} (useDensity : Bool) (J : ℝ) (s : Fin (3 * (L - 1))) :
    Fin L → Fin L → ℝ := if useDensity then protoJ J s else 0
private def protoU {L : ℕ} (U : ℝ) (s : Fin (3 * (L - 1))) : Fin L → ℝ :=
  if s.1 % 3 = 0 then stageU ⟨s.1 / 3, by have := s.isLt; omega⟩ U
  else if s.1 % 3 = 1 then 0 else stageU ⟨s.1 / 3 + 1, by have := s.isLt; omega⟩ U
private def protoMu {L : ℕ} (N : ℕ) (U : ℝ) (s : Fin (3 * (L - 1))) : Fin L → ℝ :=
  if s.1 % 3 = 0 then stageMu N ⟨s.1 / 3, by have := s.isLt; omega⟩ U
  else if s.1 % 3 = 1 then 0 else stageMu N ⟨s.1 / 3 + 1, by have := s.isLt; omega⟩ U
private def protoDur (L N : ℕ) (useDensity : Bool) (J : ℝ) (s : Fin (3 * (L - 1))) : ℝ :=
  if useDensity then
    if s.1 % 3 = 1 then Real.pi / (2 * J * N) else Real.pi / (2 * J * N * Real.sqrt N)
  else if s.1 % 3 = 1 then Real.pi / (2 * J) else Real.pi / (2 * J * Real.sqrt N)
private def protoH (L N : ℕ) (useDensity : Bool) (J U : ℝ) (s : Fin (3 * (L - 1))) :
    Matrix (FockConfig (Fin L) N) (FockConfig (Fin L) N) ℂ := interactionTunnelingHam (N := N)
  (protoJ J s) (protoT useDensity J s) (protoU U s) (protoMu N U s)
private def stageH2 (useDensity : Bool) (J U : ℝ) (N r : ℕ) :
    Matrix (FockConfig (Fin 2) N) (FockConfig (Fin 2) N) ℂ :=
  if r = 0 then
    (if useDensity then twoSiteDetunedTunneling J U N N else twoSiteDetunedHop J U N N)
  else if r = 1 then (if useDensity then twoSiteDensityTunneling J N else twoSiteHop J N)
  else (if useDensity then twoSiteDetunedTunneling J U N 1 else twoSiteDetunedHop J U N 1)
private lemma protoJ_symm {L : ℕ} (J : ℝ) (s : Fin (3 * (L - 1))) (i j : Fin L) :
    protoJ J s i j = protoJ J s j i := by simp only [protoJ, bondJ]; grind
private lemma protoT_symm {L : ℕ} (useDensity : Bool) (J : ℝ) (s : Fin (3 * (L - 1)))
    (i j : Fin L) : protoT useDensity J s i j = protoT useDensity J s j i := by
  dsimp [protoT]; split_ifs <;> [exact protoJ_symm J s i j; rfl]
private lemma proto_site_diag_exists {L N : ℕ} (U : ℝ) (s : Fin (3 * (L - 1))) :
    ∃ f : FockConfig (Fin L) N → ℝ, ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin L, (protoU U s i : ℂ) •
      (bosonNumber (Λ := Fin L) (N := N) i * (bosonNumber i - 1)) + ∑ i : Fin L,
      (protoMu N U s i : ℂ) • bosonNumber (Λ := Fin L) (N := N) i =
      Matrix.diagonal fun v ↦ (f v : ℂ) := by
  by_cases h0 : s.1 % 3 = 0
  · simp only [protoU, protoMu, h0, ↓reduceIte]; exact ⟨_, interaction_site_diag_eq _ U⟩
  · by_cases h1 : s.1 % 3 = 1
    · exact ⟨fun _ ↦ 0, by simp [protoU, protoMu, h1]⟩
    · simp only [protoU, protoMu, h0, h1, ↓reduceIte]; exact ⟨_, interaction_site_diag_eq _ U⟩
private lemma stage_eval_sub {L N : ℕ} (hN : 1 ≤ N) (useDensity : Bool) (J₀ U : ℝ)
    (s : Fin (3 * (L - 1))) (u v : FockConfig (Fin 2) N) :
    let a : Fin L := ⟨s.1 / 3, by have := s.isLt; omega⟩
    let b : Fin L := ⟨s.1 / 3 + 1, by have := s.isLt; omega⟩
    let shift : ℝ := if s.1 % 3 = 0 then U * ((N : ℝ) ^ 2 - N) else 0
    protoH L N useDensity J₀ U s (bondEmbed a b (by simp [a, b]) u)
        (bondEmbed a b (by simp [a, b]) v) =
      stageH2 useDensity J₀ U N (s.1 % 3) u v + (if u = v then (shift : ℂ) else 0) := by
  intro a b shift; have hab_succ : a.1 + 1 = b.1 := rfl; have hab : a ≠ b := by simp [a, b]
  have hh := bosonHop_bondEmbed_apply hab u v; have hd := bosonDensityHop_bondEmbed_apply hab u v
  let T₀ := if useDensity then J₀ else 0
  have hT : protoT useDensity J₀ s = bondJ a b T₀ := by
    cases useDensity <;> [ (ext; simp [protoT, bondJ, T₀]); rfl ]
  have hkin : (J₀ : ℂ) * (bosonHop (Λ := Fin 2) (N := N) 0 1 u v + bosonHop 1 0 u v) +
      (T₀ : ℂ) * (((N - 1 : ℕ) : ℂ) * bosonHop (Λ := Fin 2) (N := N) 0 1 u v +
        ((N - 1 : ℕ) : ℂ) * bosonHop (Λ := Fin 2) (N := N) 1 0 u v) =
      (if useDensity then twoSiteDensityTunneling J₀ N else twoSiteHop J₀ N) u v := by
    cases useDensity
    · simp [T₀, twoSiteHop_def]
    · simp only [T₀, ↓reduceIte, twoSiteDensityTunneling_eq_smul (M := N) J₀ hN, twoSiteHop_def,
        Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
      rw [show ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 by simp [Nat.cast_sub hN]]; ring
  have hdiag (c : Fin L) (k₀ : ℕ) (sh : ℝ) (hocc : -U * ((bondEmbed a b hab u).occ c : ℝ) ^ 2 +
      U * (2 * (N : ℝ) - 1) * ((bondEmbed a b hab u).occ c : ℝ) = -U * (u.occ 1 : ℝ) ^ 2 +
      U * (2 * (N : ℝ) - 2 * k₀ + 1) * (u.occ 1 : ℝ) + sh) :
      (Matrix.diagonal fun x : FockConfig (Fin L) N ↦ (((-U * (x.occ c : ℝ) ^ 2 +
          U * (2 * (N : ℝ) - 1) * (x.occ c : ℝ)) : ℝ) : ℂ)) (bondEmbed a b hab u)
          (bondEmbed a b hab v) =
        (Matrix.diagonal fun w : FockConfig (Fin 2) N ↦ (((-U * (w.occ 1 : ℝ) ^ 2 +
          U * (2 * (N : ℝ) - 2 * k₀ + 1) * (w.occ 1 : ℝ)) : ℝ) : ℂ)) u v +
        (if u = v then (sh : ℂ) else 0) := by
    simp only [Matrix.diagonal_apply]; by_cases huv : u = v
    · subst huv; simp only [↓reduceIte, hocc, Complex.ofReal_add]
    · simp [huv, (bondEmbed_injective a b hab).ne huv]
  dsimp only [protoH]; rw [hT, show protoJ J₀ s = bondJ a b J₀ from rfl,
    interactionTunnelingHam_on_bond a b hab_succ J₀ T₀ (protoU U s) (protoMu N U s),
    add_assoc _ _ (∑ i, _)]
  rcases (by omega : s.1 % 3 = 0 ∨ s.1 % 3 = 1 ∨ s.1 % 3 = 2) with hr | hr | hr
  · simp only [protoU, protoMu, hr, ↓reduceIte, stageH2, shift]; rw [interaction_site_diag_eq a U]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hh.1, hh.2, hd.1, hd.2]
    rw [hdiag a N (U * ((N : ℝ) ^ 2 - N)) (by
      have h : u.occ 0 + u.occ 1 = N := by simpa [Fin.sum_univ_two] using u.sum_eq
      simp only [bondEmbed_occ, ↓reduceIte]
      rw [show (u.occ 0 : ℝ) = (N : ℝ) - (u.occ 1 : ℝ) from by
        exact_mod_cast (by omega : (u.occ 0 : ℤ) = (N : ℤ) - (u.occ 1 : ℤ))]; ring),
      ← add_assoc, hkin]
    cases useDensity
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [twoSiteDetunedHop_def, twoSiteDetuned_sub_add_diag, Matrix.add_apply]
    · simp only [↓reduceIte]
      rw [twoSiteDetunedTunneling_def, twoSiteDetuned_sub_add_diag, Matrix.add_apply]
  · simp only [protoU, protoMu, hr, one_ne_zero, ↓reduceIte, Pi.zero_apply, Complex.ofReal_zero,
      zero_smul, Finset.sum_const_zero, smul_zero, add_zero, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, hh.1, hh.2, hd.1, hd.2, stageH2, shift]; rw [hkin]; simp
  · simp only [protoU, protoMu, hr, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide,
      ↓reduceIte, stageH2, shift]; rw [interaction_site_diag_eq b U]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hh.1, hh.2, hd.1, hd.2]
    rw [hdiag b 1 0 (by simp only [bondEmbed_occ, hab.symm, ↓reduceIte, Nat.cast_one]; ring),
      ← add_assoc, hkin]
    cases useDensity
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [twoSiteDetunedHop_def, twoSiteDetuned_sub_add_diag, Matrix.add_apply,
        Complex.ofReal_zero]
    · simp only [↓reduceIte]
      rw [twoSiteDetunedTunneling_def, twoSiteDetuned_sub_add_diag, Matrix.add_apply,
        Complex.ofReal_zero]
private lemma proto_stage_tendsto {L N : ℕ} (hN : 3 ≤ N) (J : ℝ) (useDensity : Bool)
    (k : ℕ) (hk : k + 1 < L) (s : Fin (3 * (L - 1))) (hdiv : s.1 / 3 = k)
    (u v : FockConfig (Fin 2) N) (htend2 : Tendsto (fun U ↦ ‖NormedSpace.exp ((-Complex.I *
      (protoDur L N useDensity J s : ℂ)) • stageH2 useDensity J U N (s.1 % 3)) v u‖)
      atTop (𝓝 1)) :
    let a : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩; let b : Fin L := ⟨k + 1, hk⟩
    let W (U : ℝ) := NormedSpace.exp
      ((-Complex.I * (protoDur L N useDensity J s : ℂ)) • protoH L N useDensity J U s)
    Tendsto (fun U ↦ W U * mottProj (bondEmbed a b (by simp [a, b]) u) * (W U)ᴴ)
      atTop (𝓝 (mottProj (bondEmbed a b (by simp [a, b]) v))) := by
  intro a b W; rcases hdiv with rfl
  have hab_succ : a.1 + 1 = b.1 := rfl; have hab : a ≠ b := by simp [a, b]
  have hnorm : Tendsto (fun U ↦ ‖W U (bondEmbed a b hab v) (bondEmbed a b hab u)‖)
      atTop (𝓝 1) := htend2.congr' (Eventually.of_forall fun U ↦ by
    let T₀ := if useDensity then J else 0
    have hT : protoT useDensity J s = bondJ a b T₀ := by
      cases useDensity <;> [ (ext; simp [protoT, bondJ, T₀]); rfl ]
    rcases proto_site_diag_exists (N := N) U s with ⟨f, hf⟩
    have h0 (p q : FockConfig (Fin L) N) (hc : p ∈ Set.range (bondEmbed a b hab) ↔
        q ∉ Set.range (bondEmbed a b hab)) (hpq : p ≠ q) :
        protoH L N useDensity J U s p q = 0 := by
      have hh := bosonHop_bondEmbed_cross_zero hab hc
      dsimp only [protoH]; rw [hT, show protoJ J s = bondJ a b J from rfl,
        interactionTunnelingHam_on_bond a b hab_succ J T₀ (protoU U s) (protoMu N U s),
        add_assoc _ _ (∑ i, _), hf]
      simp [hh.1, hh.2, bosonDensityHop_eq_smul_bosonHop hab,
        bosonDensityHop_eq_smul_bosonHop hab.symm, hpq]
    let t := protoDur L N useDensity J s; let sc : ℂ := -Complex.I * (t : ℂ)
    let sh : ℝ := if s.1 % 3 = 0 then U * ((N : ℝ) ^ 2 - N) else 0
    let H2' := stageH2 useDensity J U N (s.1 % 3) +
      (sh : ℂ) • (1 : Matrix (FockConfig (Fin 2) N) (FockConfig (Fin 2) N) ℂ)
    have hW_eq : W U (bondEmbed a b hab v) (bondEmbed a b hab u) = Complex.exp (sc * (sh : ℂ)) *
        NormedSpace.exp (sc • stageH2 useDensity J U N (s.1 % 3)) v u := by
      change NormedSpace.exp (sc • protoH L N useDensity J U s) (bondEmbed a b hab v)
          (bondEmbed a b hab u) = _
      rw [(exp_submatrix_of_blockPreserving (bondEmbed a b hab) (bondEmbed_injective a b hab)
            (sc • protoH L N useDensity J U s) (sc • H2')
            (fun x y ↦ by
              have hs : protoH L N useDensity J U s (bondEmbed a b hab x)
                  (bondEmbed a b hab y) = stageH2 useDensity J U N (s.1 % 3) x y +
                  (if x = y then (sh : ℂ) else 0) :=
                stage_eval_sub (by omega) useDensity J U s x y
              simp only [Matrix.smul_apply, smul_eq_mul, hs, H2', Matrix.add_apply,
                Matrix.one_apply]; split_ifs <;> ring)
            (fun x w hw ↦ by
              simp [h0 _ _ ⟨fun _ ↦ hw, fun _ ↦ ⟨x, rfl⟩⟩ (fun h ↦ hw (h ▸ ⟨x, rfl⟩))])
            (fun w x hw ↦ by
              simp [h0 _ _ ⟨fun h ↦ absurd h hw, fun h ↦ absurd ⟨x, rfl⟩ h⟩
                (fun h ↦ hw (h.symm ▸ ⟨x, rfl⟩))])).1 v u,
        show sc • H2' = sc • stageH2 useDensity J U N (s.1 % 3) + (sc * (sh : ℂ)) • 1 by
          ext x y; simp only [H2', Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
            Matrix.one_apply]; split_ifs <;> ring,
        exp_add_smul_one, Matrix.smul_apply, smul_eq_mul]
    dsimp only; rw [hW_eq, norm_mul, show sc * (sh : ℂ) = ((-(t * sh) : ℝ) : ℂ) * Complex.I by
      dsimp [sc]; push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hunit : ∀ᶠ U in atTop, (W U)ᴴ * W U = 1 := Eventually.of_forall fun U ↦
    (exp_neg_I_smul_isUnitary (interactionTunnelingHam_isHermitian (protoJ_symm J s)
      (protoT_symm useDensity J s) _ _) (protoDur L N useDensity J s)).1
  simpa only [← mottProj_def] using (tendsto_unitary_state_transfer hunit hnorm).2
private lemma proto_bond_transfer {L N : ℕ} (hN : 3 ≤ N) {J : ℝ} (hJ : 0 < J)
    (useDensity : Bool) (k : ℕ) (hk : k + 1 < L) :
    let s0 : Fin (3 * (L - 1)) := ⟨3 * k, by omega⟩
    let s1 : Fin (3 * (L - 1)) := ⟨3 * k + 1, by omega⟩
    let s2 : Fin (3 * (L - 1)) := ⟨3 * k + 2, by omega⟩
    let a : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩; let b : Fin L := ⟨k + 1, hk⟩
    let W (U : ℝ) (s : Fin (3 * (L - 1))) := NormedSpace.exp
      ((-Complex.I * (protoDur L N useDensity J s : ℂ)) • protoH L N useDensity J U s)
    let V3 (U : ℝ) := W U s2 * W U s1 * W U s0
    Tendsto (fun U ↦ V3 U * mottProj (FockConfig.singleSite a N) * (V3 U)ᴴ) atTop
      (𝓝 (mottProj (FockConfig.singleSite b N))) := by
  intro s0 s1 s2 a b W V3; have hab : a ≠ b := by simp [a, b]
  let m0 := twoSiteConfig N ⟨N, by omega⟩; let m1 := twoSiteConfig N ⟨N - 1, by omega⟩
  let m2 := twoSiteConfig N ⟨1, by omega⟩; let m3 := twoSiteConfig N ⟨0, by omega⟩
  have hWu (U) (s) : W U s * (W U s)ᴴ = 1 := (exp_neg_I_smul_isUnitary
    (interactionTunnelingHam_isHermitian (protoJ_symm J s) (protoT_symm useDensity J s) _ _)
    (protoDur L N useDensity J s)).2
  have hdet (k₀ : ℕ) (hk1 : 1 ≤ k₀) (hkN : k₀ ≤ N) (he : k₀ = 1 ∨ k₀ = N) :
      (useDensity = false → Tendsto (fun U ↦ ‖NormedSpace.exp ((-Complex.I *
          ((Real.pi / (2 * J * Real.sqrt N)) : ℂ)) • twoSiteDetunedHop J U N k₀)
        (twoSiteConfig N ⟨k₀ - 1, by omega⟩) (twoSiteConfig N ⟨k₀, by omega⟩)‖) atTop (𝓝 1)) ∧
      (useDensity = true → Tendsto (fun U ↦ ‖NormedSpace.exp ((-Complex.I *
          ((Real.pi / (2 * J * N * Real.sqrt N)) : ℂ)) • twoSiteDetunedTunneling J U N k₀)
        (twoSiteConfig N ⟨k₀ - 1, by omega⟩) (twoSiteConfig N ⟨k₀, by omega⟩)‖)
        atTop (𝓝 1)) := by
    have hsq : (k₀ : ℝ) * ((N : ℝ) - k₀ + 1) = N := by
      rcases he with rfl | rfl <;> [ (push_cast; ring); ring ]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have h := (lemma4_state_transfer hJ.ne' hk1 hkN).1; dsimp only at h; rw [hsq] at h
      simpa [mottKet_def, Matrix.mulVec_single_one, Matrix.col_apply] using h
    · have h := (lemma2_state_transfer hJ.ne' hN hk1 hkN).1; dsimp only at h; rw [hsq] at h
      simpa [mottKet_def, Matrix.mulVec_single_one, Matrix.col_apply] using h
  have ht0 := proto_stage_tendsto hN J useDensity k hk s0 (by dsimp [s0]; omega) m0 m1 (by
    cases hu : useDensity
    · simpa [m0, m1, stageH2, protoDur, hu, show s0.1 % 3 = 0 by dsimp [s0]; omega] using
        (hdet N (by omega) le_rfl (.inr rfl)).1 hu
    · simpa [m0, m1, stageH2, protoDur, hu, show s0.1 % 3 = 0 by dsimp [s0]; omega] using
        (hdet N (by omega) le_rfl (.inr rfl)).2 hu)
  have ht1s := proto_stage_tendsto hN J useDensity k hk s1 (by dsimp [s1]; omega) m1 m2 (by
    cases hu : useDensity
    · have h := (lemma3_state_transfer hJ.ne' hN).2.2.1
      rw [mottKet_def, Matrix.mulVec_single_one, Matrix.col_apply] at h
      simpa [m1, m2, stageH2, protoDur, hu, show s1.1 % 3 = 1 by dsimp [s1]; omega] using h
    · have h := (lemma1_state_transfer hJ.ne' hN).2.2.1
      rw [mottKet_def, Matrix.mulVec_single_one, Matrix.col_apply] at h
      simpa [m1, m2, stageH2, protoDur, hu, show s1.1 % 3 = 1 by dsimp [s1]; omega] using h)
  have ht2 := proto_stage_tendsto hN J useDensity k hk s2 (by dsimp [s2]; omega) m2 m3 (by
    cases hu : useDensity
    · simpa [m2, m3, stageH2, protoDur, hu, show s2.1 % 3 = 2 by dsimp [s2]; omega] using
        (hdet 1 le_rfl (by omega) (.inl rfl)).1 hu
    · simpa [m2, m3, stageH2, protoDur, hu, show s2.1 % 3 = 2 by dsimp [s2]; omega] using
        (hdet 1 le_rfl (by omega) (.inl rfl)).2 hu)
  have hfin := tendsto_unitary_conj_comp (Eventually.of_forall fun U ↦ hWu U s2)
    (tendsto_unitary_conj_comp (Eventually.of_forall fun U ↦ hWu U s1) ht0 ht1s) ht2
  rw [bondEmbed_singleSite_zero a b hab, bondEmbed_singleSite_one a b hab] at hfin
  simpa only [V3, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hfin
private def seqStep {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (W : Fin M → Matrix α α ℂ) (ρ₀ : Matrix α α ℂ) : ℕ → Matrix α α ℂ
  | 0 => ρ₀
  | n + 1 => if hn : n < M then W ⟨n, hn⟩ * seqStep W ρ₀ n * (W ⟨n, hn⟩)ᴴ else seqStep W ρ₀ n
private lemma seqStep_succ {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (W : Fin M → Matrix α α ℂ) (ρ₀ : Matrix α α ℂ) (s : Fin M) :
    seqStep W ρ₀ (s.1 + 1) = W s * seqStep W ρ₀ s.1 * (W s)ᴴ := by simp [seqStep, s.isLt]
private lemma proto_chain_transfer {L N : ℕ} (hL : 2 ≤ L) (hN : 3 ≤ N) {J : ℝ} (hJ : 0 < J)
    (useDensity : Bool) :
    let W (U : ℝ) (s : Fin (3 * (L - 1))) := NormedSpace.exp
      ((-Complex.I * (protoDur L N useDensity J s : ℂ)) • protoH L N useDensity J U s)
    Tendsto (fun U ↦ seqStep (W U) (mottProj (FockConfig.singleSite ⟨0, by omega⟩ N))
        (3 * (L - 1))) atTop (𝓝 (mottProj (FockConfig.singleSite ⟨L - 1, by omega⟩ N))) := by
  intro W; have hWu (U) (s) : W U s * (W U s)ᴴ = 1 := (exp_neg_I_smul_isUnitary
    (interactionTunnelingHam_isHermitian (protoJ_symm J s) (protoT_symm useDensity J s) _ _)
    (protoDur L N useDensity J s)).2
  have hbond (k : ℕ) (hk : k ≤ L - 1) :
      Tendsto (fun U ↦ seqStep (W U) (mottProj (FockConfig.singleSite ⟨0, by omega⟩ N)) (3 * k))
        atTop (𝓝 (mottProj (FockConfig.singleSite ⟨k, by omega⟩ N))) := by
    induction k with
    | zero => simp only [seqStep]; exact tendsto_const_nhds
    | succ k ih =>
      let s0 : Fin (3 * (L - 1)) := ⟨3 * k, by omega⟩
      let s1 : Fin (3 * (L - 1)) := ⟨3 * k + 1, by omega⟩
      let s2 : Fin (3 * (L - 1)) := ⟨3 * k + 2, by omega⟩
      simp_rw [show ∀ U, seqStep (W U) (mottProj (FockConfig.singleSite ⟨0, by omega⟩ N))
          (3 * (k + 1)) = (W U s2 * W U s1 * W U s0) * seqStep (W U) (mottProj
            (FockConfig.singleSite ⟨0, by omega⟩ N)) (3 * k) * (W U s2 * W U s1 * W U s0)ᴴ from
        fun U ↦ by rw [show 3 * (k + 1) = s2.1 + 1 from rfl, seqStep_succ,
          show s2.1 = s1.1 + 1 from rfl, seqStep_succ, show s1.1 = s0.1 + 1 from rfl,
          seqStep_succ]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]; rfl]
      exact tendsto_unitary_conj_comp (Eventually.of_forall fun U ↦ by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (W U s0), hWu U s0, Matrix.one_mul, ← Matrix.mul_assoc (W U s1),
          hWu U s1, Matrix.one_mul, hWu U s2]) (ih (by omega))
        (proto_bond_transfer hN hJ useDensity k (by omega))
  exact hbond (L - 1) le_rfl
private lemma protoDur_sum_total {L N : ℕ} (hL : 2 ≤ L) (useDensity : Bool) (J : ℝ) :
    ∑ s : Fin (3 * (L - 1)), protoDur L N useDensity J s = (L - 1 : ℝ) * (if useDensity then
      (Real.pi / (2 * J)) * (1 / (N : ℝ) + 2 / ((N : ℝ) * Real.sqrt N))
      else Real.pi / (2 * J) + Real.pi / (J * Real.sqrt N)) := by
  let g (i : ℕ) : ℝ := if hi : i < 3 * (L - 1) then protoDur L N useDensity J ⟨i, hi⟩ else 0
  have hblock (m : ℕ) (hm : m ≤ L - 1) : ∑ i ∈ Finset.range (3 * m), g i = (m : ℝ) *
      (if useDensity then (Real.pi / (2 * J)) * (1 / (N : ℝ) + 2 / ((N : ℝ) * Real.sqrt N))
        else Real.pi / (2 * J) + Real.pi / (J * Real.sqrt N)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
      simp only [g, show 3 * m < 3 * (L - 1) by omega, show 3 * m + 1 < 3 * (L - 1) by omega,
        show 3 * m + 2 < 3 * (L - 1) by omega, ↓reduceDIte, protoDur, show (3 * m) % 3 = 0 by
          omega, show (3 * m + 1) % 3 = 1 by omega, show (3 * m + 2) % 3 = 2 by omega]
      push_cast; cases useDensity <;> simp <;> ring
  rw [show ∑ s : Fin (3 * (L - 1)), protoDur L N useDensity J s =
      ∑ i ∈ Finset.range (3 * (L - 1)), g i by
    rw [← Fin.sum_univ_eq_sum_range g]; exact Finset.sum_congr rfl fun s _ ↦ by simp [g, s.isLt],
    hblock (L - 1) le_rfl, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
private lemma proto_finL_evolution {L N : ℕ} (hL : 2 ≤ L) (hN : 3 ≤ N) {J : ℝ} (hJ : 0 < J)
    {ε : ℝ} (hε : 0 < ε) (useDensity : Bool) :
    ∃ U₀ : ℝ,
      let H := protoH L N useDensity J U₀; let dur := protoDur L N useDensity J
      let W := fun s : Fin (3 * (L - 1)) ↦ NormedSpace.exp ((-Complex.I * (dur s : ℂ)) • H s)
      let stateSeq := seqStep W (mottProj (FockConfig.singleSite ⟨0, by omega⟩ N))
      let ρ (s : Fin (3 * (L - 1))) (t : ℝ) := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) *
        stateSeq s.1 * (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s))ᴴ
      (∀ s, 0 < dur s) ∧ (∀ s t, (ρ s t).IsDensityMatrix ∧
        HasDerivAt (ρ s) (-Complex.I • (H s * ρ s t - ρ s t * H s)) t) ∧
      ρ ⟨0, by omega⟩ 0 = mottProj (FockConfig.singleSite ⟨0, by omega⟩ N) ∧
      (∀ s : Fin (3 * (L - 1)), ∀ hs : s.1 + 1 < 3 * (L - 1), ρ ⟨s.1 + 1, hs⟩ 0 = ρ s (dur s)) ∧
      ρ ⟨3 * (L - 1) - 1, by omega⟩ (dur ⟨3 * (L - 1) - 1, by omega⟩) =
        stateSeq (3 * (L - 1)) ∧ 1 - ε ≤ quantumExp (stateSeq (3 * (L - 1)))
        (mottProj (FockConfig.singleSite ⟨L - 1, by omega⟩ N)) ∧
      1 - ε ≤ quantumExp (stateSeq (3 * (L - 1))) (concentrationOp {⟨L - 1, by omega⟩}) := by
  let dur := protoDur L N useDensity J
  let s₀ := FockConfig.singleSite (Λ := Fin L) ⟨0, by omega⟩ N
  let s₁ := FockConfig.singleSite (Λ := Fin L) ⟨L - 1, by omega⟩ N
  let W_f (U : ℝ) (s : Fin (3 * (L - 1))) :=
    NormedSpace.exp ((-Complex.I * (dur s : ℂ)) • protoH L N useDensity J U s)
  let seq_f (U : ℝ) := seqStep (W_f U) (mottProj s₀)
  have hconv := proto_chain_transfer (L := L) (N := N) hL hN hJ useDensity
  have hq1 : Tendsto (fun U ↦ quantumExp (seq_f U (3 * (L - 1))) (mottProj s₁)) atTop (𝓝 1) := by
    have ht := tendsto_quantumExp hconv (mottProj s₁)
    rwa [quantumExp_mottProj, mottProj_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.one_re] at ht
  have hq2 : Tendsto (fun U ↦ quantumExp (seq_f U (3 * (L - 1)))
      (concentrationOp {⟨L - 1, by omega⟩})) atTop (𝓝 1) := by
    have ht := tendsto_quantumExp hconv (concentrationOp {⟨L - 1, by omega⟩})
    have hconc : quantumExp (mottProj s₁) (concentrationOp {⟨L - 1, by omega⟩}) = 1 := by
      rw [quantumExp_def, concentrationOp_def, regionNumber_eq_diagonal, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, mottProj_def, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal, show (∑ v : FockConfig (Fin L) N, (v.regionOcc {⟨L - 1, by omega⟩}
          : ℂ) * if v = s₁ then 1 else 0) = (N : ℂ) from (Finset.sum_eq_single s₁ (fun v _ hv ↦
          by simp [hv]) (by simp)).trans (by simp [s₁, FockConfig.regionOcc_def]),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Complex.one_re]
    rwa [hconc] at ht
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.1 ((hq1.eventually (Ici_mem_nhds (by linarith :
    1 - ε < 1))).and (hq2.eventually (Ici_mem_nhds (by linarith : 1 - ε < 1))))
  let H := protoH L N useDensity J U₀; let W := W_f U₀; let stateSeq := seq_f U₀
  have hH (s) : (H s).IsHermitian :=
    interactionTunnelingHam_isHermitian (protoJ_symm J s) (protoT_symm useDensity J s) _ _
  have hdens (n) : (stateSeq n).IsDensityMatrix := by
    induction n with
    | zero => exact mottProj_isDensityMatrix _
    | succ n ih => dsimp only [stateSeq, seq_f, seqStep]; split_ifs with hn
                   · exact ih.conj_of_conjTranspose_mul_self
                       (exp_neg_I_smul_isUnitary (hH ⟨n, hn⟩) (dur ⟨n, hn⟩)).1
                   · exact ih
  let sl : Fin (3 * (L - 1)) := ⟨3 * (L - 1) - 1, by omega⟩
  refine ⟨U₀, fun s ↦ by dsimp [dur, protoDur]; split_ifs <;> positivity,
    fun s t ↦ ⟨(hdens s.1).conj_of_conjTranspose_mul_self (exp_neg_I_smul_isUnitary (hH s) t).1,
      hasDerivAt_unitary_conj (hH s) (stateSeq s.1) t⟩, by simp [seqStep], fun s hs ↦ by
      simp only [Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
        Matrix.conjTranspose_one, Matrix.mul_one]; exact seqStep_succ W _ s,
    (seqStep_succ W _ sl).symm.trans (congrArg (seqStep W _) (by dsimp [sl]; omega)),
    (hU₀ U₀ le_rfl).1, (hU₀ U₀ le_rfl).2⟩
/-- **Theorem 1 Remark (iii) Optimal $O(L)$ Linear-Time Transport Protocol**. -/
theorem remark_iii_optimal_linear_protocol {L N : ℕ} (hL : 2 ≤ L) (hN : 3 ≤ N)
    {J : ℝ} (hJ : 0 < J) {ε : ℝ} (hε : 0 < ε) :
    ∃ (models : Fin (3 * (L - 1)) → LongRangeBoseHubbard (chainLattice L) N)
      (J_s : Fin (3 * (L - 1)) → Fin L → Fin L → ℝ)
      (U_s μ_s : Fin (3 * (L - 1)) → Fin L → ℝ)
      (dur : Fin (3 * (L - 1)) → ℝ)
      (ρ : Fin (3 * (L - 1)) → ℝ →
        Matrix (FockConfig (chainLattice L) N) (FockConfig (chainLattice L) N) ℂ),
      (∀ s (α : ℝ), (models s).HasPowerLawHopping J α) ∧
      (∀ s t i j, (models s).hopping t i j ≠ 0 → dist i.1 j.1 = 1) ∧
      (∀ s t, (models s).hamiltonian t =
        (interactionTunnelingHam (N := N) (J_s s) 0 (U_s s) (μ_s s)).submatrix
          (FockConfig.reindex (chainSite L)).symm (FockConfig.reindex (chainSite L)).symm) ∧
      (∀ s, 0 < dur s) ∧
      (∀ s, IsVonNeumannEvolution (models s) (ρ s) (dur s)) ∧
      ρ ⟨0, by omega⟩ 0 = mottProj (FockConfig.singleSite (chainSite L ⟨0, by omega⟩) N) ∧
      (∀ s : Fin (3 * (L - 1)), ∀ hs : s.1 + 1 < 3 * (L - 1),
        ρ ⟨s.1 + 1, hs⟩ 0 = ρ s (dur s)) ∧
      ∑ s : Fin (3 * (L - 1)), dur s =
        (L - 1 : ℝ) * (Real.pi / (2 * J) + Real.pi / (J * Real.sqrt N)) ∧
      ∑ s : Fin (3 * (L - 1)), dur s ≤ (3 * Real.pi / (2 * J)) * (L - 1 : ℝ) ∧
      let ρ_final := ρ ⟨3 * (L - 1) - 1, by omega⟩ (dur ⟨3 * (L - 1) - 1, by omega⟩)
      1 - ε ≤ quantumExp ρ_final
        (mottProj (FockConfig.singleSite (chainSite L ⟨L - 1, by omega⟩) N)) ∧
      1 - ε ≤ quantumExp ρ_final (concentrationOp {chainSite L ⟨L - 1, by omega⟩}) := by
  obtain ⟨U₀, hdur_pos, hdyn, h0, hsucc, hfin, hU₀_q1, hU₀_q2⟩ :=
    proto_finL_evolution hL hN hJ hε false
  let e := FockConfig.reindex (chainSite L) (N := N); let H_L := protoH L N false J U₀
  let sub (M : Matrix (FockConfig (Fin L) N) (FockConfig (Fin L) N) ℂ) :=
    M.submatrix e.symm e.symm
  let dur := protoDur L N false J
  let stateSeq := seqStep (fun s ↦ NormedSpace.exp ((-Complex.I * (dur s : ℂ)) • H_L s))
    (mottProj (FockConfig.singleSite ⟨0, by omega⟩ N))
  let ρ_L (s : Fin (3 * (L - 1))) (t : ℝ) := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_L s) *
    stateSeq s.1 * (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_L s))ᴴ
  let models : Fin (3 * (L - 1)) → LongRangeBoseHubbard (chainLattice L) N := fun s ↦
    { hopping := fun _ x y ↦ protoJ J s ((chainSite L).symm x) ((chainSite L).symm y)
      hopping_symm := fun _ x y ↦ protoJ_symm J s _ _
      interaction := fun _ ↦ sub (((1 / 2 : ℝ) : ℂ) • ∑ i : Fin L, (protoU U₀ s i : ℂ) •
        (bosonNumber (Λ := Fin L) (N := N) i * (bosonNumber i - 1)) + ∑ i : Fin L,
        (protoMu N U₀ s i : ℂ) • bosonNumber (Λ := Fin L) (N := N) i)
      interaction_diag := fun _ ↦ by
        rw [isDiagonalInMottBasis_iff]; rcases proto_site_diag_exists U₀ s with ⟨f, hf⟩
        refine ⟨fun w ↦ f (e.symm w), ?_⟩; ext u v; dsimp only [sub]
        rw [Matrix.submatrix_apply, hf, Matrix.diagonal_apply, Matrix.diagonal_apply]
        by_cases huv : u = v <;> [ (subst huv; simp); simp [huv, e.symm.injective.ne huv] ] }
  let H_chain (s : Fin (3 * (L - 1))) := sub (H_L s)
  let ρ (s : Fin (3 * (L - 1))) (t : ℝ) := sub (ρ_L s t)
  have hham_eq (s t) : (models s).hamiltonian t = H_chain s := by
    rw [LongRangeBoseHubbard.hamiltonian_def]
    dsimp [models, H_chain, sub, H_L, protoH, protoT]; rw [interactionTunnelingHam_def]
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero,
      add_assoc]
    ext u v; simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]; congr 1; simp_rw [Finset.sum_filter]
    refine (Fintype.sum_equiv (chainSite L) _ _ fun i ↦ Fintype.sum_equiv (chainSite L) _ _
      fun j ↦ ?_).symm
    by_cases hij : i = j
    · subst hij; simp
    · have hsub := (congrFun₂ (bosonHop_reindex_submatrix (N := N) (chainSite L) hij)
        (e.symm u) (e.symm v)).symm
      by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      · simp [hadj, (chainSite L).injective.ne hij, hsub, e]
      · have hp0 : protoJ J s i j = 0 := by
          simp only [protoJ, bondJ]; split_ifs with hp
          · simp only [Fin.ext_iff] at hp; rcases hp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · rfl
        simp [hadj, (chainSite L).injective.ne hij, hp0]
  have hdist_bond (s : Fin (3 * (L - 1))) (i j : chainLattice L)
      (hp : ((chainSite L).symm i = ⟨s.1 / 3, by have := s.isLt; omega⟩ ∧
        (chainSite L).symm j = ⟨s.1 / 3 + 1, by have := s.isLt; omega⟩) ∨
       ((chainSite L).symm i = ⟨s.1 / 3 + 1, by have := s.isLt; omega⟩ ∧
        (chainSite L).symm j = ⟨s.1 / 3, by have := s.isLt; omega⟩)) : dist i.1 j.1 = 1 := by
    rw [← (chainSite L).apply_symm_apply i, ← (chainSite L).apply_symm_apply j, dist_chainSite]
    rcases hp with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rw [hi, hj] <;> push_cast <;> simp
  have hsum_dur : ∑ s : Fin (3 * (L - 1)), dur s = (L - 1 : ℝ) * (Real.pi / (2 * J) +
      Real.pi / (J * Real.sqrt N)) := by simpa [dur] using protoDur_sum_total hL false J
  have hfin' : ρ ⟨3 * (L - 1) - 1, by omega⟩ (dur ⟨3 * (L - 1) - 1, by omega⟩) =
      sub (stateSeq (3 * (L - 1))) := congrArg sub hfin
  refine ⟨models, protoJ J, protoU U₀, protoMu N U₀, dur, ρ, fun s α ↦ by
      rw [LongRangeBoseHubbard.hasPowerLawHopping_iff]; intro t i j _
      dsimp [models, protoJ, bondJ]; split_ifs with hp
      · rw [hdist_bond s i j hp, Real.one_rpow, div_one, abs_of_pos hJ]
      · rw [abs_zero]; exact div_nonneg hJ.le (Real.rpow_nonneg dist_nonneg _),
    fun s t i j hne ↦ by
      dsimp [models, protoJ, bondJ] at hne; split_ifs at hne with hp
      · exact hdist_bond s i j hp
      · exact absurd rfl hne,
    hham_eq, hdur_pos, fun s ↦ ⟨fun t _ ↦ by
      have hd := (hdyn s t).1; rw [Matrix.isDensityMatrix_iff] at hd ⊢
      exact ⟨hd.1.submatrix e.symm, (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).trans hd.2⟩,
      fun t _ ↦ by
        rw [hham_eq s t]; refine hasDerivAt_pi.mpr fun u ↦ hasDerivAt_pi.mpr fun v ↦
          (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hdyn s t).2) (e.symm u)) (e.symm v)).congr_deriv
            (by change (-Complex.I • (H_L s * ρ_L s t - ρ_L s t * H_L s)) (e.symm u) (e.symm v) =
                (-Complex.I • (H_chain s * ρ s t - ρ s t * H_chain s)) u v
                simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, H_chain, ρ, sub,
                  Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]),
      fun _ _ ↦ continuousOn_const⟩,
    (congrArg sub h0).trans (by
      ext u v; dsimp only [sub]; rw [Matrix.submatrix_apply, mottProj_apply, mottProj_apply,
        ← FockConfig.reindex_singleSite (chainSite L)]
      by_cases huv : u = v <;> [ (subst huv; simp [Equiv.symm_apply_eq, e]);
        simp [huv, e.symm.injective.ne huv] ]),
    fun s hs ↦ congrArg sub (hsucc s hs), hsum_dur, ?_, ?_, ?_⟩
  · rw [hsum_dur, mul_comm (3 * Real.pi / (2 * J)) (L - 1 : ℝ)]
    have hN1 : (1 : ℝ) ≤ Real.sqrt N :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
    have hle1 : Real.pi / (J * Real.sqrt N) ≤ Real.pi / J :=
      div_le_div_of_nonneg_left Real.pi_pos.le hJ (le_mul_of_one_le_right hJ.le hN1)
    exact mul_le_mul_of_nonneg_left (by
      linarith [hle1, show Real.pi / (2 * J) + Real.pi / J = 3 * Real.pi / (2 * J) by ring])
      (sub_nonneg.2 (by exact_mod_cast (by omega : 1 ≤ L)))
  · rw [hfin', quantumExp_mottProj]; dsimp only [sub]
    rw [Matrix.submatrix_apply, ← FockConfig.reindex_singleSite (chainSite L), e.symm_apply_apply]
    simpa [quantumExp_mottProj, stateSeq, H_L, dur, protoH, protoT] using hU₀_q1
  · rw [hfin']; have hq_eq2 : quantumExp (sub (stateSeq (3 * (L - 1))))
          (concentrationOp {chainSite L ⟨L - 1, by omega⟩}) =
        quantumExp (stateSeq (3 * (L - 1))) (concentrationOp {⟨L - 1, by omega⟩}) := by
      rw [quantumExp_def, quantumExp_def, concentrationOp_def, concentrationOp_def,
        regionNumber_eq_diagonal, regionNumber_eq_diagonal]; congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_mul]
      rw [← Fintype.sum_equiv e.symm]; intro v; simp only [sub, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, FockConfig.regionOcc_def,
        Finset.sum_singleton, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rfl
    rw [hq_eq2]; simpa [stateSeq, H_L, dur, protoH, protoT] using hU₀_q2
/-- Total duration inequality for Theorem 3: for every `L ≥ 3` and `J > 0`,
`(π / (2 J)) * ∑ k ∈ [1, L - 1], (1 / L + 2 / (L √L)) < π / J`. -/
theorem theorem3_total_time_lt_pi_div_J {L : ℕ} (hL : 3 ≤ L) {J : ℝ} (hJ : 0 < J) :
    (Real.pi / (2 * J)) *
        ∑ _k ∈ Finset.Icc 1 (L - 1), (1 / (L : ℝ) + 2 / ((L : ℝ) * Real.sqrt L)) <
      Real.pi / J := by
  rw [Finset.sum_const, Nat.card_Icc, show L - 1 + 1 - 1 = L - 1 by omega, nsmul_eq_mul,
    show Real.pi / J = (Real.pi / (2 * J)) * 2 by ring]
  refine mul_lt_mul_of_pos_left ?_ (div_pos Real.pi_pos (by positivity))
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hcmp : 2 * ((L : ℝ) - 1) < ((L : ℝ) + 1) * Real.sqrt L := by
    have hsq : (2 * ((L : ℝ) - 1)) ^ 2 < (((L : ℝ) + 1) * Real.sqrt L) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hL_pos.le]; nlinarith [sq_nonneg (L : ℝ),
        show ((L : ℝ) + 1) ^ 2 * L - 2 ^ 2 * ((L : ℝ) - 1) ^ 2 = (L : ℝ) ^ 2 * (L - 2) +
          (9 * L - 4) by ring, show (3 : ℝ) ≤ L from by exact_mod_cast hL]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < (L : ℝ) + 1) hsqrt_pos]
  rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, show ((L : ℝ) - 1) * (1 / (L : ℝ) +
    2 / ((L : ℝ) * Real.sqrt L)) = ((L : ℝ) - 1 + 2 * ((L : ℝ) - 1) / Real.sqrt L) / L by
    field_simp [hL_pos.ne', hsqrt_pos.ne'], div_lt_iff₀ hL_pos]
  linarith [(div_lt_iff₀ hsqrt_pos).2 hcmp]
/-- **Theorem 3** (`\label{thm:inf.speed}`, Eq. `\label{eq:tunneling.Hamiltonian.BH}`):
supersonic constant-time (`τ < π / J`) bosonic transport under interaction-induced tunneling. -/
theorem theorem3_supersonic_transport {L : ℕ} (hL : 3 ≤ L) {J : ℝ} (hJ : 0 < J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J_s T_s : Fin (3 * (L - 1)) → Fin L → Fin L → ℝ)
      (U_s μ_s : Fin (3 * (L - 1)) → Fin L → ℝ)
      (dur : Fin (3 * (L - 1)) → ℝ)
      (ρ : Fin (3 * (L - 1)) → ℝ → Matrix (FockConfig (Fin L) L) (FockConfig (Fin L) L) ℂ),
      (∀ s i j, J_s s i j = J_s s j i ∧ T_s s i j = T_s s j i ∧ J_s s i j = T_s s i j ∧
        |J_s s i j| ≤ J) ∧
      (∀ s : Fin (3 * (L - 1)), J_s s ⟨s.1 / 3, by omega⟩ ⟨s.1 / 3 + 1, by omega⟩ = J) ∧
      (∀ s, 0 < dur s) ∧
      (∑ s : Fin (3 * (L - 1)), dur s =
        (Real.pi / (2 * J)) *
          ∑ _k ∈ Finset.Icc 1 (L - 1), (1 / (L : ℝ) + 2 / ((L : ℝ) * Real.sqrt L))) ∧
      (∑ s : Fin (3 * (L - 1)), dur s < Real.pi / J) ∧
      (∀ s t, t ∈ Set.Icc 0 (dur s) →
        let H := interactionTunnelingHam (N := L) (J_s s) (T_s s) (U_s s) (μ_s s)
        (ρ s t).IsDensityMatrix ∧
          HasDerivAt (ρ s) (-Complex.I • (H * ρ s t - ρ s t * H)) t) ∧
      ρ ⟨0, by omega⟩ 0 = mottProj (FockConfig.singleSite ⟨0, by omega⟩ L) ∧
      (∀ s : Fin (3 * (L - 1)), ∀ hs : s.1 + 1 < 3 * (L - 1),
        ρ ⟨s.1 + 1, hs⟩ 0 = ρ s (dur s)) ∧
      let ρ_final := ρ ⟨3 * (L - 1) - 1, by omega⟩ (dur ⟨3 * (L - 1) - 1, by omega⟩)
      1 - ε ≤ quantumExp ρ_final (mottProj (FockConfig.singleSite ⟨L - 1, by omega⟩ L)) ∧
      1 - ε ≤ quantumExp ρ_final (concentrationOp {⟨L - 1, by omega⟩}) := by
  obtain ⟨U₀, hdur_pos, hdyn, h0, hsucc, hfin, hq1, hq2⟩ :=
    proto_finL_evolution (by omega : 2 ≤ L) hL hJ hε true
  let dur := protoDur L L true J
  have hsum_eq : ∑ s : Fin (3 * (L - 1)), dur s = (Real.pi / (2 * J)) *
      ∑ _k ∈ Finset.Icc 1 (L - 1), (1 / (L : ℝ) + 2 / ((L : ℝ) * Real.sqrt L)) := by
    rw [Finset.sum_const, Nat.card_Icc, show L - 1 + 1 - 1 = L - 1 by omega, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    calc ∑ s : Fin (3 * (L - 1)), dur s = ((L : ℝ) - 1) * (Real.pi / (2 * J) *
          (1 / (L : ℝ) + 2 / ((L : ℝ) * Real.sqrt L))) := by
          simpa using protoDur_sum_total (L := L) (N := L) (by omega) true J
      _ = _ := by ring
  refine ⟨protoJ J, protoT true J, protoU U₀, protoMu L U₀, dur, _, fun s i j ↦
      ⟨protoJ_symm J s i j, protoT_symm true J s i j, by simp [protoT], by
        dsimp [protoJ, bondJ]; split_ifs <;> [rw [abs_of_pos hJ]; (rw [abs_zero]; exact hJ.le)]⟩,
    fun s ↦ by simp [protoJ, bondJ], hdur_pos, hsum_eq,
    by rw [hsum_eq]; exact theorem3_total_time_lt_pi_div_J hL hJ, fun s t _ ↦ hdyn s t, h0, hsucc,
    le_trans hq1 (le_of_eq (congrArg (fun X ↦ quantumExp X _) hfin.symm)),
    le_trans hq2 (le_of_eq (congrArg (fun X ↦ quantumExp X _) hfin.symm))⟩

end Protocols
end Papers.arxiv_2307_01059
