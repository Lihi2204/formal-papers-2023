module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Natalie Parham,
   Francisca Vasconcelos, Henry Yuen, "On the Pauli Spectrum of QAC0", arXiv:2311.09631,
   https://arxiv.org/abs/2311.09631, DOI: https://doi.org/10.1145/3618260.3649662. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Papers.arxiv_2311_09631.Concentration
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Channels, Correlation Bounds, and QAC⁰ Lower Bounds for Parity and Majority

This module formalizes Section 3.3 (`sections/parity-lb.tex`) of *On the Pauli Spectrum of QAC0*
(`arXiv:2311.09631`), reusing `Cslib.BooleanFunction`, `Cslib.parity`, `Cslib.majority`,
`Cslib.BitString.fourierCoeff`, `Cslib.BitString.levelWeight`, and
`Cslib.BitString.MajorityFourier` from `CslibFrontier`:
- Classical Boolean channel `boolChannel f` and its Pauli expansion
  (`prop:fourier-to-pauli`, `choiRep_boolChannel_eq_pauli`).
- Correlation bounds from Pauli concentration (`prop:bool-correlation-from-pauli-conc`):
  - Compiling counterexample `bool_correlation_from_pauli_conc_counterexample` to the literal
    bound `1 - ½ √W^{>k-1}[f] + √W^{>k}[Φ_E]` on `n = 3, f = AND₃, k = 2, E = const 0`.
  - Proof-faithful squared repair `bool_correlation_from_pauli_conc_sq`.
  - Sharp linear Plancherel repair `bool_correlation_from_pauli_conc_linear` and pure-tail bound
    `bool_correlation_from_pauli_conc_pure_tail`.
- Elementary high-degree Fourier tail bound for `Cslib.majority` (`majority_fourier_weight_gt_ge`):
  `W^{> ⌊(n-1)/2⌋}[Maj_n] ≥ 1 / (2 √(2 (n + 1)))` for all `n ≥ 1`.
- Theorem 24 (`QAC-corr-bound`): general correlation bound, exact Parity lower bound
  (`eq:parity-corr`), and exact Majority lower bound against `QAC` circuits.

## Main definitions

* `Papers.arxiv_2311_09631.boolChannel`: classical `n`-to-`1`-qubit channel computing `f`.
* `Papers.arxiv_2311_09631.channelCorrectProb`: uniform-input probability `Pr_x[Q_E(x) = f(x)]`.
* `Papers.arxiv_2311_09631.boolFourierWeightGt`: high-degree Fourier weight `W^{>k}[f]`.

## Main results

* `Papers.arxiv_2311_09631.choiRep_boolChannel_eq_pauli`:
  Proposition 22 (`prop:fourier-to-pauli`).
* `Papers.arxiv_2311_09631.bool_correlation_from_pauli_conc_counterexample`,
  `Papers.arxiv_2311_09631.bool_correlation_from_pauli_conc_sq`,
  `Papers.arxiv_2311_09631.bool_correlation_from_pauli_conc_linear`:
  Proposition 23 (`prop:bool-correlation-from-pauli-conc`) counterexample and sharp repairs.
* `Papers.arxiv_2311_09631.majority_fourier_weight_gt_ge`:
  high-degree Fourier weight lower bound for `Majority_n`.
* `Papers.arxiv_2311_09631.qac_bool_correlation_bound`,
  `Papers.arxiv_2311_09631.qac_parity_correlation_bound`,
  `Papers.arxiv_2311_09631.qac_majority_correlation_bound`:
  Theorem 24 (`QAC-corr-bound`).
-/

public section

namespace Papers.arxiv_2311_09631

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder

/-! ### Boolean Fourier weights and classical Boolean channels -/

/-- High-degree Boolean Fourier weight `W^{>k}[f] = ∑_{|S| > k} f̂(S)²` of `f : {0,1}^n → {0,1}`
(read as signs via `Cslib.BitString.signVal`). -/
noncomputable def boolFourierWeightGt {n : ℕ} (k : ℕ) (f : Cslib.BooleanFunction n) : ℝ :=
  ∑ S : Finset (Fin n) with k < S.card,
    Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S ^ 2

theorem boolFourierWeightGt_nonneg {n : ℕ} (k : ℕ) (f : Cslib.BooleanFunction n) :
    0 ≤ boolFourierWeightGt k f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem boolFourierWeightGt_le_one {n : ℕ} (k : ℕ) (f : Cslib.BooleanFunction n) :
    boolFourierWeightGt k f ≤ 1 :=
  Cslib.BitString.sum_fourierCoeff_sq_signVal_le_one f _

/-- The classical `n`-to-`1`-qubit channel `E_f(ρ) = ∑_x ⟨x|ρ|x⟩ |f(x)⟩⟨f(x)|` computing a
Boolean function `f : {0,1}^n → {0,1}` (Equation `eq:canonical-function-chanel`). -/
noncomputable def boolChannel {n : ℕ} (f : Cslib.BooleanFunction n) : QuantumChannel n 1 :=
  QuantumChannel.ofCPTP
    { toFun := fun ρ =>
        ∑ x : Fin n → Bool,
          ρ x x • Matrix.single (fun _ : Fin 1 => f x) (fun _ : Fin 1 => f x) (1 : ℂ)
      map_add' := fun A B => by
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
    (by
      intro κ _ _ ρ hρ
      have heq : tensorIdApply κ
          { toFun := fun σ =>
              ∑ x : Fin n → Bool,
                σ x x • Matrix.single (fun _ : Fin 1 => f x) (fun _ : Fin 1 => f x) (1 : ℂ)
            map_add' := fun A B => by
              simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun c A => by
              simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
                RingHom.id_apply] } ρ =
          ∑ x : Fin n → Bool,
            (ρ.submatrix (fun k => (k, x)) (fun k => (k, x))) ⊗ₖ
              Matrix.single (fun _ : Fin 1 => f x) (fun _ : Fin 1 => f x) (1 : ℂ) := by
        ext p q
        simp [tensorIdApply_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
          Matrix.single_apply]
      rw [heq]
      refine Matrix.posSemidef_sum _ fun x _ => (hρ.submatrix _).kronecker ?_
      have h1 : Matrix.single (fun _ : Fin 1 => f x) (fun _ : Fin 1 => f x) (1 : ℂ) =
          Matrix.vecMulVec (fun b => if b = fun _ => f x then 1 else 0)
            (star fun b => if b = fun _ => f x then 1 else 0) := by
        ext b c
        simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply]
        by_cases hb : b = fun _ => f x <;> by_cases hc : c = fun _ => f x <;>
          simp [hb, hc, eq_comm]
      rw [h1]
      exact Matrix.posSemidef_vecMulVec_self_star _)
    (fun ρ => by
      change (∑ x : Fin n → Bool,
        ρ x x • Matrix.single (fun _ : Fin 1 => f x) (fun _ : Fin 1 => f x) (1 : ℂ)).trace =
        ρ.trace
      rw [Matrix.trace_sum]
      simp only [Matrix.trace_smul, trace_single_eq, ↓reduceIte, smul_eq_mul, mul_one]
      rfl)

theorem boolChannel_apply {n : ℕ} (f : Cslib.BooleanFunction n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    boolChannel f ρ =
      ∑ x : Fin n → Bool,
        ρ x x • Matrix.single (fun _ : Fin 1 => f x) (fun _ : Fin 1 => f x) (1 : ℂ) := by
  unfold boolChannel
  exact QuantumChannel.ofCPTP_apply _ _ _ ρ

/-- Uniform-input agreement probability `Pr_{x ∈ {0,1}^n}[Q_E(x) = f(x)]` when measuring
`E(|x⟩⟨x|)` in the computational basis. -/
noncomputable def channelCorrectProb {n : ℕ} (E : QuantumChannel n 1)
    (f : Cslib.BooleanFunction n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ *
    ∑ x : Fin n → Bool, (E (Matrix.single x x 1) (fun _ => f x) (fun _ => f x)).re

/-- Uniform-input error probability `E_x[w_x] = 1 - Pr_x[Q_E(x) = f(x)]`. -/
noncomputable def channelErrorProb {n : ℕ} (E : QuantumChannel n 1)
    (f : Cslib.BooleanFunction n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ *
    ∑ x : Fin n → Bool, (E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re

theorem channelErrorProb_eq {n : ℕ} (E : QuantumChannel n 1) (f : Cslib.BooleanFunction n) :
    channelErrorProb E f =
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → Bool, (E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re := by
  rfl

private theorem channel_trace_bool {n : ℕ} (E : QuantumChannel n 1) (x : Fin n → Bool) (c : Bool) :
    (E (Matrix.single x x 1) (fun _ => c) (fun _ => c)).re +
      (E (Matrix.single x x 1) (fun _ => !c) (fun _ => !c)).re = 1 := by
  have h := E.trace_preserving (Matrix.single x x 1)
  rw [trace_single_eq, ite_eq_left rfl] at h
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => c, fun _ => !c} := by
    ext b; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hc : c <;> cases hb : b 0 <;> [left; right; right; left] <;>
      (ext i; fin_cases i; simp [hb])
  have hne : (fun _ : Fin 1 => c) ≠ (fun _ => !c) := fun heq => by
    have := congrFun heq 0; cases hc : c <;> simp [hc] at this
  have h2 : (E (Matrix.single x x 1)).trace =
      E (Matrix.single x x 1) (fun _ => c) (fun _ => c) +
      E (Matrix.single x x 1) (fun _ => !c) (fun _ => !c) := by
    simp only [Matrix.trace, Matrix.diag_apply, huniv, Finset.sum_pair hne]
  rw [h2] at h; simpa using congrArg Complex.re h

theorem channelCorrectProb_add_errorProb {n : ℕ} (E : QuantumChannel n 1)
    (f : Cslib.BooleanFunction n) :
    channelCorrectProb E f + channelErrorProb E f = 1 := by
  simp only [channelCorrectProb, channelErrorProb, ← mul_add, ← Finset.sum_add_distrib]
  simp_rw [channel_trace_bool E _ (f _)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity)]

/-- Single-qubit Pauli `Z` operator on `Fin 1`. -/
def pauliZ1 : PauliString 1 := fun _ => .Z

/-- Single-qubit Pauli `I` operator on `Fin 1`. -/
def pauliI1 : PauliString 1 := fun _ => .I

private theorem pauliZ1_degree : pauliZ1.degree = 1 := by
  rw [PauliString.degree_eq_card_supp]
  have hsupp : pauliZ1.supp = Finset.univ := by
    ext i; fin_cases i; rw [PauliString.mem_supp_iff]; simp [pauliZ1]
  rw [hsupp, Finset.card_univ, Fintype.card_fin]

private theorem zSubset_supp {n : ℕ} (S : Finset (Fin n)) :
    (PauliString.zSubset S).supp = S := by
  have hsub : S ⊆ (PauliString.zSubset S).supp := by
    intro i hi
    rw [PauliString.mem_supp_iff]
    intro hI
    let x : Fin n → Bool := fun j => decide (j = i)
    have hmat := PauliString.zSubset_toMatrix_apply S x x
    rw [ite_eq_left rfl, Cslib.BitString.chi_eq_prod_univ] at hmat
    have hprod_chi : (∏ j : Fin n, (if j ∈ S then (-1 : ℝ) ^ (x j).toNat else 1)) = -1 := by
      rw [Finset.prod_eq_single i]
      · simp [x, hi]
      · intro j _ hj; simp [x, hj]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hprod_chi] at hmat
    have h0 := PauliString.zSubset_toMatrix_apply S (fun _ => false) (fun _ => false)
    rw [ite_eq_left rfl, Cslib.BitString.chi_eq_prod_univ] at h0
    have h0' : (∏ j : Fin n, (if j ∈ S then (-1 : ℝ) ^ (false : Bool).toNat else 1)) = 1 := by
      simp
    rw [h0', Complex.ofReal_one, PauliString.toMatrix_apply] at h0
    have hall : ∀ j : Fin n, (PauliString.zSubset S j).toMatrix false false = 1 := by
      intro j
      have hj_ne0 : (PauliString.zSubset S j).toMatrix false false ≠ 0 := fun hzero => by
        have := Finset.prod_eq_zero (f := fun k => (PauliString.zSubset S k).toMatrix false false)
          (Finset.mem_univ j) hzero
        rw [this] at h0; norm_num at h0
      cases hp : PauliString.zSubset S j
      · simp [SinglePauli.toMatrix_I]
      · rw [hp, SinglePauli.toMatrix_X, Cslib.Quantum.pauliX_apply] at hj_ne0
        simp at hj_ne0
      · exfalso; rw [hp] at hj_ne0; apply hj_ne0
        have hY := congrFun (congrFun (SinglePauli.transpose_toMatrix .Y) false) false
        simp only [SinglePauli.toMatrix_Y, Matrix.transpose_apply, Matrix.smul_apply,
          smul_eq_mul, ↓reduceIte, neg_mul, one_mul] at hY ⊢
        exact (mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hY)).resolve_left
          (by norm_num)
      · simp [SinglePauli.toMatrix_Z, Cslib.Quantum.pauliZ_apply]
    rw [PauliString.toMatrix_apply] at hmat
    have hprod_mat : (∏ j : Fin n, (PauliString.zSubset S j).toMatrix (x j) (x j)) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [x, hI]
      · simp [x, hj, hall j]
    rw [hprod_mat] at hmat
    norm_num at hmat
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [← PauliString.degree_eq_card_supp, PauliString.degree_zSubset])).symm

private theorem zSubset_injective {n : ℕ} :
    Function.Injective (PauliString.zSubset (n := n)) := by
  intro S T h
  rw [← zSubset_supp S, ← zSubset_supp T, h]

private theorem channel_single_posSemidef {n : ℕ} (E : QuantumChannel n 1) (x : Fin n → Bool) :
    (E (Matrix.single x x 1)).PosSemidef := by
  have hCP := E.isCompletelyPositive PUnit (Matrix.single ((), x) ((), x) 1)
    (by
      have : Matrix.single ((), x) ((), x) (1 : ℂ) =
          Matrix.vecMulVec (fun p : PUnit × _ => if p = ((), x) then 1 else 0)
            (star fun p => if p = ((), x) then 1 else 0) := by
        ext p q; simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply]
        by_cases hp : p = ((), x) <;> by_cases hq : q = ((), x) <;> simp [hp, hq, eq_comm]
      rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _)
  have hsub := hCP.submatrix (fun b : Fin 1 → Bool => ((), b))
  have hsub_eq : (tensorIdApply PUnit E.toLinearMap
      (Matrix.single ((), x) ((), x) 1)).submatrix
      (fun b => ((), b)) (fun b => ((), b)) = E (Matrix.single x x 1) := by
    ext u v
    rw [Matrix.submatrix_apply, tensorIdApply_apply]
    refine congrFun (congrFun (congrArg E.toLinearMap ?_) u) v
    ext p q; simp [Matrix.single_apply]
  exact hsub_eq ▸ hsub

/-- **Proposition 22 (`prop:fourier-to-pauli`)**: the Choi representation of `E_f` has exact Pauli
expansion `Φ_{E_f} = ½ (I^{⊗(n+1)} + ∑_{S ⊆ [n]} f̂(S) (Z_S ⊗ Z))`. -/
theorem choiRep_boolChannel_eq_pauli {n : ℕ} (f : Cslib.BooleanFunction n) :
    choiRep (boolChannel f) =
      ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) +
        ∑ S : Finset (Fin n),
          (Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S : ℂ) •
            (pauliConcat (PauliString.zSubset S) pauliZ1).toMatrix) := by
  ext z w
  set x := (finAddEquiv n 1 z).1
  set b := (finAddEquiv n 1 z).2
  set x' := (finAddEquiv n 1 w).1
  set b' := (finAddEquiv n 1 w).2
  have hLHS : choiRep (boolChannel f) z w =
      if x = x' ∧ b = (fun _ => f x) ∧ b' = (fun _ => f x) then 1 else 0 := by
    rw [choiRep_apply, boolChannel_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      x, b, x', b']
    by_cases hxx' : (finAddEquiv n 1 z).1 = (finAddEquiv n 1 w).1
    · rw [Finset.sum_eq_single (finAddEquiv n 1 z).1
        (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp only [hxx', ↓reduceIte, one_mul, true_and, eq_comm]
    · simp only [hxx', false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y = (finAddEquiv n 1 z).1
      · subst hy; simp [Ne.symm hxx']
      · simp [Ne.symm hy]
  rw [hLHS]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.one_apply, ← qubitKron_pauliString, qubitKron_apply, PauliString.zSubset_toMatrix_apply,
    x, b, x', b']
  by_cases hxx' : (finAddEquiv n 1 z).1 = (finAddEquiv n 1 w).1
  · have hbb' : (z = w) ↔ ((finAddEquiv n 1 z).2 = (finAddEquiv n 1 w).2) := by
      constructor
      · rintro rfl; rfl
      · intro h; apply (finAddEquiv n 1).injective; exact Prod.ext hxx' h
    simp only [hxx', hbb', true_and, ↓reduceIte, PauliString.toMatrix_apply, pauliZ1,
      SinglePauli.toMatrix_Z, Cslib.Quantum.pauliZ_apply, Fin.prod_univ_one]
    have hsum : (∑ S : Finset (Fin n),
        (Cslib.BitString.fourierCoeff (fun y => Cslib.BitString.signVal (f y)) S : ℂ) *
          ((Cslib.BitString.chi ℝ S (finAddEquiv n 1 w).1 : ℂ) *
            if (finAddEquiv n 1 z).2 0 = (finAddEquiv n 1 w).2 0 then
              (if (finAddEquiv n 1 z).2 0 then -1 else 1) else 0)) =
        (Cslib.BitString.signVal (f (finAddEquiv n 1 w).1) : ℂ) *
          (if (finAddEquiv n 1 z).2 0 = (finAddEquiv n 1 w).2 0 then
            (if (finAddEquiv n 1 z).2 0 then -1 else 1) else 0) := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      have hF := Cslib.BitString.sum_fourierCoeff_mul_chi
        (fun y => Cslib.BitString.signVal (f y)) (finAddEquiv n 1 w).1
      exact_mod_cast hF
    rw [hsum]
    have hb_eq : ((finAddEquiv n 1 z).2 = (finAddEquiv n 1 w).2) ↔
        ((finAddEquiv n 1 z).2 0 = (finAddEquiv n 1 w).2 0) :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
    have hbf1 : ((finAddEquiv n 1 z).2 = fun _ => f (finAddEquiv n 1 w).1) ↔
        ((finAddEquiv n 1 z).2 0 = f (finAddEquiv n 1 w).1) :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
    have hbf2 : ((finAddEquiv n 1 w).2 = fun _ => f (finAddEquiv n 1 w).1) ↔
        ((finAddEquiv n 1 w).2 0 = f (finAddEquiv n 1 w).1) :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
    simp only [hb_eq, hbf1, hbf2]
    cases hb0 : (finAddEquiv n 1 z).2 0 <;> cases hb'0 : (finAddEquiv n 1 w).2 0 <;>
      cases hfx : f (finAddEquiv n 1 w).1 <;>
      simp [Cslib.BitString.signVal] <;> norm_num
  · have hzw : z ≠ w := fun h => hxx' (congrArg (fun u => (finAddEquiv n 1 u).1) h)
    simp [hxx', hzw]

/-- Exact Pauli coefficients of `Φ_{E_f}` from Proposition 22 (`prop:fourier-to-pauli`). -/
theorem pauliCoeff_boolChannel {n : ℕ} (f : Cslib.BooleanFunction n) (P : PauliString (n + 1)) :
    pauliCoeff (choiRep (boolChannel f)) P =
      if P = fun _ => .I then (2 : ℂ)⁻¹
      else if (pauliAddEquiv n 1 P).2 = pauliZ1 ∧
          ∃ S : Finset (Fin n), (pauliAddEquiv n 1 P).1 = PauliString.zSubset S then
        (2 : ℂ)⁻¹ *
          (Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x))
            ((pauliAddEquiv n 1 P).1.supp) : ℂ)
      else 0 := by
  rw [choiRep_boolChannel_eq_pauli, pauliCoeff_smul, pauliCoeff_add, pauliCoeff_sum]
  have h1 : pauliCoeff (1 : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) P =
      if P = fun _ => .I then 1 else 0 := by
    rw [← PauliString.toMatrix_one_eq, pauliCoeff_pauliString]
  rw [h1]
  simp_rw [pauliCoeff_smul, pauliCoeff_pauliString]
  have hneI : ∀ S : Finset (Fin n),
      (fun _ : Fin (n + 1) => SinglePauli.I) ≠ pauliConcat (PauliString.zSubset S) pauliZ1 := by
    intro S heq
    have hdeg := congrArg PauliString.degree heq
    rw [pauliConcat_degree, pauliZ1_degree, PauliString.degree_eq_card_supp] at hdeg
    have h0 : PauliString.supp (fun _ : Fin (n + 1) => SinglePauli.I) = ∅ := by
      ext i; rw [PauliString.mem_supp_iff]; simp
    rw [h0, Finset.card_empty] at hdeg
    omega
  by_cases hPI : P = fun _ => .I
  · subst hPI
    simp [hneI]
  · simp only [hPI, ↓reduceIte, zero_add]
    by_cases hcond : (pauliAddEquiv n 1 P).2 = pauliZ1 ∧
        ∃ S : Finset (Fin n), (pauliAddEquiv n 1 P).1 = PauliString.zSubset S
    · rw [ite_eq_left hcond]
      obtain ⟨hZ, S, hS⟩ := hcond
      have hPeq : P = pauliConcat (PauliString.zSubset S) pauliZ1 := by
        rw [← pauliAddEquiv_symm_apply, ← hS, ← hZ, Equiv.symm_apply_apply]
      have hsupp : (pauliAddEquiv n 1 P).1.supp = S := by
        rw [hS, zSubset_supp]
      rw [hsupp, Finset.sum_eq_single S
        (fun T _ hT => by
          have hne : P ≠ pauliConcat (PauliString.zSubset T) pauliZ1 := by
            rw [hPeq]; intro heq
            have h1 := congrArg (pauliAddEquiv n 1) heq
            simp only [← pauliAddEquiv_symm_apply, Equiv.apply_symm_apply, Prod.mk.injEq] at h1
            exact hT (zSubset_injective h1.1).symm
          simp [hne])
        (by simp)]
      simp [hPeq]
    · rw [ite_eq_right hcond]
      have hzero : ∀ S : Finset (Fin n),
          P ≠ pauliConcat (PauliString.zSubset S) pauliZ1 := by
        intro S heq
        apply hcond
        have h1 := congrArg (pauliAddEquiv n 1) heq
        simp only [← pauliAddEquiv_symm_apply, Equiv.apply_symm_apply] at h1
        exact ⟨congrArg Prod.snd h1, S, congrArg Prod.fst h1⟩
      simp [hzero]

/-- **Corollary of Proposition 22**: for every `k ≥ 1`,
`W^{>k}[Φ_{E_f}] = ¼ W^{>k-1}[f]`. -/
theorem pauliWeightGt_boolChannel_eq {n k : ℕ} (hk : 1 ≤ k) (f : Cslib.BooleanFunction n) :
    pauliWeightGt k (choiRep (boolChannel f)) = (4 : ℝ)⁻¹ * boolFourierWeightGt (k - 1) f := by
  rw [pauliWeightGt_eq_sum, boolFourierWeightGt]
  let emb : Finset (Fin n) ↪ PauliString (n + 1) :=
    ⟨fun S => pauliConcat (PauliString.zSubset S) pauliZ1, fun S T h => by
      have h1 := congrArg (pauliAddEquiv n 1) h
      simp only [← pauliAddEquiv_symm_apply, Equiv.apply_symm_apply, Prod.mk.injEq] at h1
      exact zSubset_injective h1.1⟩
  have hsub : (Finset.univ.filter fun S : Finset (Fin n) => k - 1 < S.card).map emb ⊆
      Finset.univ.filter fun P : PauliString (n + 1) => k < P.degree := by
    intro P hP
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    obtain ⟨S, hS, rfl⟩ := hP
    change k < (pauliConcat (PauliString.zSubset S) pauliZ1).degree
    rw [pauliConcat_degree, PauliString.degree_zSubset, pauliZ1_degree]
    omega
  rw [← Finset.sum_subset hsub (fun P hP hnot => by
    have hdeg : k < P.degree := (Finset.mem_filter.mp hP).2
    have hPI : P ≠ fun _ => .I := by
      intro h; subst h
      have h0 : PauliString.degree (fun _ : Fin (n + 1) => SinglePauli.I) = 0 := by
        rw [PauliString.degree_eq_card_supp]
        have : PauliString.supp (fun _ : Fin (n + 1) => SinglePauli.I) = ∅ := by
          ext i; rw [PauliString.mem_supp_iff]; simp
        rw [this, Finset.card_empty]
      omega
    rw [pauliCoeff_boolChannel, ite_eq_right hPI]
    split_ifs with hcond
    · exfalso; apply hnot
      obtain ⟨hZ, S, hS⟩ := hcond
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨S, ?_, ?_⟩
      · have hdegP : P.degree = S.card + 1 := by
          have h1 : P = pauliConcat (PauliString.zSubset S) pauliZ1 := by
            rw [← pauliAddEquiv_symm_apply, ← hS, ← hZ, Equiv.symm_apply_apply]
          rw [h1, pauliConcat_degree, PauliString.degree_zSubset, pauliZ1_degree]
        omega
      · change pauliConcat (PauliString.zSubset S) pauliZ1 = P
        rw [← pauliAddEquiv_symm_apply, ← hS, ← hZ, Equiv.symm_apply_apply]
    · simp)]
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hne : emb S ≠ fun _ => .I := by
    intro heq
    have hdeg := congrArg PauliString.degree heq
    change (pauliConcat (PauliString.zSubset S) pauliZ1).degree = _ at hdeg
    rw [pauliConcat_degree, pauliZ1_degree, PauliString.degree_eq_card_supp,
      PauliString.degree_eq_card_supp] at hdeg
    have h0 : PauliString.supp (fun _ : Fin (n + 1) => SinglePauli.I) = ∅ := by
      ext i; rw [PauliString.mem_supp_iff]; simp
    rw [h0, Finset.card_empty] at hdeg
    omega
  have hcond : (pauliAddEquiv n 1 (emb S)).2 = pauliZ1 ∧
      ∃ T : Finset (Fin n), (pauliAddEquiv n 1 (emb S)).1 = PauliString.zSubset T := by
    simp [emb, ← pauliAddEquiv_symm_apply]
  have hsupp : (pauliAddEquiv n 1 (emb S)).1.supp = S := by
    change (pauliAddEquiv n 1 (pauliConcat (PauliString.zSubset S) pauliZ1)).1.supp = S
    rw [← pauliAddEquiv_symm_apply, Equiv.apply_symm_apply, zSubset_supp]
  rw [pauliCoeff_boolChannel, ite_eq_right hne, ite_eq_left hcond, hsupp, norm_mul, norm_inv,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
  norm_num

/-! ### Proposition 23: Counterexample and sharp repairs -/

/-- The `3`-bit AND Boolean function `AND₃(x) = x₀ ∧ x₁ ∧ x₂`. -/
def and3 : Cslib.BooleanFunction 3 := fun x => x 0 && x 1 && x 2

/-- Constant-zero `n`-to-`1`-qubit channel `E(ρ) = Tr(ρ) |0⟩⟨0|`. -/
noncomputable def constZeroChannel (n : ℕ) : QuantumChannel n 1 :=
  QuantumChannel.ofCPTP
    { toFun := fun ρ => ρ.trace • cleanState 1
      map_add' := fun A B => by simp [Matrix.trace_add, add_smul]
      map_smul' := fun c A => by simp [Matrix.trace_smul, mul_smul] }
    (by
      intro κ _ _ ρ hρ
      have heq : tensorIdApply κ
          { toFun := fun σ => σ.trace • cleanState 1
            map_add' := fun A B => by simp [Matrix.trace_add, add_smul]
            map_smul' := fun c A => by simp [Matrix.trace_smul, mul_smul] } ρ =
          Cslib.Quantum.partialTraceRight ρ ⊗ₖ cleanState 1 := by
        ext p q
        simp [tensorIdApply_apply, Cslib.Quantum.partialTraceRight_apply, Matrix.trace,
          Matrix.diag_apply, Finset.sum_mul]
      rw [heq]
      exact (Cslib.Quantum.posSemidef_partialTraceRight hρ).kronecker
        (isDensityMatrix_cleanState 1).posSemidef)
    (fun ρ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_smul,
        (isDensityMatrix_cleanState 1).trace_eq_one, smul_eq_mul, mul_one])

theorem constZeroChannel_apply {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    constZeroChannel n ρ = ρ.trace • cleanState 1 := by
  unfold constZeroChannel
  exact QuantumChannel.ofCPTP_apply _ _ _ ρ

/-- **Formalization note counterexample (`prop:bool-correlation-from-pauli-conc`)**:
the literal bound `Pr_x[Q_E(x) = f(x)] ≤ 1 - ½ √W^{>k-1}[f] + √W^{>k}[Φ_E]` fails for
`n = 3`, `f = AND₃`, `k = 2`, and `E = constZeroChannel 3` (`7/8 > 3/4`). -/
theorem bool_correlation_from_pauli_conc_counterexample :
    1 - (2 : ℝ)⁻¹ * Real.sqrt (boolFourierWeightGt 1 and3) +
        Real.sqrt (pauliWeightGt 2 (choiRep (constZeroChannel 3))) <
      channelCorrectProb (constZeroChannel 3) and3 := by
  -- Step 1: `channelCorrectProb (constZeroChannel 3) and3 = 7 / 8`.
  have hprob : channelCorrectProb (constZeroChannel 3) and3 = 7 / 8 := by
    simp only [channelCorrectProb, constZeroChannel_apply, trace_single_eq, ↓reduceIte, one_smul,
      cleanState_eq, Matrix.single_apply, and3]
    have hcount : (∑ x : Fin 3 → Bool,
        (if (fun _ : Fin 1 => false) = (fun _ => x 0 && x 1 && x 2) ∧
            (fun _ : Fin 1 => false) = (fun _ => x 0 && x 1 && x 2) then (1 : ℂ) else 0).re) =
              7 := by
      have h7 : #{x : Fin 3 → Bool | (x 0 && x 1 && x 2) = false} = 7 := by decide
      have hterm (x : Fin 3 → Bool) :
          (if (fun _ : Fin 1 => false) = (fun _ => x 0 && x 1 && x 2) ∧
              (fun _ : Fin 1 => false) = (fun _ => x 0 && x 1 && x 2) then (1 : ℂ) else 0).re =
          if (x 0 && x 1 && x 2) = false then 1 else 0 := by
        by_cases hx : (x 0 && x 1 && x 2) = false <;> simp [hx, funext_iff]
      simp_rw [hterm]
      rw [Finset.sum_boole, h7]
      norm_num
    rw [hcount]
    norm_num
  -- Step 2: `boolFourierWeightGt 1 and3 = 1 / 4`.
  have hwt_f : boolFourierWeightGt 1 and3 = 1 / 4 := by
    have hcoeff : ∀ S : Finset (Fin 3), 1 < S.card →
        Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (and3 x)) S ^ 2 =
          1 / 16 := by
      intro S hS
      have hfun : (fun x : Fin 3 → Bool => Cslib.BitString.signVal (and3 x)) =
          fun x => Cslib.BitString.signVal (decide (x = fun _ => true)) := by
        funext x
        have : and3 x = decide (x = fun _ => true) := by
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          simp only [and3, Bool.and_eq_true]
          constructor
          · rintro ⟨⟨h0, h1⟩, h2⟩; ext i; fin_cases i <;> assumption
          · intro h; simp [h]
        rw [this]
      rw [hfun, Cslib.BitString.fourierCoeff_signVal_decide_eq]
      have hne : S ≠ ∅ := Finset.Nonempty.ne_empty (Finset.card_pos.mp (by omega))
      rw [ite_eq_right hne, zero_sub, neg_sq, mul_pow, div_pow, Cslib.BitString.chi_const_true,
        Fintype.card_fin]
      have hsq1 : ((-1 : ℝ) ^ S.card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsq1]; norm_num
    rw [boolFourierWeightGt, Finset.sum_congr rfl fun S hS => hcoeff S (Finset.mem_filter.mp hS).2,
      Finset.sum_const, nsmul_eq_mul]
    have hcard : #{S : Finset (Fin 3) | 1 < S.card} = 4 := by decide
    rw [hcard]; norm_num
  -- Step 3: `pauliWeightGt 2 (choiRep (constZeroChannel 3)) = 0`.
  have hwt_E : pauliWeightGt 2 (choiRep (constZeroChannel 3)) = 0 := by
    have hchoi : choiRep (constZeroChannel 3) =
        qubitKron (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (cleanState 1) := by
      ext z w
      rw [choiRep_apply, constZeroChannel_apply, qubitKron_apply, trace_single_eq, Matrix.one_apply]
      simp [Matrix.smul_apply]
    rw [hchoi, pauliWeightGt_eq_sum]
    refine Finset.sum_eq_zero fun P hP => ?_
    have hdeg : 2 < P.degree := (Finset.mem_filter.mp hP).2
    have hzero : pauliCoeff (qubitKron (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
        (cleanState 1)) P = 0 := by
      have hPeq := ((pauliAddEquiv 3 1).symm_apply_apply P).symm
      rw [pauliAddEquiv_symm_apply] at hPeq
      rw [hPeq, pauliCoeff_qubitKron]
      have hdegP : P.degree = (pauliAddEquiv 3 1 P).1.degree + (pauliAddEquiv 3 1 P).2.degree := by
        simpa [pauliConcat_degree] using congrArg PauliString.degree hPeq
      have hdeg2 : (pauliAddEquiv 3 1 P).2.degree ≤ 1 := by
        rw [PauliString.degree_eq_card_supp]
        have := ((pauliAddEquiv 3 1 P).2.supp).card_le_univ; simpa using this
      have hneI : (pauliAddEquiv 3 1 P).1 ≠ fun _ => .I := by
        intro heq
        have : (pauliAddEquiv 3 1 P).1.degree = 0 := by
          rw [heq, PauliString.degree_eq_card_supp]
          have : PauliString.supp (fun _ : Fin 3 => SinglePauli.I) = ∅ := by
            ext i; rw [PauliString.mem_supp_iff]; simp
          rw [this, Finset.card_empty]
        omega
      rw [← PauliString.toMatrix_one_eq, pauliCoeff_pauliString, ite_eq_right hneI, zero_mul]
    simp [hzero]
  rw [hprob, hwt_f, hwt_E, Real.sqrt_zero, add_zero]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- **Proposition 23 — proof-faithful squared repair** (`sections/parity-lb.tex:80-85`):
for every `n`-to-`1`-qubit channel `E`, Boolean function `f`, and `k ≥ 1`,
`Pr_x[Q_E(x) = f(x)] ≤ 1 - (max(0, ½ √W^{>k-1}[f] - √W^{>k}[Φ_E]))²`. -/
theorem bool_correlation_from_pauli_conc_sq {n k : ℕ} (hk : 1 ≤ k) (E : QuantumChannel n 1)
    (f : Cslib.BooleanFunction n) :
    channelCorrectProb E f ≤
      1 - (max 0 ((2 : ℝ)⁻¹ * Real.sqrt (boolFourierWeightGt (k - 1) f) -
        Real.sqrt (pauliWeightGt k (choiRep E)))) ^ 2 := by
  have hsum := channelCorrectProb_add_errorProb E f
  suffices h : (max 0 ((2 : ℝ)⁻¹ * Real.sqrt (boolFourierWeightGt (k - 1) f) -
      Real.sqrt (pauliWeightGt k (choiRep E)))) ^ 2 ≤ channelErrorProb E f by linarith
  have hw_bound : ((2 : ℝ) ^ (n + 1))⁻¹ *
      frobeniusNormSq (measChannel (n + 1) (choiRep E) - choiRep (boolChannel f)) ≤
      channelErrorProb E f := by
    have hdiag : frobeniusNormSq (measChannel (n + 1) (choiRep E) - choiRep (boolChannel f)) =
        2 * ∑ x : Fin n → Bool,
          ((E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re) ^ 2 := by
      have hM_diag : ∀ z w, z ≠ w →
          (measChannel (n + 1) (choiRep E) - choiRep (boolChannel f)) z w = 0 := by
        intro z w hne
        simp only [Matrix.sub_apply, measChannel_apply, ite_eq_right hne, zero_sub, neg_eq_zero]
        rw [choiRep_apply, boolChannel_apply]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : (finAddEquiv n 1 z).1 = x ∧ (finAddEquiv n 1 w).1 = x
        · have h2 : (finAddEquiv n 1 z).2 ≠ (finAddEquiv n 1 w).2 := fun hb =>
            hne ((finAddEquiv n 1).injective (Prod.ext (h1.1.trans h1.2.symm) hb))
          by_cases hz : (fun _ : Fin 1 => f x) = (finAddEquiv n 1 z).2
          · have hw : (fun _ : Fin 1 => f x) ≠ (finAddEquiv n 1 w).2 :=
              fun h => h2 (hz.symm.trans h)
            simp [hw]
          · simp [hz]
        · simp [h1]
      rw [frobeniusNormSq_eq_sum]
      have hrow (z : Fin (n + 1) → Bool) :
          ∑ w : Fin (n + 1) → Bool,
            ‖(measChannel (n + 1) (choiRep E) - choiRep (boolChannel f)) z w‖ ^ 2 =
          ‖(measChannel (n + 1) (choiRep E) - choiRep (boolChannel f)) z z‖ ^ 2 :=
        Finset.sum_eq_single z (fun w _ hw => by rw [hM_diag z w (Ne.symm hw), norm_zero, sq,
          zero_mul])
          (by simp)
      simp_rw [hrow]
      rw [← (finAddEquiv n 1).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => f x, fun _ => !f x} := by
        ext b; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hfx : f x <;> cases hb : b 0 <;>
          [left; right; right; left] <;> (ext i; fin_cases i; simp [hb])
      have hne : (fun _ : Fin 1 => f x) ≠ (fun _ => !f x) := fun heq => by
        have := congrFun heq 0; cases hfx : f x <;> simp [hfx] at this
      rw [huniv, Finset.sum_pair hne]
      have hreal (b : Fin 1 → Bool) :
          E (Matrix.single x x 1) b b = ((E (Matrix.single x x 1) b b).re : ℂ) := by
        have hH := (channel_single_posSemidef E x).isHermitian
        have hstar : star (E (Matrix.single x x 1) b b) = E (Matrix.single x x 1) b b := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH b) b
        exact (Complex.conj_eq_iff_re.mp hstar).symm
      have htr := channel_trace_bool E x (f x)
      have hE1 : (measChannel (n + 1) (choiRep E) - choiRep (boolChannel f))
          ((finAddEquiv n 1).symm (x, fun _ => f x))
          ((finAddEquiv n 1).symm (x, fun _ => f x)) =
          -((E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re : ℂ) := by
        simp only [Matrix.sub_apply, measChannel_apply, ↓reduceIte, choiRep_apply,
          Equiv.apply_symm_apply]
        have hbf : boolChannel f (Matrix.single x x 1) (fun _ => f x) (fun _ => f x) = 1 := by
          rw [boolChannel_apply, Matrix.sum_apply, Finset.sum_eq_single x
            (fun c _ hc => by simp [Matrix.single_apply, Ne.symm hc]) (by simp)]
          simp
        rw [hbf, hreal (fun _ => f x)]
        have : (E (Matrix.single x x 1) (fun _ => f x) (fun _ => f x)).re - 1 =
            -(E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re := by linarith
        exact_mod_cast this
      have hE2 : (measChannel (n + 1) (choiRep E) - choiRep (boolChannel f))
          ((finAddEquiv n 1).symm (x, fun _ => !f x))
          ((finAddEquiv n 1).symm (x, fun _ => !f x)) =
          ((E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re : ℂ) := by
        simp only [Matrix.sub_apply, measChannel_apply, ↓reduceIte, choiRep_apply,
          Equiv.apply_symm_apply]
        have hbf : boolChannel f (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x) = 0 := by
          rw [boolChannel_apply, Matrix.sum_apply, Finset.sum_eq_single x
            (fun c _ hc => by simp [Matrix.single_apply, Ne.symm hc]) (by simp)]
          simp [hne]
        rw [hbf, sub_zero]
        exact hreal (fun _ => !f x)
      rw [hE1, hE2, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    rw [hdiag, channelErrorProb, pow_succ, mul_inv]
    have hwx_le : ∀ x : Fin n → Bool,
        ((E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re) ^ 2 ≤
        (E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re := by
      intro x
      have hpsd := channel_single_posSemidef E x
      have hnn (b : Fin 1 → Bool) : 0 ≤ (E (Matrix.single x x 1) b b).re := by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
          (fun u => if u = b then 1 else 0)
        have hval : star (fun u => if u = b then (1 : ℂ) else 0) ⬝ᵥ
            (E (Matrix.single x x 1) *ᵥ (fun u => if u = b then 1 else 0)) =
            E (Matrix.single x x 1) b b := by simp [dotProduct, Matrix.mulVec]
        rw [hval] at h
        exact (Complex.le_def.mp h).1
      have htr := channel_trace_bool E x (f x)
      have h0 := hnn (fun _ => !f x)
      have h1 : (E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re ≤ 1 := by
        linarith [hnn (fun _ => f x)]
      nlinarith
    have hsum_le : ∑ x : Fin n → Bool,
        ((E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re) ^ 2 ≤
        ∑ x : Fin n → Bool, (E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re :=
      Finset.sum_le_sum fun x _ => hwx_le x
    calc ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ)⁻¹ * (2 * ∑ x : Fin n → Bool,
            ((E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re) ^ 2)
        = ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
            ((E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re) ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
            (E (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re := by gcongr
  have hwt_chain : (max 0 ((2 : ℝ)⁻¹ * Real.sqrt (boolFourierWeightGt (k - 1) f) -
      Real.sqrt (pauliWeightGt k (choiRep E)))) ^ 2 ≤
      ((2 : ℝ) ^ (n + 1))⁻¹ *
        frobeniusNormSq (measChannel (n + 1) (choiRep E) - choiRep (boolChannel f)) := by
    have h1 := pauliWeightGt_le_parseval k (measChannel (n +
      1) (choiRep E) - choiRep (boolChannel f))
    refine le_trans ?_ h1
    have hrev : Real.sqrt (pauliWeightGt k (choiRep (boolChannel f))) -
        Real.sqrt (pauliWeightGt k (measChannel (n + 1) (choiRep E))) ≤
        Real.sqrt (pauliWeightGt k (measChannel (n +
          1) (choiRep E) - choiRep (boolChannel f))) := by
      have hneg : pauliWeightGt k (choiRep (boolChannel f) - measChannel (n + 1) (choiRep E)) =
          pauliWeightGt k (measChannel (n + 1) (choiRep E) - choiRep (boolChannel f)) := by
        have : choiRep (boolChannel f) - measChannel (n + 1) (choiRep E) =
            (-1 : ℂ) • (measChannel (n + 1) (choiRep E) - choiRep (boolChannel f)) := by
          simp
        rw [this, pauliWeightGt_smul]; norm_num
      rw [← hneg]
      exact sqrt_pauliWeightGt_sub_ge k _ _
    have hmeas : Real.sqrt (pauliWeightGt k (measChannel (n + 1) (choiRep E))) ≤
        Real.sqrt (pauliWeightGt k (choiRep E)) :=
      Real.sqrt_le_sqrt (pauliWeightGt_measChannel_le k (choiRep E))
    have hbool : Real.sqrt (pauliWeightGt k (choiRep (boolChannel f))) =
        (2 : ℝ)⁻¹ * Real.sqrt (boolFourierWeightGt (k - 1) f) := by
      rw [pauliWeightGt_boolChannel_eq hk f, Real.sqrt_mul (by norm_num)]
      congr 1
      rw [show (4 : ℝ)⁻¹ = (2⁻¹ : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hmax : max 0 ((2 : ℝ)⁻¹ * Real.sqrt (boolFourierWeightGt (k - 1) f) -
        Real.sqrt (pauliWeightGt k (choiRep E))) ≤
        Real.sqrt (pauliWeightGt k (measChannel (n + 1) (choiRep E) - choiRep (boolChannel f))) :=
      max_le (Real.sqrt_nonneg _) (by linarith)
    have hsq := pow_le_pow_left₀ (le_max_left 0 _) hmax 2
    rwa [Real.sq_sqrt (pauliWeightGt_nonneg k _)] at hsq
  exact hwt_chain.trans hw_bound

/-- **Proposition 23 — sharp square-root Plancherel bound**:
for every `n`-to-`1`-qubit channel `E`, Boolean function `f`, and `k ≥ 1`,
`Pr_x[Q_E(x) = f(x)] ≤ ½ + ½ √(1 - W^{>k-1}[f]) + √W^{>k}[Φ_E]`. -/
theorem bool_correlation_from_pauli_conc_sqrt {n k : ℕ} (hk : 1 ≤ k) (E : QuantumChannel n 1)
    (f : Cslib.BooleanFunction n) :
    channelCorrectProb E f ≤
      (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * Real.sqrt (1 - boolFourierWeightGt (k - 1) f) +
        Real.sqrt (pauliWeightGt k (choiRep E)) := by
  let h : (Fin n → Bool) → ℝ := fun x =>
    (E (Matrix.single x x 1) (fun _ => false) (fun _ => false)).re -
    (E (Matrix.single x x 1) (fun _ => true) (fun _ => true)).re
  have hcorr : channelCorrectProb E f =
      (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * (𝔼 x : Fin n → Bool, Cslib.BitString.signVal (f x) * h x) := by
    simp only [channelCorrectProb, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul,
      ← mul_assoc]
    have htr (x : Fin n → Bool) :
        (E (Matrix.single x x 1) (fun _ => false) (fun _ => false)).re +
        (E (Matrix.single x x 1) (fun _ => true) (fun _ => true)).re = 1 :=
      channel_trace_bool E x false
    have hpt (x : Fin n → Bool) :
        (E (Matrix.single x x 1) (fun _ => f x) (fun _ => f x)).re =
        (2 : ℝ)⁻¹ * (1 + Cslib.BitString.signVal (f x) * h x) := by
      cases hfx : f x <;> simp only [h, Cslib.BitString.signVal_false,
        Cslib.BitString.signVal_true] <;> linarith [htr x]
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2n]
  have hcoeff (S : Finset (Fin n)) :
      Cslib.BitString.fourierCoeff h S =
        2 * (pauliCoeff (choiRep E) (pauliConcat (PauliString.zSubset S) pauliZ1)).re := by
    rw [Cslib.BitString.fourierCoeff_eq_sum, Fintype.card_fin,
      pauliCoeff_eq_trace, pow_succ, mul_inv]
    have htr : ((pauliConcat (PauliString.zSubset S) pauliZ1).toMatrix * choiRep E).trace =
        ∑ x : Fin n → Bool, (Cslib.BitString.chi ℝ S x : ℂ) *
          (E (Matrix.single x x 1) (fun _ => false) (fun _ => false) -
           E (Matrix.single x x 1) (fun _ => true) (fun _ => true)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← qubitKron_pauliString,
        qubitKron_apply, choiRep_apply]
      simp_rw [PauliString.zSubset_toMatrix_apply]
      simp only [PauliString.toMatrix_apply, pauliZ1, SinglePauli.toMatrix_Z,
        Cslib.Quantum.pauliZ_apply, Fin.prod_univ_one]
      rw [← (finAddEquiv n 1).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
        ext b; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hb : b 0 <;> [left; right] <;> (ext i; fin_cases i; simp [hb])
      have hne : (fun _ : Fin 1 => false) ≠ (fun _ => true) := fun heq => by
        have := congrFun heq 0; simp at this
      have hinner (b : Fin 1 → Bool) :
          ∑ w : Fin (n + 1) → Bool,
            ((if x = (finAddEquiv n 1 w).1 then (Cslib.BitString.chi ℝ S x : ℂ) else 0) *
              if b 0 = (finAddEquiv n 1 w).2 0 then (if b 0 then -1 else 1) else 0) *
            E (Matrix.single (finAddEquiv n 1 w).1 x 1) (finAddEquiv n 1 w).2 b =
          (Cslib.BitString.chi ℝ S x : ℂ) * (if b 0 then -1 else 1) *
            E (Matrix.single x x 1) b b := by
        rw [Finset.sum_eq_single ((finAddEquiv n 1).symm (x, b))
          (fun w _ hw => by
            by_cases h1 : x = (finAddEquiv n 1 w).1
            · have h2 : b 0 ≠ (finAddEquiv n 1 w).2 0 := by
                intro hb; apply hw; apply (finAddEquiv n 1).injective
                simp only [Equiv.apply_symm_apply]
                exact Prod.ext h1.symm (funext fun i => by fin_cases i; exact hb.symm)
              simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
            · simp [h1])
          (by simp)]
        simp [Equiv.apply_symm_apply]
      simp_rw [Equiv.apply_symm_apply, hinner]
      rw [huniv, Finset.sum_pair hne]
      simp [mul_sub]; ring
    rw [htr]
    have hre : (∑ x : Fin n → Bool, (Cslib.BitString.chi ℝ S x : ℂ) *
        (E (Matrix.single x x 1) (fun _ => false) (fun _ => false) -
         E (Matrix.single x x 1) (fun _ => true) (fun _ => true))).re =
        ∑ x : Fin n → Bool, h x * Cslib.BitString.chi ℝ S x := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => by simp [h, Complex.mul_re, mul_comm]
    have hmul : (((2 : ℂ) ^ n)⁻¹ * (2 : ℂ)⁻¹ *
        ∑ x : Fin n → Bool, (Cslib.BitString.chi ℝ S x : ℂ) *
          (E (Matrix.single x x 1) (fun _ => false) (fun _ => false) -
           E (Matrix.single x x 1) (fun _ => true) (fun _ => true))).re =
        ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ)⁻¹ * ∑ x : Fin n → Bool, h x * Cslib.BitString.chi ℝ S x := by
      rw [← hre]
      have hcast : (((2 : ℂ) ^ n)⁻¹ * (2 : ℂ)⁻¹) = ((((2 : ℝ) ^ n)⁻¹ * (2 : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
    rw [hmul, div_eq_inv_mul]; ring
  have hh_abs : ∀ x : Fin n → Bool, |h x| ≤ 1 := by
    intro x
    have hpsd := channel_single_posSemidef E x
    have hnn (b : Fin 1 → Bool) : 0 ≤ (E (Matrix.single x x 1) b b).re := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
        (fun u => if u = b then 1 else 0)
      have hval : star (fun u => if u = b then (1 : ℂ) else 0) ⬝ᵥ
          (E (Matrix.single x x 1) *ᵥ (fun u => if u = b then 1 else 0)) =
          E (Matrix.single x x 1) b b := by simp [dotProduct, Matrix.mulVec]
      rw [hval] at h
      exact (Complex.le_def.mp h).1
    have htr : (E (Matrix.single x x 1) (fun _ => false) (fun _ => false)).re +
        (E (Matrix.single x x 1) (fun _ => true) (fun _ => true)).re = 1 :=
      channel_trace_bool E x false
    rw [abs_le]
    have h0 := hnn (fun _ => false); have h1 := hnn (fun _ => true)
    constructor <;> dsimp [h] <;> linarith
  rw [hcorr, Cslib.BitString.expect_mul_eq_sum_fourierCoeff_mul]
  set sLo := Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ k - 1
  set sHi := Finset.univ.filter fun S : Finset (Fin n) => k - 1 < S.card
  have hsplit : ∑ S : Finset (Fin n),
      Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S *
        Cslib.BitString.fourierCoeff h S =
      (∑ S ∈ sLo, Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S *
        Cslib.BitString.fourierCoeff h S) +
      (∑ S ∈ sHi, Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S *
        Cslib.BitString.fourierCoeff h S) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card ≤
      k - 1)]
    congr 2; ext S; simp [sHi]
  rw [hsplit]
  have hlo : ∑ S ∈ sLo,
      Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S *
        Cslib.BitString.fourierCoeff h S ≤ Real.sqrt (1 - boolFourierWeightGt (k - 1) f) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt sLo
      (fun S => |Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S|)
      (fun S => |Cslib.BitString.fourierCoeff h S|)
    have habs : ∑ S ∈ sLo,
        Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S *
          Cslib.BitString.fourierCoeff h S ≤
        ∑ S ∈ sLo,
          |Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S| *
            |Cslib.BitString.fourierCoeff h S| :=
      Finset.sum_le_sum fun S _ => by rw [← abs_mul]; exact le_abs_self _
    have hlo_f : ∑ S ∈ sLo,
        |Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S| ^ 2 =
        1 - boolFourierWeightGt (k - 1) f := by
      simp_rw [sq_abs]
      have htot := Cslib.BitString.sum_fourierCoeff_sq_signVal f
      have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin n) => S.card ≤ k - 1)
        (fun S => Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S ^ 2)
      have hnot : (Finset.univ.filter fun S : Finset (Fin n) => ¬S.card ≤ k - 1) = sHi := by
        ext S; simp [sHi]
      rw [hnot] at hsp
      change ∑ S ∈ sLo, _ = 1 - ∑ S ∈ sHi, _
      linarith
    have hlo_h : ∑ S ∈ sLo, |Cslib.BitString.fourierCoeff h S| ^ 2 ≤ 1 := by
      simp_rw [sq_abs]
      exact Cslib.BitString.sum_fourierCoeff_sq_le_one_of_abs_le_one hh_abs sLo
    calc ∑ S ∈ sLo, _ ≤ Real.sqrt (1 - boolFourierWeightGt (k - 1) f) * Real.sqrt 1 := by
            refine habs.trans (hcs.trans ?_)
            rw [hlo_f]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlo_h) (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 - boolFourierWeightGt (k - 1) f) := by simp
  have hhi : ∑ S ∈ sHi,
      Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S *
        Cslib.BitString.fourierCoeff h S ≤ 2 * Real.sqrt (pauliWeightGt k (choiRep E)) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt sHi
      (fun S => |Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S|)
      (fun S => |Cslib.BitString.fourierCoeff h S|)
    have habs : ∑ S ∈ sHi,
        Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S *
          Cslib.BitString.fourierCoeff h S ≤
        ∑ S ∈ sHi,
          |Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S| *
            |Cslib.BitString.fourierCoeff h S| :=
      Finset.sum_le_sum fun S _ => by rw [← abs_mul]; exact le_abs_self _
    have hhi_f : ∑ S ∈ sHi,
        |Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S| ^ 2 ≤ 1 := by
      simp_rw [sq_abs]
      exact Cslib.BitString.sum_fourierCoeff_sq_signVal_le_one f sHi
    have hhi_h : ∑ S ∈ sHi, |Cslib.BitString.fourierCoeff h S| ^ 2 ≤
        4 * pauliWeightGt k (choiRep E) := by
      let emb : Finset (Fin n) ↪ PauliString (n + 1) :=
        ⟨fun S => pauliConcat (PauliString.zSubset S) pauliZ1, fun S T h => by
          have h1 := congrArg (pauliAddEquiv n 1) h
          simp only [← pauliAddEquiv_symm_apply, Equiv.apply_symm_apply, Prod.mk.injEq] at h1
          exact zSubset_injective h1.1⟩
      have hsub : sHi.map emb ⊆ Finset.univ.filter fun P : PauliString (n + 1) => k < P.degree := by
        intro P hP
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, sHi] at hP ⊢
        obtain ⟨S, hS, rfl⟩ := hP
        change k < (pauliConcat (PauliString.zSubset S) pauliZ1).degree
        rw [pauliConcat_degree, PauliString.degree_zSubset, pauliZ1_degree]
        omega
      have hterm (S : Finset (Fin n)) :
          |Cslib.BitString.fourierCoeff h S| ^ 2 ≤ 4 * ‖pauliCoeff (choiRep E) (emb S)‖ ^ 2 := by
        rw [sq_abs, hcoeff S]
        have hre : ((pauliCoeff (choiRep E) (emb S)).re) ^ 2 ≤
            ‖pauliCoeff (choiRep E) (emb S)‖ ^ 2 := by
          have h1 := Complex.abs_re_le_norm (pauliCoeff (choiRep E) (emb S))
          nlinarith [sq_abs (pauliCoeff (choiRep E) (emb S)).re,
            abs_nonneg (pauliCoeff (choiRep E) (emb S)).re]
        change (2 * (pauliCoeff (choiRep E) (emb S)).re) ^ 2 ≤
          4 * ‖pauliCoeff (choiRep E) (emb S)‖ ^ 2
        nlinarith
      calc ∑ S ∈ sHi, |Cslib.BitString.fourierCoeff h S| ^ 2
          ≤ ∑ S ∈ sHi, 4 * ‖pauliCoeff (choiRep E) (emb S)‖ ^ 2 :=
            Finset.sum_le_sum fun S _ => hterm S
        _ = 4 * ∑ P ∈ sHi.map emb, ‖pauliCoeff (choiRep E) P‖ ^ 2 := by
            rw [Finset.sum_map, Finset.mul_sum]
        _ ≤ 4 * pauliWeightGt k (choiRep E) := by
            rw [pauliWeightGt_eq_sum]
            gcongr
    calc ∑ S ∈ sHi, _ ≤ Real.sqrt 1 * Real.sqrt (4 * pauliWeightGt k (choiRep E)) :=
            habs.trans (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hhi_f)
              (Real.sqrt_le_sqrt hhi_h) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      _ = 2 * Real.sqrt (pauliWeightGt k (choiRep E)) := by
            rw [Real.sqrt_one, one_mul, Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  linarith

/-- **Proposition 23 — sharp linear Plancherel repair**:
for every `n`-to-`1`-qubit channel `E`, Boolean function `f`, and `k ≥ 1`,
`Pr_x[Q_E(x) = f(x)] ≤ 1 - ¼ W^{>k-1}[f] + √W^{>k}[Φ_E]`. -/
theorem bool_correlation_from_pauli_conc_linear {n k : ℕ} (hk : 1 ≤ k) (E : QuantumChannel n 1)
    (f : Cslib.BooleanFunction n) :
    channelCorrectProb E f ≤
      1 - (4 : ℝ)⁻¹ * boolFourierWeightGt (k - 1) f +
        Real.sqrt (pauliWeightGt k (choiRep E)) := by
  have h := bool_correlation_from_pauli_conc_sqrt hk E f
  have hsqrt_le : Real.sqrt (1 - boolFourierWeightGt (k - 1) f) ≤
      1 - (2 : ℝ)⁻¹ * boolFourierWeightGt (k - 1) f := by
    have hw0 := boolFourierWeightGt_nonneg (k - 1) f
    have hw1 := boolFourierWeightGt_le_one (k - 1) f
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith), Real.sq_sqrt (by linarith)]
    nlinarith
  linarith

/-- **Pure-tail specialization of Proposition 23**: when `W^{>k-1}[f] = 1` (e.g., `Parity_n` at
`k = n`), `Pr_x[Q_E(x) = f(x)] ≤ ½ + √W^{>k}[Φ_E]`. -/
theorem bool_correlation_from_pauli_conc_pure_tail {n k : ℕ} (hk : 1 ≤ k) (E : QuantumChannel n 1)
    (f : Cslib.BooleanFunction n) (hpure : boolFourierWeightGt (k - 1) f = 1) :
    channelCorrectProb E f ≤ (2 : ℝ)⁻¹ + Real.sqrt (pauliWeightGt k (choiRep E)) := by
  have h := bool_correlation_from_pauli_conc_sqrt hk E f
  rw [hpure, sub_self, Real.sqrt_zero, mul_zero, add_zero] at h
  exact h

/-! ### High-degree Fourier tail lower bound for Majority -/

/-- Elementary central binomial lower bound: `((2m).choose m / 4^m)² ≥ 1 / (4m + 1)`. -/
theorem central_binom_sq_ge (m : ℕ) :
    ((4 * (m : ℝ) + 1)⁻¹) ≤ (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec : ((2 * (m + 1)).choose (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) := by
      have hnat : (2 * (m + 1)).choose (m + 1) * (m + 1) =
          (2 * m + 1) * (2 * m).choose m * 2 := by
        have hA := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
        have hB := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at hA
        rw [show 2 * m - m = m by omega] at hB
        have hfac : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have hm1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
        have hpos : 0 < m.factorial * (m + 1).factorial :=
          Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (m + 1))
        refine Nat.eq_of_mul_eq_mul_right hpos ?_
        calc (2 * (m + 1)).choose (m + 1) * (m + 1) * (m.factorial * (m + 1).factorial)
            = (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by
              rw [hm1]; ring
          _ = (2 * (m + 1)).factorial := hA
          _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by
              rw [hfac, hB]
          _ = (2 * m + 1) * (2 * m).choose m * 2 * (m.factorial * (m + 1).factorial) := by
              rw [hm1]; ring
      have hcast : (((2 * (m + 1)).choose (m + 1) : ℝ) * (m + 1 : ℝ)) =
          (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) * 2 := by exact_mod_cast hnat
      rw [pow_succ]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hm1, h4m]
      linarith
    rw [hrec, mul_pow]
    have hstep : (4 * ((m + 1 : ℕ) : ℝ) + 1)⁻¹ ≤
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (4 * (m : ℝ) + 1)⁻¹ := by
      push_cast
      rw [div_pow, ← one_div, ← one_div, ← mul_div_mul_comm, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

/-- High-degree Fourier tail lower bound for odd-`n` Majority:
`W^{> m}[Maj_{2m+1}] ≥ 1 / (2 √(2 (2m+1)))`. -/
theorem majority_odd_fourier_weight_gt_ge (m : ℕ) :
    (2 * Real.sqrt (2 * (2 * m + 1 : ℝ)))⁻¹ ≤
      boolFourierWeightGt m (Cslib.majority (2 * m + 1)) := by
  let f : (Fin (2 * m + 1) → Bool) → ℝ := fun x =>
    Cslib.BitString.signVal (Cslib.majority (2 * m + 1) x)
  -- Step 1: Total influence of `Maj_{2m+1}` equals `(2m+1) * (2m).choose m / 4^m`.
  have hI : Cslib.BitString.totalInfluence f =
      (2 * m + 1 : ℝ) * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) := by
    rw [Cslib.BitString.totalInfluence_eq_sum_fourierCoeff_singleton_of_monotone
      Cslib.monotone_majority]
    simp_rw [Cslib.BitString.fourierCoeff_signVal_majority_singleton]
    simp [Finset.sum_const, Fintype.card_fin]
  -- Step 2: By Corollary 5.20 (`card_mul_levelWeight_signVal_majority`),
  -- `I[Maj_{2m+1}] ≤ 2 (2m+1) W^{>m}[Maj_{2m+1}]`!
  have hsplit : Cslib.BitString.totalInfluence f ≤
      2 * (2 * m + 1 : ℝ) * boolFourierWeightGt m (Cslib.majority (2 * m + 1)) := by
    rw [Cslib.BitString.totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
    have hfiber : ∑ S : Finset (Fin (2 * m + 1)), (S.card : ℝ) *
        Cslib.BitString.fourierCoeff f S ^ 2 =
        ∑ k ∈ Finset.range (2 * m + 2), (k : ℝ) * Cslib.BitString.levelWeight k f := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
        (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Cslib.BitString.levelWeight, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
    rw [hfiber]
    have hlow_le_high :
        ∑ k ∈ Finset.range (m + 1), (k : ℝ) * Cslib.BitString.levelWeight k f ≤
        ∑ k ∈ Finset.Ioc m (2 * m + 1), (k : ℝ) * Cslib.BitString.levelWeight k f := by
      -- Map each odd `k = 2j + 1 ≤ m` to `2(m - j) + 1 ∈ Ioc m (2m+1)` using
      -- `card_mul_levelWeight_signVal_majority`!
      have heven_zero : ∀ k : ℕ, Even k → (k : ℝ) * Cslib.BitString.levelWeight k f = 0 :=
        fun k hk => by
        rw [Cslib.BitString.levelWeight_signVal_majority_of_even m hk, mul_zero]
      -- Split `range (m + 1)` and `Ioc m (2m+1)` via injection `k ↦ 2m + 2 - k`
      let g (k : ℕ) : ℕ := 2 * m + 2 - k
      have hsub : (Finset.range (m + 1) |>.filter Odd).image g ⊆ Finset.Ioc m (2 * m + 1) := by
        intro r hr
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hr
        obtain ⟨k, ⟨hk, ⟨j, rfl⟩⟩, rfl⟩ := hr
        simp only [Finset.mem_Ioc, g]
        omega
      have hinj : Set.InjOn g (Finset.range (m + 1) |>.filter Odd : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
        dsimp [g] at hab
        omega
      have h1 : ∑ k ∈ Finset.range (m + 1), (k : ℝ) * Cslib.BitString.levelWeight k f =
          ∑ k ∈ (Finset.range (m + 1)).filter Odd, (k : ℝ) * Cslib.BitString.levelWeight k f := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) Odd]
        have hzero : ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬Odd k),
            (k : ℝ) * Cslib.BitString.levelWeight k f = 0 :=
          Finset.sum_eq_zero fun k hk =>
            heven_zero k (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hk).2)
        linarith
      rw [h1]
      have h2 : ∑ k ∈ (Finset.range (m + 1)).filter Odd,
          (k : ℝ) * Cslib.BitString.levelWeight k f ≤
          ∑ r ∈ ((Finset.range (m + 1)).filter Odd).image g,
            (r : ℝ) * Cslib.BitString.levelWeight r f := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hklt, j, rfl⟩ := Finset.mem_filter.mp hk
        rw [Finset.mem_range] at hklt
        have hj : j ≤ m := by omega
        have hsym := Cslib.BitString.card_mul_levelWeight_signVal_majority m j hj
        have hg : g (2 * j + 1) = 2 * (m - j) + 1 := by dsimp [g]; omega
        rw [hg]
        change ((2 * j + 1 : ℕ) : ℝ) * _ ≤ ((2 * (m - j) + 1 : ℕ) : ℝ) * _
        exact le_of_eq hsym.symm
      exact h2.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
        mul_nonneg (Nat.cast_nonneg k) (Cslib.BitString.levelWeight_nonneg k f))
    have htot_eq : ∑ k ∈ Finset.range (2 * m + 2), (k : ℝ) * Cslib.BitString.levelWeight k f =
        (∑ k ∈ Finset.range (m + 1), (k : ℝ) * Cslib.BitString.levelWeight k f) +
        (∑ k ∈ Finset.Ioc m (2 * m + 1), (k : ℝ) * Cslib.BitString.levelWeight k f) := by
      have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ioc m (2 * m + 1)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range] at hk1; simp only [Finset.mem_Ioc] at hk2; omega
      rw [← Finset.sum_union hdisj]
      congr 1
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hhi_le : ∑ k ∈ Finset.Ioc m (2 * m + 1), (k : ℝ) * Cslib.BitString.levelWeight k f ≤
        (2 * m + 1 : ℝ) * boolFourierWeightGt m (Cslib.majority (2 * m + 1)) := by
      have hW : boolFourierWeightGt m (Cslib.majority (2 * m + 1)) =
          ∑ k ∈ Finset.Ioc m (2 * m + 1), Cslib.BitString.levelWeight k f := by
        have := Cslib.BitString.sum_levelWeight_Ioc f m
        simpa [Fintype.card_fin, boolFourierWeightGt] using this.symm
      rw [hW, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : (k : ℝ) ≤ (2 * m + 1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hk).2
      exact mul_le_mul_of_nonneg_right hk_le (Cslib.BitString.levelWeight_nonneg k f)
    linarith
  -- Step 3: Combine `hI`, `hsplit`, and `central_binom_sq_ge`
  rw [hI] at hsplit
  have h2m1 : (0 : ℝ) < (2 * m + 1 : ℝ) := by positivity
  have hbinom : (2 * Real.sqrt (2 * (2 * m + 1 : ℝ)))⁻¹ * 2 ≤
      ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by
    have hsq := central_binom_sq_ge m
    have hsqrt : Real.sqrt ((4 * (m : ℝ) + 1)⁻¹) ≤ ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by
      calc Real.sqrt ((4 * (m : ℝ) + 1)⁻¹)
          ≤ Real.sqrt ((((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := Real.sqrt_sq (by positivity)
    have hcmp : (2 * Real.sqrt (2 * (2 * m + 1 : ℝ)))⁻¹ * 2 ≤ Real.sqrt ((4 * (m : ℝ) + 1)⁻¹) := by
      rw [show (2 * Real.sqrt (2 * (2 * m + 1 : ℝ)))⁻¹ * 2 = (Real.sqrt (2 * (2 * m + 1 : ℝ)))⁻¹ by
        field_simp]
      rw [Real.sqrt_inv]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith))
    exact hcmp.trans hsqrt
  nlinarith

/-- High-degree Fourier tail lower bound for all `n ≥ 1` (both odd and even `n`):
`W^{> ⌊(n - 1) / 2⌋}[Maj_n] ≥ 1 / (2 √(2 (n + 1)))`. -/
theorem majority_fourier_weight_gt_ge {n : ℕ} (hn : 1 ≤ n) :
    (2 * Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ ≤
      boolFourierWeightGt ((n - 1) / 2) (Cslib.majority n) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- Even `n = m + m = 2m` (`m ≥ 1`): relate `Maj_{2m}` to `Maj_{2m+1}` by fixing last bit true!
    have hm : 1 ≤ m := by omega
    have hsub : (m + m - 1) / 2 = m - 1 := by omega
    rw [hsub]
    -- Show `W^{> m - 1}[Maj_{2m}] ≥ W^{> m}[Maj_{2m+1}]`!
    have hrelate : boolFourierWeightGt m (Cslib.majority (2 * m + 1)) ≤
        boolFourierWeightGt (m - 1) (Cslib.majority (m + m)) := by
      have heq_n : m + m = 2 * m := by omega
      rw [heq_n]
      -- For every `S : Finset (Fin (2m))`, `f̂_{2m}(S) = f̂_{2m+1}(S) - f̂_{2m+1}(S ∪ {last})`.
      -- Since `Maj_{2m+1}` vanishes on even sets, at least one of the two terms is `0`,
      -- so `f̂_{2m}(S)² = f̂_{2m+1}(S)² + f̂_{2m+1}(S ∪ {last})²`!
      let last : Fin (2 * m + 1) := Fin.last (2 * m)
      have hcoeff_sq (S : Finset (Fin (2 * m))) :
          Cslib.BitString.fourierCoeff
              (fun x => Cslib.BitString.signVal (Cslib.majority (2 * m) x)) S ^ 2 =
            Cslib.BitString.fourierCoeff
              (fun x => Cslib.BitString.signVal (Cslib.majority (2 * m + 1) x))
              (S.map (Fin.castSuccEmb)) ^ 2 +
            Cslib.BitString.fourierCoeff
              (fun x => Cslib.BitString.signVal (Cslib.majority (2 * m + 1) x))
              (insert last (S.map (Fin.castSuccEmb))) ^ 2 := by
        have hsnoc : ∀ x : Fin (2 * m) → Bool,
            Cslib.majority (2 * m) x = Cslib.majority (2 * m + 1) (Fin.snoc x true) := by
          intro x
          rw [Bool.eq_iff_iff, Cslib.majority_eq_true_iff, Cslib.majority_eq_true_iff]
          have hw : Cslib.BitString.weight (Fin.snoc x true) = Cslib.BitString.weight x + 1 := by
            simp only [Cslib.BitString.weight, Fin.sum_univ_castSucc, Finset.card_filter]
            simp [Fin.snoc_castSucc, Fin.snoc_last]
          rw [hw]; omega
        -- Compute `f̂_{2m}(S) = f̂_{2m+1}(S) - f̂_{2m+1}(S ∪ {last})`
        have hlin : Cslib.BitString.fourierCoeff
              (fun x => Cslib.BitString.signVal (Cslib.majority (2 * m) x)) S =
            Cslib.BitString.fourierCoeff
              (fun x => Cslib.BitString.signVal (Cslib.majority (2 * m + 1) x))
              (S.map (Fin.castSuccEmb)) -
            Cslib.BitString.fourierCoeff
              (fun x => Cslib.BitString.signVal (Cslib.majority (2 * m + 1) x))
              (insert last (S.map (Fin.castSuccEmb))) := by
          simp only [Cslib.BitString.fourierCoeff_eq_sum, Fintype.card_fin]
          rw [← sub_div, pow_succ]
          -- Split the sum over `Fin (2m+1) → Bool` by the last coordinate `b = x last`!
          let esnoc : (Fin (2 * m) → Bool) × Bool ≃ (Fin (2 * m + 1) → Bool) :=
            ⟨fun p => Fin.snoc p.1 p.2, fun y => (Fin.init y, y last),
              fun ⟨x, b⟩ => Prod.ext (by simp) (by simp [last]),
              fun y => Fin.snoc_init_self y⟩
          have hsplit_sum (T : Finset (Fin (2 * m + 1))) :
              ∑ y : Fin (2 * m + 1) → Bool,
                Cslib.BitString.signVal (Cslib.majority (2 * m + 1) y) *
                  Cslib.BitString.chi ℝ T y =
              (∑ x : Fin (2 * m) → Bool,
                Cslib.BitString.signVal (Cslib.majority (2 * m + 1) (Fin.snoc x false)) *
                  Cslib.BitString.chi ℝ T (Fin.snoc x false)) +
              (∑ x : Fin (2 * m) → Bool,
                Cslib.BitString.signVal (Cslib.majority (2 * m + 1) (Fin.snoc x true)) *
                  Cslib.BitString.chi ℝ T (Fin.snoc x true)) := by
            rw [← esnoc.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]
            rfl
          rw [hsplit_sum, hsplit_sum]
          have hchi_no (x : Fin (2 * m) → Bool) (b : Bool) :
              Cslib.BitString.chi ℝ (S.map Fin.castSuccEmb) (Fin.snoc x b) =
                Cslib.BitString.chi ℝ S x := by
            simp [Cslib.BitString.chi, Fin.snoc_castSucc]
          have hchi_yes (x : Fin (2 * m) → Bool) (b : Bool) :
              Cslib.BitString.chi ℝ (insert last (S.map Fin.castSuccEmb)) (Fin.snoc x b) =
                (-1 : ℝ) ^ b.toNat * Cslib.BitString.chi ℝ S x := by
            have hnot : last ∉ S.map Fin.castSuccEmb := by
              simp [last]
            rw [Cslib.BitString.chi, Finset.prod_insert hnot, Fin.snoc_last,
              ← Cslib.BitString.chi, hchi_no]
          simp_rw [hchi_no, hchi_yes, hsnoc]
          simp only [Bool.toNat_false, pow_zero, one_mul, Bool.toNat_true, pow_one, neg_one_mul,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          have h2 : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
          field_simp [h2]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hlin]
        have hnot : last ∉ S.map Fin.castSuccEmb := by simp [last]
        rcases Nat.even_or_odd S.card with he | ho
        · have h1 : Cslib.BitString.fourierCoeff
              (fun x => Cslib.BitString.signVal (Cslib.majority (2 * m + 1) x))
              (S.map Fin.castSuccEmb) = 0 :=
            Cslib.BitString.fourierCoeff_signVal_majority_of_even m (by simpa using he)
          rw [h1]; ring
        · have h2 : Cslib.BitString.fourierCoeff
              (fun x => Cslib.BitString.signVal (Cslib.majority (2 * m + 1) x))
              (insert last (S.map Fin.castSuccEmb)) = 0 :=
            Cslib.BitString.fourierCoeff_signVal_majority_of_even m (by
              rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
              exact ho.add_odd odd_one)
          rw [h2]; ring
      -- Split `W^{>m}[Maj_{2m+1}]` by whether `last ∈ T`!
      rw [boolFourierWeightGt, boolFourierWeightGt]
      have hsplit_T :
          ∑ T : Finset (Fin (2 * m + 1)) with m < T.card,
            Cslib.BitString.fourierCoeff
              (fun x => Cslib.BitString.signVal (Cslib.majority (2 * m + 1) x)) T ^ 2 =
          (∑ T : Finset (Fin (2 * m + 1)) with m < T.card ∧ last ∉ T,
            Cslib.BitString.fourierCoeff
              (fun x => Cslib.BitString.signVal (Cslib.majority (2 * m + 1) x)) T ^ 2) +
          (∑ T : Finset (Fin (2 * m + 1)) with m < T.card ∧ last ∈ T,
            Cslib.BitString.fourierCoeff
              (fun x => Cslib.BitString.signVal (Cslib.majority (2 * m + 1) x)) T ^ 2) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun T : Finset (Fin (2 * m +
          1)) => m < T.card)
          (fun T => last ∉ T)]
        simp only [Finset.filter_filter, not_not]
      rw [hsplit_T]
      simp_rw [hcoeff_sq]
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · -- `T` with `last ∉ T` injects into `S` with `m - 1 < S.card` via `S ↦ S.map castSuccEmb`
        have hsub : (Finset.univ.filter fun T : Finset (Fin (2 * m + 1)) => m < T.card ∧ last ∉ T) ⊆
            (Finset.univ.filter fun S : Finset (Fin (2 * m)) => m - 1 < S.card).map
              ⟨fun S => S.map Fin.castSuccEmb, fun S₁ S₂ h => Finset.map_injective _ h⟩ := by
          intro T hT
          obtain ⟨hTcard, hTlast⟩ := (Finset.mem_filter.mp hT).2
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          let S := T.preimage Fin.castSucc (fun a _ b _ h => Fin.castSucc_injective _ h)
          have hmap : S.map Fin.castSuccEmb = T := by
            ext i
            simp only [Finset.mem_map, Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha
            · intro hi
              have hne : i ≠ last := fun h => hTlast (h ▸ hi)
              exact ⟨i.castPred hne, Finset.mem_preimage.mpr (by simpa using hi),
                Fin.castSucc_castPred i hne⟩
          refine ⟨S, ?_, ?_⟩
          · rw [← Finset.card_map Fin.castSuccEmb, hmap]; omega
          · exact hmap
        calc ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (2 * m + 1)) => m < T.card ∧ last ∉ T), _
            ≤ ∑ T ∈ (Finset.univ.filter fun S : Finset (Fin (2 * m)) => m - 1 < S.card).map
                ⟨fun S => S.map Fin.castSuccEmb, fun S₁ S₂ h => Finset.map_injective _ h⟩, _ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          _ = _ := by rw [Finset.sum_map]; rfl
      · -- `T` with `last ∈ T` injects into `S` (`m - 1 < S.card`) via `insert last (S.map ...)`
        let emb2 : Finset (Fin (2 * m)) ↪ Finset (Fin (2 * m + 1)) :=
          ⟨fun S => insert last (S.map Fin.castSuccEmb), fun S₁ S₂ h => by
            have h1 := congrArg (fun U => U.erase last) h
            have hnot1 : last ∉ S₁.map Fin.castSuccEmb := by
              simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
              intro a _; exact Fin.castSucc_ne_last a
            have hnot2 : last ∉ S₂.map Fin.castSuccEmb := by
              simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
              intro a _; exact Fin.castSucc_ne_last a
            rw [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at h1
            exact Finset.map_injective _ h1⟩
        have hsub : (Finset.univ.filter fun T : Finset (Fin (2 * m + 1)) => m < T.card ∧ last ∈ T) ⊆
            (Finset.univ.filter fun S : Finset (Fin (2 * m)) => m - 1 < S.card).map emb2 := by
          intro T hT
          obtain ⟨hTcard, hTlast⟩ := (Finset.mem_filter.mp hT).2
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          let S := (T.erase last).preimage Fin.castSucc
            (fun a _ b _ h => Fin.castSucc_injective _ h)
          have hSmap : S.map Fin.castSuccEmb = T.erase last := by
            ext i
            simp only [Finset.mem_map, Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha
            · intro hi
              have hne : i ≠ last := (Finset.mem_erase.mp hi).1
              exact ⟨i.castPred hne, Finset.mem_preimage.mpr (by simpa using hi),
                Fin.castSucc_castPred i hne⟩
          refine ⟨S, ?_, ?_⟩
          · rw [← Finset.card_map Fin.castSuccEmb, hSmap, Finset.card_erase_of_mem hTlast]; omega
          · change insert last (S.map Fin.castSuccEmb) = T
            rw [hSmap, Finset.insert_erase hTlast]
        calc ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (2 * m + 1)) => m < T.card ∧ last ∈ T), _
            ≤ ∑ T ∈ (Finset.univ.filter fun S : Finset (Fin (2 * m)) => m -
              1 < S.card).map emb2, _ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          _ = _ := by rw [Finset.sum_map]; rfl
    have hodd := majority_odd_fourier_weight_gt_ge m
    have hle : (2 * Real.sqrt (2 * ((m + m : ℕ) + 1 : ℝ)))⁻¹ ≤
        (2 * Real.sqrt (2 * (2 * m + 1 : ℝ)))⁻¹ := by
      push_cast; apply le_of_eq; congr 3; ring
    exact hle.trans (hodd.trans hrelate)
  · -- Odd `n = 2m + 1`
    have hsub : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hsub]
    have hle : (2 * Real.sqrt (2 * ((2 * m + 1 : ℕ) + 1 : ℝ)))⁻¹ ≤
        (2 * Real.sqrt (2 * (2 * m + 1 : ℝ)))⁻¹ := by
      gcongr; norm_cast; omega
    exact hle.trans (majority_odd_fourier_weight_gt_ge m)

/-! ### Theorem 24 (`QAC-corr-bound`): QAC⁰ lower bounds for Boolean functions, Parity,
  and Majority -/

/-- **Theorem 24, general bound (`eq:QAC-corr-gen`, repaired)**:
for any depth-`d` (`d ≥ 1`), size-`s` `QAC` circuit `C` on `n + a` qubits with `a`-qubit auxiliary
state `ψ`, any Boolean function `f : {0,1}^n → {0,1}`, and any `k ≥ 2` (or `k ≥ 1` with `s ≥ 1`),
`Pr_x[C(x) = f(x)] ≤ 1 - ¼ W^{>k-1}[f] + 8 s · 2^{(a - k^{1/d})/2} ‖ψ‖_F`. -/
theorem qac_bool_correlation_bound {n a d k : ℕ} (h : 1 ≤ n + a) (hd : 1 ≤ d) (hk1 : 1 ≤ k)
    (C : QACCircuit (n + a) d)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ)
    (hk : 2 ≤ k ∨ 1 ≤ C.size) (f : Cslib.BooleanFunction n) :
    channelCorrectProb (unitaryChannel h C.unitary hψ) f ≤
      1 - (4 : ℝ)⁻¹ * boolFourierWeightGt (k - 1) f +
        8 * (C.size : ℝ) * (2 : ℝ) ^ (((a : ℝ) - (k : ℝ) ^ ((d : ℝ)⁻¹)) / 2) *
          frobeniusNorm ψ := by
  refine (bool_correlation_from_pauli_conc_linear hk1 (unitaryChannel h C.unitary hψ) f).trans ?_
  have hconc := qac_pauli_concentration h hd C hψ hk
  have hsqrt : Real.sqrt (pauliWeightGt k (unitaryChoiRep h C.unitary hψ)) ≤
      8 * (C.size : ℝ) * (2 : ℝ) ^ (((a : ℝ) - (k : ℝ) ^ ((d : ℝ)⁻¹)) / 2) *
        frobeniusNorm ψ := by
    have hle := Real.sqrt_le_sqrt hconc
    refine hle.trans_eq ?_
    have hpow : (2 : ℝ) ^ (-(k : ℝ) ^ ((d : ℝ)⁻¹)) * (2 : ℝ) ^ a =
        (2 : ℝ) ^ ((a : ℝ) - (k : ℝ) ^ ((d : ℝ)⁻¹)) := by
      rw [← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have h1 : 64 * (C.size : ℝ) ^ 2 * (2 : ℝ) ^ (-(k : ℝ) ^ ((d : ℝ)⁻¹)) *
        ((2 : ℝ) ^ a * frobeniusNormSq ψ) =
        (8 * (C.size : ℝ) * (2 : ℝ) ^ (((a : ℝ) - (k : ℝ) ^ ((d : ℝ)⁻¹)) / 2) *
          frobeniusNorm ψ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, frobeniusNorm_sq,
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      have h2 : (((a : ℝ) - (k : ℝ) ^ ((d : ℝ)⁻¹)) / 2) * (2 : ℕ) =
          (a : ℝ) - (k : ℝ) ^ ((d : ℝ)⁻¹) := by push_cast; ring
      rw [h2, ← hpow]; ring
    rw [h1, Real.sqrt_sq (by have := frobeniusNorm_nonneg ψ; positivity)]
  rw [unitaryChoiRep_eq_choiRep] at hsqrt
  linarith

/-- **Theorem 24, Parity bound (`eq:parity-corr`)**:
for any depth-`d` (`d ≥ 1`), size-`s` `QAC` circuit `C` on `n + a` qubits (`n ≥ 2` or `s ≥ 1`)
with `a`-qubit auxiliary state `ψ`,
`Pr_x[C(x) = Parity_n(x)] ≤ ½ + 8 s · 2^{(a - n^{1/d})/2} ‖ψ‖_F`. -/
theorem qac_parity_correlation_bound {n a d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (C : QACCircuit (n + a) d)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ)
    (hns : 2 ≤ n ∨ 1 ≤ C.size) :
    channelCorrectProb (unitaryChannel (by omega : 1 ≤ n + a) C.unitary hψ) (Cslib.parity n) ≤
      (2 : ℝ)⁻¹ +
        8 * (C.size : ℝ) * (2 : ℝ) ^ (((a : ℝ) - (n : ℝ) ^ ((d : ℝ)⁻¹)) / 2) *
          frobeniusNorm ψ := by
  have hpure : boolFourierWeightGt (n - 1) (Cslib.parity n) = 1 := by
    rw [boolFourierWeightGt]
    have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => n - 1 < S.card) = {Finset.univ} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hlt
        have hle := S.card_le_univ
        rw [Fintype.card_fin] at hle
        exact Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; omega)
      · rintro rfl; simp; omega
    rw [hfilt, Finset.sum_singleton]
    have hpar : Cslib.BitString.fourierCoeff
        (fun x => Cslib.BitString.signVal (Cslib.parity n x)) Finset.univ = 1 := by
      simpa [Cslib.parity] using
        Cslib.BitString.fourierCoeff_signVal_parityOn
          (Finset.univ : Finset (Fin n)) Finset.univ
    rw [hpar, one_pow]
  refine (bool_correlation_from_pauli_conc_pure_tail hn
    (unitaryChannel (by omega) C.unitary hψ) (Cslib.parity n) hpure).trans ?_
  have hconc := qac_pauli_concentration (by omega : 1 ≤ n + a) hd C hψ hns
  have hsqrt : Real.sqrt (pauliWeightGt n (unitaryChoiRep (by omega) C.unitary hψ)) ≤
      8 * (C.size : ℝ) * (2 : ℝ) ^ (((a : ℝ) - (n : ℝ) ^ ((d : ℝ)⁻¹)) / 2) *
        frobeniusNorm ψ := by
    have hle := Real.sqrt_le_sqrt hconc
    refine hle.trans_eq ?_
    have hpow : (2 : ℝ) ^ (-(n : ℝ) ^ ((d : ℝ)⁻¹)) * (2 : ℝ) ^ a =
        (2 : ℝ) ^ ((a : ℝ) - (n : ℝ) ^ ((d : ℝ)⁻¹)) := by
      rw [← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have h1 : 64 * (C.size : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) ^ ((d : ℝ)⁻¹)) *
        ((2 : ℝ) ^ a * frobeniusNormSq ψ) =
        (8 * (C.size : ℝ) * (2 : ℝ) ^ (((a : ℝ) - (n : ℝ) ^ ((d : ℝ)⁻¹)) / 2) *
          frobeniusNorm ψ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, frobeniusNorm_sq,
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      have h2 : (((a : ℝ) - (n : ℝ) ^ ((d : ℝ)⁻¹)) / 2) * (2 : ℕ) =
          (a : ℝ) - (n : ℝ) ^ ((d : ℝ)⁻¹) := by push_cast; ring
      rw [h2, ← hpow]; ring
    rw [h1, Real.sqrt_sq (by have := frobeniusNorm_nonneg ψ; positivity)]
  rw [unitaryChoiRep_eq_choiRep] at hsqrt
  linarith

/-- **Theorem 24, Majority bound (`sections/parity-lb.tex:109-111`)**:
for any depth-`d` (`d ≥ 1`), size-`s` `QAC` circuit `C` on `n + a` qubits (`n ≥ 3`, or `n ≥ 1`
with `s ≥ 1`) with `a`-qubit auxiliary state `ψ`, letting `k := ⌊(n - 1) / 2⌋ + 1 = Ω(n)`,
`Pr_x[C(x) = Majority_n(x)] ≤ 1 - 1 / (8 √(2 (n + 1))) + 8 s · 2^{(a - k^{1/d})/2} ‖ψ‖_F`. -/
theorem qac_majority_correlation_bound {n a d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (C : QACCircuit (n + a) d)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ)
    (hns : 3 ≤ n ∨ 1 ≤ C.size) :
    channelCorrectProb (unitaryChannel (by omega : 1 ≤ n + a) C.unitary hψ) (Cslib.majority n) ≤
      1 - (8 * Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ +
        8 * (C.size : ℝ) *
          (2 : ℝ) ^ (((a : ℝ) - (((n - 1) / 2 + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) / 2) *
          frobeniusNorm ψ := by
  set k : ℕ := (n - 1) / 2 + 1
  have hk1 : 1 ≤ k := by omega
  have hk : 2 ≤ k ∨ 1 ≤ C.size := by
    rcases hns with h3 | hs
    · left; omega
    · right; exact hs
  have hgen := qac_bool_correlation_bound (by omega : 1 ≤ n + a) hd hk1 C hψ hk (Cslib.majority n)
  have hmaj := majority_fourier_weight_gt_ge hn
  rw [show k - 1 = (n - 1) / 2 by omega] at hgen
  have hquarter : (8 * Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ ≤
      (4 : ℝ)⁻¹ * boolFourierWeightGt ((n - 1) / 2) (Cslib.majority n) := by
    have h1 : (8 * Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ =
        (4 : ℝ)⁻¹ * (2 * Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ := by
      field_simp; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hmaj (by norm_num)
  linarith

end Papers.arxiv_2311_09631
