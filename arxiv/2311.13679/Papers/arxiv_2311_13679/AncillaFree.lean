module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Slote, "Parity vs. AC0 with simple
   quantum preprocessing", arXiv:2311.13679, https://arxiv.org/abs/2311.13679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13679.Defs
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1: Lower bounds when `QNC0` is ancilla-free

Formalizes Section 1 (`sec:ancilla-free`) of `arXiv:2311.13679`:

- Observable identities (`vonNeumannObs_chi`, `obsExpect_vonNeumannObs_ketBra`,
  `unitaryObsExpect_eq_measure`).
- **Lemma 1** (`symmetry_of_correlation`, `lem:correlation`): symmetry of correlation under
  unitary conjugation and its trace representation `2⁻ⁿ tr[M_f U M_g U†]`.
- **Lemma 2** (`lightcone_lemma`, `lem:lightcone`): if `U` is a depth-`t` ancilla-free layered
  2-qubit circuit and `|S| · 2^t < n`, then `tr[Z_{[n]} U Z_S U†] = 0`.
- **Theorem 1** (`ancilla_free_correlation_bound`, `thm:ancilla-free`):
  `E_x[⟨U† M_f U⟩_x · Par_n(x)] ≤ (W^{≥ 2⁻ᵗ n}[f])^{1/2}`.
- **Example 1** (`trojanHorse`): exact Fourier spectrum (including a counterexample to the
  index swap in `main.tex:423-428` and the sharp repaired formula), exponential Fourier tail decay
  `W^{≥ t}[h] ≤ 2 · 2⁻ᵐ`, negligible correlation against ancilla-free `QNC0`, and exact
  computation of `Par_m` via a depth-0 `m`-ancilla `QNC0` circuit.
-/

public section

namespace Papers.arxiv_2311_13679

open Finset Matrix Cslib Cslib.BitString Cslib.Quantum
open scoped BigOperators

/-! ### Observable and measurement identities -/

/-- The Von Neumann observable of a Fourier character `χ_S` is the Pauli operator `Z^S`. -/
theorem vonNeumannObs_chi {n : ℕ} (S : Finset (Fin n)) :
    vonNeumannObs (chi ℝ S) = pauliZ S := by
  ext x y
  simp only [vonNeumannObs_apply, pauliZ_apply]
  split_ifs with h
  · simp only [chi, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one]
  · rfl

/-- The expectation `⟨M_f⟩_x = tr[M_f |x⟩⟨x|]` equals `f(x)`. -/
theorem obsExpect_vonNeumannObs_ketBra {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    obsExpect (vonNeumannObs f) (ketBra x) = (f x : ℂ) := by
  simp only [obsExpect_eq_trace, vonNeumannObs_apply, ketBra_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro z _ hz
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hz.symm]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Formula for `⟨A⟩_x = tr[A |x⟩⟨x|]` as the diagonal entry `A x x`. -/
theorem obsExpect_ketBra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : ι) :
    obsExpect A (ketBra x) = A x x := by
  simp only [obsExpect_eq_trace, ketBra_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro z _ hz
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hz.symm]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Expanding `unitaryObsExpect U f x` in the computational basis:
`⟨U† M_f U⟩_x = ∑_y f(y) · |U_{y, x}|²`. -/
theorem unitaryObsExpect_eq_sum {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    unitaryObsExpect U f x =
      ∑ y : Fin n → Bool, f y * ‖(U : Matrix _ _ ℂ) y x‖ ^ 2 := by
  simp only [unitaryObsExpect_eq, obsExpect_ketBra, Matrix.mul_apply, Matrix.conjTranspose_apply,
    vonNeumannObs_apply]
  have h1 : ∀ z, ((∑ y : Fin n → Bool,
      star ((U : Matrix _ _ ℂ) y x) * if y = z then (f y : ℂ) else 0) *
      (U : Matrix _ _ ℂ) z x) =
      ((f z * ‖(U : Matrix _ _ ℂ) z x‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_pow]
      have hnorm : (‖(U : Matrix _ _ ℂ) z x‖ : ℂ) ^ 2 =
          star ((U : Matrix _ _ ℂ) z x) * (U : Matrix _ _ ℂ) z x := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj']
      rw [hnorm]; ring
    · intro y _ hy; simp [hy]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  simp_rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- For a Boolean function `f` read as `±1` signs and an ancilla-free layered circuit `C`,
`unitaryObsExpect C.matrix (signVal ∘ f) x` coincides with `pmfSignExpect (channelComp f ...)`. -/
theorem unitaryObsExpect_eq_pmfSignExpect {n : ℕ} (C : LayeredQCircuit n)
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    unitaryObsExpect C.matrix (fun y => signVal (f y)) x =
      pmfSignExpect (channelComp f (QNC0Circuit.ofAncillaFree C).channel x) := by
  rw [unitaryObsExpect_eq_sum, pmfSignExpect_eq_expect, pmfExpect_eq_sum]
  have hmap : ∀ b : Bool, (channelComp f (QNC0Circuit.ofAncillaFree C).channel x b).toReal =
      ∑ y : Fin n → Bool, if f y = b then ‖(C.matrix : Matrix _ _ ℂ) y x‖ ^ 2 else 0 := by
    intro b
    rw [channelComp_eq_map, PMF.map_apply, tsum_fintype]
    simp only [QNC0Circuit.channel_eq_measure, Cslib.Quantum.measure_apply,
      QNC0Circuit.outputState_eq, QNC0Circuit.ofAncillaFree_circuit,
      QNC0Circuit.ofAncillaFree_advice]
    have hamp : ∀ y : Fin n → Bool,
        ‖(C.eval (QNC0Circuit.initState x (ket fun _ : Fin 0 => false))).ofLp y‖ ^ 2 =
          ‖(C.matrix : Matrix _ _ ℂ) y x‖ ^ 2 := by
      intro y
      have hinit : QNC0Circuit.initState x (ket fun _ : Fin 0 => false) = ket x := by
        ext z
        simp only [QNC0Circuit.initState_ofLp, ket_apply]
        have hiff : (∀ i : Fin n, z (Fin.castAdd 0 i) = x i) ↔ z = x := by
          constructor
          · intro h; funext i; exact h i
          · intro h i; rw [h]; rfl
        have h0 : (fun j : Fin 0 => z (Fin.natAdd n j)) = fun _ => false :=
          funext fun j => j.elim0
        by_cases hz : z = x
        · rw [ite_eq_left (hiff.mpr hz), ite_eq_left h0, ite_eq_left hz]
        · rw [ite_eq_right (mt hiff.mp hz), ite_eq_right hz]
      rw [hinit]
      congr 2
      simp [LayeredQCircuit.eval_eq, LayeredQCircuit.matrix_eq, Cslib.Quantum.Circuit.eval,
        mulVec, dotProduct]
    simp_rw [hamp]
    rw [ENNReal.toReal_sum (fun y _ => by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hfy : b = f y
    · rw [ite_eq_left hfy, ite_eq_left hfy.symm, ENNReal.toReal_ofReal (sq_nonneg _)]
    · rw [ite_eq_right hfy, ite_eq_right (Ne.symm hfy), ENNReal.toReal_zero]
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_bool]
  cases f y <;> simp

/-- For any real function `f` with `|f y| ≤ 1`, the observable expectation `⟨U† M_f U⟩_x` also
satisfies `|⟨U† M_f U⟩_x| ≤ 1`. -/
theorem abs_unitaryObsExpect_le_one {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ y, |f y| ≤ 1) (x : Fin n → Bool) :
    |unitaryObsExpect U f x| ≤ 1 := by
  rw [unitaryObsExpect_eq_sum]
  have hcol : ∑ y : Fin n → Bool, ‖(U : Matrix _ _ ℂ) y x‖ ^ 2 = 1 := by
    have hmat : U.1ᴴ * U.1 = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp U.2
    have hu : (U.1ᴴ * U.1) x x = 1 := by rw [hmat, Matrix.one_apply_eq]
    have hre := congrArg Complex.re hu
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.one_re] at hre
    have hterm : ∀ y : Fin n → Bool, (star (U.1 y x) * U.1 y x).re = ‖U.1 y x‖ ^ 2 := fun y => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.re_sum] at hre
    simp_rw [hterm] at hre
    exact hre
  calc
    |∑ y, f y * ‖(U : Matrix _ _ ℂ) y x‖ ^ 2|
      ≤ ∑ y, |f y * ‖(U : Matrix _ _ ℂ) y x‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, |f y| * ‖(U : Matrix _ _ ℂ) y x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(U : Matrix _ _ ℂ) y x‖)]
    _ ≤ ∑ y, 1 * ‖(U : Matrix _ _ ℂ) y x‖ ^ 2 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hf y) (sq_nonneg _)
    _ = 1 := by simp [hcol]

/-! ### Lemma 1: Symmetry of correlation (`lem:correlation`) -/

/-- **Lemma 1 (Symmetry of correlation, `lem:correlation`)**: for any `f, g : {0,1}^n → ℝ` and
any `n`-qubit unitary `U`,
`E_x[⟨U† M_f U⟩_x · g(x)] = E_x[f(x) · ⟨U M_g U†⟩_x] = 2⁻ⁿ (tr[M_f U M_g U†]).re`. -/
theorem symmetry_of_correlation {n : ℕ} (f g : (Fin n → Bool) → ℝ)
    (U : unitaryGroup (Fin n → Bool) ℂ) :
    (𝔼 x : Fin n → Bool, unitaryObsExpect U f x * g x =
      𝔼 x : Fin n → Bool, f x * unitaryObsExpect (star U) g x) ∧
    (𝔼 x : Fin n → Bool, unitaryObsExpect U f x * g x =
      (2 : ℝ)⁻¹ ^ n *
        (vonNeumannObs f * (U : Matrix _ _ ℂ) * vonNeumannObs g *
          (U : Matrix _ _ ℂ)ᴴ).trace.re) := by
  have hlhs : 𝔼 x : Fin n → Bool, unitaryObsExpect U f x * g x =
      (2 : ℝ)⁻¹ ^ n *
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          f y * g x * ‖(U : Matrix _ _ ℂ) y x‖ ^ 2 := by
    rw [Finset.expect_eq_sum_div_card]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_eq_mul_inv, inv_pow, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [unitaryObsExpect_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hrhs : 𝔼 x : Fin n → Bool, f x * unitaryObsExpect (star U) g x =
      (2 : ℝ)⁻¹ ^ n *
        ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
          f y * g x * ‖(U : Matrix _ _ ℂ) y x‖ ^ 2 := by
    rw [Finset.expect_eq_sum_div_card]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_eq_mul_inv, inv_pow, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [unitaryObsExpect_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hnorm : ‖((star U : unitaryGroup _ ℂ) : Matrix _ _ ℂ) x y‖ =
        ‖(U : Matrix _ _ ℂ) y x‖ := by
      change ‖(U : Matrix _ _ ℂ)ᴴ x y‖ = _
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.norm_conj]
    rw [hnorm]; ring
  have htr : (vonNeumannObs f * (U : Matrix _ _ ℂ) * vonNeumannObs g *
      (U : Matrix _ _ ℂ)ᴴ).trace =
      ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
        ((f y * g x * ‖(U : Matrix _ _ ℂ) y x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vonNeumannObs_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hinner : ∀ x,
        (∑ z, (∑ w, (if y = w then (f y : ℂ) else 0) * (U : Matrix _ _ ℂ) w z) *
          if z = x then (g z : ℂ) else 0) * star ((U : Matrix _ _ ℂ) y x) =
        ((f y * g x * ‖(U : Matrix _ _ ℂ) y x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_pow]
          have hnorm : (‖(U : Matrix _ _ ℂ) y x‖ : ℂ) ^ 2 =
              (U : Matrix _ _ ℂ) y x * star ((U : Matrix _ _ ℂ) y x) := by
            rw [Complex.star_def, Complex.mul_conj']
          rw [hnorm]; ring
        · intro w _ hw; simp [Ne.symm hw]
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro z _ hz; simp [hz]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    exact Finset.sum_congr rfl fun x _ => hinner x
  constructor
  · rw [hlhs, hrhs, Finset.sum_comm]
  · rw [hlhs, htr, Finset.sum_comm]
    simp only [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Trace expression in Lemma 1 as a complex equality (the trace is purely real). -/
theorem trace_vonNeumannObs_conj {n : ℕ} (f g : (Fin n → Bool) → ℝ)
    (U : unitaryGroup (Fin n → Bool) ℂ) :
    (vonNeumannObs f * (U : Matrix _ _ ℂ) * vonNeumannObs g * (U : Matrix _ _ ℂ)ᴴ).trace =
      (((2 : ℝ) ^ n * (𝔼 x : Fin n → Bool, unitaryObsExpect U f x * g x) : ℝ) : ℂ) := by
  have hsym := (symmetry_of_correlation f g U).2
  have him : (vonNeumannObs f * (U : Matrix _ _ ℂ) * vonNeumannObs g *
      (U : Matrix _ _ ℂ)ᴴ).trace.im = 0 := by
    have htr : (vonNeumannObs f * (U : Matrix _ _ ℂ) * vonNeumannObs g *
        (U : Matrix _ _ ℂ)ᴴ).trace =
        ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
          ((f y * g x * ‖(U : Matrix _ _ ℂ) y x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vonNeumannObs_apply,
        Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_pow]
          have hnorm : (‖(U : Matrix _ _ ℂ) y x‖ : ℂ) ^ 2 =
              (U : Matrix _ _ ℂ) y x * star ((U : Matrix _ _ ℂ) y x) := by
            rw [Complex.star_def, Complex.mul_conj']
          rw [hnorm]; ring
        · intro w _ hw; simp [Ne.symm hw]
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro z _ hz; simp [hz]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [htr]
    simp only [← Complex.ofReal_sum, Complex.ofReal_im]
  apply Complex.ext
  · rw [Complex.ofReal_re, hsym, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
  · rw [Complex.ofReal_im, him]

/-! ### Lightcone support tracking and Lemma 2 (`lem:lightcone`) -/

/-- A matrix `M` on `n`-qubit basis strings acts only on the qubit subset `A` (i.e., equals
`V_A ⊗ I_{Aᶜ}` for some operator `V_A` on `A`). -/
@[expose] def ActsOn {n : ℕ} (A : Finset (Fin n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∀ x y : Fin n → Bool,
    M x y = if ∀ j ∉ A, x j = y j then
      M (fun i => if i ∈ A then x i else false) (fun i => if i ∈ A then y i else false)
    else 0

/-- The set of qubits touched by a placed gate. -/
@[expose] def gateWireSet {n : ℕ} (g : PlacedGate n) : Finset (Fin n) :=
  Finset.univ.image g.wires

/-- The cardinality of a placed gate's wire set equals its arity. -/
theorem card_gateWireSet {n : ℕ} (g : PlacedGate n) :
    (gateWireSet g).card = g.arity := by
  rw [gateWireSet, Finset.card_image_of_injective _ g.wires.injective, Finset.card_univ,
    Fintype.card_fin]

/-- `ActsOn` is monotone in the support set `A`. -/
theorem ActsOn.mono {n : ℕ} {A B : Finset (Fin n)} {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : ActsOn A M) (hAB : A ⊆ B) : ActsOn B M := by
  intro x y
  by_cases hB : ∀ j ∉ B, x j = y j
  · rw [ite_eq_left hB, hM x y,
      hM (fun i => if i ∈ B then x i else false) (fun i => if i ∈ B then y i else false)]
    have hiff : (∀ j ∉ A, x j = y j) ↔
        ∀ j ∉ A, (if j ∈ B then x j else false) = if j ∈ B then y j else false := by
      constructor
      · intro h j hj; by_cases hjB : j ∈ B <;> simp [hjB, h j hj]
      · intro h j hj
        by_cases hjB : j ∈ B
        · simpa [hjB] using h j hj
        · exact hB j hjB
    have hred (z : Fin n → Bool) :
        (fun i => if i ∈ A then (if i ∈ B then z i else false) else false) =
          (fun i => if i ∈ A then z i else false) := by
      funext i
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi, ite_eq_left (hAB hi), ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right hi]
    rw [hred x, hred y]
    exact if_congr hiff rfl rfl
  · rw [ite_eq_right hB, hM x y]
    have hnotA : ¬ ∀ j ∉ A, x j = y j := fun h => hB fun j hjB => h j fun hjA => hjB (hAB hjA)
    rw [ite_eq_right hnotA]

/-- `pauliZ S` acts only on `S`. -/
theorem actsOn_pauliZ {n : ℕ} (S : Finset (Fin n)) : ActsOn S (pauliZ S) := by
  intro x y
  simp only [pauliZ_apply]
  by_cases hxy : x = y
  · subst hxy
    have hchi : chi ℂ S x = chi ℂ S (fun i => if i ∈ S then x i else false) := by
      refine Finset.prod_congr rfl fun i hi => by simp [hi]
    rw [ite_eq_left rfl, ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, hchi]
  · by_cases hout : ∀ j ∉ S, x j = y j
    · have hne : (fun i => if i ∈ S then x i else false) ≠
          (fun i => if i ∈ S then y i else false) := by
        intro heq
        apply hxy; funext j
        by_cases hj : j ∈ S
        · simpa [hj] using congrFun heq j
        · exact hout j hj
      rw [ite_eq_right hxy, ite_eq_left hout, ite_eq_right hne]
    · rw [ite_eq_right hxy, ite_eq_right hout]

/-- A placed gate matrix acts only on `gateWireSet g`. -/
theorem actsOn_placedGate {n : ℕ} (g : PlacedGate n) :
    ActsOn (gateWireSet g) (g.matrix : Matrix _ _ ℂ) := by
  intro x y
  have hmem (j : Fin n) : j ∈ gateWireSet g ↔ ∃ i, g.wires i = j := by
    simp [gateWireSet]
  rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
  have hcomp (z : Fin n → Bool) :
      (fun i => if i ∈ gateWireSet g then z i else false) ∘ g.wires = z ∘ g.wires := by
    funext i
    simp [gateWireSet]
  by_cases hout : ∀ j ∉ gateWireSet g, x j = y j
  · have h1 : ∀ j, (¬ ∃ i, g.wires i = j) → x j = y j :=
      fun j hj => hout j (mt (hmem j).mp hj)
    have h2 : ∀ j, (¬ ∃ i, g.wires i = j) →
        (if j ∈ gateWireSet g then x j else false) =
          if j ∈ gateWireSet g then y j else false :=
      fun j hj => by simp [mt (hmem j).mp hj]
    rw [ite_eq_left h1, ite_eq_left hout, ite_eq_left h2, hcomp x, hcomp y]
  · have hnot : ¬ ∀ j, (¬ ∃ i, g.wires i = j) → x j = y j :=
      fun h => hout fun j hj => h j (mt (hmem j).mpr hj)
    rw [ite_eq_right hnot, ite_eq_right hout]

/-- The conjugate transpose of an operator acting on `A` also acts on `A`. -/
theorem ActsOn.conjTranspose {n : ℕ} {A : Finset (Fin n)}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : ActsOn A M) :
    ActsOn A Mᴴ := by
  intro x y
  simp only [Matrix.conjTranspose_apply]
  rw [hM y x]
  have hsymm : (∀ j ∉ A, y j = x j) ↔ ∀ j ∉ A, x j = y j :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases hout : ∀ j ∉ A, x j = y j
  · rw [ite_eq_left (hsymm.mpr hout), ite_eq_left hout]
  · rw [ite_eq_right (mt hsymm.mp hout), ite_eq_right hout, star_zero]

/-- The product of two operators acting on `A` also acts on `A`. -/
theorem ActsOn.mul {n : ℕ} {A : Finset (Fin n)}
    {M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : ActsOn A M) (hN : ActsOn A N) :
    ActsOn A (M * N) := by
  intro x y
  simp only [Matrix.mul_apply]
  by_cases hout : ∀ j ∉ A, x j = y j
  · rw [ite_eq_left hout]
    let restrictA (z : Fin n → Bool) : Fin n → Bool := fun i => if i ∈ A then z i else false
    let splice (w z : Fin n → Bool) : Fin n → Bool := fun i => if i ∈ A then w i else z i
    have hlhs : ∑ z, M x z * N z y =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => ∀ j ∉ A, z j = x j),
          M (restrictA x) (restrictA z) * N (restrictA z) (restrictA y) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hM x z, hN z y]
      by_cases hzx : ∀ j ∉ A, z j = x j
      · have hxz : ∀ j ∉ A, x j = z j := fun j hj => (hzx j hj).symm
        have hzy : ∀ j ∉ A, z j = y j := fun j hj => (hzx j hj).trans (hout j hj)
        rw [ite_eq_left hxz, ite_eq_left hzy, ite_eq_left hzx]
      · have hnot : ¬ ∀ j ∉ A, x j = z j := fun h => hzx fun j hj => (h j hj).symm
        rw [ite_eq_right hnot, zero_mul, ite_eq_right hzx]
    have hrhs : ∑ z, M (restrictA x) z * N z (restrictA y) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => ∀ j ∉ A, z j = false),
          M (restrictA x) (restrictA z) * N (restrictA z) (restrictA y) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hM (restrictA x) z, hN z (restrictA y)]
      have hr : restrictA (restrictA x) = restrictA x := by
        funext i; by_cases hi : i ∈ A <;> simp [restrictA, hi]
      have hry : restrictA (restrictA y) = restrictA y := by
        funext i; by_cases hi : i ∈ A <;> simp [restrictA, hi]
      by_cases hzf : ∀ j ∉ A, z j = false
      · have h1 : ∀ j ∉ A, restrictA x j = z j := fun j hj => by simp [restrictA, hj, hzf j hj]
        have h2 : ∀ j ∉ A, z j = restrictA y j := fun j hj => by simp [restrictA, hj, hzf j hj]
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hzf]
        change M (restrictA (restrictA x)) (restrictA z) *
            N (restrictA z) (restrictA (restrictA y)) = _
        rw [hr, hry]
      · have hnot : ¬ ∀ j ∉ A, restrictA x j = z j := fun h =>
          hzf fun j hj => by simpa [restrictA, hj] using (h j hj).symm
        rw [ite_eq_right hnot, zero_mul, ite_eq_right hzf]
    rw [hlhs, hrhs]
    refine Finset.sum_nbij' (fun z => restrictA z) (fun z => splice z x)
      (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp [restrictA, hj]⟩)
      (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp [splice, hj]⟩)
      (fun z hz => by
        funext j; by_cases hj : j ∈ A
        · simp [splice, restrictA, hj]
        · simp [splice, hj, (Finset.mem_filter.mp hz).2 j hj])
      (fun z hz => by
        funext j; by_cases hj : j ∈ A
        · simp [splice, restrictA, hj]
        · simp [restrictA, hj, (Finset.mem_filter.mp hz).2 j hj])
      (fun z _ => by
        have hrr : restrictA (restrictA z) = restrictA z := by
          funext i; by_cases hi : i ∈ A <;> simp [restrictA, hi]
        rw [hrr])
  · rw [ite_eq_right hout]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [hM x z, hN z y]
    by_cases h1 : ∀ j ∉ A, x j = z j
    · have h2 : ¬ ∀ j ∉ A, z j = y j := fun h => hout fun j hj => (h1 j hj).trans (h j hj)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Two operators acting on disjoint qubit subsets commute. -/
theorem ActsOn.comm_of_disjoint {n : ℕ} {A B : Finset (Fin n)}
    {M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : ActsOn A M) (hN : ActsOn B N) (hdisj : Disjoint A B) :
    M * N = N * M := by
  ext x y
  simp only [Matrix.mul_apply]
  let zL : Fin n → Bool := fun i => if i ∈ A then y i else x i
  let zR : Fin n → Bool := fun i => if i ∈ B then y i else x i
  have hAB : ∀ i ∈ A, i ∉ B := fun i hi => Finset.disjoint_left.mp hdisj hi
  have hBA : ∀ i ∈ B, i ∉ A := fun i hi => Finset.disjoint_right.mp hdisj hi
  by_cases hout : ∀ j, j ∉ A → j ∉ B → x j = y j
  · rw [Finset.sum_eq_single zL, Finset.sum_eq_single zR]
    · rw [hM x zL, hN zL y, hN x zR, hM zR y]
      have h1 : ∀ j ∉ A, x j = zL j := fun j hj => by simp [zL, hj]
      have h2 : ∀ j ∉ B, zL j = y j := fun j hj => by
        by_cases hjA : j ∈ A
        · simp [zL, hjA]
        · simp [zL, hjA, hout j hjA hj]
      have h3 : ∀ j ∉ B, x j = zR j := fun j hj => by simp [zR, hj]
      have h4 : ∀ j ∉ A, zR j = y j := fun j hj => by
        by_cases hjB : j ∈ B
        · simp [zR, hjB]
        · simp [zR, hjB, hout j hj hjB]
      have hzLA : (fun i => if i ∈ A then zL i else false) =
          (fun i => if i ∈ A then y i else false) := by
        funext i; by_cases hi : i ∈ A <;> simp [zL, hi]
      have hzLB : (fun i => if i ∈ B then zL i else false) =
          (fun i => if i ∈ B then x i else false) := by
        funext i; by_cases hi : i ∈ B <;> simp [zL, hi, hBA]
      have hzRB : (fun i => if i ∈ B then zR i else false) =
          (fun i => if i ∈ B then y i else false) := by
        funext i; by_cases hi : i ∈ B <;> simp [zR, hi]
      have hzRA : (fun i => if i ∈ A then zR i else false) =
          (fun i => if i ∈ A then x i else false) := by
        funext i; by_cases hi : i ∈ A <;> simp [zR, hi, hAB]
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4,
        hzLA, hzLB, hzRB, hzRA, mul_comm]
    · intro z _ hz
      rw [hN x z, hM z y]
      by_cases h1 : ∀ j ∉ B, x j = z j
      · by_cases h2 : ∀ j ∉ A, z j = y j
        · exfalso; apply hz; funext i
          by_cases hiB : i ∈ B
          · simp [zR, hiB, h2 i (hBA i hiB)]
          · simp [zR, hiB, (h1 i hiB).symm]
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ zR) h
    · intro z _ hz
      rw [hM x z, hN z y]
      by_cases h1 : ∀ j ∉ A, x j = z j
      · by_cases h2 : ∀ j ∉ B, z j = y j
        · exfalso; apply hz; funext i
          by_cases hiA : i ∈ A
          · simp [zL, hiA, h2 i (hAB i hiA)]
          · simp [zL, hiA, (h1 i hiA).symm]
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ zL) h
  · have hlhs : ∑ z, M x z * N z y = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [hM x z, hN z y]
      by_cases h1 : ∀ j ∉ A, x j = z j
      · have h2 : ¬ ∀ j ∉ B, z j = y j := fun h =>
          hout fun j hjA hjB => (h1 j hjA).trans (h j hjB)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    have hrhs : ∑ z, N x z * M z y = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [hN x z, hM z y]
      by_cases h1 : ∀ j ∉ B, x j = z j
      · have h2 : ¬ ∀ j ∉ A, z j = y j := fun h =>
          hout fun j hjA hjB => (h1 j hjB).trans (h j hjA)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    rw [hlhs, hrhs]

/-- Conjugating an operator `M` acting on `A` by a gate `g` leaves `M` unchanged if
`gateWireSet g` is disjoint from `A`, and otherwise keeps its support within
`A ∪ gateWireSet g`. -/
theorem actsOn_conj_placedGate {n : ℕ} {A : Finset (Fin n)}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : ActsOn A M) (g : PlacedGate n) :
    (Disjoint A (gateWireSet g) →
      (g.matrix : Matrix _ _ ℂ) * M * (g.matrix : Matrix _ _ ℂ)ᴴ = M) ∧
    ActsOn (A ∪ gateWireSet g)
      ((g.matrix : Matrix _ _ ℂ) * M * (g.matrix : Matrix _ _ ℂ)ᴴ) := by
  have hg := actsOn_placedGate g
  constructor
  · intro hdisj
    have hunit : g.matrix.1 * g.matrix.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp g.matrix.2
    have hcomm : g.matrix.1 * M = M * g.matrix.1 := (hM.comm_of_disjoint hg hdisj).symm
    change g.matrix.1 * M * g.matrix.1ᴴ = M
    rw [hcomm, Matrix.mul_assoc, hunit, Matrix.mul_one]
  · exact ((hg.mono Finset.subset_union_right).mul (hM.mono Finset.subset_union_left)).mul
      (hg.conjTranspose.mono Finset.subset_union_right)

/-- Forward support propagation through one parallel layer of pairwise disjoint at-most-2-qubit
gates: the support grows to `A ∪ ⋃_{g ∈ L, ¬Disjoint A (gateWireSet g)} gateWireSet g`, of size
at most `2 * |A|`. -/
theorem actsOn_conj_layer {n : ℕ} (L : QuantumLayer n) {A : Finset (Fin n)}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : ActsOn A M) :
    ∃ A' : Finset (Fin n), A'.card ≤ 2 * A.card ∧
      ActsOn A' ((Cslib.Quantum.Circuit.matrix L.gates : Matrix _ _ ℂ) * M *
        (Cslib.Quantum.Circuit.matrix L.gates : Matrix _ _ ℂ)ᴴ) := by
  -- Prove by induction on the gate list, tracking that remaining gates are disjoint from the
  -- already-processed gate wires.
  suffices h : ∀ (gs : List (PlacedGate n)),
      (∀ g ∈ gs, g.arity ≤ 2) →
      (gs.Pairwise fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j) →
      ∀ (B : Finset (Fin n)) (N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
        ActsOn B N →
        ∃ B' : Finset (Fin n),
          B' ⊆ B ∪ (gs.filter fun g => ¬ Disjoint B (gateWireSet g)).foldr
            (fun g acc => gateWireSet g ∪ acc) ∅ ∧
          B'.card ≤ B.card + (B ∩ gs.foldr (fun g acc => gateWireSet g ∪ acc) ∅).card ∧
          ActsOn B' ((Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ) * N *
            (Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ)ᴴ) by
    obtain ⟨A', _, hcard, hacts⟩ := h L.gates L.arity_le_two L.pairwise_disjoint A M hM
    refine ⟨A', hcard.trans ?_, hacts⟩
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A)
      (s₂ := L.gates.foldr (fun g acc => gateWireSet g ∪ acc) ∅))
    omega
  intro gs har hpw
  induction gs with
  | nil =>
    intro B N hN
    refine ⟨B, Finset.subset_union_left, by simp, ?_⟩
    simpa using hN
  | cons g gs ih =>
    intro B N hN
    obtain ⟨hg_pw, hgs_pw⟩ := List.pairwise_cons.mp hpw
    have hg_ar : g.arity ≤ 2 := har g List.mem_cons_self
    have hgs_ar : ∀ g' ∈ gs, g'.arity ≤ 2 := fun g' hg' => har g' (List.mem_cons_of_mem _ hg')
    have hdisj_tail : Disjoint (gateWireSet g)
        (gs.foldr (fun g' acc => gateWireSet g' ∪ acc) ∅) := by
      rw [Finset.disjoint_left]
      intro q hq htail
      simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and] at hq
      obtain ⟨i, rfl⟩ := hq
      have : ∀ (l : List (PlacedGate n)),
          (∀ g' ∈ l, ∀ i j, g.wires i ≠ g'.wires j) →
          g.wires i ∉ l.foldr (fun g' acc => gateWireSet g' ∪ acc) ∅ := by
        intro l hl
        induction l with
        | nil => simp
        | cons g' l ihl =>
          simp only [List.foldr_cons, Finset.mem_union, not_or]
          refine ⟨?_, ihl fun g'' hg'' => hl g'' (List.mem_cons_of_mem _ hg'')⟩
          simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro j hj
          exact hl g' List.mem_cons_self i j hj.symm
      exact this gs hg_pw htail
    have hconj_eq :
        ((Cslib.Quantum.Circuit.matrix (g :: gs) : Matrix _ _ ℂ) * N *
          (Cslib.Quantum.Circuit.matrix (g :: gs) : Matrix _ _ ℂ)ᴴ) =
        (Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ) *
          ((g.matrix : Matrix _ _ ℂ) * N * (g.matrix : Matrix _ _ ℂ)ᴴ) *
          (Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ)ᴴ := by
      simp only [Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    rw [hconj_eq]
    by_cases hdisj : Disjoint B (gateWireSet g)
    · have hfix := (actsOn_conj_placedGate hN g).1 hdisj
      rw [hfix]
      obtain ⟨B', hB'sub, hB'card, hB'acts⟩ := ih hgs_ar hgs_pw B N hN
      refine ⟨B', ?_, ?_, hB'acts⟩
      · refine hB'sub.trans (Finset.union_subset_union_right ?_)
        simp [hdisj]
      · refine hB'card.trans (Nat.add_le_add_left ?_ _)
        exact Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_right)
    · have hstep := (actsOn_conj_placedGate hN g).2
      obtain ⟨B', hB'sub, hB'card, hB'acts⟩ := ih hgs_ar hgs_pw (B ∪ gateWireSet g) _ hstep
      have hsame_inter : (B ∪ gateWireSet g) ∩ gs.foldr (fun g' acc => gateWireSet g' ∪ acc) ∅ =
          B ∩ gs.foldr (fun g' acc => gateWireSet g' ∪ acc) ∅ := by
        ext q
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hq | hqg, hqt⟩
          · exact ⟨hq, hqt⟩
          · exact absurd hqt (Finset.disjoint_left.mp hdisj_tail hqg)
        · rintro ⟨hq, hqt⟩
          exact ⟨Or.inl hq, hqt⟩
      have hfilter_eq :
          (gs.filter fun g' => ¬ Disjoint (B ∪ gateWireSet g) (gateWireSet g')) =
          (gs.filter fun g' => ¬ Disjoint B (gateWireSet g')) := by
        refine List.filter_congr fun g' hg' => ?_
        have hgg' : Disjoint (gateWireSet g) (gateWireSet g') := by
          rw [Finset.disjoint_left]
          intro q hq hq'
          simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and] at hq hq'
          obtain ⟨i, rfl⟩ := hq
          obtain ⟨j, hj⟩ := hq'
          exact hg_pw g' hg' i j hj.symm
        by_cases hBg' : Disjoint B (gateWireSet g')
        · simp [hgg', hBg']
        · simp [hBg']
      have hBg_pos : 1 ≤ (B ∩ gateWireSet g).card := by
        rw [Finset.one_le_card]
        exact Finset.not_disjoint_iff_nonempty_inter.mp hdisj
      have hcard_union : (B ∪ gateWireSet g).card ≤ B.card + (B ∩ gateWireSet g).card := by
        have h1 := Finset.card_union_add_card_inter B (gateWireSet g)
        have h2 : (gateWireSet g).card ≤ 2 := by rw [card_gateWireSet]; exact hg_ar
        omega
      have hsplit : (B ∩ (gateWireSet g ∪ gs.foldr (fun g' acc => gateWireSet g' ∪ acc) ∅)).card =
          (B ∩ gateWireSet g).card +
            (B ∩ gs.foldr (fun g' acc => gateWireSet g' ∪ acc) ∅).card := by
        rw [Finset.inter_union_distrib_left]
        exact Finset.card_union_of_disjoint
          (hdisj_tail.mono Finset.inter_subset_right Finset.inter_subset_right)
      refine ⟨B', ?_, ?_, hB'acts⟩
      · rw [hfilter_eq] at hB'sub
        refine hB'sub.trans ?_
        simp only [List.filter_cons, hdisj, not_false_eq_true, decide_true, ↓reduceIte,
          List.foldr_cons]
        intro q hq
        simp only [Finset.mem_union] at hq ⊢
        tauto
      · rw [hsame_inter] at hB'card
        simp only [List.foldr_cons]
        rw [hsplit]
        omega

/-- Forward support propagation through a depth-`t` layered 2-qubit circuit:
`|A_t| ≤ |A| · 2^t`. -/
theorem actsOn_conj_layeredQCircuit {n : ℕ} (C : LayeredQCircuit n) {A : Finset (Fin n)}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : ActsOn A M) :
    ∃ A' : Finset (Fin n), A'.card ≤ A.card * 2 ^ C.depth ∧
      ActsOn A' ((C.matrix : Matrix _ _ ℂ) * M * (C.matrix : Matrix _ _ ℂ)ᴴ) := by
  induction C generalizing A M with
  | nil =>
    refine ⟨A, by simp [LayeredQCircuit.depth_nil], ?_⟩
    simpa [LayeredQCircuit.matrix_nil] using hM
  | cons L C ih =>
    obtain ⟨A₁, hA₁card, hA₁acts⟩ := actsOn_conj_layer L hM
    obtain ⟨A₂, hA₂card, hA₂acts⟩ := ih hA₁acts
    refine ⟨A₂, ?_, ?_⟩
    · calc
        A₂.card ≤ A₁.card * 2 ^ LayeredQCircuit.depth C := hA₂card
        _ ≤ (2 * A.card) * 2 ^ LayeredQCircuit.depth C := Nat.mul_le_mul_right _ hA₁card
        _ = A.card * 2 ^ LayeredQCircuit.depth (L :: C) := by
            simp only [LayeredQCircuit.depth_cons, pow_succ]; ring
    · have hmat : ((LayeredQCircuit.matrix (L :: C) : Matrix _ _ ℂ) * M *
            (LayeredQCircuit.matrix (L :: C) : Matrix _ _ ℂ)ᴴ) =
          (LayeredQCircuit.matrix C : Matrix _ _ ℂ) *
            ((Cslib.Quantum.Circuit.matrix L.gates : Matrix _ _ ℂ) * M *
              (Cslib.Quantum.Circuit.matrix L.gates : Matrix _ _ ℂ)ᴴ) *
            (LayeredQCircuit.matrix C : Matrix _ _ ℂ)ᴴ := by
        simp only [LayeredQCircuit.matrix_cons, Submonoid.coe_mul, Matrix.conjTranspose_mul,
          Matrix.mul_assoc]
      rw [hmat]
      exact hA₂acts

/-- If `M` acts only on a proper subset `A` of qubits (`j ∉ A`), then `tr[Z_{[n]} M] = 0`. -/
theorem trace_pauliZ_univ_mul_eq_zero_of_actsOn {n : ℕ} {A : Finset (Fin n)}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : ActsOn A M)
    {j : Fin n} (hj : j ∉ A) :
    (pauliZ Finset.univ * M).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZ_apply]
  have hdiag : ∀ x : Fin n → Bool,
      ∑ y, (if x = y then chi ℂ Finset.univ x else 0) * M y x =
        chi ℂ Finset.univ x * M x x := fun x => by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp_rw [hdiag]
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x j (!x j)
  have hflip_inv : Function.Involutive flip := fun x => by
    funext i
    by_cases hi : i = j
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hflip_M : ∀ x, M (flip x) (flip x) = M x x := fun x => by
    rw [hM (flip x) (flip x), hM x x, ite_eq_left (fun _ _ => rfl), ite_eq_left (fun _ _ => rfl)]
    have hres : (fun i => if i ∈ A then flip x i else false) =
        (fun i => if i ∈ A then x i else false) := by
      funext i
      by_cases hi : i ∈ A
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [flip, hi, hij]
      · simp [hi]
    rw [hres]
  have hflip_chi : ∀ x, chi ℂ Finset.univ (flip x) = -chi ℂ Finset.univ x := fun x => by
    simp only [flip, chi_update_of_mem (Finset.mem_univ j)]
    rw [chi_eq_neg_one_pow_parityOn, ← chi_eq_neg_one_pow_parityOn]
    have hbase := chi_update_of_mem (R := ℂ) (Finset.mem_univ j) x (x j)
    rw [Function.update_eq_self] at hbase
    rw [hbase]
    cases x j <;> simp
  have hsum_neg : ∑ x : Fin n → Bool, chi ℂ Finset.univ x * M x x =
      -(∑ x : Fin n → Bool, chi ℂ Finset.univ x * M x x) := by
    have hperm : ∑ x : Fin n → Bool, chi ℂ Finset.univ (flip x) * M (flip x) (flip x) =
        ∑ x : Fin n → Bool, chi ℂ Finset.univ x * M x x :=
      Equiv.sum_comp (hflip_inv.toPerm flip) fun x => chi ℂ Finset.univ x * M x x
    conv_lhs => rw [← hperm]
    simp only [hflip_chi, hflip_M, neg_mul, Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * (∑ x : Fin n → Bool, chi ℂ Finset.univ x * M x x) = 0 := by
    linear_combination hsum_neg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Lemma 2 (Lightcone lemma, `lem:lightcone`)**: if `C` is a depth-`t` ancilla-free layered
2-qubit quantum circuit on `n` qubits and `|S| · 2^t < n`, then
`tr[Z_{[n]} U Z_S U†] = 0`. -/
theorem lightcone_lemma {n : ℕ} (C : LayeredQCircuit n) (S : Finset (Fin n))
    (hS : S.card * 2 ^ C.depth < n) :
    (pauliZ Finset.univ * (C.matrix : Matrix _ _ ℂ) * pauliZ S *
      (C.matrix : Matrix _ _ ℂ)ᴴ).trace = 0 := by
  obtain ⟨A, hAcard, hAacts⟩ := actsOn_conj_layeredQCircuit C (actsOn_pauliZ S)
  have hAlt : A.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt hAcard hS
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hAlt
  have hassoc : pauliZ Finset.univ * (C.matrix : Matrix _ _ ℂ) * pauliZ S *
      (C.matrix : Matrix _ _ ℂ)ᴴ =
      pauliZ Finset.univ *
        ((C.matrix : Matrix _ _ ℂ) * pauliZ S * (C.matrix : Matrix _ _ ℂ)ᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  exact trace_pauliZ_univ_mul_eq_zero_of_actsOn hAacts hj

/-! ### Theorem 1: Correlation bound for ancilla-free `QNC0` (`thm:ancilla-free`) -/

/-- **Theorem 1 (Correlation bound for ancilla-free `QNC0`, `thm:ancilla-free`)**:
for any `f : {0,1}^n → ℝ` and any depth-`t` ancilla-free `QNC0` circuit `C`,
`|E_x[⟨U† M_f U⟩_x · Par_n(x)]| ≤ (W^{≥ 2⁻ᵗ n}[f])^{1/2}` (hence in particular the signed
correlation satisfies the same upper bound). -/
theorem ancilla_free_abs_correlation_bound {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (C : LayeredQCircuit n) :
    |unitaryParityCorr C.matrix f| ≤
      Real.sqrt (fourierTailReal ((n : ℝ) / (2 : ℝ) ^ C.depth) f) := by
  let g : (Fin n → Bool) → ℝ := fun x => unitaryObsExpect (star C.matrix) (chi ℝ Finset.univ) x
  -- Step 1: Symmetry of correlation + Plancherel
  have hcorr : unitaryParityCorr C.matrix f =
      ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
    rw [unitaryParityCorr_eq_expect, (symmetry_of_correlation f (chi ℝ Finset.univ) C.matrix).1,
      expect_mul_eq_sum_fourierCoeff_mul]
  -- Step 2: Vanishing of low-degree Fourier coefficients of `g` by Lemma 1 & Lemma 2
  have hg_zero : ∀ S : Finset (Fin n), S.card * 2 ^ C.depth < n → fourierCoeff g S = 0 := by
    intro S hS
    have htr := (symmetry_of_correlation (chi ℝ Finset.univ) (chi ℝ S) (star C.matrix)).2
    change 𝔼 x : Fin n → Bool, unitaryObsExpect (star C.matrix) (chi ℝ Finset.univ) x *
      chi ℝ S x = 0
    rw [htr, vonNeumannObs_chi, vonNeumannObs_chi]
    have hS' : S.card * 2 ^ C.adjoint.depth < n := by rwa [LayeredQCircuit.depth_adjoint]
    have hlc := lightcone_lemma C.adjoint S hS'
    rw [LayeredQCircuit.matrix_adjoint] at hlc
    rw [hlc, Complex.zero_re, mul_zero]
  -- Step 3: Restrict the Plancherel sum to `|S| ≥ 2⁻ᵗ n`
  have hcond_iff : ∀ S : Finset (Fin n),
      (n : ℝ) / (2 : ℝ) ^ C.depth ≤ (S.card : ℝ) ↔ n ≤ S.card * 2 ^ C.depth := by
    intro S
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast Iff.rfl
  have hfilt : unitaryParityCorr C.matrix f =
      ∑ S : Finset (Fin n) with (n : ℝ) / (2 : ℝ) ^ C.depth ≤ (S.card : ℝ),
        fourierCoeff f S * fourierCoeff g S := by
    rw [hcorr, ← Finset.sum_subset
      (Finset.filter_subset (fun S : Finset (Fin n) =>
        (n : ℝ) / (2 : ℝ) ^ C.depth ≤ (S.card : ℝ)) Finset.univ)]
    intro S _ hnot
    have hlt : S.card * 2 ^ C.depth < n := by
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      have := mt (hcond_iff S).mpr (not_le.mpr (hnot (Finset.mem_univ S)))
      omega
    rw [hg_zero S hlt, mul_zero]
  -- Step 4: Cauchy-Schwarz + Parseval (`|g x| ≤ 1`)
  let T := Finset.univ.filter fun S : Finset (Fin n) =>
    (n : ℝ) / (2 : ℝ) ^ C.depth ≤ (S.card : ℝ)
  have hcs : |∑ S ∈ T, fourierCoeff f S * fourierCoeff g S| ^ 2 ≤
      (∑ S ∈ T, fourierCoeff f S ^ 2) * (∑ S ∈ T, fourierCoeff g S ^ 2) := by
    rw [sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq T (fourierCoeff f) (fourierCoeff g)
  have hg_le_one : ∀ x, |g x| ≤ 1 := fun x =>
    abs_unitaryObsExpect_le_one (star C.matrix) (fun y => by simp) x
  have hparseval : ∑ S ∈ T, fourierCoeff g S ^ 2 ≤ 1 :=
    sum_fourierCoeff_sq_le_one_of_abs_le_one hg_le_one T
  have hsq : |unitaryParityCorr C.matrix f| ^ 2 ≤
      fourierTailReal ((n : ℝ) / (2 : ℝ) ^ C.depth) f := by
    rw [hfilt]
    calc
      |∑ S ∈ T, fourierCoeff f S * fourierCoeff g S| ^ 2
        ≤ (∑ S ∈ T, fourierCoeff f S ^ 2) * (∑ S ∈ T, fourierCoeff g S ^ 2) := hcs
      _ ≤ (∑ S ∈ T, fourierCoeff f S ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hparseval (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = fourierTailReal ((n : ℝ) / (2 : ℝ) ^ C.depth) f := by
          simp [fourierTailReal_eq_sum, T]
  exact Real.le_sqrt_of_sq_le hsq

/-- **Theorem 1 (`thm:ancilla-free`)**, signed form directly matching `main.tex:342`. -/
theorem ancilla_free_correlation_bound {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (C : LayeredQCircuit n) :
    unitaryParityCorr C.matrix f ≤
      Real.sqrt (fourierTailReal ((n : ℝ) / (2 : ℝ) ^ C.depth) f) :=
  (le_abs_self _).trans (ancilla_free_abs_correlation_bound f C)

/-! ### Example 1: The "Trojan horse" function (`main.tex:413-434`) -/

/-- The "Trojan horse" Boolean function on `2 * m` bits (`main.tex:414-420`):
returns `parity` of the first `m` bits if the last `m` bits are all `false` (`+1`), and `false`
(`+1`) otherwise. -/
@[expose] def trojanHorse (m : ℕ) (x : Fin (2 * m) → Bool) : Bool :=
  if ∀ j : Fin m, x ⟨m + j.1, by omega⟩ = false then
    parityOn (Finset.univ.image fun i : Fin m => (⟨i.1, by omega⟩ : Fin (2 * m))) x
  else
    false

/-- The first half `[m]` inside `Fin (2 * m)`. -/
@[expose] def firstHalf (m : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.image fun i : Fin m => ⟨i.1, by omega⟩

/-- The second half `[m+1, 2m]` inside `Fin (2 * m)`. -/
@[expose] def secondHalf (m : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.image fun j : Fin m => ⟨m + j.1, by omega⟩

/-- `firstHalf m` and `secondHalf m` are disjoint. -/
theorem disjoint_firstHalf_secondHalf (m : ℕ) : Disjoint (firstHalf m) (secondHalf m) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [firstHalf, secondHalf, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have := congrArg Fin.val hj
  dsimp at this
  omega

/-- Every coordinate in `Fin (2 * m)` lies in either `firstHalf m` or `secondHalf m`. -/
theorem firstHalf_union_secondHalf (m : ℕ) : firstHalf m ∪ secondHalf m = Finset.univ := by
  ext a
  simp only [Finset.mem_union, firstHalf, secondHalf, Finset.mem_image, Finset.mem_univ, true_and,
    iff_true]
  by_cases ha : a.1 < m
  · exact Or.inl ⟨⟨a.1, ha⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨a.1 - m, by omega⟩, Fin.ext (by dsimp; omega)⟩

/-- Cardinality of `secondHalf m` is `m`. -/
theorem card_secondHalf (m : ℕ) : (secondHalf m).card = m := by
  rw [secondHalf, Finset.card_image_of_injective]
  · simp
  · intro i j h; exact Fin.ext (by simpa using congrArg Fin.val h)

/-- Exact Fourier coefficients of `signVal ∘ trojanHorse m` for `m ≥ 1` (sharp repair of the
index swap in `main.tex:423-428`, where `[m]` and `[m+1, 2m]` were swapped in the two middle
cases). -/
theorem fourierCoeff_trojanHorse {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 * m))) :
    fourierCoeff (fun x => signVal (trojanHorse m x)) S =
      if S = ∅ then 1 - (2 : ℝ)⁻¹ ^ m
      else if S ⊆ secondHalf m then -((2 : ℝ)⁻¹ ^ m)
      else if firstHalf m ⊆ S then (2 : ℝ)⁻¹ ^ m
      else 0 := by
  -- Express `signVal ∘ trojanHorse m` explicitly as a linear combination of characters.
  have hfun : (fun x => signVal (trojanHorse m x)) =
      fun x => 1 + (2 : ℝ)⁻¹ ^ m *
        ∑ T ∈ (secondHalf m).powerset, (chi ℝ (firstHalf m ∪ T) x - chi ℝ T x) := by
    funext x
    have hind : ∑ T ∈ (secondHalf m).powerset, chi ℝ T x =
        if ∀ j : Fin m, x ⟨m + j.1, by omega⟩ = false then (2 : ℝ) ^ m else 0 := by
      have h := sum_powerset_chi_mul_chi (R := ℝ) (secondHalf m) x (fun _ => false)
      have hcf (T : Finset (Fin (2 * m))) : chi ℝ T (fun _ => false) = 1 := by simp [chi]
      simp_rw [hcf, mul_one, card_secondHalf] at h
      rw [h]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h' j; exact h' ⟨m + j.1, by omega⟩ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      · intro h' a ha
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
        exact h' j
    have hsplit : ∑ T ∈ (secondHalf m).powerset, (chi ℝ (firstHalf m ∪ T) x - chi ℝ T x) =
        (chi ℝ (firstHalf m) x - 1) * ∑ T ∈ (secondHalf m).powerset, chi ℝ T x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hdisj : Disjoint (firstHalf m) T :=
        (disjoint_firstHalf_secondHalf m).mono_right (Finset.mem_powerset.mp hT)
      rw [chi_union hdisj]
      ring
    rw [hsplit, hind]
    simp only [trojanHorse]
    split_ifs with hx
    · rw [← mul_assoc, inv_pow, mul_comm ((2 : ℝ) ^ m)⁻¹, mul_assoc,
        inv_mul_cancel₀ (by positivity), mul_one, ← chi_eq_signVal_parityOn]
      change chi ℝ (firstHalf m) x = 1 + (chi ℝ (firstHalf m) x - 1)
      ring
    · simp
  -- Compute the `S`-th Fourier coefficient using character orthonormality.
  have hexp : (fun x => signVal (trojanHorse m x)) =
      fun x => ∑ U : Finset (Fin (2 * m)),
        ((if U = ∅ then (1 : ℝ) else 0) +
          (2 : ℝ)⁻¹ ^ m * (if firstHalf m ⊆ U then (1 : ℝ) else 0) -
          (2 : ℝ)⁻¹ ^ m * (if U ⊆ secondHalf m then (1 : ℝ) else 0)) * chi ℝ U x := by
    rw [hfun]
    funext x
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, chi_empty]
    have h1 : ∑ U : Finset (Fin (2 * m)),
        (2 : ℝ)⁻¹ ^ m * (if firstHalf m ⊆ U then (1 : ℝ) else 0) * chi ℝ U x =
        (2 : ℝ)⁻¹ ^ m * ∑ T ∈ (secondHalf m).powerset, chi ℝ (firstHalf m ∪ T) x := by
      simp only [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun U => U \ firstHalf m) (fun T => firstHalf m ∪ T)
        (fun U _ => Finset.mem_powerset.mpr fun a ha => by
          have ha' := Finset.mem_sdiff.mp ha
          have hu : a ∈ firstHalf m ∪ secondHalf m := by
            rw [firstHalf_union_secondHalf]; exact Finset.mem_univ a
          exact (Finset.mem_union.mp hu).resolve_left ha'.2)
        (fun T _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
        (fun U hU => Finset.union_sdiff_of_subset (Finset.mem_filter.mp hU).2)
        (fun T hT => Finset.union_sdiff_cancel_left
          ((disjoint_firstHalf_secondHalf m).mono_right (Finset.mem_powerset.mp hT)))
        (fun U hU => by
          have hsub := (Finset.mem_filter.mp hU).2
          rw [Finset.union_sdiff_of_subset hsub])
    have h2 : ∑ U : Finset (Fin (2 * m)),
        (2 : ℝ)⁻¹ ^ m * (if U ⊆ secondHalf m then (1 : ℝ) else 0) * chi ℝ U x =
        (2 : ℝ)⁻¹ ^ m * ∑ T ∈ (secondHalf m).powerset, chi ℝ T x := by
      simp only [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext U
      simp [Finset.mem_powerset]
    rw [h1, h2]
    ring
  rw [hexp, fourierCoeff_sum_mul_chi]
  have hmem0 : (⟨0, by omega⟩ : Fin (2 * m)) ∈ firstHalf m :=
    Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩
  by_cases h0 : S = ∅
  · subst h0
    have hfh : ¬ firstHalf m ⊆ ∅ := fun hsub => absurd (hsub hmem0) (Finset.notMem_empty _)
    simp [hfh]
  · by_cases hsec : S ⊆ secondHalf m
    · have hnotf : ¬ firstHalf m ⊆ S := fun hsub =>
        Finset.disjoint_left.mp (disjoint_firstHalf_secondHalf m) hmem0 (hsec (hsub hmem0))
      simp [h0, hsec, hnotf]
    · by_cases hfst : firstHalf m ⊆ S
      · simp [h0, hsec, hfst]
      · simp [h0, hsec, hfst]

/-- Counterexample witnessing the index swap in `main.tex:423-428` (Example 1): at `m = 1` and
`S = {0} ⊆ [1]`, the actual Fourier coefficient of `trojanHorse 1` is `+1/2`, whereas the literal
case `S ⊆ [m], S ≠ ∅` in `main.tex:425` gives `-1/2`. -/
theorem trojanHorse_literal_formula_counterexample :
    fourierCoeff (fun x => signVal (trojanHorse 1 x)) ({0} : Finset (Fin 2)) = (1 / 2 : ℝ) ∧
    ({0} : Finset (Fin 2)) ⊆ firstHalf 1 ∧
    ({0} : Finset (Fin 2)) ≠ ∅ ∧
    (1 / 2 : ℝ) ≠ -((2 : ℝ)⁻¹ ^ 1) := by
  have hfh : ({0} : Finset (Fin 2)) = firstHalf 1 := by
    ext i
    fin_cases i <;> simp [firstHalf]
  have hnotsec : ¬ ({0} : Finset (Fin 2)) ⊆ secondHalf 1 := by
    intro h
    have h0 : (0 : Fin 2) ∈ secondHalf 1 := h (Finset.mem_singleton_self 0)
    simp only [secondHalf, Finset.mem_image, Finset.mem_univ, true_and] at h0
    obtain ⟨j, hj⟩ := h0
    fin_cases j
    exact absurd hj (by decide)
  refine ⟨?_, hfh.le, Finset.singleton_ne_empty 0, by norm_num⟩
  rw [fourierCoeff_trojanHorse (m := 1) le_rfl {0},
    ite_eq_right (Finset.singleton_ne_empty 0), ite_eq_right hnotsec, ite_eq_left hfh.symm.le]
  norm_num

/-- Fourier tail bound for the Trojan horse function (`main.tex:429`): for every `t ≥ 1`,
`W^{≥ t}[trojanHorse m] ≤ 2 · 2⁻ᵐ = 2 · 2⁻ⁿ/²`. -/
theorem fourierTail_trojanHorse_le (m t : ℕ) (ht : 1 ≤ t) :
    fourierTail t (fun x => signVal (trojanHorse m x)) ≤ 2 * (2 : ℝ)⁻¹ ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [fourierTail_eq_sum]
    have hempty : Finset.univ.filter (fun S : Finset (Fin (2 * 0)) => t ≤ S.card) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hcard : S.card = 0 := by
        have := Finset.card_le_univ S
        simpa using this
      omega
    rw [hempty, Finset.sum_empty]
    positivity
  have hparseval := sum_fourierCoeff_sq_signVal (trojanHorse m)
  have hsub : Finset.univ.filter (fun S : Finset (Fin (2 * m)) => t ≤ S.card) ⊆
      Finset.univ.erase ∅ := by
    intro S hS
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ S⟩
    intro h0
    have := (Finset.mem_filter.mp hS).2
    rw [h0, Finset.card_empty] at this
    omega
  have hle : fourierTail t (fun x => signVal (trojanHorse m x)) ≤
      1 - fourierCoeff (fun x => signVal (trojanHorse m x)) ∅ ^ 2 := by
    rw [fourierTail_eq_sum]
    calc
      ∑ S with t ≤ S.card, fourierCoeff (fun x => signVal (trojanHorse m x)) S ^ 2
        ≤ ∑ S ∈ Finset.univ.erase ∅, fourierCoeff (fun x => signVal (trojanHorse m x)) S ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = (∑ S : Finset (Fin (2 * m)),
            fourierCoeff (fun x => signVal (trojanHorse m x)) S ^ 2) -
            fourierCoeff (fun x => signVal (trojanHorse m x)) ∅ ^ 2 := by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ ∅)]
      _ = 1 - fourierCoeff (fun x => signVal (trojanHorse m x)) ∅ ^ 2 := by rw [hparseval]
  rw [fourierCoeff_trojanHorse hm] at hle
  simp only [↓reduceIte] at hle
  have hsq_nonneg : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ m) ^ 2 := sq_nonneg _
  linarith

/-- For any ancilla-free depth-`d` circuit `C` on `2m` qubits (`m ≥ 1`), `trojanHorse m ∘ C` has
correlation at most `√(2 · 2⁻ᵐ)` with `Par_{2m}` (`main.tex:430`). -/
theorem trojanHorse_ancilla_free_corr_le {m : ℕ} (hm : 1 ≤ m) (C : LayeredQCircuit (2 * m)) :
    |unitaryParityCorr C.matrix (fun x => signVal (trojanHorse m x))| ≤
      Real.sqrt (2 * (2 : ℝ)⁻¹ ^ m) := by
  refine (ancilla_free_abs_correlation_bound _ C).trans ?_
  refine Real.sqrt_le_sqrt ?_
  have hsub : Finset.univ.filter (fun S : Finset (Fin (2 * m)) =>
      ((2 * m : ℕ) : ℝ) / (2 : ℝ) ^ C.depth ≤ (S.card : ℝ)) ⊆
      Finset.univ.filter (fun S : Finset (Fin (2 * m)) => 1 ≤ S.card) := by
    intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra h0
    have hcard : S.card = 0 := by omega
    have hpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) / (2 : ℝ) ^ C.depth := by
      have : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
      positivity
    rw [hcard, Nat.cast_zero] at hS
    linarith [hS.2]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans
    (fourierTail_trojanHorse_le m 1 le_rfl)

/-- On the other hand, a depth-`0` `QNC0` circuit with `m` zero ancillas composed with
`trojanHorse m` computes `Par_m` with correlation `1` (`main.tex:432-433`). -/
theorem trojanHorse_comp_qnc0_eq_parity (m : ℕ) :
    let C : QNC0Circuit m m :=
      { circuit := []
        advice := ket (fun _ : Fin m => false)
        norm_advice := norm_ket _ }
    C.HasZeroAncilla ∧ C.depth = 0 ∧
      channelParityCorr
        (fun z : Fin (m + m) → Bool =>
          trojanHorse m (fun i => z ⟨i.1, by omega⟩)) C.channel = 1 := by
  intro C
  refine ⟨rfl, rfl, ?_⟩
  rw [channelParityCorr_eq_expect]
  have hpt : ∀ x : Fin m → Bool,
      pmfSignExpect (channelComp (fun z : Fin (m + m) → Bool =>
        trojanHorse m (fun i => z ⟨i.1, by omega⟩)) C.channel x) =
      signVal (parity m x) := by
    intro x
    let z₀ : Fin (m + m) → Bool := Fin.append x (fun _ => false)
    have hstate : C.outputState x = ket z₀ := by
      ext z
      simp only [QNC0Circuit.outputState_eq, C, LayeredQCircuit.eval_nil,
        QNC0Circuit.initState_ofLp, ket_apply]
      have hiff : (z = z₀) ↔
          (∀ i : Fin m, z (Fin.castAdd m i) = x i) ∧
            (fun j : Fin m => z (Fin.natAdd m j)) = fun _ => false := by
        constructor
        · rintro rfl
          exact ⟨fun i => Fin.append_left _ _ i, funext fun j => Fin.append_right _ _ j⟩
        · rintro ⟨h1, h2⟩
          funext k
          refine Fin.addCases (fun i => ?_) (fun j => ?_) k
          · simp only [z₀, Fin.append_left]; exact h1 i
          · simp only [z₀, Fin.append_right]; exact congrFun h2 j
      by_cases h1 : ∀ i : Fin m, z (Fin.castAdd m i) = x i
      · by_cases h2 : (fun j : Fin m => z (Fin.natAdd m j)) = fun _ => false
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mpr ⟨h1, h2⟩)]
        · have hne : z ≠ z₀ := fun h => h2 (hiff.mp h).2
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hne]
      · have hne : z ≠ z₀ := fun h => h1 (hiff.mp h).1
        rw [ite_eq_right h1, ite_eq_right hne]
    have hch : C.channel x = PMF.pure z₀ := by
      ext z
      simp only [QNC0Circuit.channel_eq_measure, hstate, Cslib.Quantum.measure_apply, ket_apply,
        PMF.pure_apply]
      by_cases hz : z = z₀ <;> simp [hz]
    have htr : trojanHorse m (fun i => z₀ ⟨i.1, by omega⟩) = parity m x := by
      simp only [trojanHorse]
      have hsec : ∀ j : Fin m, z₀ ⟨m + j.1, by omega⟩ = false := fun j => by
        have heq : (⟨m + j.1, by omega⟩ : Fin (m + m)) = Fin.natAdd m j := Fin.ext rfl
        rw [heq]
        exact Fin.append_right x (fun _ => false) j
      rw [ite_eq_left hsec, parity, parityOn_eq_sum, parityOn_eq_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have heq : (⟨i.1, by omega⟩ : Fin (m + m)) = Fin.castAdd m i := Fin.ext rfl
        rw [heq]
        exact Fin.append_left x (fun _ => false) i
      · intro i _ j _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    have hmap : (PMF.pure z₀).map (fun z : Fin (m + m) → Bool =>
        trojanHorse m (fun i => z ⟨i.1, by omega⟩)) = PMF.pure (parity m x) := by
      rw [← htr]
      simp [PMF.map]
    rw [pmfSignExpect_eq_expect, pmfExpect_eq_sum, channelComp_eq_map, hch, hmap]
    rw [Fintype.sum_bool]
    cases parity m x <;> simp
  simp_rw [hpt, signVal_mul_self]
  simp

/-! ### Non-degenerate witness for Section 1 -/

/-- Non-degenerate joint-hypothesis witness for Lemma 2 (`lightcone_lemma`) and Theorem 1
(`ancilla_free_correlation_bound`) on a nontrivial `n = 4` circuit of depth `1` with two disjoint
CNOT gates. -/
theorem section1_nonvacuity_witness :
    ∃ (C : LayeredQCircuit 4) (S : Finset (Fin 4)),
      C.depth = 1 ∧ S.card = 1 ∧ S.card * 2 ^ C.depth < 4 ∧
      (pauliZ Finset.univ * (C.matrix : Matrix _ _ ℂ) * pauliZ S *
        (C.matrix : Matrix _ _ ℂ)ᴴ).trace = 0 := by
  let w₁ : Fin 2 ↪ Fin 4 := ⟨![0, 1], by decide⟩
  let w₂ : Fin 2 ↪ Fin 4 := ⟨![2, 3], by decide⟩
  let g₁ : PlacedGate 4 := ⟨2, Gate.cnot, w₁⟩
  let g₂ : PlacedGate 4 := ⟨2, Gate.cnot, w₂⟩
  let L : QuantumLayer 4 :=
    { gates := [g₁, g₂]
      arity_le_two := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact le_rfl
        · rw [List.mem_singleton.mp hg]
      pairwise_disjoint := by
        simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        intro i j
        fin_cases i <;> fin_cases j <;> decide }
  refine ⟨[L], {0}, rfl, Finset.card_singleton 0, by decide, ?_⟩
  exact lightcone_lemma [L] {0} (by decide)

end Papers.arxiv_2311_13679
