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

public import Papers.arxiv_2301_00995.IdealCircuitBounds
public import Papers.arxiv_2301_00995.QuantumNorms
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Sampling `(X, majmod_p(X) ⊕ parity(X))` using a GHZ state

Formalizes Section 5 of `arXiv:2301.00995`: `ghzState`, `hadamardLayer`, Lemma 5.1
(`lem_NUrot_identity` + `counterexample_lem_NUrot_identity_phaseless`), Theorem 5.2
(`thm_NUrot_majmod_sampling`), Lemma 5.5 / Corollary 5.6, Theorem 5.12 (`thm_Urot_majmod_sampling`),
and `half_sub_inv_pi_gt_one_sixth`.
-/

public section

namespace Papers.arxiv_2301_00995

open Finset Matrix
open scoped Cslib.Probability.PMF

/-! ### GHZ state and Hadamard layer -/

/-- The `n`-qubit GHZ state `|GHZ_n⟩ = (|0^n⟩ + |1^n⟩) / √2`. -/
@[expose] noncomputable def ghzState (n : ℕ) : Cslib.Quantum.Qubits n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (Cslib.Quantum.ket (fun _ : Fin n => false) + Cslib.Quantum.ket (fun _ : Fin n => true))

theorem ghzState_apply {n : ℕ} (y : Fin n → Bool) :
    (ghzState n).ofLp y =
      ((Real.sqrt 2)⁻¹ : ℂ) *
        ((if y = fun _ => false then 1 else 0) + (if y = fun _ => true then 1 else 0)) := by
  simp [ghzState, Cslib.Quantum.ket_apply, mul_add]

theorem norm_ghzState {n : ℕ} (hn : 0 < n) : ‖ghzState n‖ = 1 := by
  have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  have hsq : ‖ghzState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ y : Fin n → Bool,
        ‖(ghzState n).ofLp y‖ ^ 2 =
          if y = (fun _ => false) ∨ y = (fun _ => true) then (1 / 2 : ℝ) else 0 := by
      intro y
      rw [ghzState_apply]
      by_cases h0 : y = fun _ => false
      · subst h0
        simp only [hne, ↓reduceIte, add_zero, mul_one, true_or]
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      · by_cases h1 : y = fun _ => true
        · subst h1
          simp only [h0, ↓reduceIte, zero_add, mul_one, or_true]
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
            inv_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        · simp [h0, h1]
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hfilt : (Finset.univ.filter fun y : Fin n → Bool =>
        y = (fun _ => false) ∨ y = (fun _ => true)) =
        {(fun _ => false), (fun _ => true)} := by
      ext y; simp
    rw [hfilt, Finset.card_pair hne]
    norm_num
  nlinarith [norm_nonneg (ghzState n)]

/-- Single-wire embedding `Fin 1 ↪ Fin n` selecting qubit `i`. -/
@[expose] def wireEmb {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- A parallel layer of Hadamard gates on all `n` qubits. -/
@[expose] noncomputable def hadamardLayer (n : ℕ) : List (Cslib.Quantum.PlacedGate n) :=
  (List.finRange n).map fun i => ⟨1, Cslib.Quantum.Gate.hadamard, wireEmb i⟩

theorem hadamardLayer_disjoint (n : ℕ) :
    (hadamardLayer n).Pairwise fun g₁ g₂ => ∀ a b, g₁.wires a ≠ g₂.wires b := by
  unfold hadamardLayer
  rw [List.pairwise_map]
  refine (List.nodup_finRange n).imp ?_
  intro i j hij _ _
  exact hij

/-- Matrix entries of a full Hadamard layer: `⟨y | H^{⊗ n} | x⟩ = 2^{-n/2} (-1)^{x · y}`. -/
theorem matrix_hadamardLayer_apply (n : ℕ) (y x : Fin n → Bool) :
    (Cslib.Quantum.Circuit.matrix (hadamardLayer n) : Matrix _ _ ℂ) y x =
      ∏ i : Fin n, (if y i && x i then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
  have hflat : hadamardLayer n =
      ((List.finRange n).map wireEmb).flatMap
        (Cslib.Quantum.Circuit.mapWires · [⟨1, Cslib.Quantum.Gate.hadamard,
          Function.Embedding.refl _⟩]) := by
    simp only [hadamardLayer, List.flatMap_map, Cslib.Quantum.Circuit.mapWires,
      Cslib.Quantum.PlacedGate.mapWires, List.map_cons, List.map_nil, Function.Embedding.refl_trans]
    induction List.finRange n with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [hflat, Cslib.Quantum.Circuit.matrix_flatMap_mapWires]
  · have hall : ∀ j : Fin n, (∀ e ∈ (List.finRange n).map wireEmb, ∀ i : Fin 1, e i ≠ j) →
        y j = x j := by
      intro j hj
      exact absurd rfl (hj (wireEmb j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩) 0)
    split_ifs
    rw [List.map_map]
    have hprod : ((List.finRange n).map fun j : Fin n =>
        (Cslib.Quantum.Circuit.matrix
          [⟨1, Cslib.Quantum.Gate.hadamard, Function.Embedding.refl _⟩] : Matrix _ _ ℂ)
          (y ∘ wireEmb j) (x ∘ wireEmb j)).prod =
        ∏ j : Fin n, (if y j && x j then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
      rw [← Fin.prod_ofFn]
      have hlist : (List.finRange n).map (fun j : Fin n =>
          (Cslib.Quantum.Circuit.matrix
            [⟨1, Cslib.Quantum.Gate.hadamard, Function.Embedding.refl _⟩] : Matrix _ _ ℂ)
            (y ∘ wireEmb j) (x ∘ wireEmb j)) =
          List.ofFn (fun j : Fin n =>
            (if y j && x j then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)) := by
        rw [List.ofFn_eq_map]
        refine List.map_congr_left fun j _ => ?_
        simp [Cslib.Quantum.Circuit.matrix, Cslib.Quantum.PlacedGate.matrix_apply,
          Cslib.Quantum.Gate.hadamard_apply, wireEmb]
        rfl
      rw [hlist]
    exact hprod
  · rw [List.pairwise_map]
    refine (List.nodup_finRange n).imp ?_
    intro i j hij _ _
    exact hij

/-- Equation (`eq:Hadarmarded_GHZ`): `H^{⊗ (k + 1)} |GHZ_{k + 1}⟩` is the uniform superposition
over all even-parity `(k + 1)`-bit strings `(x, parity(x))`. -/
theorem eval_hadamardLayer_ghzState (k : ℕ) (x : Fin k → Bool) (b : Bool) :
    (Cslib.Quantum.Circuit.eval (hadamardLayer (k + 1)) (ghzState (k + 1))).ofLp (Fin.snoc x b) =
      if b = parity x then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k else 0 := by
  let v : Fin (k + 1) → Bool := Fin.snoc x b
  let Hmat : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
    Cslib.Quantum.Circuit.matrix (hadamardLayer (k + 1))
  change (Cslib.Quantum.Circuit.eval (hadamardLayer (k + 1)) (ghzState (k + 1))).ofLp v = _
  simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct]
  have hne : (fun _ : Fin (k + 1) => false) ≠ (fun _ : Fin (k + 1) => true) := by
    intro h; have := congrFun h 0; simp at this
  have hsum : ∑ z : Fin (k + 1) → Bool, Hmat v z * (ghzState (k + 1)).ofLp z =
      ((Real.sqrt 2)⁻¹ : ℂ) * (Hmat v (fun _ => false) + Hmat v (fun _ => true)) := by
    have hpt : ∀ z : Fin (k + 1) → Bool, Hmat v z * (ghzState (k + 1)).ofLp z =
        (if z = fun _ => false then ((Real.sqrt 2)⁻¹ : ℂ) * Hmat v (fun _ => false) else 0) +
        (if z = fun _ => true then ((Real.sqrt 2)⁻¹ : ℂ) * Hmat v (fun _ => true) else 0) := by
      intro z
      rw [ghzState_apply]
      by_cases h0 : z = fun _ => false
      · subst h0; simp [hne]; ring
      · by_cases h1 : z = fun _ => true
        · subst h1; simp [h0]; ring
        · simp [h0, h1]
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  change ∑ z : Fin (k + 1) → Bool, Hmat v z * (ghzState (k + 1)).ofLp z = _
  rw [hsum]
  dsimp only [Hmat]
  rw [matrix_hadamardLayer_apply, matrix_hadamardLayer_apply]
  have h0 : ∏ i : Fin (k + 1), (if v i && false then (-1 : ℂ) else 1) *
      ((Real.sqrt 2)⁻¹ : ℝ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k + 1) := by
    simp [Finset.prod_const]
  have h1 : ∏ i : Fin (k + 1), (if v i && true then (-1 : ℂ) else 1) *
      ((Real.sqrt 2)⁻¹ : ℝ) =
      ((-1 : ℂ) ^ (hammingWeight v)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simp only [hammingWeight_eq]
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => by cases v i <;> simp
  rw [h0, h1]
  have hhw : hammingWeight v = hammingWeight x + b.toNat := by
    simp only [hammingWeight_eq]
    rw [Fin.sum_univ_castSucc]
    simp [v, Fin.snoc_castSucc, Fin.snoc_last]
  have hsign : (-1 : ℂ) ^ (hammingWeight v) = if b = parity x then 1 else -1 := by
    rw [hhw, pow_add]
    have hpx : (-1 : ℂ) ^ (hammingWeight x) = if parity x then -1 else 1 := by
      simp only [parity_eq, intParity_eq]
      rcases Int.emod_two_eq_zero_or_one (hammingWeight x : ℤ) with h | h
      · have hev : Even (hammingWeight x) := by
          rw [even_iff_two_dvd]; exact_mod_cast Int.dvd_iff_emod_eq_zero.mpr h
        simp [h, hev.neg_one_pow]
      · have hodd : Odd (hammingWeight x) := by rw [Nat.odd_iff]; omega
        simp [h, hodd.neg_one_pow]
    rw [hpx]
    cases b <;> cases parity x <;> simp
  rw [hsign]
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  split_ifs
  · push_cast
    rw [one_mul, ← two_mul, pow_succ', ← mul_assoc, mul_comm ((Real.sqrt 2 : ℂ)⁻¹) 2,
      mul_assoc, ← mul_assoc ((Real.sqrt 2 : ℂ)⁻¹), hsq2]
    ring
  · ring

/-! ### Lemma 5.1 (`lem:NUrot_identity`) with exact phase and counterexample witness -/

/-- Lemma 5.1 (`lem:NUrot_identity`), with exact phase `(-I)^{x.toNat}`:
`⟨x|_2 (A_θ†)_2 CNOT_{2, 1} |ψ⟩_1 |+⟩_2 = (1 / √2) exp(i θ x X) X^x |ψ⟩_1
= ((-I)^x / √2) exp(i (θ + π / 2) x X) |ψ⟩_1`. -/
theorem lem_NUrot_identity (θ : ℝ) (x : Bool) (ψ : Bool → ℂ) (y : Bool) :
    (∑ b₁ : Bool, (nuRot θ)ᴴ x b₁ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ (xor y b₁)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (expPauliX (if x then θ else 0) *ᵥ (fun z => ψ (xor z x))) y ∧
    (∑ b₁ : Bool, (nuRot θ)ᴴ x b₁ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ (xor y b₁)) =
      ((-Complex.I) ^ x.toNat * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        (expPauliX (if x then θ + Real.pi / 2 else 0) *ᵥ ψ) y := by
  have hnu : ∀ b₁ : Bool, (nuRot θ)ᴴ x b₁ = expPauliX (if x then θ else 0) x b₁ := by
    intro b₁
    simp only [Matrix.conjTranspose_apply, nuRot_apply]
    cases x <;> cases b₁ <;>
      simp [expPauliX_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp_rw [hnu]
  constructor
  · cases x <;> cases y <;>
      simp [Matrix.mulVec, dotProduct, expPauliX_apply] <;> ring
  · have hcos : Complex.cos ((θ : ℂ) + (Real.pi : ℂ) / 2) = -Complex.sin (θ : ℂ) := by
      rw [show (θ : ℂ) + (Real.pi : ℂ) / 2 = ((θ + Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, Real.cos_add_pi_div_two, Complex.ofReal_neg, Complex.ofReal_sin]
    have hsin : Complex.sin ((θ : ℂ) + (Real.pi : ℂ) / 2) = Complex.cos (θ : ℂ) := by
      rw [show (θ : ℂ) + (Real.pi : ℂ) / 2 = ((θ + Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Real.sin_add_pi_div_two, Complex.ofReal_cos]
    cases x with
    | false =>
      cases y <;> simp [Matrix.mulVec, dotProduct, expPauliX_apply]
    | true =>
      cases y <;>
        simp [Matrix.mulVec, dotProduct, expPauliX_apply, hcos, hsin] <;> ring_nf <;>
        simp [Complex.I_sq]

/-- Witness that the literal phaseless equality in Lemma 5.1 differs by a global phase factor `i`
when `x = true` (`θ = 0`, `ψ = |0⟩`, `y = true`). -/
theorem counterexample_lem_NUrot_identity_phaseless :
    let ψ : Bool → ℂ := fun z => if z = false then 1 else 0
    (∑ b₁ : Bool, (nuRot 0)ᴴ true b₁ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ (xor true b₁)) ≠
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (expPauliX (0 + Real.pi / 2) *ᵥ ψ) true := by
  intro ψ h
  have h1 := (lem_NUrot_identity 0 true ψ true).1
  rw [h1] at h
  simp only [↓reduceIte] at h
  have h2 : (expPauliX 0 *ᵥ (fun z => ψ (xor z true))) true = 1 := by
    simp [Matrix.mulVec, dotProduct, expPauliX_apply, ψ]
  have h3 : (expPauliX (0 + Real.pi / 2) *ᵥ ψ) true = Complex.I := by
    simp [Matrix.mulVec, dotProduct, expPauliX_apply, ψ]
  rw [h2, h3, mul_one] at h
  have hne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by simp
  have hI : (1 : ℂ) = Complex.I :=
    (mul_left_cancel₀ hne (by simpa [mul_one] using h)).symm
  have him := congrArg Complex.im hI
  simp at him

/-! ### Lemma 5.5 (`lem:multi_NUrot-NUrot_circuit_equivalence`) -/

/-- Lemma 5.5 (`lem:multi_NUrot-NUrot_circuit_equivalence`): on `CNOT`-entangled `|+⟩^{⊗ m} |ψ⟩`,
applying `A_{m, θ}†` and projecting onto `⟨x|` produces the exact same 1-qubit state as applying
`(A_θ†)^{⊗ m}` and projecting onto `⟨x|`. -/
theorem lem_multi_NUrot_NUrot_circuit_equivalence {m : ℕ} (hm : 0 < m) (θ : ℝ)
    (x : Fin m → Bool) (ψ : Bool → ℂ) (y : Bool) :
    (∑ z : Fin m → Bool, (multiNuRot m θ)ᴴ x z * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
        ψ (xor y (parity z))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
        (expPauliX (θ * (hammingWeight x : ℝ)) *ᵥ (fun b => ψ (xor b (parity x)))) y := by
  -- Expand (multiNuRot m θ)ᴴ x z = ∏ j, expPauliX (if x (prevFin j) then θ else 0) (x j) (z j)
  have hadj : ∀ z : Fin m → Bool,
      (multiNuRot m θ)ᴴ x z =
        ∏ j : Fin m, expPauliX (if x (prevFin j) then θ else 0) (x j) (z j) := by
    intro z
    simp only [Matrix.conjTranspose_apply, multiNuRot_apply]
    rw [star_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h := congrFun (congrFun (expPauliX_conjTranspose (if x (prevFin j) then -θ else 0)) (x j))
      (z j)
    simp only [Matrix.conjTranspose_apply] at h
    rw [h]; split_ifs <;> simp
  -- Prove the general wire-by-wire identity for any angle assignment α : Fin m → ℝ
  have hgeneral : ∀ (k : ℕ) (α : Fin k → ℝ) (x' : Fin k → Bool) (φ : Bool → ℂ) (y' : Bool),
      (∑ z : Fin k → Bool,
          (∏ j : Fin k, expPauliX (α j) (x' j) (z j)) * φ (xor y' (parity z))) =
        (expPauliX (∑ j : Fin k, α j) *ᵥ (fun b => φ (xor b (parity x')))) y' := by
    intro k
    induction k with
    | zero =>
      intro α x' φ y'
      cases y' <;>
        simp [parity_eq, hammingWeight, intParity_eq, expPauliX_zero, Matrix.mulVec, dotProduct,
          Matrix.one_apply]
    | succ k ih =>
      intro α x' φ y'
      let splitK : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
        { toFun := fun z => (z 0, fun j => z j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun z => by ext i; cases i using Fin.cases <;> simp
          right_inv := fun ⟨a, r⟩ => by ext <;> simp }
      rw [← Equiv.sum_comp splitK.symm, Fintype.sum_prod_type]
      simp only [splitK, Equiv.coe_fn_symm_mk]
      have hpar_cons : ∀ (a : Bool) (r : Fin k → Bool),
          parity (Fin.cons a r) = xor a (parity r) := by
        intro a r
        simp only [parity_eq, hammingWeight_eq]
        rw [Fin.sum_univ_succ, Nat.cast_add, intParity_add]
        congr 1; cases a <;> simp [intParity_eq]
      have hstep : ∀ a : Bool,
          ∑ r : Fin k → Bool,
            (∏ j : Fin (k + 1), expPauliX (α j) (x' j) (Fin.cons (α := fun _ => Bool) a r j)) *
              φ (xor y' (parity (Fin.cons a r))) =
          expPauliX (α 0) (x' 0) a *
            (expPauliX (∑ j : Fin k, α j.succ) *ᵥ
              (fun b => φ (xor (xor y' a) (xor b (parity (fun j => x' j.succ)))))) false := by
        intro a
        have hpt : ∀ r : Fin k → Bool,
            (∏ j : Fin (k + 1), expPauliX (α j) (x' j) (Fin.cons (α := fun _ => Bool) a r j)) *
              φ (xor y' (parity (Fin.cons a r))) =
            expPauliX (α 0) (x' 0) a *
              ((∏ j : Fin k, expPauliX (α j.succ) (x' j.succ) (r j)) *
                (fun b => φ (xor (xor y' a) b)) (xor false (parity r))) := by
          intro r
          rw [Fin.prod_univ_succ, hpar_cons, Bool.false_xor, ← Bool.xor_assoc]
          simp [Fin.cons_zero, Fin.cons_succ]; ring
        rw [Finset.sum_congr rfl fun r _ => hpt r, ← Finset.mul_sum]
        congr 1
        exact ih (fun j => α j.succ) (fun j => x' j.succ) (fun b => φ (xor (xor y' a) b)) false
      rw [Finset.sum_congr rfl fun a _ => hstep a, Fin.sum_univ_succ]
      -- Simplify the sum over a : Bool using expPauliX_add
      have hpar_x : parity x' = xor (x' 0) (parity (fun j => x' j.succ)) := by
        have hx' : x' = Fin.cons (x' 0) (fun j => x' j.succ) := by
          ext i; cases i using Fin.cases <;> simp
        conv_lhs => rw [hx']
        exact hpar_cons _ _
      rw [hpar_x]
      cases h0 : x' 0 <;> cases y' <;> cases hpx : parity (fun j => x' j.succ) <;>
        simp [Matrix.mulVec, dotProduct, expPauliX_apply,
          Complex.cos_add, Complex.sin_add] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
  have hmul : ∑ z : Fin m → Bool, (multiNuRot m θ)ᴴ x z * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
        ψ (xor y (parity z)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
        ∑ z : Fin m → Bool, (∏ j : Fin m, expPauliX (if x (prevFin j) then θ else 0) (x j) (z j)) *
          ψ (xor y (parity z)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by rw [hadj]; ring
  rw [hmul, hgeneral]
  congr 2
  -- Show ∑ j : Fin m, (if x (prevFin j) then θ else 0) = θ * hammingWeight x
  have hprev_bij : Function.Bijective (prevFin (m := m)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro a b hab
    have hval : (a.1 + m - 1) % m = (b.1 + m - 1) % m := congrArg Fin.val hab
    apply Fin.ext
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · omega
    · have h1 : (a.1 + m - 1) % m = m - 1 := by
        rw [ha, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (b.1 + m - 1) % m = b.1 - 1 := by
        rw [show b.1 + m - 1 = (b.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (a.1 + m - 1) % m = a.1 - 1 := by
        rw [show a.1 + m - 1 = (a.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (b.1 + m - 1) % m = m - 1 := by
        rw [hb, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      omega
    · have h1 : (a.1 + m - 1) % m = a.1 - 1 := by
        rw [show a.1 + m - 1 = (a.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (b.1 + m - 1) % m = b.1 - 1 := by
        rw [show b.1 + m - 1 = (b.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
  congr 1
  change ∑ j : Fin m, (fun k => if x k then θ else 0)
      (Equiv.ofBijective prevFin hprev_bij j) = _
  rw [Equiv.sum_comp (Equiv.ofBijective prevFin hprev_bij) (fun j => if x j then θ else 0)]
  unfold hammingWeight
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by cases x j <;> simp

/-! ### Ideal non-unitary GHZ sampling state (Theorem 5.2 & Corollary 5.6) -/

/-- Matrix `((nuRot θ)ᴴ)^{⊗ k} ⊗ exp(-i π/4 X)` acting on `(k + 1)` qubits. -/
@[expose] noncomputable def idealGHZOperator (k : ℕ) (θ : ℝ) :
    Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
  fun y z =>
    (∏ i : Fin k, (nuRot θ)ᴴ (y i.castSucc) (z i.castSucc)) *
      expPauliX (-Real.pi / 4) (y (Fin.last k)) (z (Fin.last k))

/-- Output state of the ideal non-unitary circuit applied to `|GHZ_{k + 1}⟩`. -/
@[expose] noncomputable def idealGHZState (k : ℕ) (θ : ℝ) : Cslib.Quantum.Qubits (k + 1) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (idealGHZOperator k θ)
    (Cslib.Quantum.Circuit.eval (hadamardLayer (k + 1)) (ghzState (k + 1)))

/-- Exact amplitude formula for `idealGHZState k θ` at `Fin.snoc x b`. -/
theorem idealGHZState_apply (k : ℕ) (θ : ℝ) (x : Fin k → Bool) (b : Bool) :
    (idealGHZState k θ).ofLp (Fin.snoc x b) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k *
        expPauliX (-Real.pi / 4 + θ * (hammingWeight x : ℝ)) b (parity x) := by
  unfold idealGHZState
  simp only [toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct]
  rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp, Fintype.sum_prod_type_right]
  simp only [Fin.snocEquiv_apply]
  have hterm : ∀ z : Fin k → Bool,
      ∑ c : Bool, idealGHZOperator k θ (Fin.snoc x b) (Fin.snoc z c) *
        (Cslib.Quantum.Circuit.eval (hadamardLayer (k + 1)) (ghzState (k + 1))).ofLp
          (Fin.snoc z c) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k *
        ((∏ i : Fin k, expPauliX (if x i then θ else 0) (x i) (z i)) *
          expPauliX (-Real.pi / 4) b (parity z)) := by
    intro z
    simp_rw [eval_hadamardLayer_ghzState]
    rw [Finset.sum_eq_single (parity z)]
    · simp only [↓reduceIte, idealGHZOperator, Fin.snoc_castSucc, Fin.snoc_last]
      have hnu : ∀ i : Fin k, (nuRot θ)ᴴ (x i) (z i) =
        expPauliX (if x i then θ else 0) (x i) (z i) := by
        intro i; simp only [Matrix.conjTranspose_apply, nuRot_apply]
        cases x i <;> cases z i <;>
          simp [expPauliX_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp_rw [hnu]; ring
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.mul_sum]
  congr 1
  -- Apply the same wire-by-wire evaluation with φ(c) = expPauliX (-π/4) b c
  have hwire : ∀ (r : ℕ) (α : Fin r → ℝ) (x' : Fin r → Bool) (γ : ℝ) (b' : Bool),
      ∑ z : Fin r → Bool,
          (∏ i : Fin r, expPauliX (α i) (x' i) (z i)) * expPauliX γ b' (parity z) =
        expPauliX (γ + ∑ i : Fin r, α i) b' (parity x') := by
    intro r
    induction r with
    | zero =>
      intro α x' γ b'
      simp [parity_eq, hammingWeight, intParity_eq]
    | succ r ih =>
      intro α x' γ b'
      let splitR : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
        { toFun := fun z => (z 0, fun j => z j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun z => by ext i; cases i using Fin.cases <;> simp
          right_inv := fun ⟨a, q⟩ => by ext <;> simp }
      rw [← Equiv.sum_comp splitR.symm, Fintype.sum_prod_type]
      simp only [splitR, Equiv.coe_fn_symm_mk]
      have hpar_cons : ∀ (a : Bool) (q : Fin r → Bool),
          parity (Fin.cons a q) = xor a (parity q) := by
        intro a q; simp only [parity_eq, hammingWeight_eq]
        rw [Fin.sum_univ_succ, Nat.cast_add, intParity_add]
        congr 1; cases a <;> simp [intParity_eq]
      have hstep : ∀ a : Bool,
          ∑ q : Fin r → Bool,
            (∏ i : Fin (r + 1), expPauliX (α i) (x' i) (Fin.cons (α := fun _ => Bool) a q i)) *
              expPauliX γ b' (parity (Fin.cons a q)) =
          expPauliX (α 0) (x' 0) a *
            expPauliX (γ + ∑ i : Fin r, α i.succ) (xor b' a) (parity (fun i => x' i.succ)) := by
        intro a
        have hsym : ∀ c : Bool, expPauliX γ b' (xor a c) = expPauliX γ (xor b' a) c := by
          intro c; cases a <;> cases b' <;> cases c <;> simp [expPauliX_apply]
        have hpt : ∀ q : Fin r → Bool,
            (∏ i : Fin (r + 1), expPauliX (α i) (x' i) (Fin.cons (α := fun _ => Bool) a q i)) *
              expPauliX γ b' (parity (Fin.cons a q)) =
            expPauliX (α 0) (x' 0) a *
              ((∏ i : Fin r, expPauliX (α i.succ) (x' i.succ) (q i)) *
                expPauliX γ (xor b' a) (parity q)) := by
          intro q
          rw [Fin.prod_univ_succ, hpar_cons, hsym]
          simp [Fin.cons_zero, Fin.cons_succ]; ring
        rw [Finset.sum_congr rfl fun q _ => hpt q, ← Finset.mul_sum, ih]
      rw [Finset.sum_congr rfl fun a _ => hstep a, Fin.sum_univ_succ]
      have hpar_x : parity x' = xor (x' 0) (parity (fun i => x' i.succ)) := by
        have hx' : x' = Fin.cons (x' 0) (fun i => x' i.succ) := by
          ext i; cases i using Fin.cases <;> simp
        conv_lhs => rw [hx']
        exact hpar_cons _ _
      rw [hpar_x, show γ + (α 0 + ∑ i : Fin r, α i.succ) =
        α 0 + (γ + ∑ i : Fin r, α i.succ) by ring]
      cases h0 : x' 0 <;> cases b' <;> cases hpx : parity (fun i => x' i.succ) <;>
        simp [expPauliX_apply, Complex.cos_add, Complex.sin_add] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [hwire]
  congr 1
  congr 1
  unfold hammingWeight
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by cases x i <;> simp

private theorem norm_expPauliX_sq (α : ℝ) (b c : Bool) :
    ‖expPauliX α b c‖ ^ 2 = if b = c then Real.cos α ^ 2 else Real.sin α ^ 2 := by
  cases b <;> cases c <;>
    simp [expPauliX_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem norm_idealGHZState (k : ℕ) (θ : ℝ) : ‖idealGHZState k θ‖ = 1 := by
  have hsq : ‖idealGHZState k θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type_right]
    simp only [Fin.snocEquiv_apply]
    have hinner : ∀ x : Fin k → Bool,
        ∑ b : Bool, ‖(idealGHZState k θ).ofLp (Fin.snoc x b)‖ ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
      intro x
      have hfac : (‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k‖) ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
          inv_pow, inv_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]
      have hpt : ∀ b : Bool, ‖(idealGHZState k θ).ofLp (Fin.snoc x b)‖ ^ 2 =
          ((2 : ℝ) ^ k)⁻¹ *
            ‖expPauliX (-Real.pi / 4 + θ * (hammingWeight x : ℝ)) b (parity x)‖ ^ 2 := fun b => by
        rw [idealGHZState_apply, norm_mul, mul_pow, hfac]
      rw [Finset.sum_congr rfl fun b _ => hpt b, ← Finset.mul_sum]
      have hunit : ∑ b : Bool, ‖expPauliX (-Real.pi / 4 +
        θ * (hammingWeight x : ℝ)) b (parity x)‖ ^ 2 = 1 := by
        rw [Fintype.sum_bool]
        simp_rw [norm_expPauliX_sq]
        cases parity x <;> simp [Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]
      rw [hunit, mul_one]
    rw [Finset.sum_congr rfl fun x _ => hinner x]
    simp [Finset.sum_const]
  nlinarith [norm_nonneg (idealGHZState k θ)]

/-- Exact TVD between a state of the form `2^{-k/2} exp(i α(x) X) |parity(x)⟩` and
`targetDist f` when `f(x) = g(x) ⊕ parity(x)`. -/
theorem tvd_phase_state_targetDist {k : ℕ} (α : (Fin k → Bool) → ℝ)
    (g : (Fin k → Bool) → Bool) (hpar : (Fin k → Bool) → Bool)
    (ψ : Cslib.Quantum.Qubits (k + 1)) (hψ : ‖ψ‖ = 1)
    (hamp : ∀ x b, ‖ψ.ofLp (Fin.snoc x b)‖ ^ 2 =
      ((2 : ℝ) ^ k)⁻¹ * (if b = hpar x then Real.cos (α x) ^ 2 else Real.sin (α x) ^ 2)) :
    tvd (Cslib.Quantum.measure ψ hψ) (targetDist (fun x => xor (g x) (hpar x))) =
      ((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → Bool,
        (if g x then Real.cos (α x) ^ 2 else Real.sin (α x) ^ 2) := by
  rw [tvd_eq_half_sum, ← (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type_right]
  simp only [Fin.snocEquiv_apply]
  have hinner : ∀ x : Fin k → Bool,
      ∑ b : Bool, |(Cslib.Quantum.measure ψ hψ (Fin.snoc x b)).toReal -
          (targetDist (fun x => xor (g x) (hpar x)) (Fin.snoc x b)).toReal| =
        2 * ((2 : ℝ) ^ k)⁻¹ * (if g x then Real.cos (α x) ^ 2 else Real.sin (α x) ^ 2) := by
    intro x
    rw [Fintype.sum_bool]
    have hmeas (b : Bool) : (Cslib.Quantum.measure ψ hψ (Fin.snoc x b)).toReal =
        ((2 : ℝ) ^ k)⁻¹ * (if b = hpar x then Real.cos (α x) ^ 2 else Real.sin (α x) ^ 2) := by
      rw [Cslib.Quantum.measure_apply, hamp]
      exact ENNReal.toReal_ofReal (by split_ifs <;> positivity)
    have htarg (b : Bool) :
        (targetDist (fun x => xor (g x) (hpar x)) (Fin.snoc x b)).toReal =
          if b = xor (g x) (hpar x) then ((2 : ℝ) ^ k)⁻¹ else 0 := by
      rw [targetDist_apply, Fin.snoc_last, Fin.init_snoc, inv_pow]
    rw [hmeas true, hmeas false, htarg true, htarg false]
    have hcs : Real.cos (α x) ^ 2 + Real.sin (α x) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α x)
    have hc0 : 0 ≤ Real.cos (α x) ^ 2 := sq_nonneg _
    have hs0 : 0 ≤ Real.sin (α x) ^ 2 := sq_nonneg _
    have hc1 : Real.cos (α x) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hs1 : Real.sin (α x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hp0 : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
    cases hg : g x <;> cases hh : hpar x <;> simp only [Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, sub_zero]
    · rw [abs_of_nonneg (mul_nonneg hp0 hs0),
        abs_of_nonpos (by nlinarith : ((2 : ℝ) ^ k)⁻¹ * Real.cos (α x) ^ 2 - ((2 : ℝ) ^ k)⁻¹ ≤ 0)]
      nlinarith
    · rw [abs_of_nonpos (by nlinarith : ((2 : ℝ) ^ k)⁻¹ * Real.cos (α x) ^ 2 - ((2 : ℝ) ^ k)⁻¹ ≤ 0),
        abs_of_nonneg (mul_nonneg hp0 hs0)]
      nlinarith
    · rw [abs_of_nonpos (by nlinarith : ((2 : ℝ) ^ k)⁻¹ * Real.sin (α x) ^ 2 - ((2 : ℝ) ^ k)⁻¹ ≤ 0),
        abs_of_nonneg (mul_nonneg hp0 hc0)]
      nlinarith
    · rw [abs_of_nonneg (mul_nonneg hp0 hc0),
        abs_of_nonpos (by nlinarith : ((2 : ℝ) ^ k)⁻¹ * Real.sin (α x) ^ 2 - ((2 : ℝ) ^ k)⁻¹ ≤ 0)]
      nlinarith
  rw [Finset.sum_congr rfl fun x _ => hinner x, ← Finset.mul_sum]
  ring

/-- Theorem 5.2 (`thm:NUrot_majmod_sampling`): measuring `idealGHZState k (π / p)` samples from
`(X, majmod_p(X) ⊕ parity(X))` within TVD `1/2 - 1/π + 1/(2p) + 2 √p exp(-k / p²)`. -/
theorem thm_NUrot_majmod_sampling {p k : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    tvd (Cslib.Quantum.measure (idealGHZState k (Real.pi / (p : ℝ)))
          (norm_idealGHZState k (Real.pi / (p : ℝ))))
        (targetDist (majmodParity p (n := k))) ≤
      1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) +
        2 * Real.sqrt p * Real.exp (-(k : ℝ) / (p : ℝ) ^ 2) := by
  have hamp : ∀ x b, ‖(idealGHZState k (Real.pi / (p : ℝ))).ofLp (Fin.snoc x b)‖ ^ 2 =
      ((2 : ℝ) ^ k)⁻¹ * (if b = parity x then
        Real.cos (-Real.pi / 4 + Real.pi * (hammingWeight x : ℝ) / (p : ℝ)) ^ 2
        else Real.sin (-Real.pi / 4 + Real.pi * (hammingWeight x : ℝ) / (p : ℝ)) ^ 2) := by
    intro x b
    rw [idealGHZState_apply, norm_mul, mul_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, inv_pow, ← pow_mul,
      mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]
    congr 1
    rw [show -Real.pi / 4 + Real.pi / (p : ℝ) * (hammingWeight x : ℝ) =
      -Real.pi / 4 + Real.pi * (hammingWeight x : ℝ) / (p : ℝ) by ring]
    exact norm_expPauliX_sq _ b (parity x)
  rw [show majmodParity p (n := k) = fun x => xor (majmod p x) (parity x) from rfl,
    tvd_phase_state_targetDist (fun x => -Real.pi / 4 + Real.pi * (hammingWeight x : ℝ) / (p : ℝ))
      (majmod p) parity _ _ hamp]
  have heq : ∑ x : Fin k → Bool,
        (if majmod p x then
          Real.cos (-Real.pi / 4 + Real.pi * (hammingWeight x : ℝ) / (p : ℝ)) ^ 2
        else Real.sin (-Real.pi / 4 + Real.pi * (hammingWeight x : ℝ) / (p : ℝ)) ^ 2) =
      ∑ x : Fin k → Bool, idealFailProb p (hammingWeight x : ℤ) := by
    refine Finset.sum_congr rfl fun x _ => by
      simp only [idealFailProb_eq, majmod_eq, Int.cast_natCast]; rfl
  rw [heq]
  exact claim_ideal_circuit_prob_failure hp hodd


end Papers.arxiv_2301_00995
