module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, James Jackaman, Davide
   Murari, Brynjulf Owren, "Predictions Based on Pixel Data: Insights from PDEs and Finite
   Differences", arXiv:2305.00723, https://arxiv.org/abs/2305.00723. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00723.DynamicsAndError
public import Papers.arxiv_2305_00723.FiniteDiffConsistency

/-!
# Two-Layer CNN Expressivity for Semi-Discrete PDEs

This module formalizes Section 4.2 of Celledoni, Jackaman, Murari, and Owren,
*Predictions Based on Pixel Data: Insights from PDEs and Finite Differences* (`arXiv:2305.00723`)
(Section 4.1 on periodic padding and finite-difference consistency lives in
`Papers.arxiv_2305_00723.FiniteDiffConsistency`):

1. **Activation identities (`RePU`, `ReLU`, `LeakyReLU`)** (Section 4.2, `\eqref{eq:polyProp}`–
   `\eqref{eq:relu2Quad}`): exact representation of linear convolutions and Hadamard products of
   convolutions via `RePU 2` and `ReLU`.
2. **Constructive expressivity theorems and order corollaries** (Section 4.2):
   - Theorem 1: `thm_repr_quadratic_pde`, showing a two-layer `RePU 2` CNN
     with `4 + 6 I` hidden channels of `3 × 3` filters and `1 × 1` output filters exactly
     represents any semi-discrete PDE right-hand side with `I` quadratic interactions.
   - Theorem 2: `thm_repr_linear_pde` (with `2` hidden channels of
     `ReLU` units), `erratum_line358_impossible_weight` (recording the proof typo
     `H_{1,2} = -H_{1,2} = 1` on line 358 of `main.tex`), and `thm_repr_linear_pde_leakyRelu`
     (the `LeakyReLU` extension).
   - Corollary 1: `cor_final_approximation_order`,
     `cor_final_approximation_order_with_meas_bound`, and `cor_final_approximation_order_linear`,
     establishing `O(δx² + δt^{r+1})` one-step accuracy.

## Main declarations

- Section 4.2 identities: `poly_prop_repu`, `poly_prop_repu_zero_ne`, `conv2DSame_eq_relu_sub`,
  `conv2DSame_eq_repu2_linear`, `hadamard_conv2DSame_eq_repu2_quad`.
- Theorem 1: `reprQuadraticK`, `reprQuadraticH`, `reprQuadraticB1`,
  `reprQuadraticB2`, `thm_repr_quadratic_pde`, `thm_repr_quadratic_pde_exists`.
- Theorem 2: `reprLinearK`, `reprLinearH`, `reprLinearB1`,
  `reprLinearB2`, `thm_repr_linear_pde`, `thm_repr_linear_pde_exists`,
  `erratum_line358_impossible_weight`, `reprLeakyReluH`, `thm_repr_linear_pde_leakyRelu`,
  `thm_repr_linear_pde_leakyRelu_exists`.
- Corollary 1: `cor_final_approximation_order`,
  `cor_final_approximation_order_exists`, `cor_final_approximation_order_with_meas_bound`,
  `cor_final_approximation_order_linear`.

## Source correspondence

From `main.tex` (`arXiv:2305.00723`):

- Section 4.2 (`\eqref{eq:polyProp}`, `\eqref{eq:reluLin}`, `\eqref{eq:relu2Lin}`,
  `\eqref{eq:relu2Quad}`): `poly_prop_repu`, `poly_prop_repu_zero_ne`, `conv2DSame_eq_relu_sub`,
  `conv2DSame_eq_repu2_linear`, `hadamard_conv2DSame_eq_repu2_quad`.
- Theorem 1 (, lines 285–334): `reprQuadraticK`, `reprQuadraticH`,
  `reprQuadraticB1`, `reprQuadraticB2`, `thm_repr_quadratic_pde`, `thm_repr_quadratic_pde_exists`.
- Theorem 2 (, lines 343–364): `reprLinearK`, `reprLinearH`,
  `reprLinearB1`, `reprLinearB2`, `thm_repr_linear_pde`, `thm_repr_linear_pde_exists`,
  `erratum_line358_impossible_weight`, `reprLeakyReluH`, `thm_repr_linear_pde_leakyRelu`,
  `thm_repr_linear_pde_leakyRelu_exists`.
- Corollary 1 (, lines 367–383): `cor_final_approximation_order`,
  `cor_final_approximation_order_exists`, `cor_final_approximation_order_with_meas_bound`,
  `cor_final_approximation_order_linear`.

## Formalization notes

- **Section 4.2 (`\eqref{eq:polyProp}`, line 266 of `main.tex`)**: The identity
  `x^q = RePU_q(x) + (-1)^q RePU_q(-x)` is stated for `q ∈ ℕ` using the convention `1 ∈ ℕ`
  (`0 < q`, formalized in `poly_prop_repu`); at `q = 0` with Lean's `0^0 = 1`, `RePU_0(x) = 1`
  yields `RePU_0(x) + (-1)^0 RePU_0(-x) = 2 ≠ 1 = x^0` (`poly_prop_repu_zero_ne`).
- **Section 4.2, proof of Theorem 2, line 358 of `main.tex`**: The proof
  writes `\fb{\mathcal{H}}_{1,2} = -\fb{\mathcal{H}}_{1,2} = 1`, a typographical duplication of
  index `2` for `\fb{\mathcal{H}}_{1,1} = -\fb{\mathcal{H}}_{1,2} = 1`. Formalized in
  `erratum_line358_impossible_weight` (`1 ≠ -1` in `ℝ`) and proved with the intended filter
  entries `reprLinearH 0 0 = 1`, `reprLinearH 0 1 = -1` in `thm_repr_linear_pde`.
-/

public section

namespace Papers.arxiv_2305_00723

open scoped Matrix Matrix.Norms.Frobenius

/-! ### Section 4.2: Activation Identities and Constructive Expressivity Theorems -/

/-- Polynomial identity `\eqref{eq:polyProp}`: `x^q = RePU_q(x) + (-1)^q RePU_q(-x)` for `q ≥ 1`
(the paper's `q ∈ ℕ` convention starts at `1`). -/
theorem poly_prop_repu {q : ℕ} (hq : 0 < q) (x : ℝ) :
    x ^ q = NeuralNetwork.repu q x + (-1 : ℝ) ^ q * NeuralNetwork.repu q (-x) :=
  NeuralNetwork.pow_eq_repu_add_neg hq x

/-- At `q = 0`, `RePU_0(x) = (relu x)^0 = 1`, so `RePU_0(x) + (-1)^0 RePU_0(-x) = 2 ≠ x^0`,
confirming why `\eqref{eq:polyProp}` requires `0 < q`. -/
theorem poly_prop_repu_zero_ne (x : ℝ) :
    NeuralNetwork.repu 0 x + (-1 : ℝ) ^ 0 * NeuralNetwork.repu 0 (-x) ≠ x ^ 0 := by
  simp only [NeuralNetwork.repu_zero, pow_zero, one_mul]
  norm_num

/-- Linear `ReLU` decomposition `\eqref{eq:reluLin}`: `D * U = ReLU(D * U) - ReLU(-D * U)`. -/
theorem conv2DSame_eq_relu_sub {p r : ℕ} [NeZero p]
    (D : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    NeuralNetwork.conv2DSame D U =
      (NeuralNetwork.conv2DSame D U).map NeuralNetwork.relu -
        (-NeuralNetwork.conv2DSame D U).map NeuralNetwork.relu := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.neg_apply]
  have h :=
    NeuralNetwork.pow_eq_repu_add_neg (q := 1) Nat.one_pos (NeuralNetwork.conv2DSame D U i j)
  simp only [pow_one, NeuralNetwork.repu_one] at h
  linarith

/-- Quadratic `RePU 2` representation of a linear convolution `\eqref{eq:relu2Lin}`:
`D * U = (1/2) (σ₂(D * U + J) + σ₂(-D * U - J) - σ₂(D * U) - σ₂(-D * U)) - (1/2) J`,
where `J = Matrix.of fun _ _ ↦ (1 : ℝ)` is the all-ones bias matrix. -/
theorem conv2DSame_eq_repu2_linear {p r : ℕ} [NeZero p]
    (D : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    let J : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1
    NeuralNetwork.conv2DSame D U =
      (1 / 2 : ℝ) •
          ((NeuralNetwork.conv2DSame D U + J).map (NeuralNetwork.repu 2) +
            (-NeuralNetwork.conv2DSame D U - J).map (NeuralNetwork.repu 2) -
            (NeuralNetwork.conv2DSame D U).map (NeuralNetwork.repu 2) -
            (-NeuralNetwork.conv2DSame D U).map (NeuralNetwork.repu 2)) -
        (1 / 2 : ℝ) • J := by
  intro J
  ext i j
  simp only [J, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.of_apply, Matrix.map_apply, smul_eq_mul]
  set z : ℝ := NeuralNetwork.conv2DSame D U i j
  have hz1 := NeuralNetwork.pow_eq_repu_add_neg (q := 2) (by decide) (z + 1)
  have hz0 := NeuralNetwork.pow_eq_repu_add_neg (q := 2) (by decide) z
  have hneg1 : -(z + 1) = -z - 1 := by ring
  rw [hneg1] at hz1
  norm_num at hz1 hz0
  linarith

/-- Quadratic `RePU 2` representation of the Hadamard product `(D₁ * U) ⊙ (D₂ * U)`
(`\eqref{eq:relu2Quad}`). -/
theorem hadamard_conv2DSame_eq_repu2_quad {p r : ℕ} [NeZero p]
    (D₁ D₂ : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.hadamard (NeuralNetwork.conv2DSame D₁ U) (NeuralNetwork.conv2DSame D₂ U) =
      (1 / 2 : ℝ) •
        ((NeuralNetwork.conv2DSame (D₁ + D₂) U).map (NeuralNetwork.repu 2) +
          (-NeuralNetwork.conv2DSame (D₁ + D₂) U).map (NeuralNetwork.repu 2) -
          (NeuralNetwork.conv2DSame D₁ U).map (NeuralNetwork.repu 2) -
          (-NeuralNetwork.conv2DSame D₁ U).map (NeuralNetwork.repu 2) -
          (NeuralNetwork.conv2DSame D₂ U).map (NeuralNetwork.repu 2) -
          (-NeuralNetwork.conv2DSame D₂ U).map (NeuralNetwork.repu 2)) := by
  ext i j
  simp only [Matrix.hadamard_apply, NeuralNetwork.conv2DSame_add_left, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.map_apply, smul_eq_mul]
  set x : ℝ := NeuralNetwork.conv2DSame D₁ U i j
  set y : ℝ := NeuralNetwork.conv2DSame D₂ U i j
  have hxy := NeuralNetwork.pow_eq_repu_add_neg (q := 2) (by decide) (x + y)
  have hx := NeuralNetwork.pow_eq_repu_add_neg (q := 2) (by decide) x
  have hy := NeuralNetwork.pow_eq_repu_add_neg (q := 2) (by decide) y
  norm_num at hxy hx hy
  have hneg : -y + -x = -(x + y) := by ring
  rw [hneg] at hxy
  linarith

/-- First-layer `3 × 3` filter bank `K : FilterTensor2D (4 + 6 I) 1 3 ℝ` in Theorem 1. -/
def reprQuadraticK {I : ℕ} (L : Matrix (Fin 3) (Fin 3) ℝ)
    (D₁ D₂ : Fin I → Matrix (Fin 3) (Fin 3) ℝ) :
    NeuralNetwork.FilterTensor2D (4 + 6 * I) 1 3 ℝ :=
  fun c _ ↦
    if h : c.1 < 4 then
      match c.1 with
      | 0 => L
      | 1 => -L
      | 2 => L
      | _ => -L
    else
      let i : Fin I := ⟨(c.1 - 4) / 6, by omega⟩
      match (c.1 - 4) % 6 with
      | 0 => D₁ i + D₂ i
      | 1 => -(D₁ i + D₂ i)
      | 2 => D₁ i
      | 3 => -D₁ i
      | 4 => D₂ i
      | _ => -D₂ i

/-- Second-layer `1 × 1` filter bank `H : FilterTensor2D 1 (4 + 6 I) 1 ℝ` in Theorem 1. -/
noncomputable def reprQuadraticH {I : ℕ} (β : Fin I → ℝ) :
    NeuralNetwork.FilterTensor2D 1 (4 + 6 * I) 1 ℝ :=
  fun _ c ↦
    Matrix.of fun _ _ ↦
      if h : c.1 < 4 then
        match c.1 with
        | 0 => (1 / 2 : ℝ)
        | 1 => (1 / 2 : ℝ)
        | 2 => -(1 / 2 : ℝ)
        | _ => -(1 / 2 : ℝ)
      else
        let i : Fin I := ⟨(c.1 - 4) / 6, by omega⟩
        match (c.1 - 4) % 6 with
        | 0 => β i / 2
        | 1 => β i / 2
        | 2 => -(β i / 2)
        | 3 => -(β i / 2)
        | 4 => -(β i / 2)
        | _ => -(β i / 2)

/-- First-layer bias vector `b₁ = [1, -1, 0, …, 0] ∈ ℝ^{4 + 6 I}` in Theorem 1. -/
def reprQuadraticB1 (I : ℕ) : Fin (4 + 6 * I) → ℝ :=
  fun c ↦ if c.1 = 0 then 1 else if c.1 = 1 then -1 else 0

/-- Second-layer scalar bias `b₂ = -1 / 2` in Theorem 1. -/
noncomputable def reprQuadraticB2 : ℝ := -(1 / 2 : ℝ)

/-- **Theorem 1**: Any semi-discrete PDE vector field
`F(U) = L * U + ∑_{i=1}^I β_i ((D_{2i-1} * U) ⊙ (D_{2i} * U))` with `3 × 3` stencils is
identically represented on `ℝ^{p × p}` by a two-layer periodic CNN with `RePU 2` activation,
`4 + 6 I` hidden channels of `3 × 3` filters, and `1 × 1` output filters. -/
theorem thm_repr_quadratic_pde {p I : ℕ} [NeZero p]
    (L : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin I → ℝ)
    (D₁ D₂ : Fin I → Matrix (Fin 3) (Fin 3) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    twoLayerCNNRHS (r₁ := 1) (r₂ := 0) (NeuralNetwork.repu 2)
        (reprQuadraticK L D₁ D₂) (reprQuadraticH β) (reprQuadraticB1 I) reprQuadraticB2 U =
      semidiscreteQuadraticRHS (r := 1) L β D₁ D₂ U := by
  ext m n
  rw [twoLayerCNNRHS_apply, semidiscreteQuadraticRHS_def]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    NeuralNetwork.conv2DSame_one_by_one, Matrix.map_apply, Matrix.of_apply]
  have hsplit :
      (∑ c : Fin (4 + 6 * I),
        reprQuadraticH β 0 c 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1) (reprQuadraticK L D₁ D₂ c 0) U m n +
              reprQuadraticB1 I c)) =
      (∑ c : Fin 4,
        reprQuadraticH β 0 (Fin.castAdd (6 * I) c) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.castAdd (6 * I) c) 0) U m n +
              reprQuadraticB1 I (Fin.castAdd (6 * I) c))) +
      (∑ c : Fin (6 * I),
        reprQuadraticH β 0 (Fin.natAdd 4 c) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.natAdd 4 c) 0) U m n +
              reprQuadraticB1 I (Fin.natAdd 4 c))) :=
    Fin.sum_univ_add _
  rw [hsplit]
  have hlin :
      (∑ c : Fin 4,
        reprQuadraticH β 0 (Fin.castAdd (6 * I) c) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.castAdd (6 * I) c) 0) U m n +
              reprQuadraticB1 I (Fin.castAdd (6 * I) c))) + reprQuadraticB2 =
      NeuralNetwork.conv2DSame (r := 1) L U m n := by
    rw [Fin.sum_univ_four]
    set z : ℝ := NeuralNetwork.conv2DSame (r := 1) L U m n
    have hc0 :
        reprQuadraticH β 0 (Fin.castAdd (6 * I) 0) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.castAdd (6 * I) 0) 0) U m n +
              reprQuadraticB1 I (Fin.castAdd (6 * I) 0)) =
        (1 / 2 : ℝ) * NeuralNetwork.repu 2 (z + 1) := by
      simp [reprQuadraticH, reprQuadraticK, reprQuadraticB1, z]
    have hc1 :
        reprQuadraticH β 0 (Fin.castAdd (6 * I) 1) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.castAdd (6 * I) 1) 0) U m n +
              reprQuadraticB1 I (Fin.castAdd (6 * I) 1)) =
        (1 / 2 : ℝ) * NeuralNetwork.repu 2 (-z - 1) := by
      simp [reprQuadraticH, reprQuadraticK, reprQuadraticB1, z, sub_eq_add_neg]
    have hc2 :
        reprQuadraticH β 0 (Fin.castAdd (6 * I) 2) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.castAdd (6 * I) 2) 0) U m n +
              reprQuadraticB1 I (Fin.castAdd (6 * I) 2)) =
        -(1 / 2 : ℝ) * NeuralNetwork.repu 2 z := by
      simp [reprQuadraticH, reprQuadraticK, reprQuadraticB1, z]
    have hc3 :
        reprQuadraticH β 0 (Fin.castAdd (6 * I) 3) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.castAdd (6 * I) 3) 0) U m n +
              reprQuadraticB1 I (Fin.castAdd (6 * I) 3)) =
        -(1 / 2 : ℝ) * NeuralNetwork.repu 2 (-z) := by
      simp [reprQuadraticH, reprQuadraticK, reprQuadraticB1, z]
    rw [hc0, hc1, hc2, hc3]
    dsimp [reprQuadraticB2]
    have hz1 := NeuralNetwork.pow_eq_repu_add_neg (q := 2) (by decide) (z + 1)
    have hz0 := NeuralNetwork.pow_eq_repu_add_neg (q := 2) (by decide) z
    have hneg1 : -(z + 1) = -z - 1 := by ring
    rw [hneg1] at hz1
    norm_num at hz1 hz0
    linarith
  have hquad :
      (∑ c : Fin (6 * I),
        reprQuadraticH β 0 (Fin.natAdd 4 c) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.natAdd 4 c) 0) U m n +
              reprQuadraticB1 I (Fin.natAdd 4 c))) =
      ∑ i : Fin I,
        β i *
          Matrix.hadamard
            (NeuralNetwork.conv2DSame (r := 1) (D₁ i) U)
            (NeuralNetwork.conv2DSame (r := 1) (D₂ i) U) m n := by
    let e : Fin I × Fin 6 ≃ Fin (6 * I) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm I 6))
    conv_lhs =>
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_six]
    set x : ℝ := NeuralNetwork.conv2DSame (r := 1) (D₁ i) U m n
    set y : ℝ := NeuralNetwork.conv2DSame (r := 1) (D₂ i) U m n
    have he_val (k : Fin 6) : (Fin.natAdd 4 (e (i, k))).1 = 4 + (i.1 * 6 + k.1) := by
      change 4 + (k.1 + 6 * i.1) = 4 + (i.1 * 6 + k.1)
      omega
    have hnot4 (k : Fin 6) : ¬ (Fin.natAdd 4 (e (i, k))).1 < 4 := by
      have hv := he_val k
      omega
    have hdiv_eq (k : Fin 6) :
        (⟨((Fin.natAdd 4 (e (i, k))).1 - 4) / 6,
          by have hv := he_val k; have hi := i.2; have hk := k.2; omega⟩ : Fin I) = i := by
      ext
      dsimp only
      have hv := he_val k
      have hi := i.2
      have hk := k.2
      omega
    have hmod_eq (k : Fin 6) : ((Fin.natAdd 4 (e (i, k))).1 - 4) % 6 = k.1 := by
      have hv := he_val k
      have hk := k.2
      omega
    have hb1 (k : Fin 6) : reprQuadraticB1 I (Fin.natAdd 4 (e (i, k))) = 0 := by
      have hv := he_val k
      simp only [reprQuadraticB1, hv]
      split_ifs <;> first | rfl | omega
    have hH (k : Fin 6) :
        reprQuadraticH β 0 (Fin.natAdd 4 (e (i, k))) 0 0 =
          match k.1 with
          | 0 => β i / 2
          | 1 => β i / 2
          | 2 => -(β i / 2)
          | 3 => -(β i / 2)
          | 4 => -(β i / 2)
          | _ => -(β i / 2) := by
      simp only [reprQuadraticH, Matrix.of_apply, dite_eq_right_iff, hdiv_eq, hmod_eq]
      intro hlt
      exact absurd hlt (hnot4 k)
    have hK (k : Fin 6) :
        reprQuadraticK L D₁ D₂ (Fin.natAdd 4 (e (i, k))) 0 =
          match k.1 with
          | 0 => D₁ i + D₂ i
          | 1 => -(D₁ i + D₂ i)
          | 2 => D₁ i
          | 3 => -D₁ i
          | 4 => D₂ i
          | _ => -D₂ i := by
      simp only [reprQuadraticK, dite_eq_right_iff, hdiv_eq, hmod_eq]
      intro hlt
      exact absurd hlt (hnot4 k)
    have hk0 :
        reprQuadraticH β 0 (Fin.natAdd 4 (e (i, 0))) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.natAdd 4 (e (i, 0))) 0) U m n +
              reprQuadraticB1 I (Fin.natAdd 4 (e (i, 0)))) =
        (β i / 2) * NeuralNetwork.repu 2 (x + y) := by
      simp only [hH, hK, hb1, add_zero, Fin.isValue, Fin.val_zero,
        NeuralNetwork.conv2DSame_add_left, Matrix.add_apply, x, y]
    have hk1 :
        reprQuadraticH β 0 (Fin.natAdd 4 (e (i, 1))) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.natAdd 4 (e (i, 1))) 0) U m n +
              reprQuadraticB1 I (Fin.natAdd 4 (e (i, 1)))) =
        (β i / 2) * NeuralNetwork.repu 2 (-(x + y)) := by
      simp only [hH, hK, hb1, add_zero, Fin.isValue, Fin.val_one,
        NeuralNetwork.conv2DSame_neg_left, NeuralNetwork.conv2DSame_add_left,
        Matrix.neg_apply, Matrix.add_apply, x, y]
    have hk2 :
        reprQuadraticH β 0 (Fin.natAdd 4 (e (i, 2))) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.natAdd 4 (e (i, 2))) 0) U m n +
              reprQuadraticB1 I (Fin.natAdd 4 (e (i, 2)))) =
        -(β i / 2) * NeuralNetwork.repu 2 x := by
      simp [hH, hK, hb1, x]
    have hk3 :
        reprQuadraticH β 0 (Fin.natAdd 4 (e (i, 3))) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.natAdd 4 (e (i, 3))) 0) U m n +
              reprQuadraticB1 I (Fin.natAdd 4 (e (i, 3)))) =
        -(β i / 2) * NeuralNetwork.repu 2 (-x) := by
      simp [hH, hK, hb1, x]
    have hk4 :
        reprQuadraticH β 0 (Fin.natAdd 4 (e (i, 4))) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.natAdd 4 (e (i, 4))) 0) U m n +
              reprQuadraticB1 I (Fin.natAdd 4 (e (i, 4)))) =
        -(β i / 2) * NeuralNetwork.repu 2 y := by
      simp [hH, hK, hb1, y]
    have hk5 :
        reprQuadraticH β 0 (Fin.natAdd 4 (e (i, 5))) 0 0 *
          NeuralNetwork.repu 2
            (NeuralNetwork.conv2DSame (r := 1)
              (reprQuadraticK L D₁ D₂ (Fin.natAdd 4 (e (i, 5))) 0) U m n +
              reprQuadraticB1 I (Fin.natAdd 4 (e (i, 5)))) =
        -(β i / 2) * NeuralNetwork.repu 2 (-y) := by
      simp [hH, hK, hb1, y]
    rw [hk0, hk1, hk2, hk3, hk4, hk5]
    have hxy := NeuralNetwork.pow_eq_repu_add_neg (q := 2) (by decide) (x + y)
    have hx := NeuralNetwork.pow_eq_repu_add_neg (q := 2) (by decide) x
    have hy := NeuralNetwork.pow_eq_repu_add_neg (q := 2) (by decide) y
    norm_num at hxy hx hy
    have hneg : -y + -x = -(x + y) := by ring
    rw [hneg] at hxy
    have hrhs :
        Matrix.hadamard
          (NeuralNetwork.conv2DSame (r := 1) (D₁ i) U)
          (NeuralNetwork.conv2DSame (r := 1) (D₂ i) U) m n = x * y :=
      Matrix.hadamard_apply _ _ m n
    rw [hrhs]
    have hid :
        β i * (x * y) =
          (β i / 2) * ((x + y) ^ 2 - x ^ 2 - y ^ 2) := by
      ring
    rw [hid, hxy, hx, hy]
    ring
  linarith

/-- Existential form of **Theorem 1**: there exist parameters
`(K, H, b₁, b₂)` of shape `(4 + 6 I) × 1 × 3 × 3`, `1 × (4 + 6 I) × 1 × 1`, `4 + 6 I`, and `1`
such that the two-layer `RePU 2` CNN represents `semidiscreteQuadraticRHS (r := 1) L β D₁ D₂`
on all `U : Matrix (Fin p) (Fin p) ℝ`. -/
theorem thm_repr_quadratic_pde_exists {p I : ℕ} [NeZero p]
    (L : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin I → ℝ)
    (D₁ D₂ : Fin I → Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ (K : NeuralNetwork.FilterTensor2D (4 + 6 * I) 1 3 ℝ)
      (H : NeuralNetwork.FilterTensor2D 1 (4 + 6 * I) 1 ℝ)
      (b₁ : Fin (4 + 6 * I) → ℝ) (b₂ : ℝ),
      ∀ U : Matrix (Fin p) (Fin p) ℝ,
        twoLayerCNNRHS (r₁ := 1) (r₂ := 0) (NeuralNetwork.repu 2) K H b₁ b₂ U =
          semidiscreteQuadraticRHS (r := 1) L β D₁ D₂ U :=
  ⟨reprQuadraticK L D₁ D₂, reprQuadraticH β, reprQuadraticB1 I, reprQuadraticB2,
    fun U ↦ thm_repr_quadratic_pde L β D₁ D₂ U⟩

/-- First-layer `3 × 3` filter bank `K : FilterTensor2D 2 1 3 ℝ` in Theorem 2. -/
def reprLinearK (L : Matrix (Fin 3) (Fin 3) ℝ) :
    NeuralNetwork.FilterTensor2D 2 1 3 ℝ :=
  fun c _ ↦ if c = 0 then L else -L

/-- Second-layer `1 × 1` filter bank `H : FilterTensor2D 1 2 1 ℝ` in Theorem 2: `H 0 0 = 1` and
`H 0 1 = -1`. -/
def reprLinearH : NeuralNetwork.FilterTensor2D 1 2 1 ℝ :=
  fun _ c ↦ Matrix.of fun _ _ ↦ if c = 0 then (1 : ℝ) else -1

/-- First-layer zero bias `b₁ = [0, 0]` in Theorem 2. -/
def reprLinearB1 : Fin 2 → ℝ := fun _ ↦ 0

/-- Second-layer zero bias `b₂ = 0` in Theorem 2. -/
def reprLinearB2 : ℝ := 0

/-- **Theorem 2**: Any linear convolutional operator `F(U) = L * U`
with `L ∈ ℝ^{3 × 3}` is identically represented on `ℝ^{p × p}` by a two-layer periodic `ReLU`
CNN with `2` hidden channels of `3 × 3` filters and `1 × 1` output filters. -/
theorem thm_repr_linear_pde {p : ℕ} [NeZero p]
    (L : Matrix (Fin 3) (Fin 3) ℝ) (U : Matrix (Fin p) (Fin p) ℝ) :
    twoLayerCNNRHS (r₁ := 1) (r₂ := 0) NeuralNetwork.relu
        (reprLinearK L) reprLinearH reprLinearB1 reprLinearB2 U =
      NeuralNetwork.conv2DSame (r := 1) L U := by
  ext m n
  rw [twoLayerCNNRHS_apply, Fin.sum_univ_two]
  simp only [reprLinearK, reprLinearH, reprLinearB1, reprLinearB2, Matrix.of_apply,
    NeuralNetwork.conv2DSame_one_by_one, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.add_apply, Fin.isValue, ↓reduceIte, one_ne_zero, add_zero, one_mul, neg_mul,
    NeuralNetwork.conv2DSame_neg_left, Matrix.neg_apply]
  set z : ℝ := NeuralNetwork.conv2DSame (r := 1) L U m n
  have h := NeuralNetwork.pow_eq_repu_add_neg (q := 1) Nat.one_pos z
  simp only [pow_one, NeuralNetwork.repu_one] at h
  linarith

/-- Existential form of **Theorem 2**: there exist parameters
`(K, H, b₁, b₂)` of shape `2 × 1 × 3 × 3`, `1 × 2 × 1 × 1`, `2`, and `1` such that the two-layer
`ReLU` CNN represents `U ↦ L * U` on all `U : Matrix (Fin p) (Fin p) ℝ`. -/
theorem thm_repr_linear_pde_exists {p : ℕ} [NeZero p] (L : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ (K : NeuralNetwork.FilterTensor2D 2 1 3 ℝ)
      (H : NeuralNetwork.FilterTensor2D 1 2 1 ℝ)
      (b₁ : Fin 2 → ℝ) (b₂ : ℝ),
      ∀ U : Matrix (Fin p) (Fin p) ℝ,
        twoLayerCNNRHS (r₁ := 1) (r₂ := 0) NeuralNetwork.relu K H b₁ b₂ U =
          NeuralNetwork.conv2DSame (r := 1) L U :=
  ⟨reprLinearK L, reprLinearH, reprLinearB1, reprLinearB2,
    fun U ↦ thm_repr_linear_pde L U⟩

/-- Formalization note (proof of Theorem 2, line 358 of `main.tex`): the literal assignment
`\fb{\mathcal{H}}_{1,2} = -\fb{\mathcal{H}}_{1,2} = 1` is unsatisfiable in `ℝ`. -/
theorem erratum_line358_impossible_weight :
    ¬ ∃ H : NeuralNetwork.FilterTensor2D 1 2 1 ℝ,
      H 0 1 = -H 0 1 ∧ H 0 1 = 1 := by
  rintro ⟨H, h1, h2⟩
  have h00 : H 0 1 0 0 = 1 := by
    have := congrFun (congrFun h2 0) 0
    simpa using this
  have hneg : H 0 1 0 0 = -H 0 1 0 0 := by
    have := congrFun (congrFun h1 0) 0
    simpa using this
  linarith

/-- Second-layer `1 × 1` filter bank `H 0 0 = 1 / (1 + a)`, `H 0 1 = -1 / (1 + a)` for the
`LeakyReLU` extension of Theorem 2 (lines 361–364). -/
noncomputable def reprLeakyReluH (a : ℝ) : NeuralNetwork.FilterTensor2D 1 2 1 ℝ :=
  fun _ c ↦ Matrix.of fun _ _ ↦ if c = 0 then 1 / (1 + a) else -(1 / (1 + a))

/-- `LeakyReLU` extension of Theorem 2 (lines 361–364): for any `a : ℝ` with `1 + a ≠ 0` (in
particular `a ∈ (0, 1)`), a two-layer `LeakyReLU` CNN with `2` hidden channels exactly represents
`U ↦ L * U`. -/
theorem thm_repr_linear_pde_leakyRelu {p : ℕ} [NeZero p] {a : ℝ} (ha : 1 + a ≠ 0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (U : Matrix (Fin p) (Fin p) ℝ) :
    twoLayerCNNRHS (r₁ := 1) (r₂ := 0) (NeuralNetwork.leakyRelu a)
        (reprLinearK L) (reprLeakyReluH a) reprLinearB1 reprLinearB2 U =
      NeuralNetwork.conv2DSame (r := 1) L U := by
  ext m n
  rw [twoLayerCNNRHS_apply, Fin.sum_univ_two]
  simp only [reprLinearK, reprLeakyReluH, reprLinearB1, reprLinearB2, Matrix.of_apply,
    NeuralNetwork.conv2DSame_one_by_one, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.add_apply, Fin.isValue, ↓reduceIte, one_ne_zero, add_zero,
    NeuralNetwork.conv2DSame_neg_left, Matrix.neg_apply]
  set z : ℝ := NeuralNetwork.conv2DSame (r := 1) L U m n
  have h := NeuralNetwork.leakyRelu_sub_neg a z
  have hlhs :
      1 / (1 + a) * NeuralNetwork.leakyRelu a z +
        -(1 / (1 + a)) * NeuralNetwork.leakyRelu a (-z) =
      (1 / (1 + a)) * (NeuralNetwork.leakyRelu a z - NeuralNetwork.leakyRelu a (-z)) := by
    ring
  rw [hlhs, h]
  field_simp [ha]

/-- Existential `LeakyReLU` extension of Theorem 2 (lines 361–364). -/
theorem thm_repr_linear_pde_leakyRelu_exists {p : ℕ} [NeZero p] {a : ℝ} (ha : 1 + a ≠ 0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ (K : NeuralNetwork.FilterTensor2D 2 1 3 ℝ)
      (H : NeuralNetwork.FilterTensor2D 1 2 1 ℝ)
      (b₁ : Fin 2 → ℝ) (b₂ : ℝ),
      ∀ U : Matrix (Fin p) (Fin p) ℝ,
        twoLayerCNNRHS (r₁ := 1) (r₂ := 0) (NeuralNetwork.leakyRelu a) K H b₁ b₂ U =
          NeuralNetwork.conv2DSame (r := 1) L U :=
  ⟨reprLinearK L, reprLeakyReluH a, reprLinearB1, reprLinearB2,
    fun U ↦ thm_repr_linear_pde_leakyRelu ha L U⟩

/-- **Corollary 1**: When `U¹` arises from a second-order spatial
semi-discretization `F` (`‖s_err‖ ≤ C_x * δx²`) and `Ψ^{δt}` is a numerical integrator of order `r`
(`‖Φ^{δt}_F(U⁰) - Ψ^{δt}_F(U⁰)‖ ≤ C_t * δt^{r + 1}`), choosing the two-layer `RePU 2` CNN
parameters from Theorem 1 yields `‖U¹ - Ψ^{δt}_{F_θ}(U⁰)‖ ≤ C_x * δx² + C_t * δt^{r + 1} + ‖ε¹‖`. -/
theorem cor_final_approximation_order {p I r : ℕ} [NeZero p]
    (L : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin I → ℝ)
    (D₁ D₂ : Fin I → Matrix (Fin 3) (Fin 3) ℝ)
    (U₀ U₁ s_err ε₁ : Matrix (Fin p) (Fin p) ℝ)
    (Φ_F : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (Ψ : (Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) →
      Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (δx δt C_x C_t : ℝ)
    (hdata : U₁ = Φ_F U₀ + s_err + ε₁)
    (hspatial : ‖s_err‖ ≤ C_x * δx ^ 2)
    (htime : ‖Φ_F U₀ - Ψ (semidiscreteQuadraticRHS (r := 1) L β D₁ D₂) U₀‖ ≤ C_t * δt ^ (r + 1)) :
    let F_θ := twoLayerCNNRHS (r₁ := 1) (r₂ := 0) (NeuralNetwork.repu 2)
      (reprQuadraticK L D₁ D₂) (reprQuadraticH β) (reprQuadraticB1 I) reprQuadraticB2
    ‖U₁ - Ψ F_θ U₀‖ ≤ C_x * δx ^ 2 + C_t * δt ^ (r + 1) + ‖ε₁‖ := by
  intro F_θ
  have hrepr : F_θ = semidiscreteQuadraticRHS (r := 1) L β D₁ D₂ := by
    ext U
    exact congrFun (congrFun (thm_repr_quadratic_pde L β D₁ D₂ U) _) _
  have hsplit :=
    local_error_splitting U₀ U₁ s_err ε₁ Φ_F
      (Ψ (semidiscreteQuadraticRHS (r := 1) L β D₁ D₂)) (Ψ F_θ) hdata
  rw [hrepr, sub_self, norm_zero, add_zero] at hsplit
  rw [hrepr]
  linarith

/-- Existential form of **Corollary 1**: there exist two-layer `RePU 2`
CNN parameters `(K, H, b₁, b₂)` yielding `‖U₁ - Ψ F_θ U₀‖ ≤ C_x * δx² + C_t * δt^{r + 1} + ‖ε₁‖`
simultaneously across all `(U₀, U₁, s_err, ε₁)` satisfying the spatial and temporal bounds. -/
theorem cor_final_approximation_order_exists {p I r : ℕ} [NeZero p]
    (L : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin I → ℝ)
    (D₁ D₂ : Fin I → Matrix (Fin 3) (Fin 3) ℝ)
    (Φ_F : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (Ψ : (Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) →
      Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (δx δt C_x C_t : ℝ) :
    ∃ (K : NeuralNetwork.FilterTensor2D (4 + 6 * I) 1 3 ℝ)
      (H : NeuralNetwork.FilterTensor2D 1 (4 + 6 * I) 1 ℝ)
      (b₁ : Fin (4 + 6 * I) → ℝ) (b₂ : ℝ),
      ∀ (U₀ U₁ s_err ε₁ : Matrix (Fin p) (Fin p) ℝ),
        U₁ = Φ_F U₀ + s_err + ε₁ →
        ‖s_err‖ ≤ C_x * δx ^ 2 →
        ‖Φ_F U₀ - Ψ (semidiscreteQuadraticRHS (r := 1) L β D₁ D₂) U₀‖ ≤ C_t * δt ^ (r + 1) →
        ‖U₁ - Ψ (twoLayerCNNRHS (r₁ := 1) (r₂ := 0) (NeuralNetwork.repu 2) K H b₁ b₂) U₀‖ ≤
          C_x * δx ^ 2 + C_t * δt ^ (r + 1) + ‖ε₁‖ :=
  ⟨reprQuadraticK L D₁ D₂, reprQuadraticH β, reprQuadraticB1 I, reprQuadraticB2,
    fun U₀ U₁ s_err ε₁ hdata hspatial htime ↦
      cor_final_approximation_order L β D₁ D₂ U₀ U₁ s_err ε₁ Φ_F Ψ δx δt C_x C_t
        hdata hspatial htime⟩

/-- **Corollary 1 (, bounded measurement error)**: When the measurement error
also satisfies `‖ε₁‖ ≤ C_εx * δx² + C_εt * δt^{r + 1}` (line 369), choosing the two-layer `RePU 2`
CNN parameters from Theorem 1 gives
`‖U₁ - Ψ^{δt}_{F_θ}(U₀)‖ ≤ (C_x + C_εx) * δx² + (C_t + C_εt) * δt^{r + 1}`. -/
theorem cor_final_approximation_order_with_meas_bound {p I r : ℕ} [NeZero p]
    (L : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin I → ℝ)
    (D₁ D₂ : Fin I → Matrix (Fin 3) (Fin 3) ℝ)
    (U₀ U₁ s_err ε₁ : Matrix (Fin p) (Fin p) ℝ)
    (Φ_F : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (Ψ : (Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) →
      Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (δx δt C_x C_t C_εx C_εt : ℝ)
    (hdata : U₁ = Φ_F U₀ + s_err + ε₁)
    (hspatial : ‖s_err‖ ≤ C_x * δx ^ 2)
    (htime : ‖Φ_F U₀ - Ψ (semidiscreteQuadraticRHS (r := 1) L β D₁ D₂) U₀‖ ≤ C_t * δt ^ (r + 1))
    (hmeas : ‖ε₁‖ ≤ C_εx * δx ^ 2 + C_εt * δt ^ (r + 1)) :
    let F_θ := twoLayerCNNRHS (r₁ := 1) (r₂ := 0) (NeuralNetwork.repu 2)
      (reprQuadraticK L D₁ D₂) (reprQuadraticH β) (reprQuadraticB1 I) reprQuadraticB2
    ‖U₁ - Ψ F_θ U₀‖ ≤ (C_x + C_εx) * δx ^ 2 + (C_t + C_εt) * δt ^ (r + 1) := by
  intro F_θ
  have hbase :=
    cor_final_approximation_order L β D₁ D₂ U₀ U₁ s_err ε₁ Φ_F Ψ δx δt C_x C_t
      hdata hspatial htime
  dsimp only at hbase
  calc
    ‖U₁ - Ψ F_θ U₀‖ ≤ C_x * δx ^ 2 + C_t * δt ^ (r + 1) + ‖ε₁‖ := hbase
    _ ≤ C_x * δx ^ 2 + C_t * δt ^ (r + 1) + (C_εx * δx ^ 2 + C_εt * δt ^ (r + 1)) := by linarith
    _ = (C_x + C_εx) * δx ^ 2 + (C_t + C_εt) * δt ^ (r + 1) := by ring

/-- Linear-PDE specialization of Corollary 1 (remark on line 372): using the 2-channel `ReLU`
CNN of Theorem 2 (`F(U) = L * U`) achieves the same `O(δx² + δt^{r + 1}) + ‖ε¹‖` error bound. -/
theorem cor_final_approximation_order_linear {p r : ℕ} [NeZero p]
    (L : Matrix (Fin 3) (Fin 3) ℝ)
    (U₀ U₁ s_err ε₁ : Matrix (Fin p) (Fin p) ℝ)
    (Φ_F : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (Ψ : (Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) →
      Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (δx δt C_x C_t : ℝ)
    (hdata : U₁ = Φ_F U₀ + s_err + ε₁)
    (hspatial : ‖s_err‖ ≤ C_x * δx ^ 2)
    (htime : ‖Φ_F U₀ - Ψ (NeuralNetwork.conv2DSame (r := 1) L) U₀‖ ≤ C_t * δt ^ (r + 1)) :
    let F_θ := twoLayerCNNRHS (r₁ := 1) (r₂ := 0) NeuralNetwork.relu
      (reprLinearK L) reprLinearH reprLinearB1 reprLinearB2
    ‖U₁ - Ψ F_θ U₀‖ ≤ C_x * δx ^ 2 + C_t * δt ^ (r + 1) + ‖ε₁‖ := by
  intro F_θ
  have hrepr : F_θ = NeuralNetwork.conv2DSame (r := 1) L := by
    ext U
    exact congrFun (congrFun (thm_repr_linear_pde L U) _) _
  have hsplit :=
    local_error_splitting U₀ U₁ s_err ε₁ Φ_F
      (Ψ (NeuralNetwork.conv2DSame (r := 1) L)) (Ψ F_θ) hdata
  rw [hrepr, sub_self, norm_zero, add_zero] at hsplit
  rw [hrepr]
  linarith

end Papers.arxiv_2305_00723
