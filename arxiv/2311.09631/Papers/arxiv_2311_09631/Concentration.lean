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

public import Papers.arxiv_2311_09631.AuxChannels
public import Papers.arxiv_2311_09631.QAC
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gate-Removal Distance Bounds and QAC⁰ Pauli Spectral Concentration

This module formalizes the second half of Section 3 of *On the Pauli Spectrum of QAC0*
(`arXiv:2311.09631`):
- Gate-removal Frobenius and Pauli-weight bounds (`lem:removing_CZgates`, Claims 15--17):
  `rem_cz_unitary_distance`, `choi_distance_from_unitary_distance`,
  `pauliWeightGt_of_unitary_distance`, `removing_cz_gates_choi_dist`,
  `removing_cz_gates_weight_bound`.
- Auxiliary-free spectral concentration (`thm:anc_free_concentration`, Theorem 12) together with
  the `k = 1, s = 0` counterexample witness `qac_anc_free_concentration_counterexample_k1_s0`.
- General arbitrary-auxiliary spectral concentration (`thm:pauli-concentration`, Theorem 10;
  `thm:low_deg_conc_formal_arb_anc`, Theorem 21) and convex combinations (Corollary 11).

## Main results

* `Papers.arxiv_2311_09631.rem_cz_unitary_distance`: Claim 15.
* `Papers.arxiv_2311_09631.choi_distance_from_unitary_distance`: Claim 16.
* `Papers.arxiv_2311_09631.pauliWeightGt_of_unitary_distance`: Claim 17.
* `Papers.arxiv_2311_09631.removing_cz_gates_choi_dist`: Lemma 14 (part 1).
* `Papers.arxiv_2311_09631.removing_cz_gates_weight_bound`: Lemma 14 (part 2).
* `Papers.arxiv_2311_09631.qac_anc_free_pauli_concentration`: Theorem 12.
* `Papers.arxiv_2311_09631.qac_pauli_concentration`: Theorems 10 and 21.
* `Papers.arxiv_2311_09631.qac_convex_comb_pauli_concentration`: Corollary 11.
-/

public section

namespace Papers.arxiv_2311_09631

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder

/-! ### Gate-removal bounds: Claims 15--17 and Lemma 14 (`lem:removing_CZgates`) -/

/-- **Claim 15 (`claim:rem_cz_unitary_distance`)**: removing `m` multi-qubit `CZ` gates each
acting on at least `l` qubits changes the unitary by at most
`2⁻ⁿ ‖U - Ũ‖_F² ≤ 4 m² / 2^l`. -/
theorem rem_cz_unitary_distance {n d l : ℕ} (C : QACCircuit n d) :
    ((2 : ℝ) ^ n)⁻¹ *
      frobeniusNormSq ((C.unitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        ((C.removeLargeGates l).unitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ≤
      4 * ((C.largeGates l).length : ℝ) ^ 2 / (2 : ℝ) ^ l := by
  have hfn : ∀ (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      frobeniusNorm M = Real.sqrt (frobeniusNormSq M) := fun M => by
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg M), frobeniusNorm_sq]
  have hfn0 : frobeniusNorm (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
    rw [hfn, frobeniusNormSq_eq_sum]; simp
  have hnorm : ∀ {d' : ℕ} (D : QACCircuit n d'),
      frobeniusNorm ((D.unitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        ((D.removeLargeGates l).unitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ≤
        2 * ((D.largeGates l).length : ℝ) * Real.sqrt ((2 : ℝ) ^ n / (2 : ℝ) ^ l) := by
    intro d' D
    induction d' with
    | zero =>
      simp only [QACCircuit.unitary_zero, QACCircuit.removeLargeGates_singleLayers, sub_self,
        hfn0, QACCircuit.largeGates_zero, List.length_nil, Nat.cast_zero, mul_zero, zero_mul,
        le_refl]
    | succ d' ih =>
      let U₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := D.tail.unitary
      let U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (D.tail.removeLargeGates l).unitary
      let M₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (D.czLayers 0).toUnitary
      let M₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := ((D.czLayers 0).removeLarge l).toUnitary
      let L₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (D.singleLayers 0).toUnitary
      have hdecomp :
          (D.unitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
            ((D.removeLargeGates l).unitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
            (U₁ - U₂) * (M₁ * L₀) + U₂ * ((M₁ - M₂) * L₀) := by
        simp only [QACCircuit.unitary_succ, QACCircuit.removeLargeGates_tail,
          QACCircuit.removeLargeGates_czLayers, QACCircuit.removeLargeGates_singleLayers,
          Submonoid.coe_mul, U₁, U₂, M₁, M₂, L₀]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      have htri : frobeniusNorm ((D.unitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
            ((D.removeLargeGates l).unitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ≤
          frobeniusNorm (U₁ - U₂) + frobeniusNorm (M₁ - M₂) := by
        rw [hdecomp]
        refine (frobeniusNorm_triangle _ _).trans ?_
        dsimp only [U₁, U₂, M₁, M₂, L₀]
        rw [← Matrix.mul_assoc,
          frobeniusNorm_mul_unitary _ (D.singleLayers 0).toUnitary.2,
          frobeniusNorm_mul_unitary _ (D.czLayers 0).toUnitary.2,
          frobeniusNorm_unitary_mul (D.tail.removeLargeGates l).unitary.2,
          frobeniusNorm_mul_unitary _ (D.singleLayers 0).toUnitary.2]
      have hlayer : ∀ (gs : List (Finset (Fin n))),
          frobeniusNorm (((gs.map czUnitary).prod : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
            (((gs.filter (fun G => decide (G.card < l))).map czUnitary).prod :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ≤
            2 * ((gs.filter (fun G => decide (l ≤ G.card))).length : ℝ) *
              Real.sqrt ((2 : ℝ) ^ n / (2 : ℝ) ^ l) := by
        intro gs
        induction gs with
        | nil =>
          simp only [List.map_nil, List.prod_nil, List.filter_nil, sub_self, hfn0,
            List.length_nil, Nat.cast_zero, mul_zero, zero_mul, le_refl]
        | cons G gs ihg =>
          simp only [List.map_cons, List.prod_cons, List.filter_cons]
          by_cases hG : G.card < l
          · have hnot : ¬(l ≤ G.card) := by omega
            simp only [decide_eq_true_eq, hG, ↓reduceIte, hnot, List.map_cons, List.prod_cons,
              Submonoid.coe_mul, ← Matrix.mul_sub]
            rw [frobeniusNorm_unitary_mul (czUnitary G).2]
            exact ihg
          · have hge : l ≤ G.card := by omega
            simp only [decide_eq_true_eq, hG, ↓reduceIte, hge, List.length_cons, Nat.cast_add,
              Nat.cast_one]
            let P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
              ((gs.map czUnitary).prod : unitaryGroup _ ℂ)
            let Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
              (((gs.filter (fun G => decide (G.card < l))).map czUnitary).prod :
                unitaryGroup _ ℂ)
            have hsplit : (czUnitary G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * P - Q =
                ((czUnitary G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - 1) * P + (P - Q) := by
              rw [Matrix.sub_mul, Matrix.one_mul]; abel
            rw [Submonoid.coe_mul, hsplit]
            refine (frobeniusNorm_triangle _ _).trans ?_
            rw [frobeniusNorm_mul_unitary _ ((gs.map czUnitary).prod).2]
            have hGnorm :
                frobeniusNorm ((czUnitary G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - 1) ≤
                2 * Real.sqrt ((2 : ℝ) ^ n / (2 : ℝ) ^ l) := by
              have hneg : ((czUnitary G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - 1) =
                  -(1 - czGate G) := by
                rw [czUnitary_val]; abel
              have hsq : frobeniusNormSq
                    ((czUnitary G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - 1) =
                  4 * (2 : ℝ) ^ (n - G.card) := by
                rw [hneg]
                have hneg_sq : frobeniusNormSq (-(1 - czGate G)) =
                    frobeniusNormSq (1 - czGate G) := by
                  rw [show -(1 - czGate G) = (-1 : ℂ) • (1 - czGate G) by simp,
                    frobeniusNormSq_smul]
                  norm_num
                rw [hneg_sq, frobeniusNormSq_one_sub_czGate]
              rw [hfn, hsq]
              have hpow : (2 : ℝ) ^ (n - G.card) ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ l := by
                rw [le_div_iff₀ (by positivity)]
                have hGn : G.card ≤ n := by have := G.card_le_univ; simpa using this
                rw [← pow_add]
                exact pow_le_pow_right₀ (by norm_num) (by omega)
              calc Real.sqrt (4 * (2 : ℝ) ^ (n - G.card))
                  ≤ Real.sqrt (4 * ((2 : ℝ) ^ n / (2 : ℝ) ^ l)) :=
                    Real.sqrt_le_sqrt (by gcongr)
                _ = 2 * Real.sqrt ((2 : ℝ) ^ n / (2 : ℝ) ^ l) := by
                    rw [Real.sqrt_mul (by norm_num),
                      show Real.sqrt 4 = 2 by
                        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            have hadd := add_le_add hGnorm ihg
            linarith
      have hlen : ((D.largeGates l).length : ℝ) =
          ((D.tail.largeGates l).length : ℝ) +
          (((D.czLayers 0).gates.filter (fun G => decide (l ≤ G.card))).length : ℝ) := by
        rw [QACCircuit.largeGates_succ_length, Nat.cast_add]
      have h1 := ih D.tail
      have h2 := hlayer (D.czLayers 0).gates
      dsimp only [M₁, M₂] at htri
      rw [CZLayer.toUnitary_eq, CZLayer.toUnitary_eq, CZLayer.removeLarge_gates] at htri
      rw [hlen]
      linarith [htri, h1, h2]
  have h := hnorm C
  have hsq := pow_le_pow_left₀ (frobeniusNorm_nonneg _) h 2
  rw [frobeniusNorm_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [inv_mul_le_iff₀ h2n]
  calc frobeniusNormSq ((C.unitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        ((C.removeLargeGates l).unitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
      ≤ 2 ^ 2 * ((C.largeGates l).length : ℝ) ^ 2 * ((2 : ℝ) ^ n / (2 : ℝ) ^ l) := hsq
    _ = (2 : ℝ) ^ n * (4 * ((C.largeGates l).length : ℝ) ^ 2 / (2 : ℝ) ^ l) := by ring

/-- **Claim 16 (`claim:choi_distance_from_unitary_distance`)**:
`‖Φ_U - Φ_{U'}‖_F ≤ 4√2 ‖U - U'‖_F`. -/
theorem choi_distance_from_unitary_distance {n : ℕ} (hn : 1 ≤ n)
    (U U' : unitaryGroup (Fin n → Bool) ℂ) :
    frobeniusNorm (unitaryChoiRepNoAux hn U - unitaryChoiRepNoAux hn U') ≤
      4 * Real.sqrt 2 *
        frobeniusNorm ((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
          (U' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  have hfn : ∀ {m : ℕ} (M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ),
      frobeniusNorm M = Real.sqrt (frobeniusNormSq M) := fun M => by
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg M), frobeniusNorm_sq]
  rw [unitaryChoiRep_altdef hn U, unitaryChoiRep_altdef hn U']
  set UT := qubitKron U.1ᵀ (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  set US := qubitKron U.1ᵀᴴ (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  set VT := qubitKron U'.1ᵀ (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  set VS := qubitKron U'.1ᵀᴴ (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  set R := rho0Matrix n hn
  have hUT : UT ∈ unitaryGroup (Fin (n + 1) → Bool) ℂ := by
    refine qubitKron_mem_unitaryGroup ?_ (one_mem _)
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    have htr : U.1ᵀᴴ = (U.1ᴴ)ᵀ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [htr, ← Matrix.transpose_mul]
    have hU := mem_unitaryGroup_iff'.mp U.2
    rw [star_eq_conjTranspose] at hU
    rw [hU, Matrix.transpose_one]
  have hVS : VS ∈ unitaryGroup (Fin (n + 1) → Bool) ℂ := by
    refine qubitKron_mem_unitaryGroup ?_ (one_mem _)
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have htr : U'.1ᵀᴴ = (U'.1ᴴ)ᵀ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [htr, ← Matrix.transpose_mul]
    have hU := mem_unitaryGroup_iff.mp U'.2
    rw [star_eq_conjTranspose] at hU
    rw [hU, Matrix.transpose_one]
  have hdecomp : UT * R * US - VT * R * VS =
      UT * (R * (US - VS)) + ((UT - VT) * R) * VS := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [hdecomp]
  refine (frobeniusNorm_triangle _ _).trans ?_
  rw [frobeniusNorm_unitary_mul hUT, frobeniusNorm_mul_unitary _ hVS]
  have hproj := half_rho0Matrix_isProjector n hn
  have hterm1 : frobeniusNorm (R * (US - VS)) ≤
      2 * Real.sqrt 2 * frobeniusNorm (U.1 - U'.1) := by
    have h2R : R * (US - VS) = (2 : ℂ) • (((2 : ℂ)⁻¹ • R) * (US - VS)) := by
      rw [Matrix.smul_mul, smul_smul]; norm_num
    rw [h2R, hfn, frobeniusNormSq_smul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Complex.norm_ofNat, ← hfn]
    have hle := frobeniusNorm_projector_mul_le hproj.1 hproj.2 (US - VS)
    have hUSVS : frobeniusNorm (US - VS) =
        Real.sqrt 2 * frobeniusNorm (U.1 - U'.1) := by
      have hsub : US - VS = qubitKron (U.1 - U'.1)ᵀᴴ
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
        ext z w; simp [US, VS, qubitKron_apply, Matrix.sub_apply, sub_mul]
      rw [hsub, hfn, frobeniusNormSq_qubitKron, frobeniusNormSq_conjTranspose,
        frobeniusNormSq_transpose, frobeniusNormSq_one, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, pow_one, Nat.cast_ofNat, Real.sqrt_mul (frobeniusNormSq_nonneg _),
        mul_comm, ← hfn]
    linarith
  have hterm2 : frobeniusNorm ((UT - VT) * R) ≤
      2 * Real.sqrt 2 * frobeniusNorm (U.1 - U'.1) := by
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq,
      ← frobeniusNormSq_conjTranspose, Matrix.conjTranspose_mul]
    have hRH : Rᴴ = R := by
      have h1 := hproj.1.eq
      rw [Matrix.conjTranspose_smul] at h1
      have h2 := congrArg (fun M => (2 : ℂ) • M) h1
      simp only [smul_smul] at h2
      simpa using h2
    rw [hRH]
    have h2R : R * (UT - VT)ᴴ = (2 : ℂ) • (((2 : ℂ)⁻¹ • R) * (UT - VT)ᴴ) := by
      rw [Matrix.smul_mul, smul_smul]; norm_num
    rw [← hfn, h2R, hfn, frobeniusNormSq_smul,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Complex.norm_ofNat, ← hfn]
    have hle := frobeniusNorm_projector_mul_le hproj.1 hproj.2 (UT - VT)ᴴ
    have hUTVT : frobeniusNorm (UT - VT)ᴴ =
        Real.sqrt 2 * frobeniusNorm (U.1 - U'.1) := by
      rw [hfn, frobeniusNormSq_conjTranspose]
      have hsub : UT - VT = qubitKron (U.1 - U'.1)ᵀ
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
        ext z w; simp [UT, VT, qubitKron_apply, Matrix.sub_apply, sub_mul]
      rw [hsub, frobeniusNormSq_qubitKron, frobeniusNormSq_transpose, frobeniusNormSq_one,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_one, Nat.cast_ofNat,
        Real.sqrt_mul (frobeniusNormSq_nonneg _), mul_comm, ← hfn]
    linarith
  linarith

/-- **Claim 17 (`sections/low-deg-conc.tex:160-163`)**:
if `2⁻ⁿ ‖U - U'‖_F² ≤ δ²` and `W^{>k}[Φ_{U'}] ≤ ε²` (with `0 ≤ ε, δ`), then
`W^{>k}[Φ_U] ≤ (ε + 4δ)²`. -/
theorem pauliWeightGt_of_unitary_distance {n k : ℕ} (hn : 1 ≤ n)
    (U U' : unitaryGroup (Fin n → Bool) ℂ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hdist : ((2 : ℝ) ^ n)⁻¹ *
      frobeniusNormSq ((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        (U' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ≤ δ ^ 2)
    (hwt : pauliWeightGt k (unitaryChoiRepNoAux hn U') ≤ ε ^ 2) :
    pauliWeightGt k (unitaryChoiRepNoAux hn U) ≤ (ε + 4 * δ) ^ 2 := by
  have hfn : ∀ {m : ℕ} (M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ),
      frobeniusNorm M = Real.sqrt (frobeniusNormSq M) := fun M => by
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg M), frobeniusNorm_sq]
  have h1 : unitaryChoiRepNoAux hn U =
      unitaryChoiRepNoAux hn U' + (unitaryChoiRepNoAux hn U - unitaryChoiRepNoAux hn U') := by
    abel
  rw [h1]
  refine (pauliWeightGt_add_le k _ _).trans ?_
  refine pow_le_pow_left₀ (by positivity) (add_le_add ?_ ?_) 2
  · calc Real.sqrt (pauliWeightGt k (unitaryChoiRepNoAux hn U'))
        ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hwt
      _ = ε := Real.sqrt_sq hε
  · calc Real.sqrt (pauliWeightGt k (unitaryChoiRepNoAux hn U - unitaryChoiRepNoAux hn U'))
        ≤ Real.sqrt (((2 : ℝ) ^ (n + 1))⁻¹ *
            frobeniusNormSq (unitaryChoiRepNoAux hn U - unitaryChoiRepNoAux hn U')) :=
          Real.sqrt_le_sqrt (pauliWeightGt_le_parseval k _)
      _ = Real.sqrt (((2 : ℝ) ^ (n + 1))⁻¹) *
            frobeniusNorm (unitaryChoiRepNoAux hn U - unitaryChoiRepNoAux hn U') := by
          rw [Real.sqrt_mul (by positivity), hfn]
      _ ≤ Real.sqrt (((2 : ℝ) ^ (n + 1))⁻¹) *
            (4 * Real.sqrt 2 * frobeniusNorm (U.1 - U'.1)) := by
          gcongr; exact choi_distance_from_unitary_distance hn U U'
      _ = 4 * Real.sqrt (((2 : ℝ) ^ n)⁻¹ *
            frobeniusNormSq (U.1 - U'.1)) := by
          rw [hfn, pow_succ, mul_inv, Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity)]
          have hsq2 : Real.sqrt ((2 : ℝ)⁻¹) * Real.sqrt 2 = 1 := by
            rw [← Real.sqrt_mul (by positivity), inv_mul_cancel₀ (by norm_num), Real.sqrt_one]
          calc Real.sqrt (((2 : ℝ) ^ n)⁻¹) * Real.sqrt ((2 : ℝ)⁻¹) *
                (4 * Real.sqrt 2 * Real.sqrt (frobeniusNormSq (U.1 - U'.1)))
              = 4 * (Real.sqrt ((2 : ℝ)⁻¹) * Real.sqrt 2) *
                  (Real.sqrt (((2 : ℝ) ^ n)⁻¹) * Real.sqrt (frobeniusNormSq (U.1 - U'.1))) := by
                ring
            _ = 4 * (Real.sqrt (((2 : ℝ) ^ n)⁻¹) * Real.sqrt (frobeniusNormSq (U.1 - U'.1))) := by
                rw [hsq2, mul_one]
      _ ≤ 4 * Real.sqrt (δ ^ 2) := by gcongr
      _ = 4 * δ := by rw [Real.sqrt_sq hδ]

/-- **Lemma 14, part 1 (`eqn:lem:removing_CZgates:choirepdist`)**:
`‖Φ̂_C - Φ̂_{C̃}‖₂² ≤ 64 m² / 2^l`. -/
theorem removing_cz_gates_choi_dist {n d l : ℕ} (hn : 1 ≤ n) (C : QACCircuit n d) :
    ∑ P : PauliString (n + 1),
        ‖pauliCoeff (unitaryChoiRepNoAux hn C.unitary) P -
          pauliCoeff (unitaryChoiRepNoAux hn (C.removeLargeGates l).unitary) P‖ ^ 2 ≤
      64 * ((C.largeGates l).length : ℝ) ^ 2 / (2 : ℝ) ^ l := by
  have hsub : ∀ P, pauliCoeff (unitaryChoiRepNoAux hn C.unitary) P -
      pauliCoeff (unitaryChoiRepNoAux hn (C.removeLargeGates l).unitary) P =
      pauliCoeff (unitaryChoiRepNoAux hn C.unitary -
        unitaryChoiRepNoAux hn (C.removeLargeGates l).unitary) P :=
    fun P => (pauliCoeff_sub _ _ P).symm
  simp_rw [hsub, ← pauli_parseval]
  have h1 := choi_distance_from_unitary_distance hn C.unitary (C.removeLargeGates l).unitary
  have hsq := pow_le_pow_left₀ (frobeniusNorm_nonneg _) h1 2
  rw [frobeniusNorm_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), frobeniusNorm_sq] at hsq
  have h2 := rem_cz_unitary_distance (l := l) C
  rw [pow_succ, mul_inv, mul_assoc]
  calc ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ)⁻¹ *
        frobeniusNormSq (unitaryChoiRepNoAux hn C.unitary -
          unitaryChoiRepNoAux hn (C.removeLargeGates l).unitary))
      ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ)⁻¹ * (4 ^ 2 * 2 *
          frobeniusNormSq (C.unitary.1 - (C.removeLargeGates l).unitary.1))) := by gcongr
    _ = 16 * (((2 : ℝ) ^ n)⁻¹ *
          frobeniusNormSq (C.unitary.1 - (C.removeLargeGates l).unitary.1)) := by ring
    _ ≤ 16 * (4 * ((C.largeGates l).length : ℝ) ^ 2 / (2 : ℝ) ^ l) := by gcongr
    _ = 64 * ((C.largeGates l).length : ℝ) ^ 2 / (2 : ℝ) ^ l := by ring

/-- **Lemma 14, part 2 (`eqn:weights`)**:
`W^{>k}[Φ_C] ≤ (√(W^{>k}[Φ_{C̃}]) + 8 m / √(2^l))²`. -/
theorem removing_cz_gates_weight_bound {n d l k : ℕ} (hn : 1 ≤ n) (C : QACCircuit n d) :
    pauliWeightGt k (unitaryChoiRepNoAux hn C.unitary) ≤
      (Real.sqrt (pauliWeightGt k (unitaryChoiRepNoAux hn (C.removeLargeGates l).unitary)) +
        8 * ((C.largeGates l).length : ℝ) / Real.sqrt ((2 : ℝ) ^ l)) ^ 2 := by
  have h := pauliWeightGt_of_unitary_distance hn C.unitary (C.removeLargeGates l).unitary
    (δ := 2 * ((C.largeGates l).length : ℝ) / Real.sqrt ((2 : ℝ) ^ l))
    (ε := Real.sqrt (pauliWeightGt k (unitaryChoiRepNoAux hn (C.removeLargeGates l).unitary)))
    (by positivity) (Real.sqrt_nonneg _)
    (by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using rem_cz_unitary_distance (l := l) C)
    (by rw [Real.sq_sqrt (pauliWeightGt_nonneg k _)])
  simpa [show (4 : ℝ) * (2 * ((C.largeGates l).length : ℝ) / Real.sqrt ((2 : ℝ) ^ l)) =
      8 * ((C.largeGates l).length : ℝ) / Real.sqrt ((2 : ℝ) ^ l) by ring] using h

/-! ### Spectral concentration theorems (Theorems 10, 12, 21 and Corollary 11) -/

/-- **Theorem 12 (`thm:anc_free_concentration`)**: for any depth-`d` (`d ≥ 1`), size-`s` `QAC`
circuit `C` on `n ≥ 1` qubits (without auxiliary qubits), and any `k` with `2 ≤ k` or `1 ≤ C.size`,
`W^{>k}[Φ_C] ≤ 64 s² 2^{-k^{1/d}}`. -/
theorem qac_anc_free_pauli_concentration {n d k : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (C : QACCircuit n d) (hk : 2 ≤ k ∨ 1 ≤ C.size) :
    pauliWeightGt k (unitaryChoiRepNoAux hn C.unitary) ≤
      64 * (C.size : ℝ) ^ 2 * (2 : ℝ) ^ (-(k : ℝ) ^ ((d : ℝ)⁻¹)) := by
  by_cases hk2 : 2 ≤ k
  · set r : ℕ := Nat.floor ((k - 1 : ℝ) ^ ((d : ℝ)⁻¹))
    set l : ℕ := r + 1
    have hk1_pos : (1 : ℝ) ≤ (k - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hr_pos : 1 ≤ r := by
      rw [Nat.one_le_floor_iff]
      exact Real.one_le_rpow hk1_pos (by positivity)
    have hpow_le : r ^ d + 1 ≤ k := by
      have h1 : (r : ℝ) ≤ (k - 1 : ℝ) ^ ((d : ℝ)⁻¹) := Nat.floor_le (by positivity)
      have h2 : ((r ^ d : ℕ) : ℝ) ≤ (k - 1 : ℝ) := by
        rw [Nat.cast_pow]
        calc (r : ℝ) ^ d ≤ ((k - 1 : ℝ) ^ ((d : ℝ)⁻¹)) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg r) h1 d
          _ = ((k - 1 : ℝ) ^ ((d : ℝ)⁻¹)) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
          _ = (k - 1 : ℝ) ^ (((d : ℝ)⁻¹) * (d : ℝ)) :=
              (Real.rpow_mul (by linarith) _ _).symm
          _ = (k - 1 : ℝ) := by
              rw [inv_mul_cancel₀ (by positivity : (d : ℝ) ≠ 0), Real.rpow_one]
      exact_mod_cast (show ((r ^ d + 1 : ℕ) : ℝ) ≤ (k : ℝ) by
        rw [Nat.cast_add, Nat.cast_one]; linarith)
    have hzero : pauliWeightGt k (unitaryChoiRepNoAux hn (C.removeLargeGates l).unitary) = 0 := by
      have hsmall := pauliWeightGt_qac_small_gates_eq_zero (n := n) (a := 0) (by omega) hr_pos
        (C.removeLargeGates l)
        (fun j G hG => by
          rw [QACCircuit.removeLargeGates_czLayers, CZLayer.removeLarge_gates] at hG
          have := of_decide_eq_true (List.mem_filter.mp hG).2
          omega)
        isDensityMatrix_one_zero
      have hnoaux : unitaryChoiRep (by omega : 1 ≤ n + 0) (C.removeLargeGates l).unitary
          isDensityMatrix_one_zero =
          unitaryChoiRepNoAux hn (C.removeLargeGates l).unitary := by
        rw [unitaryChoiRep_eq_choiRep, unitaryChoiRepNoAux_eq_choiRep]
        ext z w
        rw [choiRep_apply, choiRep_apply, unitaryChannel_apply, unitaryChannelNoAux_apply,
          unitaryChannel_apply]
      rw [hnoaux] at hsmall
      have hle := pauliWeightGt_antitone hpow_le
        (unitaryChoiRepNoAux hn (C.removeLargeGates l).unitary)
      have hnn := pauliWeightGt_nonneg k (unitaryChoiRepNoAux hn (C.removeLargeGates l).unitary)
      linarith [hsmall, hle, hnn]
    have hrem := removing_cz_gates_weight_bound (l := l) (k := k) hn C
    rw [hzero, Real.sqrt_zero, zero_add, div_pow, mul_pow,
      Real.sq_sqrt (by positivity)] at hrem
    have hm_le : ((C.largeGates l).length : ℝ) ≤ (C.size : ℝ) := by
      exact_mod_cast (by have := C.size_eq_sum_filter l; omega : (C.largeGates l).length ≤ C.size)
    have hl_ge : (k : ℝ) ^ ((d : ℝ)⁻¹) ≤ (l : ℝ) := by
      have hgt : (k - 1 : ℝ) ^ ((d : ℝ)⁻¹) < (l : ℝ) := by
        rw [show (l : ℝ) = (r : ℝ) + 1 by dsimp [l]; push_cast; ring]
        exact Nat.lt_floor_add_one _
      have hpow_gt : (k - 1 : ℝ) < (l : ℝ) ^ d := by
        calc (k - 1 : ℝ)
            = ((k - 1 : ℝ) ^ ((d : ℝ)⁻¹)) ^ (d : ℝ) := by
                rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ (by positivity), Real.rpow_one]
          _ = ((k - 1 : ℝ) ^ ((d : ℝ)⁻¹)) ^ d := Real.rpow_natCast _ d
          _ < (l : ℝ) ^ d := pow_lt_pow_left₀ hgt (by positivity) (by omega)
      have hpow_ge : k ≤ l ^ d := by
        have : (k - 1 : ℕ) < l ^ d := by
          exact_mod_cast (show ((k - 1 : ℕ) : ℝ) < ((l ^ d : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Nat.cast_pow]; exact hpow_gt)
        omega
      calc (k : ℝ) ^ ((d : ℝ)⁻¹)
          ≤ ((l ^ d : ℕ) : ℝ) ^ ((d : ℝ)⁻¹) :=
            Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hpow_ge) (by positivity)
        _ = ((l : ℝ) ^ (d : ℝ)) ^ ((d : ℝ)⁻¹) := by rw [Nat.cast_pow, Real.rpow_natCast]
        _ = (l : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg l), mul_inv_cancel₀ (by positivity), Real.rpow_one]
    have h2l : ((2 : ℝ) ^ l)⁻¹ ≤ (2 : ℝ) ^ (-(k : ℝ) ^ ((d : ℝ)⁻¹)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hl_ge)
    calc pauliWeightGt k (unitaryChoiRepNoAux hn C.unitary)
        ≤ 64 * ((C.largeGates l).length : ℝ) ^ 2 / (2 : ℝ) ^ l := by
            simpa [show (8 : ℝ) ^ 2 = 64 by norm_num] using hrem
      _ = 64 * ((C.largeGates l).length : ℝ) ^ 2 * ((2 : ℝ) ^ l)⁻¹ := by ring
      _ ≤ 64 * (C.size : ℝ) ^ 2 * (2 : ℝ) ^ (-(k : ℝ) ^ ((d : ℝ)⁻¹)) := by gcongr
  · have hs1 : 1 ≤ C.size := hk.resolve_left hk2
    have htotal : pauliWeightGt k (unitaryChoiRepNoAux hn C.unitary) ≤ 1 := by
      rw [unitaryChoiRepNoAux_eq_choiRep]
      exact (pauliWeightGt_le_total k _).trans
        (choiRep_weight_bounds (unitaryChannelNoAux hn C.unitary)).2
    have hs_ge : (1 : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast hs1
    by_cases hk0 : k = 0
    · subst hk0
      have hpow : (0 : ℝ) ^ ((d : ℝ)⁻¹) = 0 := Real.zero_rpow (by positivity)
      simp only [Nat.cast_zero, hpow, neg_zero, Real.rpow_zero, mul_one]
      nlinarith
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [Nat.cast_one, Real.one_rpow]
      have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
      rw [h2]
      nlinarith

/-- **Formalization note witness (`thm:anc_free_concentration` at `k = 1, s = 0`)**:
for `n = 1, d = 1`, the identity `QAC` circuit has size `s = 0`, yet `W^{>1}[Φ_I] = 3/4 > 0`. -/
theorem qac_anc_free_concentration_counterexample_k1_s0 :
    let C : QACCircuit 1 1 :=
      { singleLayers := fun _ _ => 1
        czLayers := fun _ => ⟨[], List.Pairwise.nil⟩ }
    C.size = 0 ∧
      (64 : ℝ) * (C.size : ℝ) ^ 2 * (2 : ℝ) ^ (-(1 : ℝ) ^ ((1 : ℝ)⁻¹)) <
        pauliWeightGt 1 (unitaryChoiRepNoAux (by omega) C.unitary) := by
  intro C
  have hsize : C.size = 0 := by simp [C, QACCircuit.size_eq, CZLayer.size_eq]
  refine ⟨hsize, ?_⟩
  rw [hsize]
  simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]
  have hU : C.unitary = 1 := by
    apply Subtype.ext
    simp [C, QACCircuit.unitary_succ, QACCircuit.unitary_zero, QACCircuit.tail_singleLayers,
      SingleQubitLayer.toUnitary_val, SingleQubitLayer.toMatrix_one, CZLayer.toUnitary_eq]
  rw [hU]
  let Pzz : PauliString 2 := fun _ => .Z
  have hdeg : 1 < Pzz.degree := by
    rw [PauliString.degree_eq_card_supp]
    have hsupp : Pzz.supp = Finset.univ := by
      ext i; rw [PauliString.mem_supp_iff]; simp [Pzz]
    rw [hsupp, Finset.card_univ, Fintype.card_fin]
    omega
  have hpos : 0 < ‖pauliCoeff (unitaryChoiRepNoAux (n := 1) (by omega) 1) Pzz‖ ^ 2 := by
    have h0 : pauliCoeff (unitaryChoiRepNoAux (n := 1) (by omega) 1) Pzz = 1 / 2 := by
      rw [pauliCoeff_eq_trace]
      have h1 : unitaryChoiRepNoAux (n := 1) (by omega) 1 = rho0Matrix 1 (by omega) := by
        rw [unitaryChoiRep_altdef]
        have hk : qubitKron (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
          ext z w
          rw [qubitKron_apply]
          simp only [Matrix.one_apply]
          by_cases hzw : z = w
          · subst hzw; simp
          · rw [ite_eq_right hzw]
            by_cases h1 : (finAddEquiv 1 1 z).1 = (finAddEquiv 1 1 w).1
            · have h2 : (finAddEquiv 1 1 z).2 ≠ (finAddEquiv 1 1 w).2 := fun h2 =>
                hzw ((finAddEquiv 1 1).injective (Prod.ext h1 h2))
              simp [h2]
            · simp [h1]
        simp only [Submonoid.coe_one, Matrix.transpose_one, Matrix.conjTranspose_one, hk,
          Matrix.one_mul, Matrix.mul_one]
      rw [h1]
      have htr : (Pzz.toMatrix * rho0Matrix 1 (by omega)).trace = 2 := by
        have hdiag : ∀ x : Fin 2 → Bool,
            (Pzz.toMatrix * rho0Matrix 1 (by omega)) x x =
              Pzz.toMatrix x x * rho0Matrix 1 (by omega) x x := fun x => by
          rw [Matrix.mul_apply, Finset.sum_eq_single x]
          · intro y _ hy
            have hp : Pzz.toMatrix x y = 0 := by
              rw [PauliString.toMatrix_apply]
              obtain ⟨i, hi⟩ := Function.ne_iff.mp hy.symm
              exact Finset.prod_eq_zero (Finset.mem_univ i)
                (by simp [Pzz, SinglePauli.toMatrix_Z, Cslib.Quantum.pauliZ_apply, hi])
            rw [hp, zero_mul]
          · intro hx; exact absurd (Finset.mem_univ x) hx
        simp only [Matrix.trace, Matrix.diag_apply]
        rw [Finset.sum_congr rfl fun x _ => hdiag x]
        have hfin : (Finset.univ : Finset (Fin 2 → Bool)) =
            {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
        rw [hfin]
        have hval : ∀ a b : Bool,
            Pzz.toMatrix ![a, b] ![a, b] * rho0Matrix 1 (by omega) ![a, b] ![a, b] =
              if a = b then (1 : ℂ) else 0 := fun a b => by
          rw [PauliString.toMatrix_apply, rho0Matrix_apply, Fin.prod_univ_two]
          have h0 : ((finAddEquiv 0 2) ![a, b]).2 0 = a := by
            rw [finAddEquiv_apply_snd]; rfl
          have h1 : ((finAddEquiv 0 2) ![a, b]).2 1 = b := by
            rw [finAddEquiv_apply_snd]; rfl
          cases a <;> cases b <;>
            simp [Pzz, SinglePauli.toMatrix_Z, Cslib.Quantum.pauliZ_apply, h0, h1]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        rw [hval, hval, hval, hval]
        norm_num
      rw [htr]; norm_num
    rw [h0]; norm_num
  rw [pauliWeightGt_eq_sum]
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum
      (f := fun P : PauliString 2 => ‖pauliCoeff (unitaryChoiRepNoAux (n := 1) (by omega) 1) P‖ ^ 2)
      (fun _ _ => sq_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ Pzz, hdeg⟩))

/-- **Theorems 10 and 21 (`thm:pauli-concentration`, `thm:low_deg_conc_formal_arb_anc`)**:
for any `(n + a)`-qubit `QAC` circuit `C` of depth `d ≥ 1` and size `s`, any `a`-qubit density
matrix `ψ`, and any `k` with `2 ≤ k` or `1 ≤ C.size`,
`W^{>k}[Φ_{C, ψ}] ≤ 64 s² 2^{a - k^{1/d}} ‖ψ‖_F²`. -/
theorem qac_pauli_concentration {n a d k : ℕ} (h : 1 ≤ n + a) (hd : 1 ≤ d)
    (C : QACCircuit (n + a) d)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ)
    (hk : 2 ≤ k ∨ 1 ≤ C.size) :
    pauliWeightGt k (unitaryChoiRep h C.unitary hψ) ≤
      64 * (C.size : ℝ) ^ 2 * (2 : ℝ) ^ (-(k : ℝ) ^ ((d : ℝ)⁻¹)) *
        ((2 : ℝ) ^ a * frobeniusNormSq ψ) := by
  have hchoi : unitaryChoiRep h C.unitary hψ =
      choiRep (auxChannel (unitaryChannelNoAux h C.unitary) hψ) := by
    rw [unitaryChoiRep_eq_choiRep]
    ext z w
    rw [choiRep_apply, choiRep_apply, unitaryChannel_apply, auxChannel_apply,
      unitaryChannelNoAux_apply, unitaryChannel_apply]
    have hkron :
        qubitKron (qubitKron (Matrix.single (finAddEquiv n 1 z).1 (finAddEquiv n 1 w).1 1) ψ)
          (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) =
        qubitKron (Matrix.single (finAddEquiv n 1 z).1 (finAddEquiv n 1 w).1 1) ψ := by
      ext p q
      rw [qubitKron_apply]
      have h0 : ∀ u : Fin (n + a) → Bool, (finAddEquiv (n + a) 0 u).1 = u := fun u => by
        ext i; simp [finAddEquiv_apply_fst]
      have h1 : ∀ u v : Fin 0 → Bool, (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) u v = 1 :=
        fun u v => by rw [Matrix.one_apply, ite_eq_left (funext fun i => i.elim0)]
      rw [h0 p, h0 q, h1, mul_one]
    have hlast : lastQubitSplitEquiv (n := n) (a := a) h =
        lastQubitSplitEquiv (n := n + a) (a := 0) h := by
      apply Equiv.ext; intro u
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · rw [lastQubitSplitEquiv_apply_fst, lastQubitSplitEquiv_apply_fst]
      · rw [lastQubitSplitEquiv_apply_snd, lastQubitSplitEquiv_apply_snd]
        congr 1
    rw [hkron, hlast]
  rw [hchoi]
  refine (pauliWeightGt_aux_le (unitaryChannelNoAux h C.unitary) hψ k).trans ?_
  rw [mul_comm ((2 : ℝ) ^ a * frobeniusNormSq ψ), ← unitaryChoiRepNoAux_eq_choiRep]
  exact mul_le_mul_of_nonneg_right (qac_anc_free_pauli_concentration h hd C hk)
    (mul_nonneg (by positivity) (frobeniusNormSq_nonneg ψ))

/-- **Corollary 11 (`sections/low-deg-conc.tex:18-21`)**: low-degree Pauli concentration for
convex combinations of `QAC` channels. -/
theorem qac_convex_comb_pauli_concentration {n a d k : ℕ} (h : 1 ≤ n + a) (hd : 1 ≤ d)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i) (hα1 : ∑ i : ι, α i = 1)
    (C : ι → QACCircuit (n + a) d) (s : ℕ) (hs : ∀ i, (C i).size ≤ s)
    (ψ : ι → Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (hψ : ∀ i, Cslib.Quantum.IsDensityMatrix (ψ i)) (hk : 2 ≤ k) :
    pauliWeightGt k (∑ i : ι, (α i : ℂ) • unitaryChoiRep h (C i).unitary (hψ i)) ≤
      64 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (-(k : ℝ) ^ ((d : ℝ)⁻¹)) * (2 : ℝ) ^ a *
        (Finset.univ.sup' Finset.univ_nonempty fun i => frobeniusNormSq (ψ i)) := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun i => frobeniusNormSq (ψ i)
  have hle : ∀ i : ι,
      pauliWeightGt k (choiRep (unitaryChannel h (C i).unitary (hψ i))) ≤
        64 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (-(k : ℝ) ^ ((d : ℝ)⁻¹)) * (2 : ℝ) ^ a * M := by
    intro i
    rw [← unitaryChoiRep_eq_choiRep]
    refine (qac_pauli_concentration h hd (C i) (hψ i) (Or.inl hk)).trans ?_
    have hsi : ((C i).size : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs i
    have hψi : frobeniusNormSq (ψ i) ≤ M :=
      Finset.le_sup' (fun j => frobeniusNormSq (ψ j)) (Finset.mem_univ i)
    have hmul : 64 * ((C i).size : ℝ) ^ 2 * (2 : ℝ) ^ (-(k : ℝ) ^ ((d : ℝ)⁻¹)) *
        ((2 : ℝ) ^ a * frobeniusNormSq (ψ i)) ≤
        64 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (-(k : ℝ) ^ ((d : ℝ)⁻¹)) * ((2 : ℝ) ^ a * M) := by
      have hnn_ψ : 0 ≤ (2 : ℝ) ^ a * frobeniusNormSq (ψ i) :=
        mul_nonneg (by positivity) (frobeniusNormSq_nonneg _)
      gcongr
    linarith
  have hcomb := pauliWeightGt_linearComb_le α hα
    (fun i => unitaryChannel h (C i).unitary (hψ i)) hle
  simp_rw [unitaryChoiRep_eq_choiRep]
  simpa [hα1] using hcomb

/-- Joint non-vacuity witness: a non-degenerate depth-1, size-1 `QACCircuit` on `3 + 1 = 4` qubits
with a 3-qubit `CZ` gate and clean auxiliary qubit jointly satisfies the hypotheses of the main
spectral-concentration and lower-bound theorems. -/
theorem qac_nonvacuity_witness :
    ∃ (C : QACCircuit (3 + 1) 1),
      C.size = 1 ∧
      pauliWeightGt 2 (unitaryChoiRep (by omega : 1 ≤ 3 + 1) C.unitary
        (isDensityMatrix_cleanState 1)) ≤
        64 * (C.size : ℝ) ^ 2 * (2 : ℝ) ^ (-(2 : ℝ) ^ ((1 : ℝ)⁻¹)) *
          ((2 : ℝ) ^ 1 * frobeniusNormSq (cleanState 1)) := by
  let G : Finset (Fin 4) := {0, 1, 2}
  let C : QACCircuit (3 + 1) 1 :=
    { singleLayers := fun _ _ => 1
      czLayers := fun _ => ⟨[G], List.pairwise_singleton _ _⟩ }
  refine ⟨C, by simp [C, QACCircuit.size_eq, CZLayer.size_eq], ?_⟩
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    qac_pauli_concentration (n := 3) (a := 1) (d := 1) (k := 2)
      (by omega) (by omega) C (isDensityMatrix_cleanState 1) (Or.inl (by omega))

end Papers.arxiv_2311_09631
