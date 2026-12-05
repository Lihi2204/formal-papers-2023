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

public import Papers.arxiv_2311_13679.CircuitPeeling
import Cslib.Computability.Circuit.Depth
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Wire-Size `AC0` Approximate Degree (BKT19 Theorem 5) and Corollary 8

Formalizes the Bun–Kothari–Thaler (2019) Theorem 5 sublinear approximate-degree upper bound for
linear-wire-size `AC0` (`LC^0`) circuits, together with **Corollary 8 (`cor:qnc0lin`)** and the
introduction's linear-size `AC0 ∘ QNC0/qpoly` theorem (`main.tex:224-230`, `main.tex:595-614`),
proved unconditionally under standard Lean axioms via quantum query composition:

- Depth induction over peeled circuits (`exists_quantum_query_alg_ac0`), combining sequential
  heavy-gate evaluation (`evalListAlg`, Cauchy–Schwarz) with coherent oracle substitution
  (`composeOracleAlg`) for light depth-1 gates.
- **Bun–Kothari–Thaler (2019) Theorem 5** (`bkt_linear_size_ac0_approxDegree`,
  `bkt_theorem5_sublinear`): every depth-`d` circuit of wire size `≤ W` has `ε`-approximate
  degree `O_d((W + 1)^{1 - 2^{-d}} · (log((W + 1)/ε + 2))^d)`, hence `o(n)` for `LC^0` at
  inverse-polynomial error `1 / p(n)`.
- **Corollary 8 (`cor:qnc0lin`) & Intro Theorem (`main.tex:224-230`)** (`cor_qnc0lin`):
  `LC^0 ∘ QNC0/qpoly` has `Cslib.Crypto.Negligible` correlation with `Parity_n`.
- Unconditional non-degenerate witness (`linearSizeAC0_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2311_13679

open Finset Cslib Cslib.BitString Cslib.Quantum Cslib.QueryComplexity
open Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open scoped BigOperators NNReal

/-! ### Bun–Kothari–Thaler (2019) Theorem 5 via quantum query depth induction -/

/-- Pure real-arithmetic step combining the heavy-gate query count and the coherently composed
outer-peeled query count in the depth induction for `exists_quantum_query_alg_ac0`. -/
private theorem query_step_arith {d W T_heavy T_out k_l r : ℕ} {K_d ε : ℝ}
    (hK_d : 1 ≤ K_d) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hT_heavy : (T_heavy : ℝ) ≤
      512 * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) *
        Real.log ((W + 1 : ℝ) / ε + 2))
    (hT_out : (T_out : ℝ) ≤
      K_d * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) *
        (Real.log ((W + 1 : ℝ) / (ε / 2) + 2)) ^ d)
    (hk_l_len : (2 : ℝ) ^ k_l ≤
      16 * Real.log (1 / (ε / (16 * (max T_out 1 : ℕ))) ^ 2 + 2))
    (hr_le : (r : ℝ) ≤ 2 * (W + 1 : ℝ) ^ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)))) :
    ((T_heavy + T_out * (max 1 (2 ^ k_l * (4 * (r + 1))) +
        max 1 (2 ^ k_l * (4 * (r + 1)))) : ℕ) : ℝ) ≤
      (512 + 512 * K_d * (2 : ℝ) ^ d *
        (2 * Real.log (16 * K_d * (2 : ℝ) ^ d + 2) + 2 * ((d : ℝ) + 2))) *
        (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) *
        (Real.log ((W + 1 : ℝ) / ε + 2)) ^ (d + 1) := by
  let L : ℝ := Real.log ((W + 1 : ℝ) / ε + 2)
  let C_log : ℝ := 2 * Real.log (16 * K_d * (2 : ℝ) ^ d + 2) + 2 * ((d : ℝ) + 2)
  let η : ℝ := (ε / (16 * (max T_out 1 : ℕ))) ^ 2
  let T_sub : ℕ := max 1 (2 ^ k_l * (4 * (r + 1)))
  let T_p2 : ℕ := T_out * (T_sub + T_sub)
  have hW1_ge : (1 : ℝ) ≤ W + 1 := by linarith [Nat.cast_nonneg (α := ℝ) W]
  have hdiv_ge : (1 : ℝ) ≤ (W + 1 : ℝ) / ε := (one_le_div hε).mpr (by linarith)
  have hL_ge_one : 1 ≤ L := by
    have h3 : Real.exp 1 ≤ (W + 1 : ℝ) / ε + 2 := by
      have hexp := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h3
  have hC_log_pos : 1 ≤ C_log := by
    have hlog : 0 ≤ Real.log (16 * K_d * (2 : ℝ) ^ d + 2) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    dsimp only [C_log]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hη_pos : 0 < η := by positivity
  have hT_out_simpl : (T_out : ℝ) ≤
      K_d * (2 : ℝ) ^ d * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) * L ^ d := by
    have hlog2 : Real.log ((W + 1 : ℝ) / (ε / 2) + 2) ≤ 2 * L := by
      have harg : (W + 1 : ℝ) / (ε / 2) + 2 ≤ 2 * ((W + 1 : ℝ) / ε + 2) := by
        rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc]; linarith
      calc
        Real.log ((W + 1 : ℝ) / (ε / 2) + 2)
          ≤ Real.log (2 * ((W + 1 : ℝ) / ε + 2)) :=
            Real.log_le_log (by positivity) harg
        _ = Real.log 2 + L := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * L := by linarith [Real.log_two_lt_d9]
    have hlog_nn : 0 ≤ Real.log ((W + 1 : ℝ) / (ε / 2) + 2) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) < (W + 1 : ℝ) / (ε / 2) by positivity])
    calc
      (T_out : ℝ) ≤ K_d * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) *
          (Real.log ((W + 1 : ℝ) / (ε / 2) + 2)) ^ d := hT_out
      _ ≤ K_d * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) * (2 * L) ^ d := by gcongr
      _ = K_d * (2 : ℝ) ^ d * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) * L ^ d := by
          rw [mul_pow]; ring
  have hlog_eta : Real.log (1 / η + 2) ≤ C_log * L := by
    let X : ℝ := (W + 1 : ℝ) / ε + 2
    have hX_ge : 1 ≤ X := by dsimp only [X]; linarith
    have hL_le_X : L ≤ X := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hW1_rpow_le : (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) ≤ X := by
      have h2neg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(d : ℤ)) := by positivity
      have h1 : (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) ≤ (W + 1 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hW1_ge (by linarith)
      rw [Real.rpow_one] at h1
      have h2 : (W + 1 : ℝ) ≤ (W + 1 : ℝ) / ε := by
        rw [le_div_iff₀ hε]; nlinarith
      exact h1.trans (by dsimp only [X]; linarith)
    have hmaxT_le : max (T_out : ℝ) 1 ≤ K_d * (2 : ℝ) ^ d * X ^ (d + 1) := by
      have hT1 : (T_out : ℝ) ≤ K_d * (2 : ℝ) ^ d * X ^ (d + 1) := by
        calc
          (T_out : ℝ) ≤ K_d * (2 : ℝ) ^ d * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) *
              L ^ d := hT_out_simpl
          _ ≤ K_d * (2 : ℝ) ^ d * X * X ^ d := by
              have hpow : L ^ d ≤ X ^ d := pow_le_pow_left₀ (by linarith) hL_le_X d
              have hK2 : 0 ≤ K_d * (2 : ℝ) ^ d := by positivity
              have h1 : K_d * (2 : ℝ) ^ d * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) ≤
                  K_d * (2 : ℝ) ^ d * X := mul_le_mul_of_nonneg_left hW1_rpow_le hK2
              exact mul_le_mul h1 hpow (by positivity) (by positivity)
          _ = K_d * (2 : ℝ) ^ d * X ^ (d + 1) := by rw [pow_succ']; ring
      have h1le : (1 : ℝ) ≤ K_d * (2 : ℝ) ^ d * X ^ (d + 1) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hK_d (one_le_pow₀ (by norm_num)))
          (one_le_pow₀ hX_ge)
      exact max_le hT1 h1le
    have hinv_eps : 1 / ε ≤ X := by
      have : 1 / ε ≤ (W + 1 : ℝ) / ε := div_le_div_of_nonneg_right hW1_ge hε.le
      dsimp only [X]; linarith
    have harg_le : 1 / η + 2 ≤ (16 * K_d * (2 : ℝ) ^ d + 2) ^ 2 * X ^ (2 * (d + 2)) := by
      have hbase : 16 * max (T_out : ℝ) 1 / ε ≤ (16 * K_d * (2 : ℝ) ^ d) * X ^ (d + 2) := by
        calc
          16 * max (T_out : ℝ) 1 / ε = 16 * max (T_out : ℝ) 1 * (1 / ε) := by ring
          _ ≤ 16 * (K_d * (2 : ℝ) ^ d * X ^ (d + 1)) * X := by gcongr
          _ = (16 * K_d * (2 : ℝ) ^ d) * X ^ (d + 2) := by rw [pow_succ]; ring
      have h1eta : 1 / η = (16 * max (T_out : ℝ) 1 / ε) ^ 2 := by
        dsimp only [η]
        rw [one_div, ← inv_pow, inv_div, Nat.cast_max, Nat.cast_one]
      rw [h1eta]
      have hsq1 : (16 * max (T_out : ℝ) 1 / ε) ^ 2 ≤
          (16 * K_d * (2 : ℝ) ^ d) ^ 2 * X ^ (2 * (d + 2)) := by
        calc
          (16 * max (T_out : ℝ) 1 / ε) ^ 2
            ≤ ((16 * K_d * (2 : ℝ) ^ d) * X ^ (d + 2)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hbase 2
          _ = (16 * K_d * (2 : ℝ) ^ d) ^ 2 * X ^ (2 * (d + 2)) := by
              rw [mul_pow, ← pow_mul, mul_comm (d + 2) 2]
      have hXpow : (1 : ℝ) ≤ X ^ (2 * (d + 2)) := one_le_pow₀ hX_ge
      have hcoef : (16 * K_d * (2 : ℝ) ^ d) ^ 2 + 2 ≤ (16 * K_d * (2 : ℝ) ^ d + 2) ^ 2 := by
        have hnn : 0 ≤ 16 * K_d * (2 : ℝ) ^ d := by positivity
        nlinarith
      have hcoef_mul : ((16 * K_d * (2 : ℝ) ^ d) ^ 2 + 2) * X ^ (2 * (d + 2)) ≤
          (16 * K_d * (2 : ℝ) ^ d + 2) ^ 2 * X ^ (2 * (d + 2)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      linarith
    calc
      Real.log (1 / η + 2)
        ≤ Real.log ((16 * K_d * (2 : ℝ) ^ d + 2) ^ 2 * X ^ (2 * (d + 2))) :=
          Real.log_le_log (by positivity) harg_le
      _ = 2 * Real.log (16 * K_d * (2 : ℝ) ^ d + 2) + (2 * ((d : ℝ) + 2)) * L := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast; rfl
      _ ≤ (2 * Real.log (16 * K_d * (2 : ℝ) ^ d + 2) + 2 * ((d : ℝ) + 2)) * L := by
          have hpos : 0 ≤ Real.log (16 * K_d * (2 : ℝ) ^ d + 2) := by
            refine Real.log_nonneg ?_
            have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            nlinarith
          nlinarith
      _ = C_log * L := rfl
  have hT_sub_le : (T_sub : ℝ) ≤
      256 * C_log * (W + 1 : ℝ) ^ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) * L := by
    have hpow_ge : (1 : ℝ) ≤ (W + 1 : ℝ) ^ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) :=
      Real.one_le_rpow hW1_ge (by positivity)
    have hr1_le : (r + 1 : ℝ) ≤ 4 * (W + 1 : ℝ) ^ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
      linarith
    have hright_le : ((2 ^ k_l * (4 * (r + 1)) : ℕ) : ℝ) ≤
        256 * C_log * (W + 1 : ℝ) ^ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) * L := by
      have hlog_l_nn : 0 ≤ Real.log (1 / η + 2) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) < 1 / η by positivity])
      push_cast
      calc
        (2 : ℝ) ^ k_l * (4 * ((r : ℝ) + 1))
          ≤ (16 * Real.log (1 / η + 2)) * (4 * (4 * (W + 1 : ℝ) ^
              ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))))) :=
            mul_le_mul hk_l_len (by linarith) (by positivity) (by positivity)
        _ ≤ (16 * (C_log * L)) * (4 * (4 * (W + 1 : ℝ) ^
              ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))))) := by
            gcongr
        _ = 256 * C_log * (W + 1 : ℝ) ^ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) * L := by ring
    have h1_le : (1 : ℝ) ≤
        256 * C_log * (W + 1 : ℝ) ^ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) * L :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by norm_num) hC_log_pos) hpow_ge)
        hL_ge_one
    dsimp only [T_sub]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le h1_le hright_le
  have hT_p2_le : (T_p2 : ℝ) ≤
      512 * K_d * (2 : ℝ) ^ d * C_log *
        (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) * L ^ (d + 1) := by
    have hprod_exp :
        (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) *
          (W + 1 : ℝ) ^ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) =
        (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ]
      field_simp
      ring
    have h2mul : (T_p2 : ℝ) = 2 * (T_out : ℝ) * (T_sub : ℝ) := by
      dsimp only [T_p2]; push_cast; ring
    rw [h2mul]
    calc
      2 * (T_out : ℝ) * (T_sub : ℝ)
        ≤ 2 * (K_d * (2 : ℝ) ^ d * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) * L ^ d) *
            (256 * C_log * (W + 1 : ℝ) ^ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) * L) := by
          gcongr
      _ = 512 * K_d * (2 : ℝ) ^ d * C_log *
            ((W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) *
              (W + 1 : ℝ) ^ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)))) * (L ^ d * L) := by ring
      _ = 512 * K_d * (2 : ℝ) ^ d * C_log *
            (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) * L ^ (d + 1) := by
          rw [hprod_exp, ← pow_succ]
  have hL_pow : L ≤ L ^ (d + 1) := by
    calc
      L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (d + 1) := pow_le_pow_right₀ hL_ge_one (Nat.succ_le_succ (Nat.zero_le d))
  have hheavy_pow : (T_heavy : ℝ) ≤
      512 * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) * L ^ (d + 1) :=
    hT_heavy.trans (mul_le_mul_of_nonneg_left hL_pow (by positivity))
  change ((T_heavy + T_p2 : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add]
  linarith

/-- Inductive quantum query upper bound for unbounded-fan-in `AC0` circuits: for every depth `d`,
there exists `K ≥ 1` such that every depth-`≤ d` circuit `C` on `N > 0` inputs with
`wireSize C ≤ W` can be computed within error `0 < ε ≤ 1` in at most
`K * (W + 1)^{1 - 2^{-d}} * (log((W + 1) / ε + 2))^d` quantum queries. -/
theorem exists_quantum_query_alg_ac0 (d : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {N : ℕ} (_ : 0 < N) (C : Circuit signature N 1) (W : ℕ),
        C.depth ≤ d → wireSize C ≤ W →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ (W_q : Type) (_ : Fintype W_q) (_ : DecidableEq W_q) (T : ℕ)
          (U : ℕ → State N W_q →ₗᵢ[ℂ] State N W_q) (ψ₀ : State N W_q)
          (S : Finset (Fin N × Bool × W_q)),
          ‖ψ₀‖ = 1 ∧
          (T : ℝ) ≤ K * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) *
            (Real.log ((W + 1 : ℝ) / ε + 2)) ^ d ∧
          ∀ x : Fin N → Bool,
            |measureProb (run U ψ₀ x T) S - bitVal ℝ (C.eval interpretation x 0)| ≤ ε := by
  induction d with
  | zero =>
    refine ⟨1, le_rfl, fun {N} _ C W hd _ {ε} hε _ => ?_⟩
    have hout0 : C.program.wireDepths (C.outputs 0) = 0 := by
      have hle := (Circuit.depth_le_iff C).mp hd 0
      exact Nat.le_zero.mp hle
    have hinput : ∃ i₀ : Fin N, C.outputs 0 = Wire.input i₀ := by
      cases h : C.outputs 0 with
      | input i₀ => exact ⟨i₀, rfl⟩
      | gate j =>
        rw [h, Program.wireDepths_gateWire] at hout0
        have hpos : ∀ {m : ℕ} (q : Program signature N m) (u : Fin m), 0 < q.depths u := by
          intro m q
          induction q with
          | empty => intro u; exact u.elim0
          | gate q l ih =>
            intro u
            cases u using Fin.lastCases with
            | last => rw [Program.depths_gate_last]; exact Line.depth_pos l _
            | cast u' => rw [Program.depths_gate_castSucc]; exact ih u'
        have := hpos C.program j
        omega
    obtain ⟨i₀, hi₀⟩ := hinput
    obtain ⟨W_q, hF, hD, U, ψ₀, S, hψ₀, hspec⟩ := exists_exact_lit_alg i₀ false
    refine ⟨W_q, hF, hD, 1, U, ψ₀, S, hψ₀, ?_, fun x => ?_⟩
    · simp only [Nat.cast_one, Nat.cast_zero, neg_zero, zpow_zero, sub_self, Real.rpow_zero,
        mul_one, pow_zero, le_refl]
    · have hev : C.eval interpretation x 0 = x i₀ := by
        change C.program.trace interpretation x (C.outputs 0) = x i₀
        rw [hi₀]; rfl
      rw [hspec x, hev, Bool.xor_false, sub_self, abs_zero]
      exact hε.le
  | succ d ih =>
    obtain ⟨K_d, hK_d, hIH⟩ := ih
    -- Precompute the universal constant `K_{d+1}` depending only on `K_d` and `d`.
    let C_log : ℝ := 2 * Real.log (16 * K_d * (2 : ℝ) ^ d + 2) + 2 * ((d : ℝ) + 2)
    have hC_log_pos : 1 ≤ C_log := by
      have h1 : 1 ≤ 16 * K_d * (2 : ℝ) ^ d + 2 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        nlinarith
      have h2 : 0 ≤ Real.log (16 * K_d * (2 : ℝ) ^ d + 2) := Real.log_nonneg h1
      dsimp only [C_log]
      linarith [Nat.cast_nonneg (α := ℝ) d]
    let K_next : ℝ := 512 + 512 * K_d * (2 : ℝ) ^ d * C_log
    have hK_next_ge : 1 ≤ K_next := by
      have hpos : 0 ≤ 512 * K_d * (2 : ℝ) ^ d * C_log := by positivity
      dsimp only [K_next]; linarith
    refine ⟨K_next, hK_next_ge, fun {N} hN C W hd hW {ε} hε hε1 => ?_⟩
    -- Note `L := Real.log ((W + 1) / ε + 2) ≥ 1`.
    set L : ℝ := Real.log ((W + 1 : ℝ) / ε + 2)
    have hW1_ge : (1 : ℝ) ≤ (W + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) W]
    have hdiv_ge : (1 : ℝ) ≤ (W + 1 : ℝ) / ε := by
      rw [le_div_iff₀ hε]; linarith
    have hL_ge_one : 1 ≤ L := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : Real.exp 1 ≤ (W + 1 : ℝ) / ε + 2 := by linarith
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ L := Real.log_le_log (Real.exp_pos 1) h3
    -- Set threshold `r := iterSqrt (d + 1) W + 1` and `B := r ^ 2`.
    let r : ℕ := iterSqrt (d + 1) W + 1
    let B : ℕ := r ^ 2
    have hr_ge : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
    have hB_ge : 1 ≤ B := by dsimp [B]; exact Nat.one_le_pow 2 r hr_ge
    -- Partition depth-1 gates into heavy (`arity > B`) and light (`arity ≤ B`).
    let heavyGates : List (Fin C.size) :=
      (List.finRange C.size).filter fun g =>
        decide (C.program.depths g ≤ 1 ∧ B < (C.program.lines g).op.arity)
    have hheavy_nodup : heavyGates.Nodup := (List.nodup_finRange C.size).filter _
    have hheavy_mem (g : Fin C.size) :
        g ∈ heavyGates ↔ C.program.depths g ≤ 1 ∧ B < (C.program.lines g).op.arity := by
      simp [heavyGates]
    -- Phase 1: evaluate all heavy gates sequentially with per-gate error `δ_h = ε / (8 * max k 1)`.
    let kHeavy : ℕ := heavyGates.length
    have hkHeavy_le_W : kHeavy ≤ W := by
      have hsum_le : ∑ g ∈ heavyGates.toFinset, (C.program.lines g).op.arity ≤ W :=
        (sum_le_univ_sum_of_nonneg (f := fun g : Fin C.size => (C.program.lines g).op.arity)
          fun _ => Nat.zero_le _).trans hW
      have hcard_eq : heavyGates.toFinset.card = kHeavy := List.toFinset_card_of_nodup hheavy_nodup
      have hmul : heavyGates.toFinset.card * 1 ≤
          ∑ g ∈ heavyGates.toFinset, (C.program.lines g).op.arity := by
        rw [mul_one, card_eq_sum_ones]
        refine sum_le_sum fun g hg => ?_
        have hgt := ((hheavy_mem g).mp (List.mem_toFinset.mp hg)).2
        omega
      omega
    let δ_h : ℝ := ε / (8 * (max kHeavy 1 : ℕ))
    have hδ_h_pos : 0 < δ_h := by positivity
    obtain ⟨k_h, hk_h_err, hk_h_len⟩ := exists_amp_doublings hδ_h_pos
    let T_heavy_gate (g : Fin C.size) : ℕ := 2 ^ k_h * orRange (C.program.lines g).op.arity
    have hheavy_algs : ∀ g ∈ heavyGates, ∃ (W_g : Type) (_ : Fintype W_g) (_ : DecidableEq W_g)
        (U_g : ℕ → State N W_g →ₗᵢ[ℂ] State N W_g) (ψ_g : State N W_g)
        (S_g : Finset (Fin N × Bool × W_g)),
        ‖ψ_g‖ = 1 ∧ ∀ x : Fin N → Bool,
          |measureProb (run U_g ψ_g x (T_heavy_gate g)) S_g -
            bitVal ℝ (C.program.eval interpretation x g)| ≤ δ_h := by
      intro g hg
      have ⟨hdp, har⟩ := (hheavy_mem g).mp hg
      obtain ⟨W_g, hF_g, hD_g, T_g, U_g, ψ_g, S_g, hT_g, hψ_g, hspec_g⟩ :=
        exists_depth_one_gate_alg hN C.program g hdp k_h
      let _ := hF_g; let _ := hD_g
      have hT_le : T_g ≤ T_heavy_gate g := by
        have har_ne : (C.program.lines g).op.arity ≠ 0 := by omega
        simpa [T_heavy_gate, har_ne] using hT_g
      refine ⟨W_g × Bool, inferInstance, inferInstance,
        padQueriesAlg T_g U_g, padQueriesInit ψ_g,
        univ.filter fun (i, b, w, c) => b = false ∧ (i, c, w) ∈ S_g,
        norm_padQueriesInit hψ_g, fun x => ?_⟩
      rw [measureProb_run_padQueriesAlg hT_le]
      exact (hspec_g x).trans hk_h_err
    obtain ⟨W_h, hF_h, hD_h, U_h, ψ_h, decode, hψ_h, hheavy_spec⟩ :=
      evalListAlg hN (fun g x => C.program.eval interpretation x g) δ_h hδ_h_pos.le
        heavyGates T_heavy_gate hheavy_algs
    let _ := hF_h; let _ := hD_h
    -- Bound total heavy queries `T_heavy = (heavyGates.map T_heavy_gate).sum`.
    set T_heavy : ℕ := (heavyGates.map T_heavy_gate).sum
    have hT_heavy_bound : (T_heavy : ℝ) ≤
        512 * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) * L := by
      have hsum_eq : (T_heavy : ℝ) =
          (2 ^ k_h : ℝ) * ∑ g ∈ heavyGates.toFinset,
            (orRange (C.program.lines g).op.arity : ℝ) := by
        have h1 : T_heavy = ∑ g ∈ heavyGates.toFinset, T_heavy_gate g := by
          dsimp only [T_heavy]
          rw [← List.sum_toFinset _ hheavy_nodup]
        rw [h1]
        simp only [T_heavy_gate, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_sum]
      have hor_le : ∑ g ∈ heavyGates.toFinset, (orRange (C.program.lines g).op.arity : ℝ) ≤
          8 * ∑ g ∈ heavyGates.toFinset, Real.sqrt ((C.program.lines g).op.arity : ℝ) := by
        rw [mul_sum]
        refine sum_le_sum fun g hg => ?_
        have har : 1 ≤ (C.program.lines g).op.arity := by
          have := ((hheavy_mem g).mp (List.mem_toFinset.mp hg)).2; omega
        have hsq1 : 1 ≤ Nat.sqrt (C.program.lines g).op.arity := Nat.sqrt_pos.mpr har
        have hsq_le : (Nat.sqrt (C.program.lines g).op.arity : ℝ) ≤
            Real.sqrt ((C.program.lines g).op.arity : ℝ) := Real.nat_sqrt_le_real_sqrt
        have h1R : (1 : ℝ) ≤ (Nat.sqrt (C.program.lines g).op.arity : ℝ) := by exact_mod_cast hsq1
        simp only [orRange, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        linarith
      have hcs_sqrt : ∑ g ∈ heavyGates.toFinset, Real.sqrt ((C.program.lines g).op.arity : ℝ) ≤
          (W : ℝ) / (r : ℝ) := by
        have hsum_ar : (∑ g ∈ heavyGates.toFinset, ((C.program.lines g).op.arity : ℝ)) ≤ W := by
          exact_mod_cast (sum_le_univ_sum_of_nonneg
            (f := fun g : Fin C.size => (C.program.lines g).op.arity)
            fun _ => Nat.zero_le _).trans hW
        have hcard_mul : (heavyGates.toFinset.card : ℝ) * (r : ℝ) ^ 2 ≤ (W : ℝ) := by
          have hnat : heavyGates.toFinset.card * B ≤
              ∑ g ∈ heavyGates.toFinset, (C.program.lines g).op.arity := by
            rw [← smul_eq_mul, ← sum_const]
            refine sum_le_sum fun g hg => ?_
            exact (((hheavy_mem g).mp (List.mem_toFinset.mp hg)).2).le
          have hnat2 : heavyGates.toFinset.card * r ^ 2 ≤ W :=
            hnat.trans ((sum_le_univ_sum_of_nonneg
              (f := fun g : Fin C.size => (C.program.lines g).op.arity)
              fun _ => Nat.zero_le _).trans hW)
          exact_mod_cast hnat2
        have hcs := sum_mul_sq_le_sq_mul_sq heavyGates.toFinset
          (fun _ => (1 : ℝ)) (fun g => Real.sqrt ((C.program.lines g).op.arity : ℝ))
        simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
        have hsq_rhs : ∑ g ∈ heavyGates.toFinset,
            Real.sqrt ((C.program.lines g).op.arity : ℝ) ^ 2 ≤ (W : ℝ) := by
          refine (sum_congr rfl fun g _ => Real.sq_sqrt (Nat.cast_nonneg _)).le.trans hsum_ar
        have hsq_le : (∑ g ∈ heavyGates.toFinset,
            Real.sqrt ((C.program.lines g).op.arity : ℝ)) ^ 2 ≤ ((W : ℝ) / (r : ℝ)) ^ 2 := by
          have hr_pos : (0 : ℝ) < r := by positivity
          calc
            (∑ g ∈ heavyGates.toFinset, Real.sqrt ((C.program.lines g).op.arity : ℝ)) ^ 2
              ≤ (heavyGates.toFinset.card : ℝ) *
                  ∑ g ∈ heavyGates.toFinset, Real.sqrt ((C.program.lines g).op.arity : ℝ) ^ 2 := hcs
            _ ≤ (heavyGates.toFinset.card : ℝ) * (W : ℝ) :=
                mul_le_mul_of_nonneg_left hsq_rhs (Nat.cast_nonneg _)
            _ ≤ ((W : ℝ) / (r : ℝ) ^ 2) * (W : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                rw [le_div_iff₀ (by positivity)]
                exact hcard_mul
            _ = ((W : ℝ) / (r : ℝ)) ^ 2 := by rw [div_pow]; ring
        exact (sq_le_sq₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).mp hsq_le
      have hlog_h : Real.log (1 / δ_h + 2) ≤ 4 * L := by
        have hmax_le : (max kHeavy 1 : ℝ) ≤ (W + 1 : ℝ) := by
          exact_mod_cast max_le (hkHeavy_le_W.trans (Nat.le_succ W))
            (Nat.succ_le_succ (Nat.zero_le W))
        have harg : 1 / δ_h + 2 ≤ 8 * ((W + 1 : ℝ) / ε + 2) := by
          dsimp only [δ_h]
          rw [one_div_div]
          have hmul : 8 * (max kHeavy 1 : ℝ) / ε ≤ 8 * ((W + 1 : ℝ) / ε) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmax_le hε.le) (by norm_num)
          push_cast at hmul ⊢
          linarith
        have hlog8 : Real.log 8 ≤ 3 := by
          have : (8 : ℝ) = 2 ^ 3 := by norm_num
          rw [this, Real.log_pow]
          push_cast
          linarith [Real.log_two_lt_d9]
        calc
          Real.log (1 / δ_h + 2)
            ≤ Real.log (8 * ((W + 1 : ℝ) / ε + 2)) :=
              Real.log_le_log (by positivity) harg
          _ = Real.log 8 + L := Real.log_mul (by norm_num) (by positivity)
          _ ≤ 4 * L := by linarith
      rw [hsum_eq]
      have hdiv_rpow := div_succ_iterSqrt_le_rpow (d + 1) W
      have hlog_h_nn : 0 ≤ Real.log (1 / δ_h + 2) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) < 1 / δ_h by positivity])
      calc
        (2 ^ k_h : ℝ) * ∑ g ∈ heavyGates.toFinset, (orRange (C.program.lines g).op.arity : ℝ)
          ≤ (16 * Real.log (1 / δ_h + 2)) * (8 * ((W : ℝ) / (r : ℝ))) :=
            mul_le_mul hk_h_len (hor_le.trans (mul_le_mul_of_nonneg_left hcs_sqrt (by norm_num)))
              (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
        _ ≤ (16 * (4 * L)) * (8 * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)))) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hdiv_rpow (by norm_num))
              (by positivity) (by positivity)
        _ = 512 * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) * L := by ring
    -- Phase 2: apply IH to `peelCircuit C` (`depth ≤ d`, `wireSize ≤ W`, error `ε / 2`).
    obtain ⟨hpeel_d, hpeel_W, hpeel_ev⟩ := peelCircuit_spec C
    have hMpos : 0 < N + C.size := Nat.add_pos_left hN C.size
    obtain ⟨W_out, hF_out, hD_out, T_out, U_out, ψ_out, S_out, hψ_out, hT_out_bd, hout_spec⟩ :=
      hIH hMpos (peelCircuit C) W (hpeel_d.trans (by omega)) (hpeel_W.trans hW)
        (ε := ε / 2) (by linarith) (by linarith)
    let _ := hF_out; let _ := hD_out
    -- Choose subroutine accuracy `η := (ε / (16 * max T_out 1)) ^ 2`.
    let η : ℝ := (ε / (16 * (max T_out 1 : ℕ))) ^ 2
    have hη_pos : 0 < η := by positivity
    obtain ⟨k_l, hk_l_err, hk_l_len⟩ := exists_amp_doublings hη_pos
    let T_sub : ℕ := max 1 (2 ^ k_l * (4 * (r + 1)))
    -- Build all subroutines indexed by `(q₁ : QueryBasis N W_h, j : Fin (N + C.size))`!
    let ePair : (QueryBasis N W_h × Fin (N + C.size)) ≃
        Fin (Fintype.card (QueryBasis N W_h × Fin (N + C.size))) :=
      Fintype.equivFin _
    let yVirt (q₁ : QueryBasis N W_h) (x : Fin N → Bool) : Fin (N + C.size) → Bool :=
      Fin.addCases x fun g =>
        if C.program.depths g ≤ 1 then
          if B < (C.program.lines g).op.arity then decode q₁ g
          else C.program.eval interpretation x g
        else false
    have hsub_all : ∀ idx : Fin (Fintype.card (QueryBasis N W_h × Fin (N + C.size))),
        ∃ (W_s : Type) (_ : Fintype W_s) (_ : DecidableEq W_s) (T_s : ℕ)
          (U_s : ℕ → State N W_s →ₗᵢ[ℂ] State N W_s) (ψ_s : State N W_s)
          (S_s : Finset (Fin N × Bool × W_s)),
          T_s ≤ T_sub ∧ ‖ψ_s‖ = 1 ∧
          ∀ x : Fin N → Bool,
            |measureProb (run U_s ψ_s x T_s) S_s -
              bitVal ℝ (yVirt (ePair.symm idx).1 x (ePair.symm idx).2)| ≤ η := by
      intro idx
      set q₁ := (ePair.symm idx).1
      set j := (ePair.symm idx).2
      refine Fin.addCases (motive := fun j' =>
          ∃ (W_s : Type) (_ : Fintype W_s) (_ : DecidableEq W_s) (T_s : ℕ)
            (U_s : ℕ → State N W_s →ₗᵢ[ℂ] State N W_s) (ψ_s : State N W_s)
            (S_s : Finset (Fin N × Bool × W_s)),
            T_s ≤ T_sub ∧ ‖ψ_s‖ = 1 ∧
            ∀ x : Fin N → Bool,
              |measureProb (run U_s ψ_s x T_s) S_s - bitVal ℝ (yVirt q₁ x j')| ≤ η)
        (fun i => by
          obtain ⟨W_s, hF_s, hD_s, U_s, ψ_s, S_s, hψ_s, hsp⟩ := exists_exact_lit_alg i false
          refine ⟨W_s, hF_s, hD_s, 1, U_s, ψ_s, S_s, le_max_left _ _, hψ_s, fun x => ?_⟩
          simp only [yVirt, Fin.addCases_left, hsp x, Bool.xor_false, sub_self, abs_zero]
          exact hη_pos.le)
        (fun g => by
          by_cases hdp : C.program.depths g ≤ 1
          · by_cases hhv : B < (C.program.lines g).op.arity
            · obtain ⟨W_s, hF_s, hD_s, U_s, ψ_s, S_s, hψ_s, hsp⟩ :=
                exists_const_alg hN (decode q₁ g)
              refine ⟨W_s, hF_s, hD_s, 0, U_s, ψ_s, S_s, Nat.zero_le _, hψ_s, fun x => ?_⟩
              simp only [yVirt, Fin.addCases_right, hdp, hhv, ↓reduceIte, hsp x, sub_self,
                abs_zero]
              exact hη_pos.le
            · obtain ⟨W_s, hF_s, hD_s, T_s, U_s, ψ_s, S_s, hT_s, hψ_s, hsp⟩ :=
                exists_depth_one_gate_alg hN C.program g hdp k_l
              have hT_le : T_s ≤ T_sub := by
                refine hT_s.trans ?_
                split_ifs with h0
                · exact Nat.zero_le _
                · have hsq : Nat.sqrt (C.program.lines g).op.arity ≤ r := by
                    have hleB : (C.program.lines g).op.arity ≤ r * r := by
                      have : (C.program.lines g).op.arity ≤ B := not_lt.mp hhv
                      simpa [B, sq] using this
                    exact (Nat.sqrt_le_sqrt hleB).trans_eq (Nat.sqrt_eq r)
                  have hor_le : orRange (C.program.lines g).op.arity ≤ 4 * (r + 1) := by
                    dsimp only [orRange]; omega
                  exact (Nat.mul_le_mul_left (2 ^ k_l) hor_le).trans (le_max_right _ _)
              refine ⟨W_s, hF_s, hD_s, T_s, U_s, ψ_s, S_s, hT_le, hψ_s, fun x => ?_⟩
              simp only [yVirt, Fin.addCases_right, hdp, hhv, ↓reduceIte]
              exact (hsp x).trans hk_l_err
          · obtain ⟨W_s, hF_s, hD_s, U_s, ψ_s, S_s, hψ_s, hsp⟩ := exists_const_alg hN false
            refine ⟨W_s, hF_s, hD_s, 0, U_s, ψ_s, S_s, Nat.zero_le _, hψ_s, fun x => ?_⟩
            simp only [yVirt, Fin.addCases_right, hdp, ↓reduceIte, hsp x, sub_self, abs_zero]
            exact hη_pos.le)
        j
    obtain ⟨W_uni, hF_uni, hD_uni, φ₀, V_all, S_all, hφ₀, huni_spec⟩ :=
      exists_uniform_subroutines hN T_sub
        (fun x idx => yVirt (ePair.symm idx).1 x (ePair.symm idx).2) η hsub_all
    let _ := hF_uni; let _ := hD_uni
    -- Assemble Phase 2 controlled on `q₁ : QueryBasis N W_h` via `composeOracleAlg`.
    let W_p2 := W_uni × (Fin (N + C.size) × Bool × W_out)
    let U_p2 (q₁ : QueryBasis N W_h) :=
      composeOracleAlg T_sub U_out (fun j => V_all (ePair (q₁, j)))
        (fun j => S_all (ePair (q₁, j))) T_out
    let ψ_p2 : State N W_p2 := tensorEmbed φ₀ ψ_out
    let S_p2 : Finset (Fin N × Bool × W_p2) := univ.filter fun (_, _, _, g) => g ∈ S_out
    -- Combine Phase 1 (`U_h`, `T_heavy` queries) and Phase 2 (`U_p2`, `T_out * (T_sub + T_sub)`).
    let T_p2 : ℕ := T_out * (T_sub + T_sub)
    let S_final : Finset (Fin N × Bool × ((W_h ⊕ W_p2) × QueryBasis N (W_h ⊕ W_p2))) :=
      univ.filter fun (i, b, w, q) =>
        (match w, q.work with
        | Sum.inr w₂, Sum.inl _ => decide ((i, b, w₂) ∈ S_p2)
        | _, _ => false) = true
    refine ⟨(W_h ⊕ W_p2) × QueryBasis N (W_h ⊕ W_p2), inferInstance, Classical.decEq _,
      T_heavy + T_p2, pairCtrlAlg T_heavy U_h U_p2, pairCtrlInit ψ_h ψ_p2, S_final,
      norm_pairCtrlInit hψ_h (by rw [norm_tensorEmbed hφ₀, hψ_out]), ?_, ?_⟩
    · -- Total query count bound: `T_heavy + T_p2 ≤ K_next * (W + 1)^{1 - 2^{-(d+1)}} * L^{d+1}`.
      exact query_step_arith hK_d hε hε1 hT_heavy_bound hT_out_bd hk_l_len
        (succ_iterSqrt_le_rpow (d + 1) W)
    · -- Accuracy bound: `≤ ε / 8 + (ε / 2 + ε / 4) = 7 ε / 8 ≤ ε`.
      intro x
      have hpair := measureProb_run_pairCtrlAlg (T₁ := T_heavy) (T₂ := T_p2)
        U_h U_p2 ψ_h ψ_p2 x (fun _ => S_p2)
      have hmeas_p : measureProb (run (pairCtrlAlg T_heavy U_h U_p2) (pairCtrlInit ψ_h ψ_p2) x
            (T_heavy + T_p2)) S_final =
          ∑ q₁ : QueryBasis N W_h,
            ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 *
              measureProb (run (U_p2 q₁) ψ_p2 x T_p2) S_p2 := by
        exact hpair
      rw [hmeas_p]
      set target := bitVal ℝ (C.eval interpretation x 0)
      have htot_w : ∑ q₁ : QueryBasis N W_h,
          ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 = 1 := by
        rw [Fintype.sum_equiv QueryBasis.equiv _
          (fun p => ‖(run U_h ψ_h x T_heavy).ofLp p‖ ^ 2) (fun _ => rfl),
          ← EuclideanSpace.norm_sq_eq, norm_run, hψ_h, one_pow]
      have hrew : (∑ q₁ : QueryBasis N W_h,
          ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 *
            measureProb (run (U_p2 q₁) ψ_p2 x T_p2) S_p2) - target =
          ∑ q₁ : QueryBasis N W_h,
            ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 *
              (measureProb (run (U_p2 q₁) ψ_p2 x T_p2) S_p2 - target) := by
        conv_lhs => rw [show target = 1 * target from (one_mul _).symm, ← htot_w, sum_mul]
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun q₁ _ => by ring
      rw [hrew]
      let isGood (q₁ : QueryBasis N W_h) : Prop :=
        ∀ g ∈ heavyGates, decode q₁ g = C.program.eval interpretation x g
      have hgood_err (q₁ : QueryBasis N W_h) (hq : isGood q₁) :
          |measureProb (run (U_p2 q₁) ψ_p2 x T_p2) S_p2 - target| ≤ 3 * ε / 4 := by
        have hy_eq : yVirt q₁ x = peelInput C.program x := by
          funext j
          refine Fin.addCases (fun i => by simp only [yVirt, peelInput_castAdd, Fin.addCases_left])
            (fun g => ?_) j
          simp only [yVirt, peelInput_natAdd, Fin.addCases_right]
          split_ifs with hdp hhv
          · exact hq g ((hheavy_mem g).mpr ⟨hdp, hhv⟩)
          · rfl
          · rfl
        have hcomp : |measureProb (run (U_p2 q₁) ψ_p2 x T_p2) S_p2 -
            measureProb (run U_out ψ_out (peelInput C.program x) T_out) S_out| ≤
            4 * (T_out : ℝ) * Real.sqrt η :=
          composeOracle_spec T_sub T_out U_out hψ_out S_out
            (fun j => V_all (ePair (q₁, j))) (fun j => S_all (ePair (q₁, j))) hφ₀
            x (peelInput C.program x) hη_pos.le (fun j => by
              have := huni_spec (ePair (q₁, j)) x
              simpa [Equiv.symm_apply_apply, hy_eq] using this)
        have h4sqrt : 4 * (T_out : ℝ) * Real.sqrt η ≤ ε / 4 := by
          have hsq : Real.sqrt η = ε / (16 * (max T_out 1 : ℕ)) :=
            Real.sqrt_sq (by positivity)
          rw [hsq]
          have hTle : (T_out : ℝ) ≤ (max T_out 1 : ℕ) := by exact_mod_cast le_max_left T_out 1
          have hpos : (0 : ℝ) < (max T_out 1 : ℕ) := by positivity
          calc
            4 * (T_out : ℝ) * (ε / (16 * (max T_out 1 : ℕ)))
              ≤ 4 * ((max T_out 1 : ℕ) : ℝ) * (ε / (16 * (max T_out 1 : ℕ))) := by gcongr
            _ = ε / 4 := by field_simp [hpos.ne']; ring
        have hout := hout_spec (peelInput C.program x)
        rw [hpeel_ev x] at hout
        have htri := abs_sub_le (measureProb (run (U_p2 q₁) ψ_p2 x T_p2) S_p2)
          (measureProb (run U_out ψ_out (peelInput C.program x) T_out) S_out) target
        linarith
      have hbad_err (q₁ : QueryBasis N W_h) :
          |measureProb (run (U_p2 q₁) ψ_p2 x T_p2) S_p2 - target| ≤ 1 := by
        have hm0 : 0 ≤ measureProb (run (U_p2 q₁) ψ_p2 x T_p2) S_p2 := measureProb_nonneg _ _
        have hm1 : measureProb (run (U_p2 q₁) ψ_p2 x T_p2) S_p2 ≤ 1 := by
          have := measureProb_le_measureProb_univ (run (U_p2 q₁) ψ_p2 x T_p2) S_p2
          dsimp only [ψ_p2] at this
          rwa [measureProb_univ, norm_run, norm_tensorEmbed hφ₀, hψ_out, one_pow] at this
        have ht0 : 0 ≤ target := by
          dsimp only [target]; cases C.eval interpretation x 0 <;> norm_num [bitVal]
        have ht1 : target ≤ 1 := by
          dsimp only [target]; cases C.eval interpretation x 0 <;> norm_num [bitVal]
        rw [abs_le]; constructor <;> linarith
      have hgood_weight : 1 - ε / 8 ≤ ∑ q₁ : QueryBasis N W_h,
          if isGood q₁ then ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0 := by
        have hsp := hheavy_spec x
        have hkd : (heavyGates.length : ℝ) * δ_h ≤ ε / 8 := by
          change (kHeavy : ℝ) * δ_h ≤ ε / 8
          dsimp only [δ_h]
          have hle : (kHeavy : ℝ) ≤ (max kHeavy 1 : ℕ) := by exact_mod_cast le_max_left kHeavy 1
          have hpos : (0 : ℝ) < (max kHeavy 1 : ℕ) := by positivity
          calc
            (kHeavy : ℝ) * (ε / (8 * (max kHeavy 1 : ℕ)))
              ≤ ((max kHeavy 1 : ℕ) : ℝ) * (ε / (8 * (max kHeavy 1 : ℕ))) := by gcongr
            _ = ε / 8 := by field_simp [hpos.ne']
        have hmeas_eq : measureProb (run U_h ψ_h x T_heavy)
              (univ.filter fun p => ∀ a ∈ heavyGates,
                decode (QueryBasis.equiv.symm p) a = C.program.eval interpretation x a) =
            ∑ q₁ : QueryBasis N W_h,
              if isGood q₁ then
                ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0 := by
          rw [measureProb, sum_filter, Fintype.sum_equiv QueryBasis.equiv.symm _
            (fun q₁ => if isGood q₁ then
              ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0)
            (fun ⟨i, b, w⟩ => rfl)]
        rw [← hmeas_eq]
        have hsp' : 1 - (heavyGates.length : ℝ) * δ_h ≤
            measureProb (run U_h ψ_h x T_heavy)
              (univ.filter fun p => ∀ a ∈ heavyGates,
                decode (QueryBasis.equiv.symm p) a = C.program.eval interpretation x a) := by
          convert hsp using 2
          ext p
          simp only [mem_filter, mem_univ, true_and]
        linarith
      calc
        |∑ q₁ : QueryBasis N W_h,
            ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 *
              (measureProb (run (U_p2 q₁) ψ_p2 x T_p2) S_p2 - target)|
          ≤ ∑ q₁ : QueryBasis N W_h,
              ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 *
                |measureProb (run (U_p2 q₁) ψ_p2 x T_p2) S_p2 - target| := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q₁ _ => ?_)
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        _ ≤ ∑ q₁ : QueryBasis N W_h,
              ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 *
                (if isGood q₁ then 3 * ε / 4 else 1) := by
            refine sum_le_sum fun q₁ _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            split_ifs with hq
            · exact hgood_err q₁ hq
            · exact hbad_err q₁
        _ = (3 * ε / 4) * (∑ q₁ : QueryBasis N W_h,
              if isGood q₁ then ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0) +
            (1 - ∑ q₁ : QueryBasis N W_h,
              if isGood q₁ then ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0)
                := by
            conv_rhs => rw [← htot_w]
            rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun q₁ _ => by split_ifs <;> ring
        _ ≤ (3 * ε / 4) * 1 + ε / 8 := by
            have hle1 : (∑ q₁ : QueryBasis N W_h,
                if isGood q₁ then
                  ‖(run U_h ψ_h x T_heavy).ofLp (QueryBasis.equiv q₁)‖ ^ 2 else 0) ≤ 1 := by
              rw [← htot_w]
              refine sum_le_sum fun q₁ _ => by
                split_ifs
                · exact le_rfl
                · exact sq_nonneg _
            nlinarith
        _ ≤ ε := by linarith

/-- **Bun–Kothari–Thaler (2019) Theorem 5 (explicit bound)**: for every depth `d`, there exists
`K > 0` such that any Boolean function `f : BooleanFunction N` (`0 < N`) computed by an
unbounded-fan-in `AC0` circuit of depth `≤ d` and wire size `≤ W` satisfies
`deg̃_ε[f] ≤ K * (W + 1)^{1 - 2^{-d}} * (log((W + 1) / ε + 2))^d` for all `0 < ε ≤ 1`. -/
theorem bkt_linear_size_ac0_approxDegree (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {N : ℕ} (_ : 0 < N) (f : BooleanFunction N)
        (C : Circuit signature N 1) (W : ℕ),
        C.Computes interpretation (single f) → C.depth ≤ d → wireSize C ≤ W →
        ∀ {ε : ℝ≥0}, 0 < (ε : ℝ) → (ε : ℝ) ≤ 1 →
        (approxDegree ε f : ℝ) ≤
          K * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) *
            (Real.log ((W + 1 : ℝ) / ε + 2)) ^ d := by
  obtain ⟨K, hK, hQ⟩ := exists_quantum_query_alg_ac0 d
  refine ⟨2 * K, by linarith, fun {N} hN f C W hC hd hW {ε} hε hε1 => ?_⟩
  obtain ⟨W_q, hF, hD, T, U, ψ₀, S, _, hT, hspec⟩ := hQ hN C W hd hW hε hε1
  let _ := hF; let _ := hD
  have hadeg : approxDegree ε f ≤ 2 * T :=
    approxDegree_le_two_mul U ψ₀ T S fun x => by
      have hev : C.eval interpretation x 0 = f x := congrFun (hC x) 0
      simpa [hev] using hspec x
  calc
    (approxDegree ε f : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hadeg
    _ ≤ 2 * (K * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) *
          (Real.log ((W + 1 : ℝ) / ε + 2)) ^ d) := by gcongr
    _ = (2 * K) * (W + 1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) *
          (Real.log ((W + 1 : ℝ) / ε + 2)) ^ d := by ring

/-- **Bun–Kothari–Thaler (2019) Theorem 5 (`main.tex:595-599`)**: for every depth `d`, linear
wire-size factor `c_w`, and polynomial bound `p` (`1 ≤ p n`), the `1 / p(n)`-approximate degree
of depth-`≤ d`, wire-size-`≤ c_w * n` `AC0` circuits is `o(n)`. -/
theorem bkt_theorem5_sublinear (d c_w : ℕ) (p : ℕ → ℕ) (hp : PolynomiallyBounded p)
    (hp1 : ∀ n, 1 ≤ p n) :
    ∀ γ : ℝ, 0 < γ → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (f : BooleanFunction n)
      (C : Circuit signature n 1),
      C.Computes interpretation (single f) → C.depth ≤ d → wireSize C ≤ c_w * n →
      (approxDegree (1 / (p n : ℝ≥0)) f : ℝ) ≤ γ * n := by
  obtain ⟨K, hK, hBKT⟩ := bkt_linear_size_ac0_approxDegree d
  obtain ⟨A_p, deg_p, hpoly⟩ := Cslib.polynomiallyBounded_iff_le.mp hp
  intro γ hγ
  -- Choose `α := 2^{-(d+1)} / (max d 1 * (deg_p + 2))` so `log(poly(n))^d ≤ C * n^{2^{-(d+1)}}`.
  let e1 : ℝ := (2 : ℝ) ^ (-(d : ℤ))
  have he1_pos : 0 < e1 := by positivity
  let α : ℝ := e1 / (2 * (max d 1 : ℕ) * (deg_p + 2 : ℕ))
  have hα_pos : 0 < α := by positivity
  let c₀ : ℝ := max (c_w : ℝ) 1
  let B_arg : ℝ := (c₀ + 1) * ((A_p : ℝ) + 1) * (2 : ℝ) ^ (deg_p + 1) + 2
  have hB_pos : 1 ≤ B_arg := by
    have : 0 ≤ (c₀ + 1) * ((A_p : ℝ) + 1) * (2 : ℝ) ^ (deg_p + 1) := by positivity
    dsimp only [B_arg]; linarith
  let C_tot : ℝ := K * (c₀ + 1) ^ (1 - e1) * (B_arg ^ α / α) ^ d
  have hC_pos : 0 < C_tot := by positivity
  let N₀ : ℕ := max 1 ⌈(C_tot / γ) ^ ((2 : ℝ) ^ (d + 1))⌉₊
  refine ⟨N₀, fun n hn f C hC hd hW => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpn_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr (hp1 n)
  have hε_pos : (0 : ℝ) < ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]; positivity
  have hε_le1 : ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ) ≤ 1 := by
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
    rw [div_le_one hpn_pos]; exact_mod_cast hp1 n
  have hbound := hBKT hn1 f C (c_w * n) hC hd hW hε_pos hε_le1
  have hW1_le : ((c_w * n : ℕ) + 1 : ℝ) ≤ (c₀ + 1) * (n : ℝ) := by
    push_cast
    have hc : (c_w : ℝ) ≤ c₀ := le_max_left _ _
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have hpn_le : (p n : ℝ) ≤ ((A_p : ℝ) + 1) * (2 * (n : ℝ)) ^ deg_p := by
    have h1 : (p n : ℝ) ≤ (A_p : ℝ) * ((n : ℝ) + 1) ^ deg_p := by exact_mod_cast hpoly n
    have h2 : ((n : ℝ) + 1) ^ deg_p ≤ (2 * (n : ℝ)) ^ deg_p :=
      pow_le_pow_left₀ (by positivity) (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]) _
    have h3 : (A_p : ℝ) * (2 * (n : ℝ)) ^ deg_p ≤ ((A_p : ℝ) + 1) * (2 * (n : ℝ)) ^ deg_p := by
      gcongr; linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans h3)
  have harg_le : ((c_w * n : ℕ) + 1 : ℝ) / ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ) + 2 ≤
      B_arg * (n : ℝ) ^ (deg_p + 2) := by
    simp only [one_div, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    have hnpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (deg_p + 2) := one_le_pow₀ (by exact_mod_cast hn1)
    have hmul : ((c_w * n : ℕ) + 1 : ℝ) * (p n : ℝ) ≤
        ((c₀ + 1) * ((A_p : ℝ) + 1) * (2 : ℝ) ^ (deg_p + 1)) * (n : ℝ) ^ (deg_p + 2) := by
      have h1 : ((c_w * n : ℕ) + 1 : ℝ) * (p n : ℝ) ≤
          ((c₀ + 1) * (n : ℝ)) * (((A_p : ℝ) + 1) * (2 * (n : ℝ)) ^ deg_p) :=
        mul_le_mul hW1_le hpn_le (by positivity) (by positivity)
      have h2pow : (2 : ℝ) ^ deg_p ≤ (2 : ℝ) ^ (deg_p + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ deg_p)
      have hnpow : (n : ℝ) ^ (deg_p + 1) ≤ (n : ℝ) ^ (deg_p + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast hn1) (Nat.le_succ _)
      calc
        ((c_w * n : ℕ) + 1 : ℝ) * (p n : ℝ)
          ≤ ((c₀ + 1) * (n : ℝ)) * (((A_p : ℝ) + 1) * (2 * (n : ℝ)) ^ deg_p) := h1
        _ = (c₀ + 1) * ((A_p : ℝ) + 1) * (2 : ℝ) ^ deg_p * (n : ℝ) ^ (deg_p + 1) := by
            rw [mul_pow, pow_succ]; ring
        _ ≤ (c₀ + 1) * ((A_p : ℝ) + 1) * (2 : ℝ) ^ (deg_p + 1) * (n : ℝ) ^ (deg_p + 2) := by
            gcongr
    dsimp only [B_arg]
    nlinarith
  have hlog_le : Real.log (((c_w * n : ℕ) + 1 : ℝ) / ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ) + 2) ≤
      (B_arg ^ α / α) * (n : ℝ) ^ (α * ((deg_p + 2 : ℕ) : ℝ)) := by
    calc
      Real.log (((c_w * n : ℕ) + 1 : ℝ) / ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ) + 2)
        ≤ Real.log (B_arg * (n : ℝ) ^ (deg_p + 2)) :=
          Real.log_le_log (by positivity) harg_le
      _ ≤ (B_arg * (n : ℝ) ^ (deg_p + 2)) ^ α / α :=
          log_le_rpow_div (by positivity) hα_pos
      _ = (B_arg ^ α / α) * (n : ℝ) ^ (α * ((deg_p + 2 : ℕ) : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (n : ℝ),
            ← Real.rpow_mul hn_pos.le, mul_comm ((deg_p + 2 : ℕ) : ℝ) α]
          ring
  have hlog_nn : 0 ≤ Real.log (((c_w * n : ℕ) + 1 : ℝ) / ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ) + 2) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) < ((c_w * n : ℕ) + 1 : ℝ) /
      ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ) by positivity])
  have hlog_pow : (Real.log (((c_w * n : ℕ) + 1 : ℝ) / ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ) + 2)) ^ d ≤
      (B_arg ^ α / α) ^ d * (n : ℝ) ^ (e1 / 2) := by
    calc
      (Real.log (((c_w * n : ℕ) + 1 : ℝ) / ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ) + 2)) ^ d
        ≤ ((B_arg ^ α / α) * (n : ℝ) ^ (α * ((deg_p + 2 : ℕ) : ℝ))) ^ d :=
          pow_le_pow_left₀ hlog_nn hlog_le d
      _ = (B_arg ^ α / α) ^ d * (n : ℝ) ^ ((d : ℝ) * (α * ((deg_p + 2 : ℕ) : ℝ))) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
            mul_comm _ (d : ℝ)]
      _ ≤ (B_arg ^ α / α) ^ d * (n : ℝ) ^ (e1 / 2) := by
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_) (by positivity)
          have hd_le : (d : ℝ) ≤ (max d 1 : ℕ) := by exact_mod_cast le_max_left d 1
          have hpos_m : (0 : ℝ) < (max d 1 : ℕ) := by positivity
          have hpos_p : (0 : ℝ) < (deg_p + 2 : ℕ) := by positivity
          dsimp only [α]
          have heq : (d : ℝ) * (e1 / (2 * (max d 1 : ℕ) * (deg_p + 2 : ℕ)) * (deg_p + 2 : ℕ)) =
              ((d : ℝ) / (max d 1 : ℕ)) * (e1 / 2) := by
            field_simp [hpos_m.ne', hpos_p.ne']
          rw [heq]
          have hfrac : (d : ℝ) / (max d 1 : ℕ) ≤ 1 := (div_le_one hpos_m).mpr hd_le
          nlinarith
  have hW_rpow : ((c_w * n : ℕ) + 1 : ℝ) ^ (1 - e1) ≤
      (c₀ + 1) ^ (1 - e1) * (n : ℝ) ^ (1 - e1) := by
    have he_nn : 0 ≤ 1 - e1 := by
      have : e1 ≤ 1 := by
        dsimp only [e1]; rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    rw [← Real.mul_rpow (by positivity) hn_pos.le]
    exact Real.rpow_le_rpow (by positivity) hW1_le he_nn
  have hmain : (approxDegree (1 / (p n : ℝ≥0)) f : ℝ) ≤
      C_tot * (n : ℝ) ^ (1 - e1 / 2) := by
    have hlog_pow_nn :
        0 ≤ (Real.log (((c_w * n : ℕ) + 1 : ℝ) / ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ) + 2)) ^ d :=
      pow_nonneg hlog_nn d
    calc
      (approxDegree (1 / (p n : ℝ≥0)) f : ℝ)
        ≤ K * ((c_w * n : ℕ) + 1 : ℝ) ^ (1 - e1) *
            (Real.log (((c_w * n : ℕ) + 1 : ℝ) / ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ) + 2)) ^ d :=
          hbound
      _ ≤ K * ((c₀ + 1) ^ (1 - e1) * (n : ℝ) ^ (1 - e1)) *
            ((B_arg ^ α / α) ^ d * (n : ℝ) ^ (e1 / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hW_rpow hK.le) hlog_pow hlog_pow_nn (by positivity)
      _ = C_tot * ((n : ℝ) ^ (1 - e1) * (n : ℝ) ^ (e1 / 2)) := by dsimp only [C_tot]; ring
      _ = C_tot * (n : ℝ) ^ (1 - e1 / 2) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  -- Finally, `C_tot * n^{1 - e1/2} ≤ γ * n` because `n ≥ (C_tot / γ)^{2^{d+1}}`.
  have hC_div : C_tot / γ ≤ (n : ℝ) ^ (e1 / 2) := by
    have hn_ge : (C_tot / γ) ^ ((2 : ℝ) ^ (d + 1)) ≤ (n : ℝ) := by
      have hceil : ⌈(C_tot / γ) ^ ((2 : ℝ) ^ (d + 1))⌉₊ ≤ n := (le_max_right _ _).trans hn
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hpow := Real.rpow_le_rpow (by positivity) hn_ge (show (0 : ℝ) ≤ e1 / 2 by positivity)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hcancel : (2 : ℝ) ^ (d + 1) * (e1 / 2) = 1 := by
      dsimp only [e1]; rw [pow_succ, zpow_neg, zpow_natCast]; field_simp
    rwa [hcancel, Real.rpow_one] at hpow
  have hfinal : C_tot * (n : ℝ) ^ (1 - e1 / 2) ≤ γ * (n : ℝ) := by
    have hsplit : (n : ℝ) = (n : ℝ) ^ (1 - e1 / 2) * (n : ℝ) ^ (e1 / 2) := by
      rw [← Real.rpow_add hn_pos]; ring_nf; exact (Real.rpow_one _).symm
    have h1 : C_tot ≤ γ * (n : ℝ) ^ (e1 / 2) := by
      linarith [(div_le_iff₀ hγ).mp hC_div]
    have h2 : C_tot * (n : ℝ) ^ (1 - e1 / 2) ≤
        (γ * (n : ℝ) ^ (e1 / 2)) * (n : ℝ) ^ (1 - e1 / 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    conv_rhs => rw [hsplit]
    linarith
  exact hmain.trans hfinal

/-! ### Corollary 8 (`cor:qnc0lin`) and Introduction Linear-Size Theorem (`main.tex:224-230`) -/

/-- **Corollary 8 (`cor:qnc0lin`, `main.tex:609-614`) and Introduction Theorem
(`main.tex:224-230`)**: if `C_n` is a family of constant-depth `QNC0` circuits with arbitrary
ancillas and arbitrary quantum advice (`QNC0/qpoly`), and `f_n` is computed by a constant-depth
`AC0` circuit of linear wire size `O(n)` (`LC^0`), then `|E[(f_n ∘ C_n)(x) · Par_n(x)]|` is
negligible (`Cslib.Crypto.Negligible`). -/
theorem cor_qnc0lin (d_ac d_q c_w : ℕ) (m : ℕ → ℕ)
    (C : ∀ n, QNC0Circuit n (m n)) (hCd : ∀ n, (C n).depth ≤ d_q)
    (f : ∀ n, BooleanFunction (n + m n))
    (A : ∀ n, Circuit signature (n + m n) 1)
    (hA : ∀ n, (A n).Computes interpretation (single (f n)))
    (hAd : ∀ n, (A n).depth ≤ d_ac)
    (hAw : ∀ n, wireSize (A n) ≤ c_w * n) :
    Cslib.Crypto.Negligible
      (fun n => Real.toNNReal |channelParityCorr (f n) (C n).channel|) := by
  rw [Cslib.Crypto.negligible_iff]
  intro k δ₀ hδ₀
  let D : ℕ := 2 ^ d_q * (2 ^ d_q - 1) + 1
  have hD_pos : 1 ≤ D := by dsimp [D]; omega
  -- Apply `bkt_theorem5_sublinear` at depth `d_ac + 1`, wire factor `c_w * D`, error `1 / p(m')`!
  let c_inv : ℕ := ⌈(3 : ℝ) / (δ₀ : ℝ)⌉₊ + 2
  let p_err : ℕ → ℕ := fun N => c_inv * (D * N + 1) ^ k + 2
  have hp_poly : PolynomiallyBounded p_err := by
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨c_inv * (D + 1) ^ k + 2, k, fun N => ?_⟩
    dsimp only [p_err]
    have h1 : D * N + 1 ≤ (D + 1) * (N + 1) := by nlinarith
    have h2 : (D * N + 1) ^ k ≤ (D + 1) ^ k * (N + 1) ^ k := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left h1 k
    have h3 : 1 ≤ (N + 1) ^ k := Nat.one_le_pow k (N + 1) (Nat.succ_pos N)
    nlinarith
  have hp1 : ∀ N, 1 ≤ p_err N := fun _ => by dsimp [p_err]; omega
  -- Choose `γ := 1 / (2 * 2 ^ d_q)` so `γ * (m' * 2 ^ d_q) = m' / 2 < m'`!
  obtain ⟨N₁, hN₁⟩ :=
    bkt_theorem5_sublinear (d_ac + 1) (c_w * D) p_err hp_poly hp1
      (1 / (2 * (2 ^ d_q : ℝ))) (by positivity)
  let N₀ : ℕ := max (max 1 (2 ^ d_q)) (D * N₁)
  refine ⟨N₀, fun n hn => ?_⟩
  by_contra hnot
  push Not at hnot
  have hn1 : 1 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hfit : 2 ^ d_q ≤ n + m n :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans hn).trans (Nat.le_add_right n (m n))
  have hcorr : (δ₀ : ℝ) / (n : ℝ) ^ k ≤ |channelParityCorr (f n) (C n).channel| := by
    have hnotR : (δ₀ : ℝ) ≤ (n : ℝ) ^ k * |channelParityCorr (f n) (C n).channel| := by
      have h' := NNReal.coe_le_coe.mpr hnot
      simpa [Real.coe_toNNReal _ (abs_nonneg _)] using h'
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ k)).mpr (by linarith)
  -- Pick `δ := 1 / p_err (n * 2 ^ d_q)`? Better: apply `thm_approx_deg` with `δ_n = δ₀ / (3 n^k)`.
  let δ_n : ℝ≥0 := δ₀ / (3 * (n : ℝ≥0) ^ k)
  have hδn_lt : 2 * (δ_n : ℝ) < (δ₀ : ℝ) / (n : ℝ) ^ k := by
    have hδ0_pos : (0 : ℝ) < (δ₀ : ℝ) := by exact_mod_cast hδ₀
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    simp only [δ_n, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow,
      NNReal.coe_natCast]
    rw [show 2 * ((δ₀ : ℝ) / (3 * (n : ℝ) ^ k)) = (2 / 3) * ((δ₀ : ℝ) / (n : ℝ) ^ k) by ring]
    have : (0 : ℝ) < (δ₀ : ℝ) / (n : ℝ) ^ k := div_pos hδ0_pos hnk_pos
    linarith
  obtain ⟨m', e, a, hm'1, hm'bound, _, hdeg_ge, _⟩ :=
    thm_approx_deg hn1 hfit (C n) (hCd n) (f n) hcorr hδn_lt
  let N_sub : ℕ := m' * 2 ^ d_q
  have hNsub_ge : N₁ ≤ N_sub := by
    have hDN : D * N₁ ≤ n := (le_max_right _ _).trans hn
    have h1 : D * N₁ ≤ D * m' := hDN.trans (by simpa [D, mul_comm] using hm'bound)
    have hm'_ge : N₁ ≤ m' := Nat.le_of_mul_le_mul_left h1 hD_pos
    exact hm'_ge.trans (Nat.le_mul_of_pos_right m' (Nat.two_pow_pos d_q))
  let B := restrictUnboundedCircuit (A n) e a
  obtain ⟨hB_comp, _, hB_d⟩ := restrictUnboundedCircuit_spec (A n) (hA n) e a
  have hB_w : wireSize B ≤ (c_w * D) * N_sub := by
    rw [wireSize_restrictUnboundedCircuit]
    have h1 : wireSize (A n) ≤ c_w * (m' * D) := (hAw n).trans (Nat.mul_le_mul_left c_w hm'bound)
    have h2 : m' ≤ N_sub := Nat.le_mul_of_pos_right m' (Nat.two_pow_pos d_q)
    calc
      wireSize (A n) ≤ c_w * (m' * D) := h1
      _ = (c_w * D) * m' := by ring
      _ ≤ (c_w * D) * N_sub := Nat.mul_le_mul_left _ h2
  have hBKT := hN₁ N_sub hNsub_ge (restrictFun (f n) e a) B hB_comp
    (hB_d.trans (Nat.add_le_add_right (hAd n) 1)) hB_w
  -- Compare `1 / p_err N_sub ≤ δ_n` so `approxDegree δ_n ≤ approxDegree (1 / p_err N_sub)`.
  have hε_le : (1 / (p_err N_sub : ℝ≥0) : ℝ≥0) ≤ δ_n := by
    rw [← NNReal.coe_le_coe]
    have hδ0_pos : (0 : ℝ) < (δ₀ : ℝ) := by exact_mod_cast hδ₀
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    simp only [δ_n, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_pow, NNReal.coe_natCast]
    rw [div_le_div_iff₀ (by exact_mod_cast hp1 N_sub) (by positivity), one_mul]
    have hn_le_DN : (n : ℝ) ≤ (D : ℝ) * (N_sub : ℝ) + 1 := by
      have h1 : n ≤ D * m' := by simpa [D, mul_comm] using hm'bound
      have h2 : m' ≤ N_sub := Nat.le_mul_of_pos_right m' (Nat.two_pow_pos d_q)
      have h3 : n ≤ D * N_sub + 1 := (h1.trans (Nat.mul_le_mul_left D h2)).trans (Nat.le_succ _)
      exact_mod_cast h3
    have hcinv : 3 / (δ₀ : ℝ) ≤ (c_inv : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [c_inv]; push_cast; linarith)
    have h3nk : 3 * (n : ℝ) ^ k ≤ (δ₀ : ℝ) * (p_err N_sub : ℝ) := by
      have h1 : 3 ≤ (δ₀ : ℝ) * (c_inv : ℝ) := (div_le_iff₀ hδ0_pos).mp hcinv |> fun h => by linarith
      have h2 : (n : ℝ) ^ k ≤ ((D : ℝ) * (N_sub : ℝ) + 1) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_DN k
      have h3 : (c_inv : ℝ) * ((D : ℝ) * (N_sub : ℝ) + 1) ^ k ≤ (p_err N_sub : ℝ) := by
        dsimp only [p_err]; push_cast; linarith
      calc
        3 * (n : ℝ) ^ k ≤ ((δ₀ : ℝ) * (c_inv : ℝ)) * ((D : ℝ) * (N_sub : ℝ) + 1) ^ k :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (δ₀ : ℝ) * ((c_inv : ℝ) * ((D : ℝ) * (N_sub : ℝ) + 1) ^ k) := by ring
        _ ≤ (δ₀ : ℝ) * (p_err N_sub : ℝ) := mul_le_mul_of_nonneg_left h3 hδ0_pos.le
    exact h3nk
  have hmono : approxDegree δ_n (restrictFun (f n) e a) ≤
      approxDegree (1 / (p_err N_sub : ℝ≥0)) (restrictFun (f n) e a) :=
    approxDegree_antitone hε_le
  have hcontra : (m' : ℝ) ≤ (m' : ℝ) / 2 := by
    calc
      (m' : ℝ) ≤ (approxDegree δ_n (restrictFun (f n) e a) : ℝ) := by exact_mod_cast hdeg_ge
      _ ≤ (approxDegree (1 / (p_err N_sub : ℝ≥0)) (restrictFun (f n) e a) : ℝ) := by
          exact_mod_cast hmono
      _ ≤ 1 / (2 * (2 ^ d_q : ℝ)) * (N_sub : ℝ) := hBKT
      _ = (m' : ℝ) / 2 := by
          dsimp only [N_sub]; push_cast
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ d_q := by positivity
          field_simp [h2pos.ne']
  have hm'_pos : (0 : ℝ) < m' := Nat.cast_pos.mpr hm'1
  linarith

/-! ### Unconditional non-degenerate non-vacuity witness -/

/-- Non-degenerate witness instantiating the hypotheses of `bkt_linear_size_ac0_approxDegree` and
`cor_qnc0lin`: a depth-`1` `OR_n` circuit of wire size `n` on `n + 1` bits and a depth-`1`
CNOT-layered `QNC0` circuit family on `n + 1` qubits with `1` ancilla (applying CNOT on qubits `0`
and `1` whenever `n ≥ 1`). -/
theorem linearSizeAC0_nonvacuity_witness :
    ∃ (C : ∀ n, QNC0Circuit n 1) (A : ∀ n, Circuit signature (n + 1) 1)
      (f : ∀ n, BooleanFunction (n + 1)),
      (∀ n, (C n).depth = 1) ∧
      (∀ n, (A n).Computes interpretation (single (f n))) ∧
      (∀ n, (A n).depth = 1) ∧
      (∀ n, wireSize (A n) = n) ∧
      Cslib.Crypto.Negligible
        (fun n => Real.toNNReal |channelParityCorr (f n) (C n).channel|) := by
  let L : ∀ n, QuantumLayer (n + 1)
    | 0 => ⟨[], fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil⟩
    | n + 1 =>
      let g : PlacedGate (n + 1 + 1) :=
        ⟨2, Gate.cnot, ⟨fun i => if i = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, by
          intro i j h
          fin_cases i <;> fin_cases j <;> simp_all⟩⟩
      ⟨[g], fun g' hg' => by simp only [List.mem_singleton] at hg'; subst hg'; rfl,
        List.pairwise_singleton _ _⟩
  let C : ∀ n, QNC0Circuit n 1 := fun n =>
    { circuit := [L n]
      advice := ket (fun _ : Fin 1 => false)
      norm_advice := norm_ket _ }
  let p : ∀ n, Program signature (n + 1) 1 := fun n =>
    Program.empty.gate ⟨Op.or n, fun j => Wire.input (Fin.castAdd 1 j)⟩
  let A : ∀ n, Circuit signature (n + 1) 1 := fun n => ⟨p n, fun _ => Wire.gate 0⟩
  let f : ∀ n, BooleanFunction (n + 1) := fun n x =>
    decide (∃ j : Fin n, x (Fin.castAdd 1 j) = true)
  have hA : ∀ n, (A n).Computes interpretation (single (f n)) := fun n x => by
    funext o; fin_cases o
    change (p n).eval interpretation x (Fin.last 0) = f n x
    dsimp only [p]
    rw [Program.eval_gate_last]; rfl
  have hAd : ∀ n, (A n).depth = 1 := fun n => by
    have h1 : (A n).depth ≤ 1 := by
      rw [Circuit.depth_le_iff]; intro o; fin_cases o
      change (p n).depths (Fin.last 0) ≤ 1
      dsimp only [p]
      rw [Program.depths_gate_last, Line.depth_le_add_one_iff]
      intro j; rfl
    have h2 : 0 < (A n).depth := by
      have := (A n).outputDepths_le_depth 0
      have hpos : 0 < (A n).outputDepths 0 := by
        change 0 < (p n).depths (Fin.last 0)
        dsimp only [p]
        rw [Program.depths_gate_last]; exact Line.depth_pos _ _
      omega
    omega
  have hAw : ∀ n, wireSize (A n) = n := fun n => by
    rw [wireSize_eq_sum]
    simp only [A]
    rw [Fin.sum_univ_one]
    change ((p n).lines (Fin.last 0)).op.arity = n
    dsimp only [p]
    rw [Program.lines_gate_last]; rfl
  refine ⟨C, A, f, fun _ => rfl, hA, hAd, hAw, ?_⟩
  exact cor_qnc0lin 1 1 1 (fun _ => 1) C (fun _ => le_rfl) f A hA
    (fun n => (hAd n).le) (fun n => by rw [hAw n]; omega)

end Papers.arxiv_2311_13679
