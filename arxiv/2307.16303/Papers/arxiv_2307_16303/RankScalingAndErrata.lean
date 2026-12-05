module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V A Kandappan, Vaishnavi Gujjula, Sivaram
   Ambikasaran, "HODLR3D: Hierarchical matrices for $N$-body problems in three dimensions",
   arXiv:2307.16303 (v1), https://arxiv.org/abs/2307.16303. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2307_16303.RankBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Theorem 1 Rank Scaling (`Asymptotics.IsBigO`) and Section 1.1 / 3 Errata

Establishes uniform non-asymptotic logarithmic upper bounds for `tauBound` across all four
distinct-box cases of Theorem 1 (`\label{tm:ranks3D}`), links `IsQuasiUniformInCube` to
`N ≤ C₀ * 8^L` (`N = 8^L` for Footnote 3), proves the exact `Asymptotics.IsBigO` scaling
$\tau \in \mathcal{O}(R(N) \log^2(S(N) Q / (l \varepsilon)))$ and $\mathcal{O}(\log^3 N)$
vertex-sharing scaling, combines `tm_ranks3D` with `IsBigO` on quasi-uniform families, and exhibits
compiling counterexamples on genuine carriers for the five literal formula discrepancies in
Sections 1.1 and 3 (`\label{tm:ranks3D}`, `\label{tm:prank}`, and `\label{sec:Proof}` Cases
(ii)–(iv)).

## Main declarations

- `card_le_of_isQuasiUniformInCube`: `N ≤ C₀ * 8 ^ L` under `IsQuasiUniformInCube B L C₀ z`.
- `tauPrefactor`, `tauLogFactor`: exact $R(N)$ and $S(N)$ functions of Theorem 1.
- `tauBound_wellSeparated_le`, `tauBound_vertex_le`, `tauBound_edge_le`, `tauBound_face_le`:
  uniform non-asymptotic bounds independent of `Q, l, ε` (and `L, C₀`).
- `tauBound_wellSeparated_isBigO_param`, `tauBound_wellSeparated_isBigO_nat`,
  `tauBound_vertex_isBigO`, `tauBound_edge_isBigO`, `tauBound_face_isBigO`, `tauBound_isBigO`,
  `tauBound_vertex_isBigO_log_cube`, `tm_ranks3D_quasiUniform_scaling`,
  `tm_ranks3D_quasiUniform_scaling_pow8`: `Asymptotics.IsBigO` scaling matching `\label{tm:ranks3D}`
  and Footnote 3.
- `tm_ranks3D_index_typo_counterexample`, `tm_prank_forall_p_counterexample`,
  `proof_case_ii_sphere_counterexample`, `proof_case_iii_sphere_counterexample`,
  `proof_case_iv_eps_sum_counterexample`: Section 1.1 and Section 3 counterexamples.

## Source correspondence

- `mainArticle.tex`: `\label{tm:ranks3D}` (lines 190–201),
  `\label{tm:prank}` (line 444), `\label{sec:Proof}` (lines 446–674), Footnote 3 (line 674).

## Formalization notes

Documents five literal discrepancies in Sections 1.1 and 3 (`tm:ranks3D` index typo
`|w_j - z_j|`, `tm:prank` `"for any p"`, Case (ii) sphere radius `l√17/4`, Case (iii) sphere center
`(l/2, l/4, l/4)`, and Case (iv) `ε_k = 2^k ε_1` error sum) in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16303

open scoped Matrix InnerProductSpace

section QuasiUniformHelpers

/-- A `C₀`-quasi-uniform charge array of length `N` at depth `L` inside `B` satisfies
`N ≤ C₀ * 8 ^ L`. -/
theorem card_le_of_isQuasiUniformInCube {N L C₀ : ℕ} {B : Cube3D}
    {z : Fin N → EuclideanSpace ℝ (Fin 3)} (hz : IsQuasiUniformInCube B L C₀ z) :
    N ≤ C₀ * 8 ^ L := by
  classical
  have huniv : (Finset.univ : Finset (Fin N)) = Finset.univ.biUnion fun c : OctreeCoord L ↦
      Finset.univ.filter (fun j : Fin N ↦ octreeCell B L (z j) = c) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨octreeCell B L (z j), rfl⟩
  calc N = (Finset.univ : Finset (Fin N)).card := by simp
    _ = (Finset.univ.biUnion fun c : OctreeCoord L ↦
          Finset.univ.filter (fun j : Fin N ↦ octreeCell B L (z j) = c)).card := by
        conv_lhs => rw [huniv]
    _ ≤ ∑ c : OctreeCoord L,
          (Finset.univ.filter (fun j : Fin N ↦ octreeCell B L (z j) = c)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c : OctreeCoord L, C₀ :=
        Finset.sum_le_sum fun c _ ↦ card_octreeCell_le_of_isQuasiUniform hz c
    _ = C₀ * 8 ^ L := by
        rw [Finset.sum_const, Finset.card_univ, card_octreeCoord, smul_eq_mul, Nat.mul_comm]

/-- For $N = 8^L$, $N^{1/3} = 2^L$. -/
theorem pow_two_eq_rpow_one_third (L : ℕ) :
    (2 : ℝ) ^ L = ((8 : ℝ) ^ L) ^ ((1 : ℝ) / 3) := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [← Real.rpow_natCast (8 : ℝ) L, h8, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  have hexp : (3 : ℝ) * ((L : ℝ) * ((1 : ℝ) / 3)) = (L : ℝ) := by ring
  rw [hexp, Real.rpow_natCast]

/-- For $N = 8^L$, $N^{2/3} = 4^L$. -/
theorem pow_four_eq_rpow_two_third (L : ℕ) :
    (4 : ℝ) ^ L = ((8 : ℝ) ^ L) ^ ((2 : ℝ) / 3) := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  have h4 : (4 : ℝ) ^ L = (2 : ℝ) ^ (2 * L) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, ← Real.rpow_natCast (8 : ℝ) L, h8, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) (2 * L)]
  congr 1
  push_cast
  ring

private lemma sum_four_pow_succ_le (L : ℕ) : ∑ k : Fin L, 4 ^ (k.val + 1) ≤ 2 * 4 ^ L := by
  have h : 3 * ∑ k : Fin L, 4 ^ (k.val + 1) ≤ 4 * 4 ^ L := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ 4 ^ (k + 1))]
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      omega
  omega

end QuasiUniformHelpers

section NonAsymptoticScaling

/-- Prefactor $R(N)$ in Theorem 1 (`\label{tm:ranks3D}`), matching lines 195–198 of
`mainArticle.tex`. -/
noncomputable def tauPrefactor (kind : InteractionKind) (N : ℝ) : ℝ :=
  match kind with
  | .self => 0
  | .wellSeparated => 1
  | .vertex => Real.log N
  | .edge => N ^ ((1 : ℝ) / 3)
  | .face => N ^ ((2 : ℝ) / 3)

/-- Inner logarithmic factor $S(N)$ in Theorem 1 (`\label{tm:ranks3D}`), matching lines 195–198 of
`mainArticle.tex`. -/
noncomputable def tauLogFactor (kind : InteractionKind) (N : ℝ) : ℝ :=
  match kind with
  | .self => 0
  | .wellSeparated => 1
  | .vertex => N ^ ((1 : ℝ) / 3)
  | .edge => N ^ ((2 : ℝ) / 3)
  | .face => N

@[simp] theorem tauPrefactor_wellSeparated (N : ℝ) : tauPrefactor .wellSeparated N = 1 := rfl
@[simp] theorem tauPrefactor_vertex (N : ℝ) : tauPrefactor .vertex N = Real.log N := rfl
@[simp] theorem tauPrefactor_edge (N : ℝ) : tauPrefactor .edge N = N ^ ((1 : ℝ) / 3) := rfl
@[simp] theorem tauPrefactor_face (N : ℝ) : tauPrefactor .face N = N ^ ((2 : ℝ) / 3) := rfl

@[simp] theorem tauLogFactor_wellSeparated (N : ℝ) : tauLogFactor .wellSeparated N = 1 := rfl
@[simp] theorem tauLogFactor_vertex (N : ℝ) : tauLogFactor .vertex N = N ^ ((1 : ℝ) / 3) := rfl
@[simp] theorem tauLogFactor_edge (N : ℝ) : tauLogFactor .edge N = N ^ ((2 : ℝ) / 3) := rfl
@[simp] theorem tauLogFactor_face (N : ℝ) : tauLogFactor .face N = N := rfl

private lemma multipoleOrder_add_one_le {Q l ε a_c r_c : ℝ} (hQ : 0 ≤ Q) (hl : 0 < l)
    (hε : 0 < ε) (ha : 0 < a_c) (har : a_c < r_c) :
    (multipoleOrder Q (a_c * l) (r_c * l) ε : ℝ) + 1 ≤
      (2 + max 0 (Real.log (r_c - a_c)⁻¹) / Real.log (r_c / a_c)) +
        (Real.log (r_c / a_c))⁻¹ * max 0 (Real.log (Q / (l * ε))) := by
  have hc_gt : 1 < r_c / a_c := (one_lt_div ha).mpr har
  have hlogc_pos : 0 < Real.log (r_c / a_c) := Real.log_pos hc_gt
  have hca_pos : 0 < r_c - a_c := sub_pos.mpr har
  have hdiv_inv : 0 ≤ (Real.log (r_c / a_c))⁻¹ := (inv_pos.mpr hlogc_pos).le
  have hlog_cinv_nn : 0 ≤ max 0 (Real.log (r_c - a_c)⁻¹) / Real.log (r_c / a_c) :=
    div_nonneg (le_max_left _ _) hlogc_pos.le
  have hlog_arg_nn : 0 ≤ (Real.log (r_c / a_c))⁻¹ * max 0 (Real.log (Q / (l * ε))) :=
    mul_nonneg hdiv_inv (le_max_left _ _)
  rcases eq_or_lt_of_le hQ with rfl | hQpos
  · simp only [multipoleOrder_of_nonpos le_rfl, Nat.cast_zero, zero_add]
    linarith
  · have hstep := multipoleOrder_cast_le (Q := Q) (a := a_c * l) (rmin := r_c * l) (ε := ε)
    have hrat : (r_c * l) / (a_c * l) = r_c / a_c := by field_simp [hl.ne']
    have harg : Q / ((r_c * l - a_c * l) * ε) = (r_c - a_c)⁻¹ * (Q / (l * ε)) := by
      field_simp [hl.ne', hε.ne', hca_pos.ne']
    have hlog_eq : Real.log (Q / ((r_c * l - a_c * l) * ε)) =
        Real.log (r_c - a_c)⁻¹ + Real.log (Q / (l * ε)) := by
      rw [harg, Real.log_mul (inv_pos.mpr hca_pos).ne' (div_pos hQpos (mul_pos hl hε)).ne']
    rw [hrat, hlog_eq] at hstep
    have hmax : max 0 ((Real.log (r_c - a_c)⁻¹ + Real.log (Q / (l * ε))) / Real.log (r_c / a_c)) ≤
        max 0 (Real.log (r_c - a_c)⁻¹) / Real.log (r_c / a_c) +
          (Real.log (r_c / a_c))⁻¹ * max 0 (Real.log (Q / (l * ε))) := by
      refine max_le (by positivity) ?_
      rw [div_eq_mul_inv, add_mul]
      refine add_le_add ?_ ?_
      · rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (le_max_right _ _) hlogc_pos.le
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hdiv_inv
    linarith

private lemma multipoleOrder_sq_exists {a_c r_c : ℝ} (ha : 0 < a_c) (har : a_c < r_c) :
    ∃ c0 > 0, ∀ (Q : ℝ) {l ε : ℝ}, 0 ≤ Q → 0 < l → 0 < ε →
      ((multipoleOrder Q (a_c * l) (r_c * l) ε + 1 : ℕ) : ℝ) ^ 2 ≤
        c0 ^ 2 * (1 + max 0 (Real.log (Q / (l * ε)))) ^ 2 := by
  set c0 := max (2 + max 0 (Real.log (r_c - a_c)⁻¹) / Real.log (r_c / a_c))
    ((Real.log (r_c / a_c))⁻¹)
  have hlogc_pos : 0 < Real.log (r_c / a_c) := Real.log_pos ((one_lt_div ha).mpr har)
  have hc0_pos : 0 < c0 :=
    lt_of_lt_of_le (add_pos_of_pos_of_nonneg two_pos (div_nonneg (le_max_left _ _) hlogc_pos.le))
      (le_max_left _ _)
  refine ⟨c0, hc0_pos, fun Q {l ε} hQ hl hε ↦ ?_⟩
  have hlin := multipoleOrder_add_one_le hQ hl hε ha har
  have h1 : ((multipoleOrder Q (a_c * l) (r_c * l) ε + 1 : ℕ) : ℝ) ≤
      c0 * (1 + max 0 (Real.log (Q / (l * ε)))) := by
    have h_a : 2 + max 0 (Real.log (r_c - a_c)⁻¹) / Real.log (r_c / a_c) ≤ c0 := le_max_left _ _
    have h_b : (Real.log (r_c / a_c))⁻¹ ≤ c0 := le_max_right _ _
    have hm_nn : 0 ≤ max 0 (Real.log (Q / (l * ε))) := le_max_left _ _
    push_cast at hlin ⊢
    nlinarith
  have hpow := pow_le_pow_left₀ (by positivity) h1 2
  simpa [mul_pow] using hpow

/-- Uniform non-asymptotic logarithmic upper bound for Case (i) (`tauBound .wellSeparated`). -/
theorem tauBound_wellSeparated_le :
    ∃ K > 0, ∀ (L C₀ : ℕ) {Q l ε : ℝ}, 0 ≤ Q → 0 < l → 0 < ε →
      (tauBound .wellSeparated L C₀ Q l ε : ℝ) ≤
        K * (1 + max 0 (Real.log (Q / (l * ε)))) ^ 2 := by
  let a_c := Real.sqrt 3 / 2
  let r_c := (3 : ℝ) / 2
  have ha : 0 < a_c := by dsimp [a_c]; positivity
  have har : a_c < r_c := by
    dsimp [a_c, r_c]
    have hsq : Real.sqrt 3 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨c0, hc0_pos, hbd⟩ := multipoleOrder_sq_exists ha har
  refine ⟨c0 ^ 2, pow_pos hc0_pos 2, fun L C₀ {Q l ε} hQ hl hε ↦ ?_⟩
  have haeq : l * Real.sqrt 3 / 2 = a_c * l := by dsimp [a_c]; ring
  have hreq : 3 * l / 2 = r_c * l := by dsimp [r_c]; ring
  rw [tauBound_wellSeparated, haeq, hreq]
  exact_mod_cast hbd Q hQ hl hε

/-- Uniform non-asymptotic logarithmic upper bound for Case (ii) (`tauBound .vertex`, `1 ≤ L`). -/
theorem tauBound_vertex_le :
    ∃ K > 0, ∀ {L : ℕ}, 1 ≤ L → ∀ (C₀ : ℕ) {Q l ε : ℝ}, 0 ≤ Q → 0 < l → 0 < ε →
      (tauBound .vertex L C₀ Q l ε : ℝ) ≤
        ((C₀ : ℝ) + K) * (L : ℝ) *
          (1 + max 0 (Real.log ((2 : ℝ) ^ L * Q / (l * ε)))) ^ 2 := by
  let a_c := Real.sqrt 19 / 4
  let r_c := 3 * Real.sqrt 3 / 4
  have ha : 0 < a_c := by dsimp [a_c]; positivity
  have har : a_c < r_c := by
    dsimp [a_c, r_c]
    have hsq : Real.sqrt 19 < 3 * Real.sqrt 3 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  obtain ⟨c0, hc0_pos, hbd⟩ := multipoleOrder_sq_exists ha har
  refine ⟨c0 ^ 2, pow_pos hc0_pos 2, fun {L} hL C₀ {Q l ε} hQ hl hε ↦ ?_⟩
  have hbd' := hbd ((2 : ℝ) ^ L * Q) (mul_nonneg (by positivity) hQ) hl hε
  have haeq : l * Real.sqrt 19 / 4 = a_c * l := by dsimp [a_c]; ring
  have hreq : 3 * l * Real.sqrt 3 / 4 = r_c * l := by dsimp [r_c]; ring
  rw [tauBound_vertex, Nat.cast_add, Nat.cast_mul, haeq, hreq]
  have hL_ge1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsq1 : (1 : ℝ) ≤ (1 + max 0 (Real.log (2 ^ L * Q / (l * ε)))) ^ 2 := by
    have hm : 0 ≤ max 0 (Real.log (2 ^ L * Q / (l * ε))) := le_max_left _ _
    nlinarith
  have hC0 : (C₀ : ℝ) ≤ (C₀ : ℝ) * (L : ℝ) *
      (1 + max 0 (Real.log (2 ^ L * Q / (l * ε)))) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hL_ge1 (Nat.cast_nonneg C₀)]
  have hmul : (L : ℝ) * ((multipoleOrder ((2 : ℝ) ^ L * Q) (a_c * l) (r_c * l) ε + 1 : ℕ) : ℝ) ^ 2 ≤
      (L : ℝ) * (c0 ^ 2 * (1 + max 0 (Real.log (2 ^ L * Q / (l * ε)))) ^ 2) :=
    mul_le_mul_of_nonneg_left hbd' (Nat.cast_nonneg L)
  push_cast at hmul ⊢
  linarith

/-- Uniform non-asymptotic logarithmic upper bound for Case (iii) (`tauBound .edge`). -/
theorem tauBound_edge_le :
    ∃ K > 0, ∀ (L C₀ : ℕ) {Q l ε : ℝ}, 0 ≤ Q → 0 < l → 0 < ε →
      (tauBound .edge L C₀ Q l ε : ℝ) ≤
        ((C₀ : ℝ) + K) * (2 : ℝ) ^ L *
          (1 + max 0 (Real.log ((4 : ℝ) ^ L * Q / (l * ε)))) ^ 2 := by
  let a_c := Real.sqrt (7 / 8)
  let r_c := 3 / (2 * Real.sqrt 2)
  have ha : 0 < a_c := by dsimp [a_c]; positivity
  have har : a_c < r_c := by
    dsimp [a_c, r_c]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [Real.sq_sqrt (by norm_num), div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨c0, hc0_pos, hbd⟩ := multipoleOrder_sq_exists ha har
  refine ⟨c0 ^ 2, pow_pos hc0_pos 2, fun L C₀ {Q l ε} hQ hl hε ↦ ?_⟩
  have hbd' := hbd ((4 : ℝ) ^ L * Q) (mul_nonneg (by positivity) hQ) hl hε
  have haeq : l * Real.sqrt (7 / 8) = a_c * l := by dsimp [a_c]; ring
  have hreq : 3 * l / (2 * Real.sqrt 2) = r_c * l := by dsimp [r_c]; ring
  rw [tauBound_edge, haeq, hreq]
  have hp2 : ((2 ^ L - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
    exact_mod_cast Nat.sub_le (2 ^ L) 1
  have hsq1 : (1 : ℝ) ≤ (1 + max 0 (Real.log (4 ^ L * Q / (l * ε)))) ^ 2 := by
    have hm : 0 ≤ max 0 (Real.log (4 ^ L * Q / (l * ε))) := le_max_left _ _
    nlinarith
  have h1 : (C₀ : ℝ) * (2 : ℝ) ^ L ≤
      (C₀ : ℝ) * (2 : ℝ) ^ L * (1 + max 0 (Real.log (4 ^ L * Q / (l * ε)))) ^ 2 :=
    le_mul_of_one_le_right (by positivity) hsq1
  have h2 : ((2 ^ L - 1 : ℕ) : ℝ) *
      ((multipoleOrder ((4 : ℝ) ^ L * Q) (a_c * l) (r_c * l) ε + 1 : ℕ) : ℝ) ^ 2 ≤
      (2 : ℝ) ^ L * (c0 ^ 2 * (1 + max 0 (Real.log (4 ^ L * Q / (l * ε)))) ^ 2) :=
    mul_le_mul hp2 hbd' (by positivity) (by positivity)
  push_cast at h2 ⊢
  linarith

/-- Uniform non-asymptotic logarithmic upper bound for Case (iv) (`tauBound .face`). -/
theorem tauBound_face_le :
    ∃ K > 0, ∀ (L C₀ : ℕ) {Q l ε : ℝ}, 0 ≤ Q → 0 < l → 0 < ε →
      (tauBound .face L C₀ Q l ε : ℝ) ≤
        ((C₀ : ℝ) + K) * (4 : ℝ) ^ L *
          (1 + max 0 (Real.log ((8 : ℝ) ^ L * Q / (l * ε)))) ^ 2 := by
  let a_c := Real.sqrt 3 / 4
  let r_c := (3 : ℝ) / 4
  have ha : 0 < a_c := by dsimp [a_c]; positivity
  have har : a_c < r_c := by
    dsimp [a_c, r_c]
    have hsq : Real.sqrt 3 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨c0, hc0_pos, hbd⟩ := multipoleOrder_sq_exists ha har
  refine ⟨2 * c0 ^ 2, mul_pos two_pos (pow_pos hc0_pos 2), fun L C₀ {Q l ε} hQ hl hε ↦ ?_⟩
  have hbd' := hbd ((8 : ℝ) ^ L * Q) (mul_nonneg (by positivity) hQ) hl hε
  have haeq : l * Real.sqrt 3 / 4 = a_c * l := by dsimp [a_c]; ring
  have hreq : 3 * l / 4 = r_c * l := by dsimp [r_c]; ring
  rw [tauBound_face, haeq, hreq]
  have hsum4 : ((∑ k : Fin L, 4 ^ (k.val + 1) : ℕ) : ℝ) ≤ 2 * (4 : ℝ) ^ L := by
    exact_mod_cast sum_four_pow_succ_le L
  have hsq1 : (1 : ℝ) ≤ (1 + max 0 (Real.log (8 ^ L * Q / (l * ε)))) ^ 2 := by
    have hm : 0 ≤ max 0 (Real.log (8 ^ L * Q / (l * ε))) := le_max_left _ _
    nlinarith
  have h1 : (C₀ : ℝ) * (4 : ℝ) ^ L ≤
      (C₀ : ℝ) * (4 : ℝ) ^ L * (1 + max 0 (Real.log (8 ^ L * Q / (l * ε)))) ^ 2 :=
    le_mul_of_one_le_right (by positivity) hsq1
  have h2 : ((∑ k : Fin L, 4 ^ (k.val + 1) : ℕ) : ℝ) *
      ((multipoleOrder ((8 : ℝ) ^ L * Q) (a_c * l) (r_c * l) ε + 1 : ℕ) : ℝ) ^ 2 ≤
      (2 * (4 : ℝ) ^ L) * (c0 ^ 2 * (1 + max 0 (Real.log (8 ^ L * Q / (l * ε)))) ^ 2) :=
    mul_le_mul hsum4 hbd' (by positivity) (by positivity)
  push_cast at h2 ⊢
  linarith

end NonAsymptoticScaling

section AsymptoticScaling

private lemma one_add_max_log_sq_le_of_one_le {x : ℝ} (hx : 1 ≤ Real.log x) :
    (1 + max 0 (Real.log x)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
  have hmax : max 0 (Real.log x) = Real.log x := max_eq_right (zero_le_one.trans hx)
  rw [hmax]
  nlinarith

private lemma eventually_one_le_log_pow_mul {b c : ℝ} (hb : 1 < b) (hc : 0 < c) :
    ∀ᶠ L : ℕ in Filter.atTop, 1 ≤ Real.log (b ^ L * c) := by
  have htend : Filter.Tendsto (fun L : ℕ ↦ b ^ L * c) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_const hc
  filter_upwards [htend.eventually_ge_atTop (Real.exp 1)] with L hL
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hL

/-- Theorem 1 (`\label{tm:ranks3D}`), Case (i) asymptotic scaling as `Q → ∞`:
`tauBound .wellSeparated L C₀ Q l ε = O(log²(Q / (l * ε)))`. -/
theorem tauBound_wellSeparated_isBigO_param (L C₀ : ℕ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) :
    (fun Q : ℝ ↦ (tauBound .wellSeparated L C₀ Q l ε : ℝ)) =O[Filter.atTop]
      (fun Q : ℝ ↦ (Real.log (Q / (l * ε))) ^ 2) := by
  obtain ⟨K, hK, hbd⟩ := tauBound_wellSeparated_le
  refine Asymptotics.IsBigO.of_bound (4 * K) ?_
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1 * (l * ε))] with Q hQ
  have hQ_nn : 0 ≤ Q := le_trans (by positivity) hQ
  have hdiv : Real.exp 1 ≤ Q / (l * ε) := (le_div_iff₀ (mul_pos hl hε)).mpr hQ
  have hlog : 1 ≤ Real.log (Q / (l * ε)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hdiv
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hsq : (1 + max 0 (Real.log (Q / (l * ε)))) ^ 2 ≤ 4 * (Real.log (Q / (l * ε))) ^ 2 :=
    one_add_max_log_sq_le_of_one_le hlog
  calc (tauBound .wellSeparated L C₀ Q l ε : ℝ)
      ≤ K * (1 + max 0 (Real.log (Q / (l * ε)))) ^ 2 := hbd L C₀ hQ_nn hl hε
    _ ≤ K * (4 * (Real.log (Q / (l * ε))) ^ 2) := mul_le_mul_of_nonneg_left hsq hK.le
    _ = 4 * K * (Real.log (Q / (l * ε))) ^ 2 := by ring

/-- Theorem 1 (`\label{tm:ranks3D}`), Case (i) asymptotic scaling in octree depth `L` when
`Q ≠ l * ε`: `tauBound .wellSeparated L C₀ Q l ε = O(R(8^L) * log²(S(8^L) * Q / (l * ε)))`. -/
theorem tauBound_wellSeparated_isBigO_nat (C₀ : ℕ) {Q l ε : ℝ} (hQ : 0 < Q) (hl : 0 < l)
    (hε : 0 < ε) (hne : Q ≠ l * ε) :
    (fun L : ℕ ↦ (tauBound .wellSeparated L C₀ Q l ε : ℝ)) =O[Filter.atTop]
      (fun L : ℕ ↦
        tauPrefactor .wellSeparated ((8 : ℝ) ^ L) *
          (Real.log (tauLogFactor .wellSeparated ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) := by
  have hlog_ne : Real.log (Q / (l * ε)) ≠ 0 := by
    intro hzero
    have hdiv_pos : 0 < Q / (l * ε) := div_pos hQ (mul_pos hl hε)
    rcases Real.log_eq_zero.mp hzero with h0 | h1 | hm1
    · exact absurd h0 hdiv_pos.ne'
    · exact hne ((div_eq_one_iff_eq (mul_pos hl hε).ne').mp h1)
    · linarith
  have hden_pos : 0 < (Real.log (Q / (l * ε))) ^ 2 := sq_pos_iff.mpr hlog_ne
  let c : ℝ := (tauBound .wellSeparated 0 C₀ Q l ε : ℝ) / (Real.log (Q / (l * ε))) ^ 2
  refine Asymptotics.IsBigO.of_bound c ?_
  filter_upwards with L
  simp only [tauPrefactor_wellSeparated, tauLogFactor_wellSeparated,
    one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hc : c * (Real.log (Q / (l * ε))) ^ 2 = (tauBound .wellSeparated 0 C₀ Q l ε : ℝ) := by
    dsimp only [c]
    exact div_mul_cancel₀ _ hden_pos.ne'
  simp only [tauBound_wellSeparated] at hc ⊢
  linarith

/-- Theorem 1 (`\label{tm:ranks3D}`), Case (ii) asymptotic scaling in octree depth `L`
(`N = 8^L`): `tauBound .vertex L C₀ Q l ε = O(log(8^L) * log²((8^L)^(1/3) * Q / (l * ε)))`. -/
theorem tauBound_vertex_isBigO (C₀ : ℕ) {Q l ε : ℝ} (hQ : 0 < Q) (hl : 0 < l) (hε : 0 < ε) :
    (fun L : ℕ ↦ (tauBound .vertex L C₀ Q l ε : ℝ)) =O[Filter.atTop]
      (fun L : ℕ ↦
        tauPrefactor .vertex ((8 : ℝ) ^ L) *
          (Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) := by
  obtain ⟨K, hK, hbd⟩ := tauBound_vertex_le
  have hc_pos : 0 < Q / (l * ε) := div_pos hQ (mul_pos hl hε)
  have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  refine Asymptotics.IsBigO.of_bound (4 * ((C₀ : ℝ) + K) / Real.log 8) ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_one_le_log_pow_mul (by norm_num : (1 : ℝ) < 2) hc_pos] with L hL hlog
  have hlog_eq : Real.log ((2 : ℝ) ^ L * (Q / (l * ε))) =
      Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε)) := by
    simp only [tauLogFactor_vertex, ← pow_two_eq_rpow_one_third]
    ring_nf
  rw [hlog_eq] at hlog
  have hpref : tauPrefactor .vertex ((8 : ℝ) ^ L) = (L : ℝ) * Real.log 8 := by
    simp [tauPrefactor_vertex, Real.log_pow]
  have hsq : (1 + max 0 (Real.log ((2 : ℝ) ^ L * Q / (l * ε)))) ^ 2 ≤
      4 * (Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2 := by
    have heq : (2 : ℝ) ^ L * Q / (l * ε) =
        tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε) := by
      simp only [tauLogFactor_vertex, ← pow_two_eq_rpow_one_third]
    rw [heq]
    exact one_add_max_log_sq_le_of_one_le hlog
  have hrhs_nn : 0 ≤ tauPrefactor .vertex ((8 : ℝ) ^ L) *
      (Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2 := by
    rw [hpref]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog8_pos.le) (sq_nonneg _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn, hpref]
  have hCK : 0 ≤ (C₀ : ℝ) + K := by positivity
  calc (tauBound .vertex L C₀ Q l ε : ℝ)
      ≤ ((C₀ : ℝ) + K) * (L : ℝ) *
          (1 + max 0 (Real.log ((2 : ℝ) ^ L * Q / (l * ε)))) ^ 2 :=
        hbd hL C₀ hQ.le hl hε
    _ ≤ ((C₀ : ℝ) + K) * (L : ℝ) *
          (4 * (Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg hCK (Nat.cast_nonneg _))
    _ = 4 * ((C₀ : ℝ) + K) / Real.log 8 * ((L : ℝ) * Real.log 8 *
          (Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) := by
        field_simp [hlog8_pos.ne']

/-- Theorem 1 (`\label{tm:ranks3D}`), Case (iii) asymptotic scaling in octree depth `L`
(`N = 8^L`): `tauBound .edge L C₀ Q l ε = O((8^L)^(1/3) * log²((8^L)^(2/3) * Q / (l * ε)))`. -/
theorem tauBound_edge_isBigO (C₀ : ℕ) {Q l ε : ℝ} (hQ : 0 < Q) (hl : 0 < l) (hε : 0 < ε) :
    (fun L : ℕ ↦ (tauBound .edge L C₀ Q l ε : ℝ)) =O[Filter.atTop]
      (fun L : ℕ ↦
        tauPrefactor .edge ((8 : ℝ) ^ L) *
          (Real.log (tauLogFactor .edge ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) := by
  obtain ⟨K, hK, hbd⟩ := tauBound_edge_le
  have hc_pos : 0 < Q / (l * ε) := div_pos hQ (mul_pos hl hε)
  refine Asymptotics.IsBigO.of_bound (4 * ((C₀ : ℝ) + K)) ?_
  filter_upwards [eventually_one_le_log_pow_mul (by norm_num : (1 : ℝ) < 4) hc_pos] with L hlog
  have hlog_eq : Real.log ((4 : ℝ) ^ L * (Q / (l * ε))) =
      Real.log (tauLogFactor .edge ((8 : ℝ) ^ L) * Q / (l * ε)) := by
    simp only [tauLogFactor_edge, ← pow_four_eq_rpow_two_third]
    ring_nf
  rw [hlog_eq] at hlog
  have hpref : tauPrefactor .edge ((8 : ℝ) ^ L) = (2 : ℝ) ^ L := by
    rw [tauPrefactor_edge, ← pow_two_eq_rpow_one_third]
  have hsq : (1 + max 0 (Real.log ((4 : ℝ) ^ L * Q / (l * ε)))) ^ 2 ≤
      4 * (Real.log (tauLogFactor .edge ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2 := by
    have heq : (4 : ℝ) ^ L * Q / (l * ε) =
        tauLogFactor .edge ((8 : ℝ) ^ L) * Q / (l * ε) := by
      simp only [tauLogFactor_edge, ← pow_four_eq_rpow_two_third]
    rw [heq]
    exact one_add_max_log_sq_le_of_one_le hlog
  have hrhs_nn : 0 ≤ tauPrefactor .edge ((8 : ℝ) ^ L) *
      (Real.log (tauLogFactor .edge ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2 := by
    rw [hpref]; positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn, hpref]
  have hCK : 0 ≤ (C₀ : ℝ) + K := by positivity
  calc (tauBound .edge L C₀ Q l ε : ℝ)
      ≤ ((C₀ : ℝ) + K) * (2 : ℝ) ^ L *
          (1 + max 0 (Real.log ((4 : ℝ) ^ L * Q / (l * ε)))) ^ 2 :=
        hbd L C₀ hQ.le hl hε
    _ ≤ ((C₀ : ℝ) + K) * (2 : ℝ) ^ L *
          (4 * (Real.log (tauLogFactor .edge ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * ((C₀ : ℝ) + K) * ((2 : ℝ) ^ L *
          (Real.log (tauLogFactor .edge ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) := by ring

/-- Theorem 1 (`\label{tm:ranks3D}`), Case (iv) asymptotic scaling in octree depth `L`
(`N = 8^L`): `tauBound .face L C₀ Q l ε = O((8^L)^(2/3) * log²(8^L * Q / (l * ε)))`. -/
theorem tauBound_face_isBigO (C₀ : ℕ) {Q l ε : ℝ} (hQ : 0 < Q) (hl : 0 < l) (hε : 0 < ε) :
    (fun L : ℕ ↦ (tauBound .face L C₀ Q l ε : ℝ)) =O[Filter.atTop]
      (fun L : ℕ ↦
        tauPrefactor .face ((8 : ℝ) ^ L) *
          (Real.log (tauLogFactor .face ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) := by
  obtain ⟨K, hK, hbd⟩ := tauBound_face_le
  have hc_pos : 0 < Q / (l * ε) := div_pos hQ (mul_pos hl hε)
  refine Asymptotics.IsBigO.of_bound (4 * ((C₀ : ℝ) + K)) ?_
  filter_upwards [eventually_one_le_log_pow_mul (by norm_num : (1 : ℝ) < 8) hc_pos] with L hlog
  have hlog_eq : Real.log ((8 : ℝ) ^ L * (Q / (l * ε))) =
      Real.log (tauLogFactor .face ((8 : ℝ) ^ L) * Q / (l * ε)) := by
    simp only [tauLogFactor_face]; ring_nf
  rw [hlog_eq] at hlog
  have hpref : tauPrefactor .face ((8 : ℝ) ^ L) = (4 : ℝ) ^ L := by
    simp [tauPrefactor_face, ← pow_four_eq_rpow_two_third]
  have hsq : (1 + max 0 (Real.log ((8 : ℝ) ^ L * Q / (l * ε)))) ^ 2 ≤
      4 * (Real.log (tauLogFactor .face ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2 := by
    simpa [tauLogFactor_face] using one_add_max_log_sq_le_of_one_le hlog
  have hrhs_nn : 0 ≤ tauPrefactor .face ((8 : ℝ) ^ L) *
      (Real.log (tauLogFactor .face ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2 := by
    rw [hpref]; positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn, hpref]
  have hCK : 0 ≤ (C₀ : ℝ) + K := by positivity
  calc (tauBound .face L C₀ Q l ε : ℝ)
      ≤ ((C₀ : ℝ) + K) * (4 : ℝ) ^ L *
          (1 + max 0 (Real.log ((8 : ℝ) ^ L * Q / (l * ε)))) ^ 2 :=
        hbd L C₀ hQ.le hl hε
    _ ≤ ((C₀ : ℝ) + K) * (4 : ℝ) ^ L *
          (4 * (Real.log (tauLogFactor .face ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * ((C₀ : ℝ) + K) * ((4 : ℝ) ^ L *
          (Real.log (tauLogFactor .face ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) := by ring

/-- Unified asymptotic Theorem 1 (`\label{tm:ranks3D}`) across all four off-diagonal interaction
types (`N = 8^L`). -/
theorem tauBound_isBigO {kind : InteractionKind} (hk : kind ≠ .self) (C₀ : ℕ) {Q l ε : ℝ}
    (hQ : 0 < Q) (hl : 0 < l) (hε : 0 < ε) (hws : kind = .wellSeparated → Q ≠ l * ε) :
    (fun L : ℕ ↦ (tauBound kind L C₀ Q l ε : ℝ)) =O[Filter.atTop]
      (fun L : ℕ ↦
        tauPrefactor kind ((8 : ℝ) ^ L) *
          (Real.log (tauLogFactor kind ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) := by
  cases kind with
  | self => exact absurd rfl hk
  | face => exact tauBound_face_isBigO C₀ hQ hl hε
  | edge => exact tauBound_edge_isBigO C₀ hQ hl hε
  | vertex => exact tauBound_vertex_isBigO C₀ hQ hl hε
  | wellSeparated => exact tauBound_wellSeparated_isBigO_nat C₀ hQ hl hε (hws rfl)

/-- Cubic logarithmic scaling for vertex-sharing interactions (`N = 8^L`):
`tauBound .vertex L C₀ Q l ε = O(log³(8^L))`. -/
theorem tauBound_vertex_isBigO_log_cube (C₀ : ℕ) {Q l ε : ℝ} (hQ : 0 < Q) (hl : 0 < l)
    (hε : 0 < ε) :
    (fun L : ℕ ↦ (tauBound .vertex L C₀ Q l ε : ℝ)) =O[Filter.atTop]
      (fun L : ℕ ↦ (Real.log ((8 : ℝ) ^ L)) ^ 3) := by
  have h1 := tauBound_vertex_isBigO C₀ hQ hl hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  let c : ℝ := Q / (l * ε)
  have hc_pos : 0 < c := div_pos hQ (mul_pos hl hε)
  let B : ℝ := (Real.log 2 + |Real.log c|) / Real.log 8
  have hB_nn : 0 ≤ B := by positivity
  have h2 : (fun L : ℕ ↦
      tauPrefactor .vertex ((8 : ℝ) ^ L) *
        (Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) =O[Filter.atTop]
      (fun L : ℕ ↦ (Real.log ((8 : ℝ) ^ L)) ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (B ^ 2) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL_ge : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hlog_mul : Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε)) =
        (L : ℝ) * Real.log 2 + Real.log c := by
      have heq : tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε) = (2 : ℝ) ^ L * c := by
        simp only [tauLogFactor_vertex, ← pow_two_eq_rpow_one_third, c]; ring
      rw [heq, Real.log_mul (pow_pos zero_lt_two L).ne' hc_pos.ne', Real.log_pow]
    have hlog8_eq : Real.log ((8 : ℝ) ^ L) = (L : ℝ) * Real.log 8 := Real.log_pow 8 L
    have hlog8_nn : 0 ≤ Real.log ((8 : ℝ) ^ L) := by rw [hlog8_eq]; positivity
    have habs_le : |Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε))| ≤
        B * Real.log ((8 : ℝ) ^ L) := by
      rw [hlog_mul, hlog8_eq]
      calc |(L : ℝ) * Real.log 2 + Real.log c|
          ≤ |(L : ℝ) * Real.log 2| + |Real.log c| := abs_add_le _ _
        _ = (L : ℝ) * Real.log 2 + |Real.log c| := by
            rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog2_pos.le)]
        _ ≤ (L : ℝ) * Real.log 2 + (L : ℝ) * |Real.log c| := by
            nlinarith [abs_nonneg (Real.log c)]
        _ = B * ((L : ℝ) * Real.log 8) := by dsimp [B]; field_simp [hlog8_pos.ne']
    have hsq_le : (Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2 ≤
        B ^ 2 * (Real.log ((8 : ℝ) ^ L)) ^ 2 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      simpa only [sq_abs, mul_pow] using hpow
    have hpref_nn : 0 ≤ tauPrefactor .vertex ((8 : ℝ) ^ L) *
        (Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2 := by
      rw [tauPrefactor_vertex]; exact mul_nonneg hlog8_nn (sq_nonneg _)
    rw [Real.norm_of_nonneg hpref_nn, Real.norm_of_nonneg (pow_nonneg hlog8_nn 3)]
    have hfin : Real.log ((8 : ℝ) ^ L) *
        (Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2 ≤
        B ^ 2 * (Real.log ((8 : ℝ) ^ L)) ^ 3 := by
      calc Real.log ((8 : ℝ) ^ L) *
            (Real.log (tauLogFactor .vertex ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2
          ≤ Real.log ((8 : ℝ) ^ L) * (B ^ 2 * (Real.log ((8 : ℝ) ^ L)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le hlog8_nn
        _ = B ^ 2 * (Real.log ((8 : ℝ) ^ L)) ^ 3 := by ring
    simpa [tauPrefactor_vertex] using hfin
  exact h1.trans h2

/-- End-to-end asymptotic Theorem 1 (`\label{tm:ranks3D}`) on any family of `C₀`-quasi-uniform
octree charge distributions of fixed interaction type `kind ≠ .self`: proves `N L ≤ C₀ * 8^L`
and constructs approximating matrices `Atilde L` achieving pointwise error `< ε` whose ranks
satisfy `O(R(8^L) * log²(S(8^L) * Q / (l * ε)))` (and `O(log³(8^L))` when
`kind = .vertex`). -/
theorem tm_ranks3D_quasiUniform_scaling {kind : InteractionKind} (hk : kind ≠ .self)
    (B : ℕ → Cube3D) (d : ℕ → ℕ) (c1 c2 : ∀ L : ℕ, OctreeCoord (d L))
    (hcl : ∀ L : ℕ, classify (c1 L) (c2 L) = kind) (M N : ℕ → ℕ) (C₀ : ℕ) {l Q ε : ℝ}
    (hl : 0 < l) (hQ : 0 < Q) (hε : 0 < ε) (hws : kind = .wellSeparated → Q ≠ l * ε)
    (q : ∀ L : ℕ, Fin (N L) → ℝ)
    (z : ∀ L : ℕ, Fin (N L) → EuclideanSpace ℝ (Fin 3))
    (w : ∀ L : ℕ, Fin (M L) → EuclideanSpace ℝ (Fin 3))
    (hside : ∀ L : ℕ, ((B L).subcube (d L) (c1 L)).side = l)
    (hQ_eq : ∀ L : ℕ, ∑ j : Fin (N L), |q L j| = Q)
    (hz : ∀ L : ℕ, IsQuasiUniformInCube ((B L).subcube (d L) (c1 L)) L C₀ (z L))
    (hw : ∀ L : ℕ, ∀ i : Fin (M L), w L i ∈ ((B L).subcube (d L) (c2 L)).toSet) :
    (∀ L : ℕ, N L ≤ C₀ * 8 ^ L) ∧
      ∃ Atilde : ∀ L : ℕ, Matrix (Fin (M L)) (Fin (N L)) ℝ,
        (∀ L : ℕ, ∀ i : Fin (M L),
          |laplacePotential (q L) (z L) (w L i) - (Atilde L *ᵥ q L) i| < ε) ∧
        (fun L : ℕ ↦ ((Atilde L).rank : ℝ)) =O[Filter.atTop]
          (fun L : ℕ ↦
            tauPrefactor kind ((8 : ℝ) ^ L) *
              (Real.log (tauLogFactor kind ((8 : ℝ) ^ L) * Q / (l * ε))) ^ 2) ∧
        (kind = .vertex →
          (fun L : ℕ ↦ ((Atilde L).rank : ℝ)) =O[Filter.atTop]
            (fun L : ℕ ↦ (Real.log ((8 : ℝ) ^ L)) ^ 3)) := by
  refine ⟨fun L ↦ card_le_of_isQuasiUniformInCube (hz L), ?_⟩
  have hex : ∀ L : ℕ, ∃ A : Matrix (Fin (M L)) (Fin (N L)) ℝ,
      A.rank ≤ tauBound kind L C₀ Q l ε ∧
        ∀ i : Fin (M L), |laplacePotential (q L) (z L) (w L i) - (A *ᵥ q L) i| < ε := by
    intro L
    have hne : c1 L ≠ c2 L := by
      intro heq
      rw [← classify_eq_self_iff] at heq
      exact hk ((hcl L).symm.trans heq)
    have htm := tm_ranks3D (q := q L) (B L) (c1 L) (c2 L) hne (hz L) (hw L) hε
    dsimp only at htm
    rwa [hcl L, hside L, hQ_eq L] at htm
  choose Atilde hrank herr using hex
  have hle_tau : (fun L : ℕ ↦ ((Atilde L).rank : ℝ)) =O[Filter.atTop]
      (fun L : ℕ ↦ (tauBound kind L C₀ Q l ε : ℝ)) := by
    refine Asymptotics.isBigO_of_le' Filter.atTop (c := 1) fun L ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast hrank L
  refine ⟨Atilde, herr, hle_tau.trans (tauBound_isBigO hk C₀ hQ hl hε hws), fun hv ↦ ?_⟩
  subst hv
  exact hle_tau.trans (tauBound_vertex_isBigO_log_cube C₀ hQ hl hε)

/-- Footnote 3 (`N = 8^L`, line 674) specialization of `tm_ranks3D_quasiUniform_scaling`
expressing the asymptotic rank bound directly in terms of `(N L : ℝ)`. -/
theorem tm_ranks3D_quasiUniform_scaling_pow8 {kind : InteractionKind} (hk : kind ≠ .self)
    (B : ℕ → Cube3D) (d : ℕ → ℕ) (c1 c2 : ∀ L : ℕ, OctreeCoord (d L))
    (hcl : ∀ L : ℕ, classify (c1 L) (c2 L) = kind) (M N : ℕ → ℕ)
    (hN : ∀ L : ℕ, N L = 8 ^ L) (C₀ : ℕ) {l Q ε : ℝ} (hl : 0 < l) (hQ : 0 < Q) (hε : 0 < ε)
    (hws : kind = .wellSeparated → Q ≠ l * ε) (q : ∀ L : ℕ, Fin (N L) → ℝ)
    (z : ∀ L : ℕ, Fin (N L) → EuclideanSpace ℝ (Fin 3))
    (w : ∀ L : ℕ, Fin (M L) → EuclideanSpace ℝ (Fin 3))
    (hside : ∀ L : ℕ, ((B L).subcube (d L) (c1 L)).side = l)
    (hQ_eq : ∀ L : ℕ, ∑ j : Fin (N L), |q L j| = Q)
    (hz : ∀ L : ℕ, IsQuasiUniformInCube ((B L).subcube (d L) (c1 L)) L C₀ (z L))
    (hw : ∀ L : ℕ, ∀ i : Fin (M L), w L i ∈ ((B L).subcube (d L) (c2 L)).toSet) :
    ∃ Atilde : ∀ L : ℕ, Matrix (Fin (M L)) (Fin (N L)) ℝ,
      (∀ L : ℕ, ∀ i : Fin (M L),
        |laplacePotential (q L) (z L) (w L i) - (Atilde L *ᵥ q L) i| < ε) ∧
      (fun L : ℕ ↦ ((Atilde L).rank : ℝ)) =O[Filter.atTop]
        (fun L : ℕ ↦
          tauPrefactor kind (N L : ℝ) *
            (Real.log (tauLogFactor kind (N L : ℝ) * Q / (l * ε))) ^ 2) ∧
      (kind = .vertex →
        (fun L : ℕ ↦ ((Atilde L).rank : ℝ)) =O[Filter.atTop]
          (fun L : ℕ ↦ (Real.log (N L : ℝ)) ^ 3)) := by
  obtain ⟨-, Atilde, herr, hO, hV⟩ :=
    tm_ranks3D_quasiUniform_scaling hk B d c1 c2 hcl M N C₀ hl hQ hε hws q z w hside hQ_eq hz hw
  have hcast : ∀ L : ℕ, (N L : ℝ) = (8 : ℝ) ^ L := fun L ↦ by
    rw [hN L]; push_cast; rfl
  refine ⟨Atilde, herr, ?_, fun hv ↦ ?_⟩
  · simpa only [hcast] using hO
  · simpa only [hcast] using hV hv

end AsymptoticScaling

section Section1And3Errata

/-- Section 1.1 (`\label{tm:ranks3D}`, lines 191 & 193) index-typo counterexample:
for two quasi-uniform unit charges in `B₁ = [0, 1]^3` (`IsQuasiUniformInCube B₁ 1 1 z`) and two
target points `w₀ = (2, 0, 0)`, `w₁ = (3, 0, 0)` in the well-separated octree subcube
`B₂ = [2, 3] × [0, 1]^2` of `B = [0, 4]^3`, the literal printed formula
`∑ j, q j / dist (w j) (z j)` and matrix `A_{ij} = 1 / dist (w j) (z j)` are constant in `i`,
whereas the true potential satisfies `laplacePotential q z (w 1) < laplacePotential q z (w 0)`. -/
theorem tm_ranks3D_index_typo_counterexample :
    let B : Cube3D := canonCube 4 (by norm_num)
    let c1 : OctreeCoord 2 := ![0, 0, 0]
    let c2 : OctreeCoord 2 := ![2, 0, 0]
    let q : Fin 2 → ℝ := ![1, 1]
    let z : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1 / 4, 1 / 2, 1 / 2], WithLp.toLp 2 ![3 / 4, 1 / 2, 1 / 2]]
    let w : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![2, 0, 0], WithLp.toLp 2 ![3, 0, 0]]
    let ATypo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ (dist (w j) (z j))⁻¹
    classify c1 c2 = .wellSeparated ∧
      IsQuasiUniformInCube (B.subcube 2 c1) 1 1 z ∧
      (∀ i : Fin 2, w i ∈ (B.subcube 2 c2).toSet) ∧
      laplacePotential q z (w 1) < laplacePotential q z (w 0) ∧
      ¬ (∀ i : Fin 2, (ATypo *ᵥ q) i = laplacePotential q z (w i)) := by
  intro B c1 c2 q z w ATypo
  have hcl : classify c1 c2 = .wellSeparated := by
    rw [classify_eq_wellSeparated_iff, isWellSeparated_iff]
    refine ⟨0, ?_⟩
    simp [c1, c2]
  have hz_mem : ∀ j : Fin 2, z j ∈ (B.subcube 2 c1).toSet := fun j d ↦ by
    simp only [B, c1, Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin,
      canonCube_side, PiLp.zero_apply, zero_add]
    have hside : (4 : ℝ) / 2 ^ 2 = 1 := by norm_num
    rw [hside]
    fin_cases j <;> fin_cases d <;> norm_num [z]
  have hqu : IsQuasiUniformInCube (B.subcube 2 c1) 1 1 z := by
    classical
    refine ⟨hz_mem, fun c ↦ ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    have ha := a.2 0
    have hb := b.2 0
    simp only [B, c1, Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin,
      canonCube_side, PiLp.zero_apply, zero_add] at ha hb
    have hstep : (4 : ℝ) / 2 ^ 2 / 2 ^ 1 = 1 / 2 := by norm_num
    rw [hstep] at ha hb
    have hca : (c 0).val = 0 ∨ (c 0).val = 1 := by have := (c 0).isLt; omega
    rcases a with ⟨ja, _⟩
    rcases b with ⟨jb, _⟩
    fin_cases ja <;> fin_cases jb
    · rfl
    · simp only [z] at ha hb
      rcases hca with hc0 | hc1
      · rw [hc0] at hb; norm_num at hb
      · rw [hc1] at ha; norm_num at ha
    · simp only [z] at ha hb
      rcases hca with hc0 | hc1
      · rw [hc0] at ha; norm_num at ha
      · rw [hc1] at hb; norm_num at hb
    · rfl
  have hw_mem : ∀ i : Fin 2, w i ∈ (B.subcube 2 c2).toSet := fun i d ↦ by
    simp only [B, c2, Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin,
      canonCube_side, PiLp.zero_apply, zero_add]
    have hside : (4 : ℝ) / 2 ^ 2 = 1 := by norm_num
    rw [hside]
    fin_cases i <;> fin_cases d <;> norm_num [w]
  have hdist_lt : ∀ j : Fin 2, dist (w 0) (z j) < dist (w 1) (z j) := fun j ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases j <;> norm_num [w, z, Real.dist_eq]
  have hpot_lt : laplacePotential q z (w 1) < laplacePotential q z (w 0) := by
    rw [laplacePotential_def, laplacePotential_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hpos : ∀ i j : Fin 2, 0 < dist (w i) (z j) := fun i j ↦ dist_pos.mpr fun heq ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) heq
      fin_cases i <;> fin_cases j <;> norm_num [w, z] at h0
    have hinv0 : (dist (w 1) (z 0))⁻¹ < (dist (w 0) (z 0))⁻¹ :=
      inv_strictAnti₀ (hpos 0 0) (hdist_lt 0)
    have hinv1 : (dist (w 1) (z 1))⁻¹ < (dist (w 0) (z 1))⁻¹ :=
      inv_strictAnti₀ (hpos 0 1) (hdist_lt 1)
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    linarith
  refine ⟨hcl, hqu, hw_mem, hpot_lt, fun hcon ↦ ?_⟩
  have h01 : (ATypo *ᵥ q) 0 = (ATypo *ᵥ q) 1 := by
    simp only [ATypo, Matrix.mulVec, dotProduct, Matrix.of_apply]
  linarith [hcon 0, hcon 1]

/-- Section 3 (`\label{tm:prank}`, line 444) counterexample:
for a unit charge strictly inside the ball `B(0, 1)` (`z₀ = (1/2, 0, 0)`) and target strictly
outside `B(0, 1)` (`w₀ = (2, 0, 0)`), with `M = N = 1` and `ε = 1/100`, the multipole
approximant `multipoleU 0 w p * multipoleV 0 z p` fails `|φ₀ - (Atilde *ᵥ q)₀| < ε` at
both `p = 0` (error `1/6 > 1/100`) and `p = 1` (error `1/24 > 1/100`), refuting `"for any p"`. -/
theorem tm_prank_forall_p_counterexample :
    let a : ℝ := 1
    let q : Fin 1 → ℝ := ![1]
    let z : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![WithLp.toLp 2 ![1 / 2, 0, 0]]
    let w : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![WithLp.toLp 2 ![2, 0, 0]]
    let ε : ℝ := 1 / 100
    ‖z 0‖ < a ∧ a < ‖w 0‖ ∧ 0 < ε ∧
      ε ≤ |laplacePotential q z (w 0) - ((multipoleU 0 w 0 * multipoleV 0 z 0) *ᵥ q) 0| ∧
      ε ≤ |laplacePotential q z (w 0) - ((multipoleU 0 w 1 * multipoleV 0 z 1) *ᵥ q) 0| := by
  intro a q z w ε
  have hz_norm : ‖z 0‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hsq : ∑ i : Fin 3, ‖z 0 i‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_three]; simp [z]
    rw [Fin.sum_univ_three] at hsq
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hw_norm : ‖w 0‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hsq : ∑ i : Fin 3, ‖w 0 i‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_three]; simp [w]
    rw [Fin.sum_univ_three] at hsq
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hdist_wz : dist (w 0) (z 0) = 3 / 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    have hsq : ∑ i : Fin 3, dist (w 0 i) (z 0 i) ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_three]; simp [w, z, Real.dist_eq]; norm_num
    rw [Fin.sum_univ_three] at hsq
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hpot : laplacePotential q z (w 0) = 2 / 3 := by
    simp [laplacePotential_def, q, hdist_wz]
  have hcos : SphericalHarmonic.sphericalCos
      (SphericalHarmonic.sphericalAngles (w 0 - 0)).1
      (SphericalHarmonic.sphericalAngles (w 0 - 0)).2
      (SphericalHarmonic.sphericalAngles (z 0 - 0)).1
      (SphericalHarmonic.sphericalAngles (z 0 - 0)).2 = 1 := by
    have hinner : ⟪w 0, z 0⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [w, z]
    have hsph := SphericalHarmonic.inner_sphericalVec
      ‖w 0 - 0‖
      (SphericalHarmonic.sphericalAngles (w 0 - 0)).1
      (SphericalHarmonic.sphericalAngles (w 0 - 0)).2
      ‖z 0 - 0‖
      (SphericalHarmonic.sphericalAngles (z 0 - 0)).1
      (SphericalHarmonic.sphericalAngles (z 0 - 0)).2
    rw [SphericalHarmonic.sphericalVec_sphericalAngles,
      SphericalHarmonic.sphericalVec_sphericalAngles, sub_zero, sub_zero, hz_norm, hw_norm,
      hinner] at hsph
    simp only [sub_zero]
    linarith
  have heval : ∀ p : ℕ, ((multipoleU 0 w p * multipoleV 0 z p) *ᵥ q) 0 =
      ∑ n ∈ Finset.range (p + 1), (1 / 2 : ℝ) ^ n / (2 : ℝ) ^ (n + 1) := fun p ↦ by
    rw [multipoleU_mul_multipoleV_mulVec]
    dsimp only
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hleg : ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (SphericalHarmonic.realMultipoleMoment Finset.univ q (fun j ↦ dist (z j) 0)
          (fun j ↦ (SphericalHarmonic.sphericalAngles (z j - 0)).1)
          (fun j ↦ (SphericalHarmonic.sphericalAngles (z j - 0)).2) n m /
            dist (w 0) 0 ^ (n + 1)) *
          SphericalHarmonic.realSemiNormHarmonic n m
            (SphericalHarmonic.sphericalAngles (w 0 - 0)).1
            (SphericalHarmonic.sphericalAngles (w 0 - 0)).2 =
        (1 / 2 : ℝ) ^ n / (2 : ℝ) ^ (n + 1) *
          (Polynomial.legendre n).eval
            (SphericalHarmonic.sphericalCos
              (SphericalHarmonic.sphericalAngles (w 0 - 0)).1
              (SphericalHarmonic.sphericalAngles (w 0 - 0)).2
              (SphericalHarmonic.sphericalAngles (z 0 - 0)).1
              (SphericalHarmonic.sphericalAngles (z 0 - 0)).2) := by
      simp only [SphericalHarmonic.realMultipoleMoment_def, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, q, Matrix.cons_val_zero, one_mul,
        dist_zero_right, hz_norm, hw_norm]
      rw [SphericalHarmonic.legendre_sphericalCos_eq_sum_realSemiNormHarmonic n
        (SphericalHarmonic.sphericalAngles (w 0 - 0)).1
        (SphericalHarmonic.sphericalAngles (z 0 - 0)).1
        (SphericalHarmonic.sphericalAngles_snd_mem_Icc (w 0 - 0))
        (SphericalHarmonic.sphericalAngles_snd_mem_Icc (z 0 - 0)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hleg, hcos, Polynomial.legendre_eval_one, mul_one]
  have hp0 : ((multipoleU 0 w 0 * multipoleV 0 z 0) *ᵥ q) 0 = 1 / 2 := by
    rw [heval 0]; norm_num
  have hp1 : ((multipoleU 0 w 1 * multipoleV 0 z 1) *ᵥ q) 0 = 5 / 8 := by
    rw [heval 1, Finset.sum_range_succ]; norm_num
  refine ⟨by rw [hz_norm]; norm_num, by rw [hw_norm]; norm_num, by norm_num, ?_, ?_⟩
  · rw [hpot, hp0]; norm_num [ε]
  · rw [hpot, hp1]; norm_num [ε]

/-- Section 3 (`\label{sec:Proof}`, Case (ii), line 504) counterexample:
for the depth-`1` partition of `B₁ = [0, l]^3` (`l > 0`), the interior point
`x = (39l/40, l/40, 39l/40)` lies in the non-vertex-sharing level-`1` subcube `c = (1, 0, 1) ≠
(1, 1, 1)` of `B₁^{(1)}`, yet lies strictly outside the printed sphere centered at `(l/4, l/4, l/4)`
with radius `l * √17 / 4` (its squared distance is `(1763/1600) l² > (17/16) l²`). -/
theorem proof_case_ii_sphere_counterexample {l : ℝ} (hl : 0 < l) :
    let B1 : Cube3D := canonCube l hl
    let c : OctreeCoord 1 := ![1, 0, 1]
    let cTop : OctreeCoord 1 := ![1, 1, 1]
    let cs : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![l / 4, l / 4, l / 4]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![39 * l / 40, l / 40, 39 * l / 40]
    c ≠ cTop ∧ x ∈ (B1.subcube 1 c).toSet ∧ l * Real.sqrt 17 / 4 < dist x cs := by
  intro B1 c cTop cs x
  have hne : c ≠ cTop := fun h ↦ by
    have h1 := congrArg (fun f : OctreeCoord 1 ↦ (f 1).val) h
    simp [c, cTop] at h1
  have hx : x ∈ (B1.subcube 1 c).toSet := fun d ↦ by
    simp only [B1, Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin,
      canonCube_side, PiLp.zero_apply, zero_add]
    fin_cases d <;> norm_num [x, c] <;> constructor <;> linarith
  have hdist : l * Real.sqrt 17 / 4 < dist x cs := by
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.dist_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_three]
    simp [x, cs, Real.dist_eq]
    nlinarith [sq_pos_of_pos hl]
  exact ⟨hne, hx, hdist⟩

/-- Section 3 (`\label{sec:Proof}`, Case (iii), line 563) counterexample:
for edge-sharing boxes `B₁ = [0, l]^3` and `B₂ = [l, 2l]^2 × [0, l]` (`l > 0`), the printed
sphere centered at `c_s = (l/2, l/4, l/4)` of radius `r_s = l * √(7/8)` both:
(1) fails to enclose the interior point `x = (l/40, 39l/40, 39l/40)` of the non-edge-sharing
level-`1` subcube `c = (0, 1, 1)` of `B₁^{(1)}`, and
(2) strictly penetrates the interior of the target cube `B₂` at `y = (101l/100, 101l/100, l/4)`,
violating the multipole outer-region separation condition. -/
theorem proof_case_iii_sphere_counterexample {l : ℝ} (hl : 0 < l) :
    let B : Cube3D := canonCube (2 * l) (by positivity)
    let c1 : OctreeCoord 1 := ![0, 0, 0]
    let c2 : OctreeCoord 1 := ![1, 1, 0]
    let B1 : Cube3D := B.subcube 1 c1
    let c : OctreeCoord 1 := ![0, 1, 1]
    let cs : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![l / 2, l / 4, l / 4]
    let rs : ℝ := l * Real.sqrt (7 / 8)
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![l / 40, 39 * l / 40, 39 * l / 40]
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![101 * l / 100, 101 * l / 100, l / 4]
    classify c1 c2 = .edge ∧
      ((c 0).val ≠ 1 ∨ (c 1).val ≠ 1) ∧
      x ∈ (B1.subcube 1 c).toSet ∧ rs < dist x cs ∧
      y ∈ (B.subcube 1 c2).toSet ∧ dist y cs < rs := by
  intro B c1 c2 B1 c cs rs x y
  have hcl : classify c1 c2 = .edge := by
    rw [classify_eq_edge_iff_existsUnique]
    refine ⟨2, ⟨rfl, fun d hd ↦ ?_⟩, fun d ⟨hd, _⟩ ↦ ?_⟩
    · fin_cases d <;> simp_all [c1, c2, coordAbsDiff_def]
    · fin_cases d <;> simp_all [c1, c2]
  have hc_sub : (c 0).val ≠ 1 ∨ (c 1).val ≠ 1 := by left; simp [c]
  have hx : x ∈ (B1.subcube 1 c).toSet := fun d ↦ by
    simp only [B1, B, c1, Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin,
      canonCube_side, PiLp.zero_apply, zero_add]
    have hside : 2 * l / 2 ^ 1 / 2 ^ 1 = l / 2 := by ring
    rw [hside]
    fin_cases d <;> norm_num [x, c] <;> constructor <;> linarith
  have hy : y ∈ (B.subcube 1 c2).toSet := fun d ↦ by
    simp only [B, c2, Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin,
      canonCube_side, PiLp.zero_apply, zero_add]
    have hside : 2 * l / 2 ^ 1 = l := by ring
    rw [hside]
    fin_cases d <;> norm_num [y, c2] <;> constructor <;> linarith
  have hdist_x : rs < dist x cs := by
    dsimp only [rs]
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.dist_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_three]
    simp [x, cs, Real.dist_eq]
    nlinarith [sq_pos_of_pos hl]
  have hdist_y : dist y cs < rs := by
    dsimp only [rs]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.dist_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_three]
    simp [y, cs, Real.dist_eq]
    nlinarith [sq_pos_of_pos hl]
  exact ⟨hcl, hc_sub, hx, hdist_x, hy, hdist_y⟩

private lemma sum_Icc_eight_pow (κ : ℕ) :
    ∑ k ∈ Finset.Icc 1 κ, (8 : ℝ) ^ k = (8 / 7 : ℝ) * ((8 : ℝ) ^ κ - 1) := by
  induction κ with
  | zero => simp
  | succ κ ih =>
    rcases Nat.eq_zero_or_pos κ with rfl | hpos
    · norm_num
    · have hIcc : Finset.Icc 1 (κ + 1) = insert (κ + 1) (Finset.Icc 1 κ) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]
      ring

/-- Section 3 (`\label{sec:Proof}`, Case (iv), lines 657–661) counterexample:
with `ε_k = 2^k * ε₁` (`ε₁ = ε_k / 2^k`), the geometric sum `∑_{k=1}^κ 4^k ε_k` equals
`(8/7)(8^κ - 1) ε₁` rather than `(4/7)(8^κ - 1) ε₁`; it strictly exceeds `8^κ ε₁` for `κ ≥ 2`
and `ε₁ > 0`, and with `ε₁ = ε / 8^κ` (`ε > 0`) it fails `< ε` for all `κ ≥ 1` (and strictly
exceeds `ε` for `κ ≥ 2`). -/
theorem proof_case_iv_eps_sum_counterexample :
    (∀ (κ : ℕ) (ε₁ : ℝ),
      ∑ k ∈ Finset.Icc 1 κ, (4 : ℝ) ^ k * (2 ^ k * ε₁) =
        (8 / 7 : ℝ) * ((8 : ℝ) ^ κ - 1) * ε₁) ∧
    (∀ {κ : ℕ}, 2 ≤ κ → ∀ {ε₁ : ℝ}, 0 < ε₁ →
      (8 : ℝ) ^ κ * ε₁ < ∑ k ∈ Finset.Icc 1 κ, (4 : ℝ) ^ k * (2 ^ k * ε₁)) ∧
    (∀ {κ : ℕ}, 1 ≤ κ → ∀ {ε : ℝ}, 0 < ε →
      ε ≤ ∑ k ∈ Finset.Icc 1 κ, (4 : ℝ) ^ k * (2 ^ k * (ε / (8 : ℝ) ^ κ))) := by
  have hsum_eq : ∀ (κ : ℕ) (ε₁ : ℝ),
      ∑ k ∈ Finset.Icc 1 κ, (4 : ℝ) ^ k * (2 ^ k * ε₁) =
        (8 / 7 : ℝ) * ((8 : ℝ) ^ κ - 1) * ε₁ := by
    intro κ ε₁
    have hterm : ∀ k : ℕ, (4 : ℝ) ^ k * (2 ^ k * ε₁) = (8 : ℝ) ^ k * ε₁ := fun k ↦ by
      rw [← mul_assoc, ← mul_pow]; norm_num
    simp_rw [hterm, ← Finset.sum_mul, sum_Icc_eight_pow]
  refine ⟨hsum_eq, ?_, ?_⟩
  · intro κ hκ ε₁ hε₁
    rw [hsum_eq]
    have h8 : (64 : ℝ) ≤ (8 : ℝ) ^ κ := by
      have : (8 : ℝ) ^ 2 ≤ (8 : ℝ) ^ κ :=
        pow_le_pow_right₀ (by norm_num) hκ
      linarith
    have hnum : (8 : ℝ) ^ κ < (8 / 7 : ℝ) * ((8 : ℝ) ^ κ - 1) := by linarith
    exact mul_lt_mul_of_pos_right hnum hε₁
  · intro κ hκ ε hε
    rw [hsum_eq]
    have h8 : (8 : ℝ) ≤ (8 : ℝ) ^ κ := by
      have : (8 : ℝ) ^ 1 ≤ (8 : ℝ) ^ κ :=
        pow_le_pow_right₀ (by norm_num) hκ
      linarith
    have h8pos : (0 : ℝ) < (8 : ℝ) ^ κ := by positivity
    have hnum : (8 : ℝ) ^ κ ≤ (8 / 7 : ℝ) * ((8 : ℝ) ^ κ - 1) := by linarith
    calc ε = (8 : ℝ) ^ κ * (ε / (8 : ℝ) ^ κ) := (mul_div_cancel₀ ε h8pos.ne').symm
      _ ≤ (8 / 7 : ℝ) * ((8 : ℝ) ^ κ - 1) * (ε / (8 : ℝ) ^ κ) :=
          mul_le_mul_of_nonneg_right hnum (div_nonneg hε.le h8pos.le)

end Section1And3Errata

end Papers.arxiv_2307_16303
