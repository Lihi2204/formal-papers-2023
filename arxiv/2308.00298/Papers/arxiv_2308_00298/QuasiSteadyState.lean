module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunjoong Kim, Yoichiro Mori, Joshua B
   Plotkin, "Finite population effects on optimal communication for social foragers",
   arXiv:2308.00298 (v1), https://arxiv.org/abs/2308.00298. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2308_00298.FiniteModel
public import Papers.arxiv_2308_00298.InfiniteModel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quasi-Steady States, Boundary Layer, and Optimal Recruitment

Formalization of Section 4 (`\label{sect4}`, equations `(571)`–`(860)`) of Kim, Mori, and Plotkin
(`arXiv:2308.00298v1`), analyzing the finite-population stationary distribution at full recruitment
`ρ = 1` and the resulting boundary layer that produces an intermediate optimal recruitment rate
`ρ* < 1`.

## Main declarations

- Mean escape times and QSS stationary distribution approximation (`\label{sect4.1}`,
  `(571)`–`(592)`): `escapeBase`, `escapeProb`, `meanEscapeTime`, `escapeBase_supportSteadyState`,
  `escapeBase_single`, `meanEscapeTime_single`, `qssApproxDist`, `tendsto_qssApproxDist_strict`,
  `tendsto_qssApproxDist_tie`.
- Simplex minimax bound (`\label{alphabeta}`, `(708)`–`(765)`): `simplexBaseG`, `simplexMaxG`,
  `alphaStar`, `betaStar`, `continuousOn_simplexBaseG`, `strictAntiOn_baseG`,
  `isCompact_probSimplex`, `lemma_alphabeta`.
- Edge-state concentration at `ρ = 1` (`\label{p:piB}`, `(640)`–`(800)`): `bulkMass`, `edgeMass`,
  `bulkMass_add_edgeMass`, `bulkEdgeColSum_le`, `bulkBulkColSum_le`, `prop_piB`,
  `tendsto_bulkMass_one`, `tendsto_edgeMass_one`.
- Boundary-layer reward gap and intermediate optimal recruitment (`\label{sect4.3}`,
  `(805)`–`(860)`): `edgeStateReward_le`, `finiteRewardRate_one_le`,
  `eventually_finiteRewardRate_one_lt_infLimit`, `boundary_layer_gap`,
  `exists_lt_one_maximizer_of_exists_gt`, `eventually_exists_intermediate_optimal_recruitment`.

## Source correspondence

- `ex_article_final.tex` (`arXiv:2308.00298v1`):
  - Section 4.1, Eqs. `(571)`–`(592)`.
  - Section 4.2, Eqs. `\label{ABE}`–`\label{ABBest}`, Lemma `\label{alphabeta}`, and Proposition
    `\label{p:piB}`.
  - Section 4.3, Eqs. `\label{winfty}`–`\label{gap}` and `(858)`–`(860)`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2308_00298

open Filter Topology

public section

noncomputable section

/-! ### 1. Mean escape time and QSS stationary distribution approximation -/

section EscapeTime

/-- Single-step all-failure escape base `ψ(u) = ∏_i (1 - φ_i(u_i))^{u_i}` (`(571)`), adopting the
standard convention `0 ^ (0 : ℝ) = 1` when `u_i = 0`. -/
def escapeBase {m : ℕ} (K : Fin m → ℝ) (u : Fin m → ℝ) : ℝ :=
  ∏ i, (1 - foragingProb (K i) (u i)) ^ u i

/-- Definitional unfolding of `escapeBase`. -/
theorem escapeBase_def {m : ℕ} (K : Fin m → ℝ) (u : Fin m → ℝ) :
    escapeBase K u = ∏ i, (1 - foragingProb (K i) (u i)) ^ u i := by
  unfold escapeBase; rfl

/-- Escape probability `P_esc(ξ u) = ψ(u)^ξ` from a quasi-steady state `x = ξ u` (`(571)`). -/
def escapeProb {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (u : Fin m → ℝ) : ℝ :=
  escapeBase K u ^ ξ

/-- Definitional unfolding of `escapeProb`. -/
theorem escapeProb_def {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (u : Fin m → ℝ) :
    escapeProb K ξ u = escapeBase K u ^ ξ := by
  unfold escapeProb; rfl

/-- Mean escape time `τ_esc(ξ u) = P_esc(ξ u)⁻¹` from a quasi-steady state `x = ξ u` (`(575)`). -/
def meanEscapeTime {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (u : Fin m → ℝ) : ℝ :=
  (escapeProb K ξ u)⁻¹

/-- Definitional unfolding of `meanEscapeTime`. -/
theorem meanEscapeTime_def {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (u : Fin m → ℝ) :
    meanEscapeTime K ξ u = (escapeProb K ξ u)⁻¹ := by
  unfold meanEscapeTime; rfl

private lemma rpow_sum_of_pos {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 < a) (f : ι → ℝ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.sum_insert hb, Finset.prod_insert hb, Real.rpow_add ha, ih]

/-- Evaluation of `escapeBase` at any support-restricted steady state `supportSteadyState K I`:
`ψ(u_I) = (1 + ∑_{i ∈ I} K_i)⁻¹`. -/
theorem escapeBase_supportSteadyState {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {I : Finset (Fin m)} (hI : I.Nonempty) :
    escapeBase K (supportSteadyState K I) = (1 + ∑ i ∈ I, K i)⁻¹ := by
  have hS : 0 < ∑ j ∈ I, K j := Finset.sum_pos (fun i _ ↦ hK i) hI
  have h1S : 0 < 1 + ∑ j ∈ I, K j := by linarith
  rw [escapeBase_def]
  have hterm : ∀ i : Fin m,
      (1 - foragingProb (K i) (supportSteadyState K I i)) ^ supportSteadyState K I i =
        if i ∈ I then ((1 + ∑ j ∈ I, K j)⁻¹) ^ (K i / ∑ j ∈ I, K j) else 1 := by
    intro i
    rw [supportSteadyState_apply, foragingProb_def]
    split_ifs with hi
    · have hbase : 1 - K i / (K i + K i / ∑ j ∈ I, K j) = (1 + ∑ j ∈ I, K j)⁻¹ := by
        have hpos : 0 < K i / ∑ j ∈ I, K j := div_pos (hK i) hS
        have hden : K i + K i / ∑ j ∈ I, K j ≠ 0 := by linarith [hK i]
        field_simp [(hK i).ne', hS.ne', h1S.ne', hden]
        ring
      rw [hbase]
    · simp
  simp_rw [hterm]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← rpow_sum_of_pos I (inv_pos.mpr h1S), ← Finset.sum_div, div_self hS.ne', Real.rpow_one]

/-- Specialization of `escapeBase_supportSteadyState` to corner states `Pi.single i 1`. -/
theorem escapeBase_single {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) (i : Fin m) :
    escapeBase K (Pi.single i 1) = (1 + K i)⁻¹ := by
  have hsingle : (Pi.single i (1 : ℝ) : Fin m → ℝ) = supportSteadyState K {i} := by
    ext j
    rw [supportSteadyState_apply]
    rcases eq_or_ne j i with rfl | hj
    · simp [(hK j).ne']
    · simp [hj]
  rw [hsingle, escapeBase_supportSteadyState hK (Finset.singleton_nonempty i),
    Finset.sum_singleton]

/-- Mean escape time from the corner state `Pi.single i 1` equals `(1 + K i)^ξ`. -/
theorem meanEscapeTime_single {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) (ξ : ℕ) (i : Fin m) :
    meanEscapeTime K ξ (Pi.single i 1) = (1 + K i) ^ ξ := by
  rw [meanEscapeTime_def, escapeProb_def, escapeBase_single hK i, inv_pow, inv_inv]

/-- Escape-time approximation `π_approx(e_i, ξ)` (`(580)`) to the stationary distribution over the
corner quasi-steady states `e_i = Pi.single i 1`. -/
def qssApproxDist {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (i : Fin m) : ℝ :=
  meanEscapeTime K ξ (Pi.single i 1) / ∑ j : Fin m, meanEscapeTime K ξ (Pi.single j 1)

/-- Definitional unfolding of `qssApproxDist`. -/
theorem qssApproxDist_def {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (i : Fin m) :
    qssApproxDist K ξ i =
      meanEscapeTime K ξ (Pi.single i 1) / ∑ j : Fin m, meanEscapeTime K ξ (Pi.single j 1) := by
  unfold qssApproxDist; rfl

private lemma tendsto_sum_finset_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Concentration limit `(584)` of the QSS escape-time approximation when resource abundances are
strictly ordered (`K 0 > K 1 > ⋯ > K (m - 1) > 0`). -/
theorem tendsto_qssApproxDist_strict {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    (hanti : StrictAnti K) (i : Fin m) :
    Tendsto (fun ξ ↦ qssApproxDist K ξ i) atTop (nhds (if i = ⟨0, hm⟩ then 1 else 0)) := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hbase_pos : 0 < 1 + K i₀ := by linarith [hK i₀]
  have hrew : ∀ ξ : ℕ, qssApproxDist K ξ i =
      ((1 + K i) / (1 + K i₀)) ^ ξ / ∑ j : Fin m, ((1 + K j) / (1 + K i₀)) ^ ξ := by
    intro ξ
    rw [qssApproxDist_def]
    simp_rw [meanEscapeTime_single hK ξ, div_pow, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ (pow_ne_zero ξ hbase_pos.ne')]
  simp_rw [hrew]
  have hterm_lim : ∀ j : Fin m,
      Tendsto (fun ξ : ℕ ↦ ((1 + K j) / (1 + K i₀)) ^ ξ) atTop
        (nhds (if j = i₀ then 1 else 0)) := by
    intro j
    by_cases hj : j = i₀
    · simp [hj, hbase_pos.ne']
    · simp only [hj, ↓reduceIte]
      have hlt_idx : i₀ < j := lt_of_le_of_ne (Nat.zero_le j.1) (Ne.symm hj)
      have hratio_nn : 0 ≤ (1 + K j) / (1 + K i₀) :=
        div_nonneg (by linarith [hK j]) hbase_pos.le
      have hratio_lt : (1 + K j) / (1 + K i₀) < 1 := by
        rw [div_lt_one hbase_pos]
        linarith [hanti hlt_idx]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
  have hden_lim : Tendsto (fun ξ : ℕ ↦ ∑ j : Fin m, ((1 + K j) / (1 + K i₀)) ^ ξ)
      atTop (nhds 1) := by
    have h1 := tendsto_sum_finset_atTop Finset.univ
      (fun j (ξ : ℕ) ↦ ((1 + K j) / (1 + K i₀)) ^ ξ)
      (fun j ↦ if j = i₀ then (1 : ℝ) else 0) (fun j _ ↦ hterm_lim j)
    simpa using h1
  convert (hterm_lim i).div hden_lim one_ne_zero using 1
  simp [i₀]

/-- Tied-maximum limit `(589)` of the QSS escape-time approximation when the first `m'` sites
share the maximal resource abundance `K 0 = ⋯ = K (m' - 1) > K j` (`j ≥ m'`). -/
theorem tendsto_qssApproxDist_tie {m m' : ℕ} (hm'1 : 1 ≤ m') (hm'm : m' ≤ m) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i)
    (htie : ∀ i : Fin m, i.1 < m' → K i = K ⟨0, Nat.lt_of_lt_of_le hm'1 hm'm⟩)
    (hlt : ∀ i : Fin m, m' ≤ i.1 → K i < K ⟨0, Nat.lt_of_lt_of_le hm'1 hm'm⟩) (i : Fin m) :
    Tendsto (fun ξ ↦ qssApproxDist K ξ i) atTop
      (nhds (if i.1 < m' then 1 / (m' : ℝ) else 0)) := by
  let i₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le hm'1 hm'm⟩
  have hbase_pos : 0 < 1 + K i₀ := by linarith [hK i₀]
  have hm'_ne : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∀ ξ : ℕ, qssApproxDist K ξ i =
      ((1 + K i) / (1 + K i₀)) ^ ξ / ∑ j : Fin m, ((1 + K j) / (1 + K i₀)) ^ ξ := by
    intro ξ
    rw [qssApproxDist_def]
    simp_rw [meanEscapeTime_single hK ξ, div_pow, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ (pow_ne_zero ξ hbase_pos.ne')]
  simp_rw [hrew]
  have hterm_lim : ∀ j : Fin m,
      Tendsto (fun ξ : ℕ ↦ ((1 + K j) / (1 + K i₀)) ^ ξ) atTop
        (nhds (if j.1 < m' then 1 else 0)) := by
    intro j
    by_cases hj : j.1 < m'
    · have hKj : K j = K i₀ := htie j hj
      simp [hj, hKj, hbase_pos.ne']
    · simp only [hj, ↓reduceIte]
      have hratio_nn : 0 ≤ (1 + K j) / (1 + K i₀) :=
        div_nonneg (by linarith [hK j]) hbase_pos.le
      have hratio_lt : (1 + K j) / (1 + K i₀) < 1 := by
        rw [div_lt_one hbase_pos]
        linarith [hlt j (Nat.not_lt.mp hj)]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
  have hcard : (Finset.univ.filter (fun j : Fin m ↦ j.1 < m')).card = m' := by
    conv_rhs => rw [← Fintype.card_fin m']
    refine Finset.card_bij (fun (j : Fin m) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m'))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro k _
      exact ⟨⟨k.1, lt_of_lt_of_le k.2 hm'm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, by ext; rfl⟩
  have hden_lim : Tendsto (fun ξ : ℕ ↦ ∑ j : Fin m, ((1 + K j) / (1 + K i₀)) ^ ξ)
      atTop (nhds (m' : ℝ)) := by
    have h1 := tendsto_sum_finset_atTop Finset.univ
      (fun j (ξ : ℕ) ↦ ((1 + K j) / (1 + K i₀)) ^ ξ)
      (fun j ↦ if j.1 < m' then (1 : ℝ) else 0) (fun j _ ↦ hterm_lim j)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h1
    exact h1
  convert (hterm_lim i).div hden_lim hm'_ne using 1
  by_cases hi : i.1 < m'
  · simp [hi]
  · simp [hi]

end EscapeTime

/-! ### 2. Simplex minimax bound: Lemma `\ref{alphabeta}` -/

section AlphaBeta

/-- Coordinate function `G_i(u) = (u_i / (u_i + K_i))^{u_i}` (`(708)`) on the simplex. -/
def simplexBaseG {m : ℕ} (K : Fin m → ℝ) (u : Fin m → ℝ) (i : Fin m) : ℝ :=
  (u i / (u i + K i)) ^ u i

/-- Definitional unfolding of `simplexBaseG`. -/
theorem simplexBaseG_def {m : ℕ} (K : Fin m → ℝ) (u : Fin m → ℝ) (i : Fin m) :
    simplexBaseG K u i = (u i / (u i + K i)) ^ u i := by
  unfold simplexBaseG; rfl

@[simp]
lemma simplexBaseG_apply {m : ℕ} (K : Fin m → ℝ) (u : Fin m → ℝ) (i : Fin m) :
    simplexBaseG K u i = (u i / (u i + K i)) ^ u i := by
  unfold simplexBaseG; rfl

/-- Pointwise maximum `G_max(u) = max_{1 ≤ i ≤ m} G_i(u)` (`(731)`). -/
def simplexMaxG {m : ℕ} (K : Fin m → ℝ) (hm : 0 < m) (u : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) (simplexBaseG K u)

/-- Definitional unfolding of `simplexMaxG`. -/
theorem simplexMaxG_def {m : ℕ} (K : Fin m → ℝ) (hm : 0 < m) (u : Fin m → ℝ) :
    simplexMaxG K hm u =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (simplexBaseG K u) := by
  unfold simplexMaxG; rfl

/-- Constant `α_* = (1 + min_i K_i)⁻¹` (`\eqref{alphastar}`). -/
def alphaStar {m : ℕ} (K : Fin m → ℝ) (hm : 0 < m) : ℝ :=
  (1 + Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) K)⁻¹

/-- Definitional unfolding of `alphaStar`. -/
theorem alphaStar_def {m : ℕ} (K : Fin m → ℝ) (hm : 0 < m) :
    alphaStar K hm =
      (1 + Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) K)⁻¹ := by
  unfold alphaStar; rfl

/-- Minimax simplex constant `β_* = inf_{u ∈ Σ} max_{1 ≤ i ≤ m} G_i(u)` (`\eqref{alphabeta}`). -/
def betaStar {m : ℕ} (K : Fin m → ℝ) (hm : 0 < m) : ℝ :=
  sInf (simplexMaxG K hm '' probSimplex m)

/-- Definitional unfolding of `betaStar`. -/
theorem betaStar_def {m : ℕ} (K : Fin m → ℝ) (hm : 0 < m) :
    betaStar K hm = sInf (simplexMaxG K hm '' probSimplex m) := by
  unfold betaStar; rfl

private lemma continuousOn_baseG {K : ℝ} (hK : 0 < K) :
    ContinuousOn (fun t : ℝ ↦ (t / (t + K)) ^ t) (Set.Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
  · have hlog1 : Tendsto (fun s : ℝ ↦ s * Real.log s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := Real.continuous_mul_log.tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
    have hlog2 : Tendsto (fun s : ℝ ↦ s * Real.log (s + K))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hadd : ContinuousAt (fun s : ℝ ↦ s + K) 0 := continuousAt_id.add continuousAt_const
      have hlog : ContinuousAt (fun s : ℝ ↦ Real.log (s + K)) 0 :=
        (Real.continuousAt_log (by linarith : (0 : ℝ) + K ≠ 0)).comp (g := Real.log)
          (f := fun s : ℝ ↦ s + K) hadd
      have hcont : ContinuousAt (fun s : ℝ ↦ s * Real.log (s + K)) 0 := continuousAt_id.mul hlog
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hsub0 : Tendsto (fun s : ℝ ↦ s * Real.log s - s * Real.log (s + K))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hlog1.sub hlog2
    have hexp : Tendsto (fun s : ℝ ↦ (s / (s + K)) ^ s)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 : Tendsto (fun s : ℝ ↦ Real.exp (s * Real.log s - s * Real.log (s + K)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        rw [← Real.exp_zero]
        exact (Real.continuous_exp.tendsto 0).comp hsub0
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_pos : 0 < s := Set.mem_Ioi.mp hs
      have hquot_pos : 0 < s / (s + K) := div_pos hs_pos (by linarith)
      rw [Real.rpow_def_of_pos hquot_pos, Real.log_div hs_pos.ne' (by linarith)]
      congr 1
      ring
    unfold ContinuousWithinAt
    rw [Metric.tendsto_nhdsWithin_nhds] at hexp ⊢
    intro ε hε
    obtain ⟨δ, hδ_pos, hball⟩ := hexp ε hε
    refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
    · simpa using hε
    · simpa using hball hs_pos hdist
  · have hquot_pos : 0 < t / (t + K) := div_pos ht_pos (by linarith)
    have hden : (fun s : ℝ ↦ s + K) t ≠ 0 := by dsimp; linarith
    have hcont : ContinuousAt (fun s : ℝ ↦ (s / (s + K)) ^ s) t :=
      (continuousAt_id.div (continuous_id.add continuous_const).continuousAt hden).rpow
        continuousAt_id (Or.inl hquot_pos.ne')
    exact hcont.continuousWithinAt

/-- Continuity of `u ↦ simplexBaseG K u i` on `probSimplex m` (including the boundary `u i = 0`). -/
theorem continuousOn_simplexBaseG {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) (i : Fin m) :
    ContinuousOn (fun u ↦ simplexBaseG K u i) (probSimplex m) :=
  (continuousOn_baseG (hK i)).comp (continuous_apply i).continuousOn
    (fun _ hu ↦ (mem_probSimplex_iff.mp hu).1 i)

private lemma continuousOn_simplexMaxG {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) :
    ContinuousOn (simplexMaxG K hm) (probSimplex m) := by
  classical
  have hfin : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
      ContinuousOn (fun u ↦ s.sup' hs (simplexBaseG K u)) (probSimplex m) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a t ha ih =>
      intro _
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using continuousOn_simplexBaseG hK a
      · have hrew : (fun u ↦ (insert a t).sup' ⟨a, Finset.mem_insert_self a t⟩
            (simplexBaseG K u)) =
            fun u ↦ max (simplexBaseG K u a) (t.sup' ht (simplexBaseG K u)) := by
          ext u; exact Finset.sup'_insert ht (simplexBaseG K u)
        rw [hrew]
        exact (continuousOn_simplexBaseG hK a).sup (ih ht)
  exact hfin Finset.univ (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))

/-- Strict antitonicity `(736)` of `t ↦ (t / (t + K)) ^ t` on `[0, 1]` for `K > 0`. -/
theorem strictAntiOn_baseG {K : ℝ} (hK : 0 < K) :
    StrictAntiOn (fun t : ℝ ↦ (t / (t + K)) ^ t) (Set.Icc 0 1) := by
  let h : ℝ → ℝ := fun t ↦ t * Real.log t - t * Real.log (t + K)
  have hderiv_h : ∀ {t : ℝ}, 0 < t →
      HasDerivAt h (Real.log t + 1 - (1 * Real.log (t + K) + t * (t + K)⁻¹)) t := by
    intro t ht_pos
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t :=
      Real.hasDerivAt_mul_log ht_pos.ne'
    have hadd : HasDerivAt (fun s : ℝ ↦ s + K) 1 t := (hasDerivAt_id t).add_const K
    have hlog_add : HasDerivAt (fun s : ℝ ↦ Real.log (s + K)) (t + K)⁻¹ t := by
      rw [← mul_one (t + K)⁻¹]
      exact (Real.hasDerivAt_log (by linarith : t + K ≠ 0)).comp t hadd
    exact h1.sub ((hasDerivAt_id t).mul hlog_add)
  have hh_anti : StrictAntiOn h (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · intro t ht
      exact (hderiv_h (Set.mem_Ioi.mp ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      rw [(hderiv_h ht_pos).deriv]
      have hy_pos : 0 < t / (t + K) := div_pos ht_pos (by linarith)
      have hy_lt : t / (t + K) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hlog_lt := Real.log_lt_sub_one_of_pos hy_pos hy_lt.ne
      rw [Real.log_div ht_pos.ne' (by linarith)] at hlog_lt
      have hsub : t / (t + K) - 1 = t * (t + K)⁻¹ - 1 := by ring
      linarith
  intro a ha b hb hab
  dsimp only
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · have hb_pos : 0 < b := hab
    have hquot_pos : 0 < b / (b + K) := div_pos hb_pos (by linarith)
    have hquot_lt : b / (b + K) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hlog_neg : Real.log (b / (b + K)) < 0 := Real.log_neg hquot_pos hquot_lt
    simp only [zero_div, Real.rpow_zero]
    rw [Real.rpow_def_of_pos hquot_pos, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos hlog_neg hb_pos
  · have hb_pos : 0 < b := lt_trans ha_pos hab
    have hqa : 0 < a / (a + K) := div_pos ha_pos (by linarith)
    have hqb : 0 < b / (b + K) := div_pos hb_pos (by linarith)
    rw [Real.rpow_def_of_pos hqa, Real.rpow_def_of_pos hqb, Real.exp_lt_exp]
    have hfa : Real.log (a / (a + K)) * a = h a := by
      dsimp [h]; rw [Real.log_div ha_pos.ne' (by linarith)]; ring
    have hfb : Real.log (b / (b + K)) * b = h b := by
      dsimp [h]; rw [Real.log_div hb_pos.ne' (by linarith)]; ring
    rw [hfa, hfb]
    exact hh_anti ha_pos hb_pos hab

/-- Compactness of the standard probability simplex `probSimplex m`. -/
theorem isCompact_probSimplex (m : ℕ) : IsCompact (probSimplex m) :=
  isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous

private lemma probSimplex_nonempty {m : ℕ} (hm : 0 < m) : (probSimplex m).Nonempty := by
  refine ⟨Pi.single ⟨0, hm⟩ 1, mem_probSimplex_iff.mpr ⟨fun j ↦ ?_, by simp⟩⟩
  rcases eq_or_ne j ⟨0, hm⟩ with rfl | hj <;> simp [*]

private lemma alphaStar_pos {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) :
    0 < alphaStar K hm := by
  let huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  have hmin : 0 < Finset.univ.inf' huniv K :=
    (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hK i
  rw [alphaStar_def]
  exact inv_pos.mpr (by linarith)

private lemma alphaStar_lt_one {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) :
    alphaStar K hm < 1 := by
  let huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  have hmin : 0 < Finset.univ.inf' huniv K :=
    (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hK i
  rw [alphaStar_def]
  exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma inv_one_add_le_alphaStar {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    (i : Fin m) :
    (1 + K i)⁻¹ ≤ alphaStar K hm := by
  let huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  have hmin_pos : 0 < Finset.univ.inf' huniv K :=
    (Finset.lt_inf'_iff huniv).mpr fun j _ ↦ hK j
  have hle : Finset.univ.inf' huniv K ≤ K i := Finset.inf'_le K (Finset.mem_univ i)
  rw [alphaStar_def]
  exact inv_anti₀ (by linarith) (by linarith)

private lemma simplexBaseG_nonneg {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {u : Fin m → ℝ} (hu : u ∈ probSimplex m) (i : Fin m) :
    0 ≤ simplexBaseG K u i := by
  have hui := (mem_probSimplex_iff.mp hu).1 i
  rw [simplexBaseG_apply]
  exact Real.rpow_nonneg (div_nonneg hui (by linarith [hK i])) _

private lemma simplexBaseG_le_one {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {u : Fin m → ℝ} (hu : u ∈ probSimplex m) (i : Fin m) :
    simplexBaseG K u i ≤ 1 := by
  have hui := (mem_probSimplex_iff.mp hu).1 i
  rw [simplexBaseG_apply]
  refine Real.rpow_le_one (div_nonneg hui (by linarith [hK i])) ?_ hui
  rw [div_le_one (by linarith [hK i])]
  linarith [hK i]

private lemma simplexMaxG_nonneg {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {u : Fin m → ℝ} (hu : u ∈ probSimplex m) :
    0 ≤ simplexMaxG K hm u := by
  rw [simplexMaxG_def]
  exact le_trans (simplexBaseG_nonneg hK hu ⟨0, hm⟩) (Finset.le_sup' _ (Finset.mem_univ _))

private lemma simplexMaxG_le_one {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {u : Fin m → ℝ} (hu : u ∈ probSimplex m) :
    simplexMaxG K hm u ≤ 1 := by
  rw [simplexMaxG_def, Finset.sup'_le_iff]
  intro i _
  exact simplexBaseG_le_one hK hu i

/-- Lemma `\ref{alphabeta}` (`(724)`): on the closed `(m - 1)`-simplex (`m ≥ 2`),
`0 < α_* < β_* ≤ 1`. -/
theorem lemma_alphabeta {m : ℕ} (hm2 : 2 ≤ m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) :
    0 < alphaStar K (by omega) ∧ alphaStar K (by omega) < betaStar K (by omega) ∧
      betaStar K (by omega) ≤ 1 := by
  have hm : 0 < m := by omega
  let huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  have hbdd : BddBelow (simplexMaxG K hm '' probSimplex m) :=
    ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact simplexMaxG_nonneg hm hK hu⟩
  have hpt_gt : ∀ u ∈ probSimplex m, alphaStar K hm < simplexMaxG K hm u := by
    intro u hu
    by_cases hbd : ∃ i : Fin m, u i = 0
    · obtain ⟨i, hi⟩ := hbd
      have hgi : simplexBaseG K u i = 1 := by simp [hi]
      have hle : 1 ≤ simplexMaxG K hm u := by
        rw [simplexMaxG_def, ← hgi]
        exact Finset.le_sup' (simplexBaseG K u) (Finset.mem_univ i)
      exact lt_of_lt_of_le (alphaStar_lt_one hm hK) hle
    · push Not at hbd
      obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' huniv K
      have hα_eq : alphaStar K hm = (1 + K imin)⁻¹ := by
        rw [alphaStar_def, himin]
      have _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm2
      obtain ⟨j, hj⟩ := exists_ne imin
      have hu_mem := mem_probSimplex_iff.mp hu
      have huj_pos : 0 < u j := lt_of_le_of_ne (hu_mem.1 j) (Ne.symm (hbd j))
      have hu_pair : u imin + u j ≤ 1 := by
        calc u imin + u j = ∑ k ∈ ({imin, j} : Finset (Fin m)), u k :=
              (Finset.sum_pair hj.symm).symm
          _ ≤ ∑ k : Fin m, u k :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hu_mem.1 k
          _ = 1 := hu_mem.2
      have huimin_lt : u imin < 1 := by linarith
      have hg_lt : (1 + K imin)⁻¹ < simplexBaseG K u imin := by
        have h1 : ((1 : ℝ) / (1 + K imin)) ^ (1 : ℝ) <
            (u imin / (u imin + K imin)) ^ u imin :=
          strictAntiOn_baseG (hK imin) ⟨hu_mem.1 imin, le_of_lt huimin_lt⟩
            ⟨zero_le_one, le_rfl⟩ huimin_lt
        simpa [simplexBaseG_apply] using h1
      calc alphaStar K hm = (1 + K imin)⁻¹ := hα_eq
        _ < simplexBaseG K u imin := hg_lt
        _ ≤ simplexMaxG K hm u := Finset.le_sup' (simplexBaseG K u) (Finset.mem_univ imin)
  obtain ⟨ustar, hustar_mem, hustar_min⟩ :=
    (isCompact_probSimplex m).exists_isMinOn (probSimplex_nonempty hm)
      (continuousOn_simplexMaxG hm hK)
  have hβ_eq : betaStar K hm = simplexMaxG K hm ustar := by
    rw [betaStar_def]
    refine le_antisymm (csInf_le hbdd ⟨ustar, hustar_mem, rfl⟩) ?_
    refine le_csInf ((probSimplex_nonempty hm).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hustar_min hu
  refine ⟨alphaStar_pos hm hK, ?_, ?_⟩
  · rw [hβ_eq]
    exact hpt_gt ustar hustar_mem
  · rw [hβ_eq]
    exact simplexMaxG_le_one hm hK hustar_mem

end AlphaBeta

/-! ### 3. Edge-state concentration at `ρ = 1`: Proposition `\ref{p:piB}` -/

section EdgeConcentration

/-- Total stationary probability mass `‖π_ℬ‖₁ = ∑_{x ∈ ℬ} π(x)` in the bulk. -/
def bulkMass {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (ρ : ℝ) : ℝ :=
  ∑ x : ForagingState m ξ with IsBulkState x, stationaryDist K ξ ρ x

/-- Definitional unfolding of `bulkMass`. -/
theorem bulkMass_def {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (ρ : ℝ) :
    bulkMass K ξ ρ = ∑ x : ForagingState m ξ with IsBulkState x, stationaryDist K ξ ρ x := by
  unfold bulkMass; rfl

/-- Total stationary probability mass `‖π_ℰ‖₁ = ∑_{x ∈ ℰ} π(x)` on the edge. -/
def edgeMass {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (ρ : ℝ) : ℝ :=
  ∑ x : ForagingState m ξ with IsEdgeState x, stationaryDist K ξ ρ x

/-- Definitional unfolding of `edgeMass`. -/
theorem edgeMass_def {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (ρ : ℝ) :
    edgeMass K ξ ρ = ∑ x : ForagingState m ξ with IsEdgeState x, stationaryDist K ξ ρ x := by
  unfold edgeMass; rfl

private lemma bulkMass_nonneg {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bulkMass K ξ ρ :=
  Finset.sum_nonneg fun x _ ↦ stationaryDist_nonneg hm hξ hK hρ x

private lemma edgeMass_nonneg {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ edgeMass K ξ ρ :=
  Finset.sum_nonneg fun x _ ↦ stationaryDist_nonneg hm hξ hK hρ x

/-- Bulk and edge stationary masses partition the total probability mass `1`. -/
theorem bulkMass_add_edgeMass {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    bulkMass K ξ ρ + edgeMass K ξ ρ = 1 := by
  rw [bulkMass_def, edgeMass_def]
  have hcongr : (Finset.univ.filter (fun x : ForagingState m ξ ↦ IsEdgeState x)) =
      Finset.univ.filter (fun x : ForagingState m ξ ↦ ¬ IsBulkState x) := by
    ext x
    simp
  rw [hcongr, Finset.sum_filter_add_sum_filter_not, sum_stationaryDist hm hξ hK hρ]

private lemma bulkMass_le_one {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    bulkMass K ξ ρ ≤ 1 := by
  linarith [bulkMass_add_edgeMass hm hξ hK hρ, edgeMass_nonneg hm hξ hK hρ]

private lemma edgeMass_le_one {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    edgeMass K ξ ρ ≤ 1 := by
  linarith [bulkMass_add_edgeMass hm hξ hK hρ, bulkMass_nonneg hm hξ hK hρ]

private lemma redistKernel_one_bulk_eq_zero_of_ne_zero {m ξ : ℕ} {y : Fin m → ℕ} (hy : y ≠ 0)
    {i₀ : Fin m} (hyi₀ : y i₀ = 0) {x : ForagingState m ξ} (hx : IsBulkState x) :
    redistKernel 1 ξ y x = 0 := by
  rw [redistKernel_def]
  split_ifs with hall
  · rw [multinomialProb_def]
    split_ifs with hsum
    · have hysum_ne : ∑ j, y j ≠ 0 := by
        intro h0
        apply hy
        ext j
        exact (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
      have hq0 : redistributionProb 1 m y i₀ = 0 := by
        simp [redistributionProb_def, hysum_ne, hyi₀]
      have hpos : 0 < x.1 i₀ - y i₀ := by
        have := (isBulkState_iff x).mp hx i₀
        omega
      have hprod0 : ∏ i, redistributionProb 1 m y i ^ (x.1 i - y i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hq0, zero_pow hpos.ne'])
      rw [hprod0, mul_zero]
    · rfl
  · rfl

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn := hf a (Finset.mem_insert_self a t)
    have ha_le := hfg a (Finset.mem_insert_self a t)
    have ht_nn : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ht_le : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha_le ht_le ht_nn (le_trans ha_nn ha_le)

private lemma successKernel_zero_le_alphaStar_pow {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ)
    {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) (x' : ForagingState m ξ) :
    successKernel K ξ x' 0 ≤ alphaStar K hm ^ ξ := by
  have hξ_pos : (0 : ℝ) < (ξ : ℝ) := Nat.cast_pos.mpr hξ
  rw [successKernel_zero]
  have hprod_le : ∏ i : Fin m, (1 - siteForagingProb (K i) (x'.1 i) ξ) ^ (x'.1 i) ≤
      ∏ i : Fin m, alphaStar K hm ^ (x'.1 i) := by
    refine prod_le_prod_of_nonneg Finset.univ _ _ ?_ ?_
    · intro i _
      exact (one_sub_siteForagingProb_pow_pos (hK i) (x'.1 i) hξ).le
    · intro i _
      have hxi_nn : (0 : ℝ) ≤ (x'.1 i : ℝ) / (ξ : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) hξ_pos.le
      refine pow_le_pow_left₀ ?_ ?_ (x'.1 i)
      · rw [one_sub_siteForagingProb_eq (hK i) (x'.1 i) hξ]
        exact div_nonneg hxi_nn (by linarith [hK i])
      · rw [one_sub_siteForagingProb_eq (hK i) (x'.1 i) hξ]
        have hle1 : (x'.1 i : ℝ) / (ξ : ℝ) ≤ 1 := by
          rw [div_le_one hξ_pos]
          exact_mod_cast x'.le_population i
        have hquot_le : ((x'.1 i : ℝ) / (ξ : ℝ)) / (K i + (x'.1 i : ℝ) / (ξ : ℝ)) ≤
            (1 + K i)⁻¹ := by
          rw [← one_div, div_le_div_iff₀ (by linarith [hK i]) (by linarith [hK i])]
          nlinarith [hK i]
        exact hquot_le.trans (inv_one_add_le_alphaStar hm hK i)
  calc ∏ i : Fin m, (1 - siteForagingProb (K i) (x'.1 i) ξ) ^ (x'.1 i)
      ≤ ∏ i : Fin m, alphaStar K hm ^ (x'.1 i) := hprod_le
    _ = alphaStar K hm ^ ∑ i : Fin m, x'.1 i := Finset.prod_pow_eq_pow_sum _ _ _
    _ = alphaStar K hm ^ ξ := by rw [x'.2]

/-- Column sum bound `\eqref{ABEest}` on `A_{ℬℰ}` at `ρ = 1`: from any edge state `x' ∈ ℰ`,
transitioning into the bulk `ℬ` requires all foragers to fail, so its probability is at most
`α_*^ξ`. -/
theorem bulkEdgeColSum_le {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {x' : ForagingState m ξ} (hx' : IsEdgeState x') :
    ∑ x : ForagingState m ξ with IsBulkState x, transitionMatrix K ξ 1 x x' ≤
      alphaStar K hm ^ ξ := by
  have hρ1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨i₀, hi₀⟩ := (isEdgeState_iff x').mp hx'
  simp only [transitionMatrix_apply]
  rw [Finset.sum_comm]
  let box := Fintype.piFinset (fun i ↦ Finset.Iic (x'.1 i))
  have h0_mem : (0 : Fin m → ℕ) ∈ box :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Iic.mpr (Nat.zero_le _)
  have hterm : ∀ y ∈ box,
      ∑ x : ForagingState m ξ with IsBulkState x,
        redistKernel 1 ξ y x * successKernel K ξ x' y =
      if y = 0 then
        (∑ x : ForagingState m ξ with IsBulkState x, redistKernel 1 ξ 0 x) *
          successKernel K ξ x' 0
      else 0 := by
    intro y hy
    rw [← Finset.sum_mul]
    split_ifs with hy0
    · subst hy0; rfl
    · have hyi₀ : y i₀ = 0 := Nat.eq_zero_of_le_zero
        (hi₀ ▸ Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hy i₀))
      have hzero : ∑ x : ForagingState m ξ with IsBulkState x, redistKernel 1 ξ y x = 0 :=
        Finset.sum_eq_zero fun x hx ↦
          redistKernel_one_bulk_eq_zero_of_ne_zero hy0 hyi₀ (Finset.mem_filter.mp hx).2
      rw [hzero, zero_mul]
  calc ∑ y ∈ box, ∑ x : ForagingState m ξ with IsBulkState x,
          redistKernel 1 ξ y x * successKernel K ξ x' y
      = ∑ y ∈ box, if y = 0 then
          (∑ x : ForagingState m ξ with IsBulkState x, redistKernel 1 ξ 0 x) *
            successKernel K ξ x' 0
        else 0 := Finset.sum_congr rfl hterm
    _ = (∑ x : ForagingState m ξ with IsBulkState x, redistKernel 1 ξ 0 x) *
          successKernel K ξ x' 0 := by simp [h0_mem]
    _ ≤ (∑ x : ForagingState m ξ, redistKernel 1 ξ 0 x) * successKernel K ξ x' 0 := by
        refine mul_le_mul_of_nonneg_right ?_ (successKernel_nonneg hK hξ x' 0)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ ↦ redistKernel_nonneg hm ξ hρ1 0 x
    _ = 1 * successKernel K ξ x' 0 := by rw [sum_redistKernel hm ξ 1 (by simp)]
    _ ≤ alphaStar K hm ^ ξ := by rw [one_mul]; exact successKernel_zero_le_alphaStar_pow hm hξ hK x'

private lemma prod_le_one_of_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ j ∈ s, f j ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a t)
    have ha1 := hf1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ j ∈ t, f j :=
      Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj)
    have ht1 : ∏ j ∈ t, f j ≤ 1 :=
      ih (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf1 j (Finset.mem_insert_of_mem hj))
    nlinarith

private lemma prod_le_elem_of_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) {i : ι} (hi : i ∈ s) :
    ∏ j ∈ s, f j ≤ f i := by
  classical
  rw [← Finset.mul_prod_erase s f hi]
  have hrest_nn : 0 ≤ ∏ j ∈ s.erase i, f j :=
    Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_of_mem_erase hj)
  have hrest_le : ∏ j ∈ s.erase i, f j ≤ 1 :=
    prod_le_one_of_mem_Icc (s.erase i) f (fun j hj ↦ hf0 j (Finset.mem_of_mem_erase hj))
      (fun j hj ↦ hf1 j (Finset.mem_of_mem_erase hj))
  nlinarith [hf0 i hi]

private lemma all_pos_successKernel_le {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {x' : ForagingState m ξ} (hx' : IsBulkState x') :
    ∑ y ∈ Fintype.piFinset (fun i ↦ Finset.Ioc 0 (x'.1 i)), successKernel K ξ x' y ≤
      1 - betaStar K hm ^ ξ := by
  have hξ_pos : (0 : ℝ) < (ξ : ℝ) := Nat.cast_pos.mpr hξ
  let huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  have hprod : ∑ y ∈ Fintype.piFinset (fun i ↦ Finset.Ioc 0 (x'.1 i)), successKernel K ξ x' y =
      ∏ i : Fin m, (1 - (1 - siteForagingProb (K i) (x'.1 i) ξ) ^ (x'.1 i)) := by
    simp only [successKernel_def]
    rw [← Finset.prod_univ_sum (fun i ↦ Finset.Ioc 0 (x'.1 i))
      (fun i k ↦ binomProb (x'.1 i) k (siteForagingProb (K i) (x'.1 i) ξ))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hiic : Finset.Iic (x'.1 i) = insert 0 (Finset.Ioc 0 (x'.1 i)) := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hsum1 := sum_binomProb (x'.1 i) (siteForagingProb (K i) (x'.1 i) ξ)
    rw [hiic, Finset.sum_insert (by simp), binomProb_zero] at hsum1
    linarith
  let u : Fin m → ℝ := fun i ↦ (x'.1 i : ℝ) / (ξ : ℝ)
  have hu_mem : u ∈ probSimplex m := by
    rw [mem_probSimplex_iff]
    refine ⟨fun i ↦ by positivity, ?_⟩
    dsimp [u]
    rw [← Finset.sum_div, ← Nat.cast_sum, x'.2, div_self hξ_pos.ne']
  have hbase_eq : ∀ i : Fin m,
      (1 - siteForagingProb (K i) (x'.1 i) ξ) ^ (x'.1 i) = simplexBaseG K u i ^ ξ := by
    intro i
    have hxi_pos : 0 < x'.1 i := (isBulkState_iff x').mp hx' i
    have hui_pos : 0 < u i := div_pos (Nat.cast_pos.mpr hxi_pos) hξ_pos
    have hquot_pos : 0 < u i / (u i + K i) := div_pos hui_pos (by linarith [hK i])
    rw [one_sub_siteForagingProb_eq (hK i) (x'.1 i) hξ, simplexBaseG_apply]
    have hcomm : K i + (x'.1 i : ℝ) / (ξ : ℝ) = u i + K i := by dsimp [u]; ring
    rw [hcomm, ← Real.rpow_natCast, ← Real.rpow_natCast]
    rw [← Real.rpow_mul hquot_pos.le]
    congr 1
    dsimp [u]
    field_simp [hξ_pos.ne']
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' huniv (simplexBaseG K u)
  have hmax_ge : betaStar K hm ≤ simplexMaxG K hm u := by
    rw [betaStar_def]
    refine csInf_le ?_ ⟨u, hu_mem, rfl⟩
    exact ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact simplexMaxG_nonneg hm hK hv⟩
  have hβ_nn : 0 ≤ betaStar K hm := le_trans (alphaStar_pos hm hK).le (by
    rw [betaStar_def]
    refine le_csInf ((probSimplex_nonempty hm).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' huniv K
    by_cases hbd : ∃ k : Fin m, v k = 0
    · obtain ⟨k, hk⟩ := hbd
      have h1 : 1 ≤ simplexMaxG K hm v := by
        rw [simplexMaxG_def, ← show simplexBaseG K v k = 1 by simp [hk]]
        exact Finset.le_sup' _ (Finset.mem_univ k)
      exact le_trans (alphaStar_lt_one hm hK).le h1
    · push Not at hbd
      have hvk_le : v j ≤ 1 := by
        rw [← (mem_probSimplex_iff.mp hv).2]
        exact Finset.single_le_sum (fun k _ ↦ (mem_probSimplex_iff.mp hv).1 k) (Finset.mem_univ j)
      have hgj : (1 + K j)⁻¹ ≤ simplexBaseG K v j := by
        have h1 := (strictAntiOn_baseG (hK j)).antitoneOn
          ⟨(mem_probSimplex_iff.mp hv).1 j, hvk_le⟩ ⟨zero_le_one, le_rfl⟩ hvk_le
        simpa [simplexBaseG_apply] using h1
      calc alphaStar K hm = (1 + K j)⁻¹ := by rw [alphaStar_def, hj]
        _ ≤ simplexBaseG K v j := hgj
        _ ≤ simplexMaxG K hm v := Finset.le_sup' _ (Finset.mem_univ j))
  rw [hprod]
  simp_rw [hbase_eq]
  have hfactor_le : ∏ i : Fin m, (1 - simplexBaseG K u i ^ ξ) ≤
      1 - simplexBaseG K u imax ^ ξ := by
    refine prod_le_elem_of_mem_Icc Finset.univ _
      (fun i _ ↦ ?_) (fun i _ ↦ ?_) (Finset.mem_univ imax)
    · have h1 := pow_le_one₀ (n := ξ) (simplexBaseG_nonneg hK hu_mem i)
        (simplexBaseG_le_one hK hu_mem i)
      linarith
    · have h0 := pow_nonneg (simplexBaseG_nonneg hK hu_mem i) ξ
      linarith
  have hpow_le : betaStar K hm ^ ξ ≤ simplexBaseG K u imax ^ ξ := by
    rw [← himax, ← simplexMaxG_def]
    exact pow_le_pow_left₀ hβ_nn hmax_ge ξ
  linarith

/-- Column sum bound `\eqref{ABBest}` on `A_{ℬℬ}` at `ρ = 1`: from any bulk state `x' ∈ ℬ`,
remaining in `ℬ` requires either every site to have at least one success or all foragers to fail,
yielding `∑_{x ∈ ℬ} A(x | x') ≤ 1 - β_*^ξ + α_*^ξ`. -/
theorem bulkBulkColSum_le {m ξ : ℕ} (hm2 : 2 ≤ m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {x' : ForagingState m ξ} (hx' : IsBulkState x') :
    ∑ x : ForagingState m ξ with IsBulkState x, transitionMatrix K ξ 1 x x' ≤
      1 - betaStar K (by omega) ^ ξ + alphaStar K (by omega) ^ ξ := by
  have hm : 0 < m := by omega
  have hρ1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  simp only [transitionMatrix_apply]
  rw [Finset.sum_comm]
  let box := Fintype.piFinset (fun i ↦ Finset.Iic (x'.1 i))
  let posBox := Fintype.piFinset (fun i ↦ Finset.Ioc 0 (x'.1 i))
  have h0_mem : (0 : Fin m → ℕ) ∈ box :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Iic.mpr (Nat.zero_le _)
  have h0_notMem : (0 : Fin m → ℕ) ∉ posBox := by
    intro h0
    have := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp h0 ⟨0, hm⟩)
    simp at this
  have hsub : posBox ⊆ box := by
    intro y hy
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr ?_
    exact (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hy i)).2
  have hterm : ∀ y ∈ box,
      ∑ x : ForagingState m ξ with IsBulkState x,
        redistKernel 1 ξ y x * successKernel K ξ x' y ≤
      if y ∈ insert 0 posBox then successKernel K ξ x' y else 0 := by
    intro y hy
    rw [← Finset.sum_mul]
    split_ifs with hy_ins
    · refine mul_le_of_le_one_left (successKernel_nonneg hK hξ x' y) ?_
      have hy_le : ∑ i, y i ≤ ξ := by
        rw [← x'.2]
        exact Finset.sum_le_sum fun i _ ↦ Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hy i)
      calc ∑ x : ForagingState m ξ with IsBulkState x, redistKernel 1 ξ y x
          ≤ ∑ x : ForagingState m ξ, redistKernel 1 ξ y x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun x _ _ ↦ redistKernel_nonneg hm ξ hρ1 y x
        _ = 1 := sum_redistKernel hm ξ 1 hy_le
    · rw [Finset.mem_insert, not_or] at hy_ins
      have hnot_all : ¬ ∀ i : Fin m, 0 < y i := by
        intro hall
        apply hy_ins.2
        refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Ioc.mpr ⟨hall i, ?_⟩
        exact Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hy i)
      push Not at hnot_all
      obtain ⟨i₀, hi₀⟩ := hnot_all
      have hzero : ∑ x : ForagingState m ξ with IsBulkState x, redistKernel 1 ξ y x = 0 :=
        Finset.sum_eq_zero fun x hx ↦
          redistKernel_one_bulk_eq_zero_of_ne_zero hy_ins.1 (Nat.eq_zero_of_le_zero hi₀)
            (Finset.mem_filter.mp hx).2
      rw [hzero, zero_mul]
  have hins_sub : insert (0 : Fin m → ℕ) posBox ⊆ box :=
    Finset.insert_subset h0_mem hsub
  calc ∑ y ∈ box, ∑ x : ForagingState m ξ with IsBulkState x,
          redistKernel 1 ξ y x * successKernel K ξ x' y
      ≤ ∑ y ∈ box, if y ∈ insert 0 posBox then successKernel K ξ x' y else 0 :=
        Finset.sum_le_sum hterm
    _ = ∑ y ∈ insert 0 posBox, successKernel K ξ x' y := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hins_sub]
    _ = successKernel K ξ x' 0 + ∑ y ∈ posBox, successKernel K ξ x' y :=
        Finset.sum_insert h0_notMem
    _ ≤ alphaStar K hm ^ ξ + (1 - betaStar K hm ^ ξ) :=
        add_le_add (successKernel_zero_le_alphaStar_pow hm hξ hK x')
          (all_pos_successKernel_le hm hξ hK hx')
    _ = 1 - betaStar K hm ^ ξ + alphaStar K hm ^ ξ := by ring

/-- Proposition `\ref{p:piB}` (`(778)`): at `ρ = 1`, the bulk stationary probability mass obeys
`‖π_ℬ‖₁ ≤ 2 (α_* / β_*)^ξ`. -/
theorem prop_piB {m ξ : ℕ} (hm2 : 2 ≤ m) (hξ : 0 < ξ) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) :
    bulkMass K ξ 1 ≤ 2 * (alphaStar K (by omega) / betaStar K (by omega)) ^ ξ := by
  have hm : 0 < m := by omega
  have hρ1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  set α := alphaStar K hm
  set β := betaStar K hm
  set M := bulkMass K ξ 1
  obtain ⟨hα_pos, hα_lt_β, _⟩ := lemma_alphabeta hm2 hK
  have hβ_pos : 0 < β := lt_trans hα_pos hα_lt_β
  have hM_nn : 0 ≤ M := bulkMass_nonneg hm hξ hK hρ1
  have hM_le1 : M ≤ 1 := bulkMass_le_one hm hξ hK hρ1
  have hstat : M =
      (∑ x' : ForagingState m ξ with IsBulkState x',
        (∑ x : ForagingState m ξ with IsBulkState x, transitionMatrix K ξ 1 x x') *
          stationaryDist K ξ 1 x') +
      (∑ x' : ForagingState m ξ with IsEdgeState x',
        (∑ x : ForagingState m ξ with IsBulkState x, transitionMatrix K ξ 1 x x') *
          stationaryDist K ξ 1 x') := by
    have heig := transitionMatrix_mulVec_stationaryDist hm hξ hK hρ1
    have hsplit_inner : ∀ x : ForagingState m ξ,
        stationaryDist K ξ 1 x =
          (∑ x' : ForagingState m ξ with IsBulkState x',
            transitionMatrix K ξ 1 x x' * stationaryDist K ξ 1 x') +
          (∑ x' : ForagingState m ξ with IsEdgeState x',
            transitionMatrix K ξ 1 x x' * stationaryDist K ξ 1 x') := by
      intro x
      have hrow : stationaryDist K ξ 1 x =
          ∑ x' : ForagingState m ξ, transitionMatrix K ξ 1 x x' * stationaryDist K ξ 1 x' :=
        (congrFun heig x).symm
      have hcongr : (Finset.univ.filter (fun x' : ForagingState m ξ ↦ IsEdgeState x')) =
          Finset.univ.filter (fun x' : ForagingState m ξ ↦ ¬ IsBulkState x') := by
        ext x'; simp
      rw [hrow, hcongr, Finset.sum_filter_add_sum_filter_not]
    calc M = ∑ x : ForagingState m ξ with IsBulkState x, stationaryDist K ξ 1 x := rfl
      _ = ∑ x : ForagingState m ξ with IsBulkState x,
            ((∑ x' : ForagingState m ξ with IsBulkState x',
              transitionMatrix K ξ 1 x x' * stationaryDist K ξ 1 x') +
            (∑ x' : ForagingState m ξ with IsEdgeState x',
              transitionMatrix K ξ 1 x x' * stationaryDist K ξ 1 x')) :=
          Finset.sum_congr rfl fun x _ ↦ hsplit_inner x
      _ = (∑ x : ForagingState m ξ with IsBulkState x,
            ∑ x' : ForagingState m ξ with IsBulkState x',
              transitionMatrix K ξ 1 x x' * stationaryDist K ξ 1 x') +
          (∑ x : ForagingState m ξ with IsBulkState x,
            ∑ x' : ForagingState m ξ with IsEdgeState x',
              transitionMatrix K ξ 1 x x' * stationaryDist K ξ 1 x') :=
          Finset.sum_add_distrib
      _ = _ := by
          rw [Finset.sum_comm]
          conv_lhs => rhs; rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul]
  have hM_ineq : M ≤ (1 - β ^ ξ + α ^ ξ) * M + α ^ ξ := by
    have h1 : ∑ x' : ForagingState m ξ with IsBulkState x',
        (∑ x : ForagingState m ξ with IsBulkState x, transitionMatrix K ξ 1 x x') *
          stationaryDist K ξ 1 x' ≤ (1 - β ^ ξ + α ^ ξ) * M := by
      dsimp [M, bulkMass]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x' hx' ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (bulkBulkColSum_le hm2 hξ hK (Finset.mem_filter.mp hx').2)
        (stationaryDist_nonneg hm hξ hK hρ1 x')
    have h2 : ∑ x' : ForagingState m ξ with IsEdgeState x',
        (∑ x : ForagingState m ξ with IsBulkState x, transitionMatrix K ξ 1 x x') *
          stationaryDist K ξ 1 x' ≤ α ^ ξ := by
      calc ∑ x' : ForagingState m ξ with IsEdgeState x',
            (∑ x : ForagingState m ξ with IsBulkState x, transitionMatrix K ξ 1 x x') *
              stationaryDist K ξ 1 x'
          ≤ ∑ x' : ForagingState m ξ with IsEdgeState x',
              α ^ ξ * stationaryDist K ξ 1 x' := by
            refine Finset.sum_le_sum fun x' hx' ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (bulkEdgeColSum_le hm hξ hK (Finset.mem_filter.mp hx').2)
              (stationaryDist_nonneg hm hξ hK hρ1 x')
        _ = α ^ ξ * edgeMass K ξ 1 := (Finset.mul_sum _ _ _).symm
        _ ≤ α ^ ξ * 1 := mul_le_mul_of_nonneg_left (edgeMass_le_one hm hξ hK hρ1)
              (pow_nonneg hα_pos.le ξ)
        _ = α ^ ξ := mul_one _
    linarith
  have hdiff_mul : (β ^ ξ - α ^ ξ) * M ≤ α ^ ξ := by linarith
  have hβ_pow_pos : 0 < β ^ ξ := pow_pos hβ_pos ξ
  by_cases hhalf : α ^ ξ ≤ (1 / 2) * β ^ ξ
  · have h1 : (1 / 2) * β ^ ξ * M ≤ α ^ ξ := by nlinarith
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hβ_pow_pos]
    linarith
  · push Not at hhalf
    have hgt1 : 1 ≤ 2 * (α / β) ^ ξ := by
      rw [div_pow, ← mul_div_assoc, one_le_div hβ_pow_pos]
      linarith
    exact hM_le1.trans hgt1

/-- Asymptotic vanishing `(782)` of bulk stationary mass as `ξ → ∞` at `ρ = 1`. -/
theorem tendsto_bulkMass_one {m : ℕ} (hm2 : 2 ≤ m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) :
    Tendsto (fun ξ ↦ bulkMass K ξ 1) atTop (nhds 0) := by
  have hm : 0 < m := by omega
  have hρ1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hα_pos, hα_lt_β, _⟩ := lemma_alphabeta hm2 hK
  have hβ_pos : 0 < betaStar K hm := lt_trans hα_pos hα_lt_β
  have hratio_nn : 0 ≤ alphaStar K hm / betaStar K hm := div_nonneg hα_pos.le hβ_pos.le
  have hratio_lt : alphaStar K hm / betaStar K hm < 1 := (div_lt_one hβ_pos).mpr hα_lt_β
  have hlim : Tendsto (fun ξ : ℕ ↦ 2 * (alphaStar K hm / betaStar K hm) ^ ξ) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    exact bulkMass_nonneg hm hξ hK hρ1
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    exact prop_piB hm2 hξ hK

/-- Asymptotic concentration `\eqref{conv_weak}` of the stationary distribution on edge states
`ℰ` as `ξ → ∞` at `ρ = 1`. -/
theorem tendsto_edgeMass_one {m : ℕ} (hm2 : 2 ≤ m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) :
    Tendsto (fun ξ ↦ edgeMass K ξ 1) atTop (nhds 1) := by
  have hm : 0 < m := by omega
  have hρ1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hlim : Tendsto (fun ξ : ℕ ↦ 1 - bulkMass K ξ 1) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_bulkMass_one hm2 hK)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ξ hξ
  linarith [bulkMass_add_edgeMass hm hξ hK hρ1]

end EdgeConcentration

/-! ### 4. Boundary-layer gap and intermediate optimal recruitment -/

section OptimalRecruitment

private lemma div_one_add_le_div_one_add {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have hb : 0 ≤ b := le_trans ha hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma div_one_add_lt_div_one_add {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a / (1 + a) < b / (1 + b) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma sum_erase_eq_sum_succAbove {n : ℕ} (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ∑ i ∈ Finset.univ.erase j, f i = ∑ k : Fin n, f (j.succAbove k) := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)
  have h2 := Fin.sum_univ_succAbove f j
  linarith

private lemma filter_lt_sub_one_eq_erase_last {n : ℕ} :
    Finset.univ.filter (fun l : Fin (n + 1) ↦ l.1 < n) =
      Finset.univ.erase ⟨n, Nat.lt_succ_self n⟩ := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
  constructor
  · intro h
    refine ⟨fun heq ↦ ?_, trivial⟩
    rw [heq] at h
    exact Nat.lt_irrefl n h
  · rintro ⟨hne, _⟩
    have hl : l.1 < n + 1 := l.isLt
    have hne' : l.1 ≠ n := fun h ↦ hne (Fin.ext h)
    omega

/-- Edge-state reward bound `(830)`: when `K 0 ≥ K 1 ≥ ⋯ ≥ K (m - 1) > 0`, every edge state
`x ∈ ℰ` has instantaneous reward at most `(∑_{l < m - 1} K_l) / (1 + ∑_{l < m - 1} K_l)`. -/
theorem edgeStateReward_le {m ξ : ℕ} (hm2 : 2 ≤ m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) (hant : Antitone K) {x : ForagingState m ξ} (hx : IsEdgeState x) :
    stateReward K ξ x ≤
      (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) /
        (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) := by
  have hξ_pos : (0 : ℝ) < (ξ : ℝ) := Nat.cast_pos.mpr hξ
  obtain ⟨j, hj⟩ := (isEdgeState_iff x).mp hx
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let u' : Fin n → ℝ := fun k ↦ (x.1 (j.succAbove k) : ℝ) / (ξ : ℝ)
  let K' : Fin n → ℝ := fun k ↦ K (j.succAbove k)
  have hsum_erase : ∑ i ∈ Finset.univ.erase j, (x.1 i : ℝ) = (ξ : ℝ) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin (n + 1) ↦ (x.1 i : ℝ))
      (Finset.mem_univ j)
    have htot : ∑ i : Fin (n + 1), (x.1 i : ℝ) = (ξ : ℝ) := by exact_mod_cast x.2
    simp only [hj, Nat.cast_zero, zero_add] at hsplit
    linarith
  have hu'_mem : u' ∈ probSimplex n := by
    rw [mem_probSimplex_iff]
    refine ⟨fun k ↦ by positivity, ?_⟩
    dsimp [u']
    rw [← Finset.sum_div, ← sum_erase_eq_sum_succAbove (fun i ↦ (x.1 i : ℝ)) j,
      hsum_erase, div_self hξ_pos.ne']
  have hrew : stateReward K ξ x = ∑ k : Fin n, foragingRate (K' k) (u' k) := by
    rw [stateReward_def]
    simp_rw [← foragingRate_def]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hj, Nat.cast_zero, zero_div,
      foragingRate_zero, zero_add,
      sum_erase_eq_sum_succAbove (fun i ↦ foragingRate (K i) ((x.1 i : ℝ) / (ξ : ℝ))) j]
  have hbound_j : stateReward K ξ x ≤
      (∑ i ∈ Finset.univ.erase j, K i) / (1 + ∑ i ∈ Finset.univ.erase j, K i) := by
    rw [hrew, sum_erase_eq_sum_succAbove K j]
    exact sum_foragingRate_le (fun k ↦ hK (j.succAbove k)) hu'_mem
  let ilast : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hsum_K_le : ∑ i ∈ Finset.univ.erase j, K i ≤ ∑ i ∈ Finset.univ.erase ilast, K i := by
    have h1 := Finset.add_sum_erase Finset.univ K (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase Finset.univ K (Finset.mem_univ ilast)
    have hj_le : j ≤ ilast := Nat.le_of_lt_succ j.2
    have hKj : K ilast ≤ K j := hant hj_le
    linarith
  rw [Nat.add_sub_cancel, filter_lt_sub_one_eq_erase_last]
  refine hbound_j.trans (div_one_add_le_div_one_add ?_ hsum_K_le)
  exact Finset.sum_nonneg fun i _ ↦ (hK i).le

/-- Quantitative upper bound `(841)` on the finite-population reward rate at `ρ = 1`. -/
theorem finiteRewardRate_one_le {m ξ : ℕ} (hm2 : 2 ≤ m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) (hant : Antitone K) :
    finiteRewardRate K ξ 1 ≤
      (2 * ∑ l, K l) / (1 + ∑ l, K l) * (alphaStar K (by omega) / betaStar K (by omega)) ^ ξ +
        (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) /
          (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) := by
  have hm : 0 < m := by omega
  have hξ_pos : (0 : ℝ) < (ξ : ℝ) := Nat.cast_pos.mpr hξ
  have hρ1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let L := (∑ l, K l) / (1 + ∑ l, K l)
  let R := (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) /
    (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l)
  have hS_nn : 0 ≤ ∑ l, K l := Finset.sum_nonneg fun i _ ↦ (hK i).le
  have hS'_nn : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l :=
    Finset.sum_nonneg fun i _ ↦ (hK i).le
  have hL_nn : 0 ≤ L := div_nonneg hS_nn (by linarith)
  have hR_nn : 0 ≤ R := div_nonneg hS'_nn (by linarith)
  have hstate_le : ∀ x : ForagingState m ξ, stateReward K ξ x ≤ L := by
    intro x
    let ux : Fin m → ℝ := fun i ↦ (x.1 i : ℝ) / (ξ : ℝ)
    have hux : ux ∈ probSimplex m := by
      rw [mem_probSimplex_iff]
      refine ⟨fun i ↦ by positivity, ?_⟩
      dsimp [ux]
      rw [← Finset.sum_div, ← Nat.cast_sum, x.2, div_self hξ_pos.ne']
    have hrew : stateReward K ξ x = ∑ i : Fin m, foragingRate (K i) (ux i) := by
      rw [stateReward_def]
      simp_rw [← foragingRate_def]
      dsimp [ux]
    rw [hrew]
    exact sum_foragingRate_le hK hux
  have hcongr : (Finset.univ.filter (fun x : ForagingState m ξ ↦ IsEdgeState x)) =
      Finset.univ.filter (fun x : ForagingState m ξ ↦ ¬ IsBulkState x) := by
    ext x; simp
  rw [finiteRewardRate_def, ← Finset.sum_filter_add_sum_filter_not _ (fun x ↦ IsBulkState x),
    ← hcongr]
  have hbulk : ∑ x : ForagingState m ξ with IsBulkState x,
      stateReward K ξ x * stationaryDist K ξ 1 x ≤
      (2 * ∑ l, K l) / (1 + ∑ l, K l) * (alphaStar K hm / betaStar K hm) ^ ξ := by
    calc ∑ x : ForagingState m ξ with IsBulkState x, stateReward K ξ x * stationaryDist K ξ 1 x
        ≤ ∑ x : ForagingState m ξ with IsBulkState x, L * stationaryDist K ξ 1 x :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hstate_le x)
            (stationaryDist_nonneg hm hξ hK hρ1 x)
      _ = L * bulkMass K ξ 1 := (Finset.mul_sum _ _ _).symm
      _ ≤ L * (2 * (alphaStar K hm / betaStar K hm) ^ ξ) :=
          mul_le_mul_of_nonneg_left (prop_piB hm2 hξ hK) hL_nn
      _ = (2 * ∑ l, K l) / (1 + ∑ l, K l) * (alphaStar K hm / betaStar K hm) ^ ξ := by
          dsimp [L]; ring
  have hedge : ∑ x : ForagingState m ξ with IsEdgeState x,
      stateReward K ξ x * stationaryDist K ξ 1 x ≤ R := by
    calc ∑ x : ForagingState m ξ with IsEdgeState x, stateReward K ξ x * stationaryDist K ξ 1 x
        ≤ ∑ x : ForagingState m ξ with IsEdgeState x, R * stationaryDist K ξ 1 x :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right
            (edgeStateReward_le hm2 hξ hK hant (Finset.mem_filter.mp hx).2)
            (stationaryDist_nonneg hm hξ hK hρ1 x)
      _ = R * edgeMass K ξ 1 := (Finset.mul_sum _ _ _).symm
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left (edgeMass_le_one hm hξ hK hρ1) hR_nn
      _ = R := mul_one _
  exact add_le_add hbulk hedge

private lemma edge_bound_lt_infLimit {m : ℕ} (hm2 : 2 ≤ m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) /
      (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) <
      (∑ l, K l) / (1 + ∑ l, K l) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, filter_lt_sub_one_eq_erase_last]
  let ilast : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hsplit := Finset.add_sum_erase Finset.univ K (Finset.mem_univ ilast)
  have hlt_sum : ∑ l ∈ Finset.univ.erase ilast, K l < ∑ l, K l := by linarith [hK ilast]
  exact div_one_add_lt_div_one_add (Finset.sum_nonneg fun i _ ↦ (hK i).le) hlt_sum

private lemma eventually_finiteRewardRate_one_le_mid {m : ℕ} (hm2 : 2 ≤ m) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) (hant : Antitone K) :
    ∀ᶠ ξ in atTop, finiteRewardRate K ξ 1 ≤
      ((∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) /
        (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) +
        (∑ l, K l) / (1 + ∑ l, K l)) / 2 := by
  have hm : 0 < m := by omega
  obtain ⟨hα_pos, hα_lt_β, _⟩ := lemma_alphabeta hm2 hK
  have hβ_pos : 0 < betaStar K hm := lt_trans hα_pos hα_lt_β
  let L := (∑ l, K l) / (1 + ∑ l, K l)
  let R := (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) /
    (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l)
  have hRL : R < L := edge_bound_lt_infLimit hm2 hK
  have hlim : Tendsto
      (fun ξ : ℕ ↦ (2 * ∑ l, K l) / (1 + ∑ l, K l) * (alphaStar K hm / betaStar K hm) ^ ξ)
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hα_pos.le hβ_pos.le)
        ((div_lt_one hβ_pos).mpr hα_lt_β))
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (eventually_lt_nhds (half_pos (sub_pos.mpr hRL)))] with ξ hξ hsmall
  have hbound := finiteRewardRate_one_le hm2 hξ hK hant
  change finiteRewardRate K ξ 1 ≤ (R + L) / 2
  dsimp [R, L] at hbound hsmall ⊢
  linarith

/-- Strict asymptotic suboptimality `(845)` of `ρ = 1` in finite populations: for all
sufficiently large `ξ`, `μ_ξ(1) < (∑_l K_l) / (1 + ∑_l K_l)`. -/
theorem eventually_finiteRewardRate_one_lt_infLimit {m : ℕ} (hm2 : 2 ≤ m) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) (hant : Antitone K) :
    ∀ᶠ ξ in atTop, finiteRewardRate K ξ 1 < (∑ l, K l) / (1 + ∑ l, K l) := by
  have hRL := edge_bound_lt_infLimit hm2 hK
  filter_upwards [eventually_finiteRewardRate_one_le_mid hm2 hK hant] with ξ hle
  linarith

/-- Boundary-layer gap `\eqref{gap}` (`(850)`): the `ξ → ∞` limit superior of
`lim_{ρ → 1⁻} μ_ξ(ρ) = μ_ξ(1)` is strictly smaller than the infinite-population limit
`lim_{ρ → 1⁻} μ(ρ) = (∑_l K_l) / (1 + ∑_l K_l)`. -/
theorem boundary_layer_gap {m : ℕ} (hm2 : 2 ≤ m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    (hant : Antitone K) :
    limsup (fun ξ ↦ finiteRewardRate K ξ 1) atTop < (∑ l, K l) / (1 + ∑ l, K l) := by
  have hm : 0 < m := by omega
  have hρ1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let L := (∑ l, K l) / (1 + ∑ l, K l)
  let R := (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) /
    (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l)
  have hRL : R < L := edge_bound_lt_infLimit hm2 hK
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·) (fun ξ ↦ finiteRewardRate K ξ 1) := by
    refine ⟨0, ?_⟩
    intro a ha
    rw [Filter.eventually_map] at ha
    obtain ⟨ξ, hξa, hξ1⟩ := (ha.and (eventually_ge_atTop 1)).exists
    exact le_trans (finiteRewardRate_nonneg hm hξ1 hK hρ1) hξa
  have hlimsup_le : limsup (fun ξ ↦ finiteRewardRate K ξ 1) atTop ≤ (R + L) / 2 :=
    limsup_le_of_le hcobdd (eventually_finiteRewardRate_one_le_mid hm2 hK hant)
  linarith

/-- If a strict improvement `μ_ξ(1) < μ_ξ(ρ₀)` occurs at some `ρ₀ ∈ [0, 1)`, then the continuous
reward function `μ_ξ` attains its global maximum on `[0, 1]` at an intermediate recruitment rate
`ρ_* ∈ [0, 1)`, and every global maximizer on `[0, 1]` satisfies `ρ_* < 1`. -/
theorem exists_lt_one_maximizer_of_exists_gt {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ)
    {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ico (0 : ℝ) 1)
    (hgt : finiteRewardRate K ξ 1 < finiteRewardRate K ξ ρ₀) :
    (∃ ρ_star ∈ Set.Ico (0 : ℝ) 1, IsMaxOn (finiteRewardRate K ξ) (Set.Icc (0 : ℝ) 1) ρ_star) ∧
      ∀ ρ_star ∈ Set.Icc (0 : ℝ) 1,
        IsMaxOn (finiteRewardRate K ξ) (Set.Icc (0 : ℝ) 1) ρ_star → ρ_star < 1 := by
  have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨(0 : ℝ), le_rfl, zero_le_one⟩
  have hstrict : ∀ ρ_star ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (finiteRewardRate K ξ) (Set.Icc (0 : ℝ) 1) ρ_star → ρ_star < 1 := by
    intro ρ_star hρ_star hmax
    have hge : finiteRewardRate K ξ ρ₀ ≤ finiteRewardRate K ξ ρ_star :=
      hmax ⟨hρ₀.1, le_of_lt hρ₀.2⟩
    have hne1 : ρ_star ≠ 1 := by
      intro h1
      rw [h1] at hge
      linarith
    exact lt_of_le_of_ne hρ_star.2 hne1
  obtain ⟨ρ_star, hρ_star, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne (continuousOn_finiteRewardRate hm hξ hK)
  exact ⟨⟨ρ_star, ⟨hρ_star.1, hstrict ρ_star hρ_star hmax⟩, hmax⟩, hstrict⟩

/-- Existence of intermediate optimal recruitment `(860)`: under population-limit convergence
`μ_ξ(ρ) → μ(ρ)` for `0 ≤ ρ < 1` (`(858)`), for all sufficiently large finite populations `ξ`,
`μ_ξ` attains its global maximum on `[0, 1]` at some `ρ_* < 1` and every global maximizer
satisfies `ρ_* < 1`. -/
theorem eventually_exists_intermediate_optimal_recruitment {m : ℕ} (hm2 : 2 ≤ m) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) (hant : Antitone K)
    (hconv : ∀ ρ ∈ Set.Ico (0 : ℝ) 1,
      Tendsto (fun ξ ↦ finiteRewardRate K ξ ρ) atTop (nhds (infRateK K ρ))) :
    ∀ᶠ ξ in atTop,
      (∃ ρ_star ∈ Set.Ico (0 : ℝ) 1, IsMaxOn (finiteRewardRate K ξ) (Set.Icc (0 : ℝ) 1) ρ_star) ∧
        ∀ ρ_star ∈ Set.Icc (0 : ℝ) 1,
          IsMaxOn (finiteRewardRate K ξ) (Set.Icc (0 : ℝ) 1) ρ_star → ρ_star < 1 := by
  have hm : 0 < m := by omega
  let L := (∑ l, K l) / (1 + ∑ l, K l)
  let R := (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l) /
    (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l.1 < m - 1), K l)
  have hRL : R < L := edge_bound_lt_infLimit hm2 hK
  have hmid_lt : (R + L) / 2 < L := by linarith
  have hev_Ico : ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Iio 1), ρ ∈ Set.Ico (0 : ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one), self_mem_nhdsWithin] with ρ h0 h1
    exact ⟨h0, Set.mem_Iio.mp h1⟩
  obtain ⟨ρ₀, hρ₀, hinf_gt⟩ :=
    (hev_Ico.and ((tendsto_infRewardRate_one hm hK).eventually (eventually_gt_nhds hmid_lt))).exists
  have hconv_ρ₀ := (hconv ρ₀ hρ₀).eventually (eventually_gt_nhds hinf_gt)
  filter_upwards [eventually_ge_atTop 1,
    eventually_finiteRewardRate_one_le_mid hm2 hK hant, hconv_ρ₀] with ξ hξ hle hgt
  exact exists_lt_one_maximizer_of_exists_gt hm hξ hK hρ₀ (lt_of_le_of_lt hle hgt)

end OptimalRecruitment

end

end

end Papers.arxiv_2308_00298
