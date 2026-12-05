module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Papers.arxiv_2307_03732.KaramataAppendix

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generalized Inverse Bounds, Normalization Products, and Tail Sums

Formalizes the generalized inverse $F^{-1}$ asymptotic properties and gap bounds, degree
normalization products $\phi$, $\xi$, $\psi$, constant-$p$ power bounds, and Freedman tail sums
from Alves, Ribeiro, and Sanchis (*Clustering and Cliques in P.A random graphs with edge
insertion*, `arXiv:2307.03732v1`).

## Main declarations

- `IsRVEdgeStep.expectedVertexInv_natCast`, `IsRVEdgeStep.one_le_expectedVertexInvNat`,
  `IsRVEdgeStep.le_expectedVertexSum_expectedVertexInv`,
  `IsRVEdgeStep.expectedVertexSum_expectedVertexInv_le_add_one`,
  `IsRVEdgeStep.isAsymptoticInverseAtTop_expectedVertexInv`,
  `IsRVEdgeStep.isRegularlyVarying_expectedVertexInv`,
  `IsRVEdgeStep.exists_expectedVertexSum_diff_bounds`, `paPhi`, `paXi`, `paPsi`,
  `exists_paPhi_const_rpow_bounds`, `IsEdgeStepFun.exists_freedman_paPhi_sum_bound`,
  `IsEdgeStepFun.exists_paPhi_sq_tail_sum_bound`.

## Source correspondence

`{triangles,edgesghat}.tex` (`arXiv:2307.03732v1`):
`\label{eq:Finvdef}`, `\label{eq:Finvdef2}`, `\label{eq:cotaF2}`, `\label{def:phi}`,
`\label{def:xi}`, `\label{l:xislow}`, `\label{ineq:phibound}`, `\label{def:psi}`,
`\label{eq:phiFphiFsobre2}`, `\label{eq:phi_linear_bound}`.
-/

@[expose] public section

namespace Papers.arxiv_2307_03732

open Filter MeasureTheory Set
open scoped Topology Asymptotics

/-! ### 1. Generalized Inverse $F^{-1}$ Properties and Gap Bounds -/

private lemma IsRVEdgeStep.nonempty_expectedVertexSum_ge {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) (y : ℝ) :
    {n : ℕ | 1 ≤ n ∧ y ≤ expectedVertexSum f (n : ℝ)}.Nonempty := by
  have htop : Tendsto (expectedVertexSum f) atTop atTop :=
    ((Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (hf.isRegularlyVarying_expectedVertexSum hγ1)).tendsto_rpow_mul_atTop
      ((measurable_id.pow_const (-(1 - γ))).mul (measurable_expectedVertexSum f))
      (by linarith : 0 < 1 - γ)).congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ by
        rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
  obtain ⟨n, hn⟩ := (((eventually_ge_atTop 1).and <|
    (htop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop y)).exists
  exact ⟨n, hn.1, hn.2⟩

private lemma IsRVEdgeStep.monotone_expectedVertexInv {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) : Monotone (expectedVertexInv f) := fun _ y₂ hy ↦ by
  obtain ⟨n, hn⟩ := hf.nonempty_expectedVertexSum_ge hγ1 y₂
  exact csInf_le_csInf ⟨1, fun _ hs ↦ hs.1⟩ ⟨n, by exact_mod_cast hn.1, hn.2⟩
    fun _ hs ↦ ⟨hs.1, hy.trans hs.2⟩

/-- Agreement $F^{-1}(i) = F^{-1}_{\mathbb{N}}(i)$ for all $i \in \mathbb{N}$ when $\gamma < 1$. -/
theorem IsRVEdgeStep.expectedVertexInv_natCast {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) (i : ℕ) : expectedVertexInv f (i : ℝ) = (expectedVertexInvNat f i : ℝ) :=
  expectedVertexInv_eq_nat_sInf (i : ℝ) (hf.nonempty_expectedVertexSum_ge hγ1 (i : ℝ))

/-- Lower bound $1 \le F^{-1}_{\mathbb{N}}(i)$ for every $i \in \mathbb{N}$. -/
theorem IsRVEdgeStep.one_le_expectedVertexInvNat {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) (i : ℕ) : 1 ≤ expectedVertexInvNat f i :=
  (Nat.sInf_mem (hf.nonempty_expectedVertexSum_ge hγ1 (i : ℝ))).1

/-- Lower sandwich bound $r \le F(F^{-1}(r))$ for all $r \in \mathbb{R}$. -/
theorem IsRVEdgeStep.le_expectedVertexSum_expectedVertexInv {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) (r : ℝ) :
    r ≤ expectedVertexSum f (expectedVertexInv f r) := by
  have hne := hf.nonempty_expectedVertexSum_ge hγ1 r
  rw [expectedVertexInv_eq_nat_sInf r hne]; exact (Nat.sInf_mem hne).2

/-- Upper sandwich bound $F(F^{-1}(r)) \le r + 1$ for all $r \ge 1$. -/
theorem IsRVEdgeStep.expectedVertexSum_expectedVertexInv_le_add_one {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) {r : ℝ} (hr : 1 ≤ r) :
    expectedVertexSum f (expectedVertexInv f r) ≤ r + 1 := by
  have hne := hf.nonempty_expectedVertexSum_ge hγ1 r
  set n₀ := sInf {n : ℕ | 1 ≤ n ∧ r ≤ expectedVertexSum f (n : ℝ)}
  have hn₀ := Nat.sInf_mem hne; rw [expectedVertexInv_eq_nat_sInf r hne]
  rcases eq_or_lt_of_le hn₀.1 with hn1 | hn2
  · rw [← hn1, Nat.cast_one, expectedVertexSum_one]; linarith
  · have hprev_lt : expectedVertexSum f ((n₀ - 1 : ℕ) : ℝ) < r := by
      by_contra hge; exact Nat.notMem_of_lt_sInf (by omega : n₀ - 1 < n₀) ⟨by omega, not_lt.mp hge⟩
    rw [expectedVertexSum_natCast f hn₀.1, show Finset.Icc 2 n₀ = insert n₀ (Finset.Icc 2 (n₀ - 1))
      by ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega)]
    rw [expectedVertexSum_natCast f (by omega : 1 ≤ n₀ - 1)] at hprev_lt
    linarith [hf.1.1.le_one (by exact_mod_cast (by omega : 0 < n₀) : 0 < (n₀ : ℝ))]

private lemma IsRVEdgeStep.le_expectedVertexInv {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) (r : ℝ) : r ≤ expectedVertexInv f r := by
  have hne := hf.nonempty_expectedVertexSum_ge hγ1 r
  set n₀ := sInf {n : ℕ | 1 ≤ n ∧ r ≤ expectedVertexSum f (n : ℝ)}
  have hn₀ := Nat.sInf_mem hne; rw [expectedVertexInv_eq_nat_sInf r hne]
  have hle : ∑ s ∈ Finset.Icc 2 n₀, f (s : ℝ) ≤ ∑ _s ∈ Finset.Icc 2 n₀, (1 : ℝ) :=
    Finset.sum_le_sum fun s hs ↦
      hf.1.1.le_one (Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le (Finset.mem_Icc.mp hs).1))
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hle
  have hF := expectedVertexSum_natCast f hn₀.1
  have hcard : ((n₀ + 1 - 2 : ℕ) : ℝ) = (n₀ : ℝ) - 1 := by
    rw [show n₀ + 1 - 2 = n₀ - 1 by omega, Nat.cast_sub hn₀.1, Nat.cast_one]
  linarith [hn₀.2]

/-- `expectedVertexInv f` is an asymptotic inverse of `expectedVertexSum f` at $+\infty$. -/
theorem IsRVEdgeStep.isAsymptoticInverseAtTop_expectedVertexInv {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) :
    Asymptotics.IsAsymptoticInverseAtTop (expectedVertexSum f) (expectedVertexInv f) := by
  refine ⟨tendsto_atTop_mono (hf.le_expectedVertexInv hγ1) tendsto_id,
    Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero)
    ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ (one_le_div (zero_lt_one.trans_le hr)).mpr
      (hf.le_expectedVertexSum_expectedVertexInv hγ1 r)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr; dsimp only [Pi.div_apply, id_eq]
  exact (div_le_div_of_nonneg_right (hf.expectedVertexSum_expectedVertexInv_le_add_one hγ1 hr)
    hr0.le).trans_eq (by rw [add_div, div_self hr0.ne', one_div])

/-- Regular variation of index $1 / (1 - \gamma)$ for `expectedVertexInv f` when $\gamma < 1$. -/
theorem IsRVEdgeStep.isRegularlyVarying_expectedVertexInv {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) :
    Asymptotics.IsRegularlyVarying (expectedVertexInv f) (1 / (1 - γ)) :=
  (hf.isRegularlyVarying_expectedVertexSum hγ1).isRegularlyVarying_of_comp_isEquivalent_id
    (measurable_expectedVertexSum f) (by linarith)
    (hf.isAsymptoticInverseAtTop_expectedVertexInv hγ1)

/-- Uniform lower and upper vertex-sum gap bounds around $F^{-1}(i)$ across all $\delta \in (0, 1)$
satisfying $\delta F^{-1}(i) \ge 2$. -/
theorem IsRVEdgeStep.exists_expectedVertexSum_diff_bounds {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) :
    ∃ c_f > 0, ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i → ∀ δ ∈ Ioo (0 : ℝ) 1,
      2 ≤ δ * expectedVertexInv f (i : ℝ) →
        c_f * (1 - γ) * δ * (i : ℝ) ≤
            (i : ℝ) - expectedVertexSum f ((1 - δ) * expectedVertexInv f (i : ℝ)) ∧
          c_f * (1 - γ) * δ * (i : ℝ) ≤
            expectedVertexSum f (⌈(1 + δ) * expectedVertexInv f (i : ℝ)⌉₊ : ℝ) - (i : ℝ) := by
  have hγ0 : 0 ≤ γ := hf.index_nonneg; have h1γ : 0 < 1 - γ := by linarith
  have hF_ratio := (Asymptotics.isEquivalent_iff_tendsto_one <|
    (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ mul_ne_zero
      (mul_ne_zero (one_div_ne_zero h1γ.ne') hr.ne') (hf.2.1 r hr).ne').mp
    (hf.isEquivalent_expectedVertexSum hγ1)
  have h2pow : (1 / 2 : ℝ) < (2 : ℝ) ^ (-γ) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop (4 : ℝ)).and <|
    (hF_ratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
    ((hf.2.2.tendsto_div two_pos).eventually (Ioi_mem_nhds h2pow))
  refine ⟨1 / 4, by norm_num, max 2 ⌈R₀⌉₊, fun i hi δ hδ hδN ↦ ?_⟩
  set N := expectedVertexInvNat f i
  have hN_eq : expectedVertexInv f (i : ℝ) = (N : ℝ) := hf.expectedVertexInv_natCast hγ1 i
  rw [hN_eq] at hδN ⊢; have hN_1 : 1 ≤ N := hf.one_le_expectedVertexInvNat hγ1 i
  obtain ⟨hN_4, hFN_lt, hf2N_gt⟩ := hR₀ (N : ℝ) <|
    ((Nat.le_ceil R₀).trans (Nat.cast_le.mpr ((le_max_right 2 ⌈R₀⌉₊).trans hi))).trans
      (hN_eq ▸ hf.le_expectedVertexInv hγ1 (i : ℝ))
  have hN_pos : (0 : ℝ) < N := by linarith
  have hfN_pos : 0 < f (N : ℝ) := hf.2.1 (N : ℝ) hN_pos
  have hFN_ge : (i : ℝ) ≤ expectedVertexSum f (N : ℝ) :=
    hN_eq ▸ hf.le_expectedVertexSum_expectedVertexInv hγ1 (i : ℝ)
  have hN_mul_fN : (1 - γ) / 2 * (i : ℝ) ≤ (N : ℝ) * f (N : ℝ) := by
    have hFN_le := ((div_lt_iff₀ (by positivity)).mp hFN_lt).le
    have hstep : (i : ℝ) ≤ 2 / (1 - γ) * ((N : ℝ) * f (N : ℝ)) := hFN_ge.trans (by linarith
      [show 2 * (1 / (1 - γ) * (N : ℝ) * f (N : ℝ)) = 2 / (1 - γ) * ((N : ℝ) * f (N : ℝ)) by ring])
    exact ((div_le_iff₀' (div_pos two_pos h1γ)).mpr hstep).trans_eq' (by field_simp [h1γ.ne'])
  have hsum_diff : ∀ {a b : ℕ} {c : ℝ}, 1 ≤ a → a ≤ b →
      (∀ s ∈ Finset.Icc (a + 1) b, c ≤ f (s : ℝ)) →
      ((b - a : ℕ) : ℝ) * c ≤ expectedVertexSum f (b : ℝ) - expectedVertexSum f (a : ℝ) :=
    fun {a b c} ha hab hlow ↦ by
      rw [expectedVertexSum_natCast f (ha.trans hab), expectedVertexSum_natCast f ha,
        show Finset.Icc 2 b = Finset.Icc 2 a ∪ Finset.Icc (a + 1) b by
          ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
          have := (Finset.mem_Icc.mp hs₁).2; have := (Finset.mem_Icc.mp hs₂).1; omega)]
      have hle := Finset.sum_le_sum hlow; simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show b + 1 - (a + 1) = b - a by omega] at hle; linarith
  constructor
  · by_cases hlt1 : (1 - δ) * (N : ℝ) < 1
    · rw [expectedVertexSum_of_lt_one f hlt1, sub_zero]
      exact mul_le_of_le_one_left (Nat.cast_nonneg i) (by nlinarith [hδ.1, hδ.2])
    · have hge1 : 1 ≤ (1 - δ) * (N : ℝ) := not_lt.mp hlt1; let m : ℕ := ⌊(1 - δ) * (N : ℝ)⌋₊
      have hm_1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hge1)
      have hm_le : (m : ℝ) ≤ (1 - δ) * (N : ℝ) := Nat.floor_le (zero_le_one.trans hge1)
      have hm_N : m + 2 ≤ N := by exact_mod_cast (by linarith : (m : ℝ) + 2 ≤ (N : ℝ))
      have hprev_lt : expectedVertexSum f ((N - 1 : ℕ) : ℝ) < (i : ℝ) := by
        by_contra hge; exact Nat.notMem_of_lt_sInf (by omega : N - 1 < N) ⟨by omega, not_lt.mp hge⟩
      rw [expectedVertexSum_eq_floor f hge1]
      have hsum_ge := hsum_diff hm_1 (by omega : m ≤ N - 1) (c := f (N : ℝ)) fun s hs ↦
        hf.1.2.1 (mem_Ioi.mpr (Nat.cast_pos.mpr ((Nat.succ_pos m).trans_le
          (Finset.mem_Icc.mp hs).1))) (mem_Ioi.mpr hN_pos)
          (Nat.cast_le.mpr ((Finset.mem_Icc.mp hs).2.trans (Nat.sub_le N 1)))
      have hcnt : δ / 2 * (N : ℝ) ≤ ((N - 1 - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : m ≤ N - 1), Nat.cast_sub hN_1, Nat.cast_one]; linarith
      linarith [mul_le_mul_of_nonneg_left hN_mul_fN (half_pos hδ.1).le,
        mul_le_mul_of_nonneg_right hcnt hfN_pos.le,
        show (δ / 2) * ((1 - γ) / 2 * (i : ℝ)) = 1 / 4 * (1 - γ) * δ * (i : ℝ) by ring,
        show (δ / 2) * ((N : ℝ) * f (N : ℝ)) = (δ / 2 * (N : ℝ)) * f (N : ℝ) by ring]
  · let M : ℕ := ⌈(1 + δ) * (N : ℝ)⌉₊
    have hM_ge_real : (1 + δ) * (N : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
    have hN_le_M : N ≤ M := by exact_mod_cast (by nlinarith [hδ.1] : (N : ℝ) ≤ (M : ℝ))
    have hM_le_2N : M ≤ 2 * N := Nat.ceil_le.mpr (by push_cast; nlinarith [hδ.2])
    have hf2N_ge : (1 / 2) * f (N : ℝ) ≤ f (2 * (N : ℝ)) := ((lt_div_iff₀ hfN_pos).mp hf2N_gt).le
    have hsum_ge := hsum_diff hN_1 hN_le_M (c := (1 / 2) * f (N : ℝ)) fun s hs ↦
      hf2N_ge.trans <| hf.1.2.1 (mem_Ioi.mpr (Nat.cast_pos.mpr
        ((Nat.succ_pos N).trans_le (Finset.mem_Icc.mp hs).1)))
        (mem_Ioi.mpr (by positivity : 0 < 2 * (N : ℝ))) (by simpa using
          (Nat.cast_le.mpr ((Finset.mem_Icc.mp hs).2.trans hM_le_2N) : (s : ℝ) ≤ ((2 * N : ℕ) : ℝ)))
    have hcnt : δ * (N : ℝ) ≤ ((M - N : ℕ) : ℝ) := by rw [Nat.cast_sub hN_le_M]; linarith
    linarith [mul_le_mul_of_nonneg_left hN_mul_fN (half_pos hδ.1).le,
      mul_le_mul_of_nonneg_right hcnt (half_pos hfN_pos).le,
      show (δ / 2) * ((1 - γ) / 2 * (i : ℝ)) = 1 / 4 * (1 - γ) * δ * (i : ℝ) by ring,
      show (δ / 2) * ((N : ℝ) * f (N : ℝ)) = (δ * (N : ℝ)) * (1 / 2 * f (N : ℝ)) by ring]

/-! ### 2. Degree-Normalization Products $\phi$, $\xi$, $\psi$ and Power-Law Bounds -/

/-- Degree-normalization product $\phi(t) = \prod_{s=1}^{t-1} (1 + 1 / s - f(s + 1) / (2 s))$. -/
noncomputable def paPhi (f : ℝ → ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Finset.Icc 1 (t - 1), (1 + 1 / (s : ℝ) - f ((s : ℝ) + 1) / (2 * (s : ℝ)))

lemma paPhi_def (f : ℝ → ℝ) (t : ℕ) : paPhi f t =
    ∏ s ∈ Finset.Icc 1 (t - 1), (1 + 1 / (s : ℝ) - f ((s : ℝ) + 1) / (2 * (s : ℝ))) := rfl

@[simp, grind =] lemma paPhi_zero (f : ℝ → ℝ) : paPhi f 0 = 1 := by simp [paPhi]
@[simp, grind =] lemma paPhi_one (f : ℝ → ℝ) : paPhi f 1 = 1 := by simp [paPhi]

lemma paPhi_succ (f : ℝ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    paPhi f (t + 1) = paPhi f t * (1 + 1 / (t : ℝ) - f ((t : ℝ) + 1) / (2 * (t : ℝ))) := by
  rw [paPhi, paPhi, Nat.add_sub_cancel]; conv_lhs => rw [show t = t - 1 + 1 by omega]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ t - 1 + 1), Nat.sub_add_cancel ht]

/-- Normalized product $\xi(t) = \prod_{s=1}^{t-1} (1 - f(s + 1) / (2 (s + 1)))$. -/
noncomputable def paXi (f : ℝ → ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Finset.Icc 1 (t - 1), (1 - f ((s : ℝ) + 1) / (2 * ((s : ℝ) + 1)))

lemma paXi_def (f : ℝ → ℝ) (t : ℕ) :
    paXi f t = ∏ s ∈ Finset.Icc 1 (t - 1), (1 - f ((s : ℝ) + 1) / (2 * ((s : ℝ) + 1))) := rfl

@[simp, grind =] lemma paXi_zero (f : ℝ → ℝ) : paXi f 0 = 1 := by simp [paXi]
@[simp, grind =] lemma paXi_one (f : ℝ → ℝ) : paXi f 1 = 1 := by simp [paXi]

lemma paXi_succ (f : ℝ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    paXi f (t + 1) = paXi f t * (1 - f ((t : ℝ) + 1) / (2 * ((t : ℝ) + 1))) := by
  rw [paXi, paXi, Nat.add_sub_cancel]; conv_lhs => rw [show t = t - 1 + 1 by omega]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ t - 1 + 1), Nat.sub_add_cancel ht]

/-- Auxiliary composition $\psi(i) = \phi(\max(1, \lfloor F^{-1}(i) \rfloor))$. -/
noncomputable def paPsi (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  paPhi f (max 1 ⌊expectedVertexInv f (i : ℝ)⌋₊)

lemma paPsi_def (f : ℝ → ℝ) (i : ℕ) :
    paPsi f i = paPhi f (max 1 ⌊expectedVertexInv f (i : ℝ)⌋₊) := rfl

/-- For `IsRVEdgeStep f γ` with $\gamma < 1$, $\psi(i) = \phi(F^{-1}_{\mathbb{N}}(i))$. -/
theorem IsRVEdgeStep.paPsi_eq_paPhi_expectedVertexInvNat {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) (i : ℕ) : paPsi f i = paPhi f (expectedVertexInvNat f i) := by
  rw [paPsi, hf.expectedVertexInv_natCast hγ1 i, Nat.floor_natCast,
    max_eq_right (hf.one_le_expectedVertexInvNat hγ1 i)]

/-- Exact product factorization $\phi(t) = t \xi(t)$ for every $t \ge 1$. -/
theorem paPhi_eq_mul_paXi (f : ℝ → ℝ) {t : ℕ} (ht : 1 ≤ t) : paPhi f t = (t : ℝ) * paXi f t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [paPhi_succ f hk, paXi_succ f hk, ih, Nat.cast_add, Nat.cast_one]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp [hk_pos.ne', (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']

private lemma IsEdgeStepFun.paXi_term_bounds {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {s : ℕ}
    (hs : 1 ≤ s) : f ((s : ℝ) + 1) / (2 * ((s : ℝ) + 1)) ∈ Icc (0 : ℝ) (1 / 4) := by
  have hs_1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  refine ⟨div_nonneg (hf.nonneg (by linarith)) (by linarith), ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith [hf.le_one (by linarith : 0 < (s : ℝ) + 1)]

/-- Strict positivity $0 < \xi(t)$ for every edge-step function $f$ and $t \in \mathbb{N}$. -/
theorem IsEdgeStepFun.paXi_pos {f : ℝ → ℝ} (hf : IsEdgeStepFun f) (t : ℕ) : 0 < paXi f t :=
  Finset.prod_pos fun _ hs ↦ by linarith [(hf.paXi_term_bounds (Finset.mem_Icc.mp hs).1).2]

/-- Uniform upper bound $\xi(t) \le 1$ for every edge-step function $f$ and $t \in \mathbb{N}$. -/
theorem IsEdgeStepFun.paXi_le_one {f : ℝ → ℝ} (hf : IsEdgeStepFun f) (t : ℕ) : paXi f t ≤ 1 :=
  Finset.prod_le_one₀ (fun _ hs ↦ by linarith [(hf.paXi_term_bounds (Finset.mem_Icc.mp hs).1).2])
    fun _ hs ↦ by linarith [(hf.paXi_term_bounds (Finset.mem_Icc.mp hs).1).1]

private lemma IsEdgeStepFun.antitone_paXi {f : ℝ → ℝ} (hf : IsEdgeStepFun f) : Antitone (paXi f) :=
  antitone_nat_of_succ_le fun t ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · rw [paXi_succ f ht]
      exact mul_le_of_le_one_right (hf.paXi_pos t).le (sub_le_self 1 (hf.paXi_term_bounds ht).1)

/-- Monotone decay of $\xi$ on $\{1, 2, \dots\}$ for every edge-step function $f$. -/
theorem IsEdgeStepFun.antitoneOn_paXi {f : ℝ → ℝ} (hf : IsEdgeStepFun f) :
    AntitoneOn (paXi f) (Ici 1) := hf.antitone_paXi.antitoneOn _

/-- Strict positivity $0 < \phi(t)$ for every edge-step function $f$ and $t \in \mathbb{N}$. -/
theorem IsEdgeStepFun.paPhi_pos {f : ℝ → ℝ} (hf : IsEdgeStepFun f) (t : ℕ) : 0 < paPhi f t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [paPhi_eq_mul_paXi f ht]; exact mul_pos (by exact_mod_cast ht) (hf.paXi_pos t)

private lemma IsEdgeStepFun.paPhi_step_ge {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {t : ℕ} (ht : 1 ≤ t) :
    paPhi f t / (2 * (t : ℝ)) ≤ paPhi f (t + 1) - paPhi f t := by
  rw [paPhi_succ f ht]; have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hfac : 1 / (2 * (t : ℝ)) ≤ 1 / (t : ℝ) - f ((t : ℝ) + 1) / (2 * (t : ℝ)) := by
    rw [show 1 / (t : ℝ) = 2 / (2 * (t : ℝ)) by field_simp [ht_pos.ne'], ← sub_div]
    exact div_le_div_of_nonneg_right
      (by linarith [hf.le_one (by linarith : 0 < (t : ℝ) + 1)]) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hfac (hf.paPhi_pos t).le,
    show paPhi f t * (1 / (2 * (t : ℝ))) = paPhi f t / (2 * (t : ℝ)) by ring]

/-- Strict monotonicity of $\phi$ on $\{1, 2, \dots\}$ for every edge-step function $f$. -/
theorem IsEdgeStepFun.strictMonoOn_paPhi {f : ℝ → ℝ} (hf : IsEdgeStepFun f) :
    StrictMonoOn (paPhi f) (Ici 1) := by
  have hstep : ∀ {t : ℕ}, 1 ≤ t → paPhi f t < paPhi f (t + 1) := fun {t} ht ↦ by
    linarith [hf.paPhi_step_ge ht,
      div_pos (hf.paPhi_pos t) (mul_pos two_pos (by exact_mod_cast ht : (0 : ℝ) < t))]
  intro a ha b hb hab; have ha1 : 1 ≤ a := mem_Ici.mp ha; clear ha hb
  induction b, hab using Nat.le_induction with
  | base => exact hstep ha1
  | succ k hk ih => exact ih.trans (hstep (ha1.trans (Nat.le_of_succ_le hk)))

/-- Linear upper bound $\phi(t) \le t$ for every edge-step function $f$ and $t \ge 1$. -/
theorem IsEdgeStepFun.paPhi_le_natCast {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {t : ℕ} (ht : 1 ≤ t) :
    paPhi f t ≤ t := by
  rw [paPhi_eq_mul_paXi f ht]; exact mul_le_of_le_one_right (Nat.cast_nonneg t) (hf.paXi_le_one t)

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.prod_insert hjt]
    have hj := ha j (Finset.mem_insert_self j t)
    have ht : ∀ i ∈ t, a i ∈ Icc (0 : ℝ) 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hprod_nn := Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (ht i hi).2
    have hsum_nn := Finset.sum_nonneg fun i hi ↦ (ht i hi).1
    by_cases hpos : 0 ≤ 1 - ∑ i ∈ t, a i
    · exact (by nlinarith [hj.1] : 1 - (a j + ∑ i ∈ t, a i) ≤ (1 - a j) * (1 - ∑ i ∈ t, a i)).trans
        (mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr hj.2))
    · exact (by linarith [hj.1] : 1 - (a j + ∑ i ∈ t, a i) ≤ 0).trans
        (mul_nonneg (sub_nonneg.mpr hj.2) hprod_nn)

/-- Slow variation of $x \mapsto \xi(\max(1, \lfloor x \rfloor))$ when $f(x) \to 0$. -/
theorem IsEdgeStepFun.isSlowlyVarying_paXi_floor {f : ℝ → ℝ} (hf : IsEdgeStepFun f)
    (hf0 : Tendsto f atTop (𝓝 0)) :
    Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ paXi f (max 1 ⌊x⌋₊)) := by
  let ξ : ℝ → ℝ := fun x ↦ paXi f (max 1 ⌊x⌋₊)
  have hquot : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → paXi f n / paXi f m =
      ∏ s ∈ Finset.Icc m (n - 1), (1 - f ((s : ℝ) + 1) / (2 * ((s : ℝ) + 1))) :=
    fun {m n} hm hmn ↦ by
      rw [div_eq_iff (hf.paXi_pos m).ne']
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rw [Finset.Icc_eq_empty_of_lt (by omega : m - 1 < m), Finset.prod_empty, one_mul]
      · simp only [paXi]
        have hsplit : Finset.Icc 1 (n - 1) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (n - 1) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
          have := (Finset.mem_Icc.mp hs₁).2; have := (Finset.mem_Icc.mp hs₂).1; omega), mul_comm]
  have hge1 : ∀ c : ℝ, 1 ≤ c → Tendsto (fun x ↦ ξ (c * x) / ξ x) atTop (𝓝 1) := fun c hc ↦ by
    have hc_pos : 0 < c := zero_lt_one.trans_le hc; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hf0 (ε / c) (div_pos hε hc_pos)
    refine ⟨max 2 X₀, fun x hx ↦ ?_⟩
    have hx_2 : (2 : ℝ) ≤ x := (le_max_left 2 X₀).trans hx; have hx_pos : 0 < x := by linarith
    let m : ℕ := ⌊x⌋₊; let n : ℕ := ⌊c * x⌋₊
    have hm_1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ x))
    have hmn : m ≤ n := Nat.floor_mono (by nlinarith)
    have hξ_eq : ξ (c * x) / ξ x = paXi f n / paXi f m := by
      simp only [ξ, m, n, max_eq_right hm_1, max_eq_right (hm_1.trans hmn)]
    rw [hξ_eq, hquot hm_1 hmn]
    have hprod_le1 :=
      (hquot hm_1 hmn).symm.trans_le ((div_le_one (hf.paXi_pos m)).mpr (hf.antitone_paXi hmn))
    have hmem_Icc : ∀ s ∈ Finset.Icc m (n - 1),
        f ((s : ℝ) + 1) / (2 * ((s : ℝ) + 1)) ∈ Icc (0 : ℝ) 1 := fun _ hs ↦ by
      have hb := hf.paXi_term_bounds (hm_1.trans (Finset.mem_Icc.mp hs).1)
      exact ⟨hb.1, hb.2.trans (by norm_num)⟩
    have hsum_le : ∑ s ∈ Finset.Icc m (n - 1), f ((s : ℝ) + 1) / (2 * ((s : ℝ) + 1)) ≤ ε / 2 := by
      have hterm : ∀ s ∈ Finset.Icc m (n - 1),
          f ((s : ℝ) + 1) / (2 * ((s : ℝ) + 1)) ≤ (ε / c) / (2 * x) := fun s hs ↦ by
        have hx_lt_s1 : x < (s : ℝ) + 1 := (Nat.lt_floor_add_one x).trans_le
          (by exact_mod_cast Nat.add_le_add_right (Finset.mem_Icc.mp hs).1 1)
        have hfs_lt := hX₀ ((s : ℝ) + 1) (((le_max_right 2 X₀).trans hx).trans hx_lt_s1.le)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf.nonneg (hx_pos.trans hx_lt_s1))] at hfs_lt
        exact div_le_div₀ (div_pos hε hc_pos).le hfs_lt.le (by positivity) (by linarith)
      have hcard_le : ((Finset.Icc m (n - 1)).card : ℝ) ≤ c * x := by
        rcases eq_or_lt_of_le hmn with heq | hlt
        · rw [heq, Finset.Icc_eq_empty_of_lt (by omega : n - 1 < n), Finset.card_empty,
            Nat.cast_zero]; positivity
        · rw [Nat.card_Icc, show n - 1 + 1 - m = n - m by omega, Nat.cast_sub hmn]
          linarith [Nat.floor_le (by positivity : 0 ≤ c * x), Nat.lt_floor_add_one x]
      exact (Finset.sum_le_sum hterm).trans <| (by simp [Finset.sum_const, nsmul_eq_mul] :
        ∑ _s ∈ Finset.Icc m (n - 1), (ε / c) / (2 * x) = ((Finset.Icc m (n - 1)).card : ℝ) *
          ((ε / c) / (2 * x))).trans_le <| (mul_le_mul_of_nonneg_right hcard_le
        (by positivity)).trans_eq (by field_simp [hc_pos.ne', hx_pos.ne'])
    have hprod_ge := one_sub_sum_le_prod_one_sub (Finset.Icc m (n - 1)) hmem_Icc
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  refine ⟨Eventually.of_forall fun _ ↦ hf.paXi_pos _, fun c hc ↦ ?_⟩
  rcases le_total 1 c with hc1 | hc1
  · exact hge1 c hc1
  · have hinv := ((hge1 c⁻¹ ((one_le_inv₀ hc).mpr hc1)).comp
      (tendsto_id.const_mul_atTop hc)).inv₀ one_ne_zero
    rw [inv_one] at hinv; exact hinv.congr fun _ ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [inv_mul_cancel_left₀ hc.ne', inv_div]

/-- Combined monotonicity, boundedness in $(0, 1]$, and slow variation of $\xi$ for decreasing
edge-step functions. -/
theorem IsDecreasingEdgeStep.antitoneOn_and_isSlowlyVarying_paXi {f : ℝ → ℝ}
    (hf : IsDecreasingEdgeStep f) :
    AntitoneOn (paXi f) (Ici 1) ∧ (∀ t : ℕ, 1 ≤ t → 0 < paXi f t ∧ paXi f t ≤ 1) ∧
      Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ paXi f (max 1 ⌊x⌋₊)) :=
  ⟨hf.1.antitoneOn_paXi, fun t _ ↦ ⟨hf.1.paXi_pos t, hf.1.paXi_le_one t⟩,
    hf.1.isSlowlyVarying_paXi_floor hf.2.2⟩

/-- Polynomial lower bound $\phi(t) \ge C t^{1 - \delta}$ for $t \ge 1$ when $f(x) \to 0$. -/
theorem IsEdgeStepFun.exists_rpow_le_paPhi {f : ℝ → ℝ} (hf : IsEdgeStepFun f)
    (hf0 : Tendsto f atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t → C * (t : ℝ) ^ (1 - δ) ≤ paPhi f t := by
  let ξ : ℝ → ℝ := fun x ↦ paXi f (max 1 ⌊x⌋₊)
  have hξ_meas : Measurable ξ := (measurable_of_countable (paXi f)).comp
    ((measurable_const (a := (1 : ℕ))).max Nat.measurable_floor)
  obtain ⟨T, hT⟩ := eventually_atTop.mp <| (eventually_ge_atTop 1).and
    ((((hf.isSlowlyVarying_paXi_floor hf0).tendsto_rpow_mul_atTop hξ_meas hδ).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  refine ⟨paXi f T, hf.paXi_pos T, fun t ht ↦ ?_⟩; have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hxi_bound : paXi f T ≤ (t : ℝ) ^ δ * paXi f t := by
    rcases le_total t T with htT | hTt
    · exact (one_mul (paXi f T)).symm.trans_le <| mul_le_mul (Real.one_le_rpow
        (by exact_mod_cast ht) hδ.le) (hf.antitone_paXi htT) (hf.paXi_pos T).le
        (Real.rpow_nonneg ht_pos.le δ)
    · have h := (hT t hTt).2; dsimp only [Function.comp_apply, ξ] at h
      rw [Nat.floor_natCast, max_eq_right ht] at h; exact (hf.paXi_le_one T).trans h
  exact (mul_comm (paXi f T) _).trans_le <| (mul_le_mul_of_nonneg_left hxi_bound
    (Real.rpow_nonneg ht_pos.le _)).trans_eq (by rw [paPhi_eq_mul_paXi f ht, ← mul_assoc,
    ← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one])

/-- Linear lower bound $\phi(t) \ge c_f t$ for all $t \ge 1$ when `IsRVEdgeStep f γ` holds with
$\gamma > 0$. -/
theorem IsRVEdgeStep.exists_linear_le_paPhi {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ0 : 0 < γ) : ∃ c_f > 0, ∀ t : ℕ, 1 ≤ t → c_f * (t : ℝ) ≤ paPhi f t := by
  let L : ℝ → ℝ := fun x ↦ x ^ γ * clampedEdgeStep f x
  have hL : Asymptotics.IsSlowlyVarying L := by
    simpa only [L, neg_neg] using Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      hf.isRegularlyVarying_clampedEdgeStep
  have hdecay : Tendsto (fun x : ℝ ↦ x ^ (γ / 2) * f x) atTop (𝓝 0) :=
    (hL.tendsto_rpow_neg_mul_nhds_zero ((measurable_id.pow_const γ).mul
      hf.1.measurable_clampedEdgeStep) (half_pos hγ0)).congr' <|
      (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        dsimp only [L]; rw [clampedEdgeStep_of_pos f hx, ← mul_assoc, ← Real.rpow_add hx,
          show -(γ / 2) + γ = γ / 2 by ring]
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hdecay.eventually (Iio_mem_nhds zero_lt_one))
  let g : ℕ → ℝ := fun s ↦ f ((s : ℝ) + 1) / ((s : ℝ) + 1)
  have hg_nn : ∀ s : ℕ, 0 ≤ g s := fun _ ↦
    div_nonneg (hf.1.1.nonneg (by positivity)) (by positivity)
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded_eventually_nat ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : -1 - γ / 2 < -1))) ?_
    filter_upwards [eventually_ge_atTop ⌈X₀⌉₊] with s hs
    have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hlt := hX₀ ((s : ℝ) + 1)
      ((Nat.le_ceil X₀).trans ((Nat.cast_le.mpr hs).trans (by linarith)))
    have hfs : f ((s : ℝ) + 1) ≤ ((s : ℝ) + 1) ^ (-(γ / 2)) := by
      rw [Real.rpow_neg hs1_pos.le, ← one_div]
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hs1_pos _)).mpr hlt.le
    rw [Real.norm_of_nonneg (hg_nn s)]
    exact (div_le_div_of_nonneg_right hfs hs1_pos.le).trans_eq <| by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one ((s : ℝ) + 1), ← Real.rpow_add hs1_pos,
        Nat.cast_add, Nat.cast_one]; congr 1; ring
  refine ⟨Real.exp (- ∑' s : ℕ, g s), Real.exp_pos _, fun t ht ↦ ?_⟩
  rw [paPhi_eq_mul_paXi f ht, mul_comm _ (t : ℝ)]
  refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg
    (hg_sum.sum_le_tsum (Finset.Icc 1 (t - 1)) fun s _ ↦ hg_nn s))).trans ?_) (Nat.cast_nonneg t)
  rw [← Finset.sum_neg_distrib, Real.exp_sum, paXi]
  refine Finset.prod_le_prod₀ (fun s _ ↦ (Real.exp_pos (-g s)).le) fun s hs ↦ ?_
  have hb := hf.1.1.paXi_term_bounds (Finset.mem_Icc.mp hs).1
  let u : ℝ := f ((s : ℝ) + 1) / (2 * ((s : ℝ) + 1))
  rw [show g s = 2 * u by dsimp only [u, g]; field_simp [(by positivity : (s : ℝ) + 1 ≠ 0)],
    Real.exp_neg]
  exact (inv_anti₀ (by linarith [hb.1]) (Real.add_one_le_exp (2 * u))).trans
    ((inv_le_iff_one_le_mul₀' (by linarith [hb.1])).mpr (by nlinarith [hb.1, hb.2]))

/-- Sharp two-sided power-law bounds $c_1 s^{1 - p / 2} \le \phi(s) \le c_2 s^{1 - p / 2}$ for all
$s \ge 1$ when the edge-step function is a constant $p \in (0, 1)$. -/
theorem exists_paPhi_const_rpow_bounds {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ s : ℕ, 1 ≤ s →
      c₁ * (s : ℝ) ^ (1 - p / 2) ≤ paPhi (fun _ ↦ p) s ∧
        paPhi (fun _ ↦ p) s ≤ c₂ * (s : ℝ) ^ (1 - p / 2) := by
  let β : ℝ := 1 - p / 2; have hβ0 : 0 < β := by dsimp only [β]; linarith [hp.2]
  have hβ1 : β < 1 := by dsimp only [β]; linarith [hp.1]
  have hrpow_amgm : ∀ z : ℝ, 0 ≤ z → z ^ β ≤ 1 - β + β * z := fun z hz ↦ by
    simpa using Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hβ1.le) hβ0.le
      zero_le_one hz (sub_add_cancel 1 β)
  have hstep_eq : ∀ k : ℕ, 1 ≤ k →
      paPhi (fun _ ↦ p) (k + 1) = paPhi (fun _ ↦ p) k * (1 + β / (k : ℝ)) := fun k hk ↦ by
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    rw [paPhi_succ _ hk]; congr 1; dsimp only [β]; field_simp [hk0]; ring
  have hlow : ∀ s : ℕ, 1 ≤ s → (s : ℝ) ^ β ≤ paPhi (fun _ ↦ p) s := fun s hs ↦ by
    induction s, hs using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hz := hrpow_amgm (((k : ℝ) + 1) / (k : ℝ)) (by positivity)
      rw [Real.div_rpow (by positivity) hk_pos.le, div_le_iff₀ (Real.rpow_pos_of_pos hk_pos β),
        show (1 - β + β * (((k : ℝ) + 1) / (k : ℝ))) * (k : ℝ) ^ β =
          (k : ℝ) ^ β * (1 + β / (k : ℝ)) by field_simp [hk_pos.ne']; ring] at hz
      rw [Nat.cast_add, Nat.cast_one, hstep_eq k hk]
      exact hz.trans (mul_le_mul_of_nonneg_right ih (by positivity))
  have hup_shift : ∀ s : ℕ, 2 ≤ s → paPhi (fun _ ↦ p) s ≤ (1 + β) * ((s : ℝ) - 1) ^ β :=
    fun s hs ↦ by
      induction s, hs using Nat.le_induction with
      | base => rw [hstep_eq 1 le_rfl, paPhi_one]; norm_num
      | succ k hk ih =>
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hk1_nn : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k))
        have hz := hrpow_amgm (((k : ℝ) - 1) / (k : ℝ)) (div_nonneg hk1_nn hk_pos.le)
        rw [Real.div_rpow hk1_nn hk_pos.le, div_le_iff₀ (Real.rpow_pos_of_pos hk_pos β),
          show (1 - β + β * (((k : ℝ) - 1) / (k : ℝ))) * (k : ℝ) ^ β =
            (k : ℝ) ^ β * (1 - β / (k : ℝ)) by field_simp [hk_pos.ne']; ring] at hz
        have hstep_up : ((k : ℝ) - 1) ^ β * (1 + β / (k : ℝ)) ≤ (k : ℝ) ^ β :=
          (mul_le_mul_of_nonneg_right hz (by positivity)).trans <| by
            rw [mul_assoc, show (1 - β / (k : ℝ)) * (1 + β / (k : ℝ)) = 1 - (β / (k : ℝ)) ^ 2 by
              ring]
            exact mul_le_of_le_one_right (Real.rpow_nonneg hk_pos.le β)
              (sub_le_self 1 (sq_nonneg _))
        rw [hstep_eq k (by omega), Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hstep_up (by positivity))
  refine ⟨1, zero_lt_one, 1 + β, by positivity, fun s hs ↦ ⟨by simpa using hlow s hs, ?_⟩⟩
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp [hβ0.le]
  · exact (hup_shift s hs2).trans <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (sub_nonneg.mpr (by exact_mod_cast hs : (1 : ℝ) ≤ s)) (by linarith) hβ0.le) (by positivity)

/-- Exact integer ratio bound $\phi(r) / \phi(m) \le r / m$ for $1 \le m \le r$. -/
theorem IsEdgeStepFun.paPhi_div_paPhi_le_div {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {m r : ℕ}
    (hm : 1 ≤ m) (hmr : m ≤ r) : paPhi f r / paPhi f m ≤ (r : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [paPhi_eq_mul_paXi f (hm.trans hmr), paPhi_eq_mul_paXi f hm, mul_div_mul_comm]
  exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg r) hm_pos.le)
    ((div_le_one (hf.paXi_pos m)).mpr (hf.antitone_paXi hmr))

/-- Ceiling-rounded ratio bound $\phi(r) / \phi(\lceil (1 - \delta) r \rceil) \le 1 / (1 - \delta)$
for $r \ge 1$ and $\delta \in (0, 1)$. -/
theorem IsEdgeStepFun.paPhi_div_paPhi_ceil_le {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {r : ℕ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    paPhi f r / paPhi f ⌈(1 - δ) * (r : ℝ)⌉₊ ≤ 1 / (1 - δ) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hm_pos : 0 < (1 - δ) * (r : ℝ) := mul_pos h1δ hr_pos
  have hm_1 : 1 ≤ ⌈(1 - δ) * (r : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hm_pos).ne'
  exact (hf.paPhi_div_paPhi_le_div hm_1 (Nat.ceil_le.mpr (by nlinarith [hδ.1]))).trans <|
    (div_le_div_of_nonneg_left hr_pos.le hm_pos (Nat.le_ceil _)).trans_eq
      (by field_simp [hr_pos.ne', h1δ.ne'])

/-- Floor-rounded ratio bound
$\phi(r) / \phi(\max(1, \lfloor (1 - \delta) r \rfloor)) \le r / ((1 - \delta) r - 1)$ whenever
$(1 - \delta) r > 1$. -/
theorem IsEdgeStepFun.paPhi_div_paPhi_floor_le {f : ℝ → ℝ} (hf : IsEdgeStepFun f)
    {r : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hgt : 1 < (1 - δ) * (r : ℝ)) :
    paPhi f r / paPhi f (max 1 ⌊(1 - δ) * (r : ℝ)⌋₊) ≤ (r : ℝ) / ((1 - δ) * (r : ℝ) - 1) := by
  let m : ℕ := max 1 ⌊(1 - δ) * (r : ℝ)⌋₊
  have hm_eq : m = ⌊(1 - δ) * (r : ℝ)⌋₊ := max_eq_right (Nat.le_floor (by exact_mod_cast hgt.le))
  have hr_pos : (0 : ℝ) < r := by nlinarith [hδ.1, hδ.2]
  have hmr : m ≤ r := by
    rw [hm_eq]; exact Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans (by nlinarith [hδ.1]))
  have hm_ge : (1 - δ) * (r : ℝ) - 1 ≤ (m : ℝ) := by
    rw [hm_eq]; linarith [Nat.lt_floor_add_one ((1 - δ) * (r : ℝ))]
  exact (hf.paPhi_div_paPhi_le_div (le_max_left _ _) hmr).trans
    (div_le_div_of_nonneg_left hr_pos.le (sub_pos.mpr hgt) hm_ge)

/-- Floor-rounded constant-factor ratio bound
$\phi(r) / \phi(\max(1, \lfloor (1 - \delta) r \rfloor)) \le 2 / (1 - \delta)$ for
$(1 - \delta) r \ge 2$. -/
theorem IsEdgeStepFun.paPhi_div_paPhi_floor_le_two_div {f : ℝ → ℝ} (hf : IsEdgeStepFun f)
    {r : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hge : 2 ≤ (1 - δ) * (r : ℝ)) :
    paPhi f r / paPhi f (max 1 ⌊(1 - δ) * (r : ℝ)⌋₊) ≤ 2 / (1 - δ) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2; have hr_pos : (0 : ℝ) < r := by nlinarith [hδ.1, hδ.2]
  exact (hf.paPhi_div_paPhi_floor_le hδ (by linarith)).trans <| (div_le_div_of_nonneg_left hr_pos.le
    (by linarith) (by linarith : (1 - δ) * (r : ℝ) / 2 ≤ (1 - δ) * (r : ℝ) - 1)).trans_eq
    (by field_simp [hr_pos.ne', h1δ.ne'])

/-- Polynomial lower bound $\psi(i) \ge c\, i^{1 / (1 - \gamma) - \delta}$ for $i \ge 1$ and
$\delta > 0$ when `IsRVEdgeStep f γ` holds with $\gamma < 1$. -/
theorem IsRVEdgeStep.exists_rpow_le_paPsi {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ i : ℕ, 1 ≤ i → c * (i : ℝ) ^ (1 / (1 - γ) - δ) ≤ paPsi f i := by
  have h1γ : 0 < 1 - γ := by linarith
  have hphi_ge1 : ∀ i : ℕ, 1 ≤ paPhi f (expectedVertexInvNat f i) := fun i ↦ by
    have hN1 := hf.one_le_expectedVertexInvNat hγ1 i
    rcases eq_or_lt_of_le hN1 with h1 | hgt
    · simp [← h1]
    · exact (paPhi_one f).symm.trans_le
        (hf.1.1.strictMonoOn_paPhi (mem_Ici.mpr le_rfl) (mem_Ici.mpr hN1) hgt).le
  by_cases hnonpos : 1 / (1 - γ) - δ ≤ 0
  · refine ⟨1, zero_lt_one, fun i hi ↦ ?_⟩
    rw [one_mul, hf.paPsi_eq_paPhi_expectedVertexInvNat hγ1 i]
    exact (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hi) hnonpos).trans (hphi_ge1 i)
  · have hpos_exp : 0 < 1 / (1 - γ) - δ := not_le.mp hnonpos
    let η : ℝ := δ * (1 - γ) / 2; have hη_pos : 0 < η := by positivity
    have h1η_pos : 0 < 1 - η := by
      dsimp only [η]; linarith [(lt_div_iff₀ h1γ).mp (by linarith : δ < 1 / (1 - γ))]
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := hf.1.1.exists_rpow_le_paPhi hf.1.2.2 hη_pos
    let L_inv : ℝ → ℝ := fun y ↦ y ^ (-(1 / (1 - γ))) * expectedVertexInv f y
    have hL_inv := Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (hf.isRegularlyVarying_expectedVertexInv hγ1)
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop 1).and
      (((hL_inv.tendsto_rpow_mul_atTop
        ((measurable_id.pow_const _).mul (hf.monotone_expectedVertexInv hγ1).measurable)
        (half_pos hδ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
    let c : ℝ := min C₁ ((I₀ : ℝ) ^ (-(1 / (1 - γ) - δ)))
    have hI₀_pos : (0 : ℝ) < I₀ := by exact_mod_cast (hI₀ I₀ le_rfl).1
    refine ⟨c, lt_min hC₁_pos (Real.rpow_pos_of_pos hI₀_pos _), fun i hi ↦ ?_⟩
    rw [hf.paPsi_eq_paPhi_expectedVertexInvNat hγ1 i]
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
    rcases le_or_gt i I₀ with hi_le | hi_gt
    · calc c * (i : ℝ) ^ (1 / (1 - γ) - δ)
          ≤ (I₀ : ℝ) ^ (-(1 / (1 - γ) - δ)) * (I₀ : ℝ) ^ (1 / (1 - γ) - δ) := mul_le_mul
            (min_le_right _ _) (Real.rpow_le_rpow hi_pos.le (Nat.cast_le.mpr hi_le) hpos_exp.le)
            (Real.rpow_nonneg hi_pos.le _) (Real.rpow_nonneg hI₀_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hI₀_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ paPhi f (expectedVertexInvNat f i) := hphi_ge1 i
    · have hstep := (hI₀ i hi_gt.le).2; dsimp only [Function.comp_apply, L_inv] at hstep
      have hinv_ge : (i : ℝ) ^ (1 / (1 - γ) - δ / 2) ≤ (expectedVertexInvNat f i : ℝ) := by
        rw [← hf.expectedVertexInv_natCast hγ1 i]
        have hmul := mul_le_mul_of_nonneg_left hstep
          (Real.rpow_nonneg hi_pos.le (1 / (1 - γ) - δ / 2))
        rw [mul_one] at hmul; exact hmul.trans_eq (by rw [← mul_assoc, ← mul_assoc,
          ← Real.rpow_add hi_pos, ← Real.rpow_add hi_pos,
          show 1 / (1 - γ) - δ / 2 + δ / 2 + -(1 / (1 - γ)) = 0 by ring, Real.rpow_zero, one_mul])
      have hexp_le : 1 / (1 - γ) - δ ≤ (1 / (1 - γ) - δ / 2) * (1 - η) := by
        have : (1 / (1 - γ) - δ / 2) * (1 - η) - (1 / (1 - γ) - δ) = η * (δ / 2) := by
          dsimp only [η]; field_simp [h1γ.ne']; ring
        nlinarith
      refine (mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hi)
        hexp_le) (Real.rpow_nonneg hi_pos.le _) hC₁_pos.le).trans ?_
      rw [Real.rpow_mul hi_pos.le]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hi_pos.le _) hinv_ge
        h1η_pos.le) hC₁_pos.le).trans (hC₁ _ (hf.one_le_expectedVertexInvNat hγ1 i))

/-! ### 3. Freedman Quadratic-Variation Tail Sums -/

private lemma summable_and_tsum_ite_le_of_Ico {u : ℕ → ℝ} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ s ≥ n, 0 ≤ u s) (hIco : ∀ M : ℕ, n < M → ∑ s ∈ Finset.Ico n M, u s ≤ B) :
    Summable (fun s : ℕ ↦ if n ≤ s then u s else 0) ∧
      (∑' s : ℕ, if n ≤ s then u s else 0) ≤ B := by
  let g : ℕ → ℝ := fun s ↦ if n ≤ s then u s else 0
  have hg_nn : ∀ s : ℕ, 0 ≤ g s := fun s ↦ by
    dsimp only [g]; split_ifs with h <;> [exact hu s h; exact le_rfl]
  have hrange : ∀ M : ℕ, ∑ s ∈ Finset.range M, g s ≤ B := fun M ↦ by
    rcases le_or_gt M n with hMn | hnM
    · rwa [Finset.sum_eq_zero fun s hs ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ((Finset.mem_range.mp hs).trans_le hMn))]
    · rw [← Finset.sum_range_add_sum_Ico _ hnM.le, Finset.sum_eq_zero fun s hs ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hs)), zero_add,
        Finset.sum_congr rfl fun s hs ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hs).1 h]; exact hIco M hnM
  exact ⟨summable_of_sum_range_le hg_nn hrange, Real.tsum_le_of_sum_range_le hg_nn hrange⟩

private lemma sum_Ico_two_mul_sub {v : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ s ∈ Finset.Ico a b, 2 * (v s - v (s + 1)) = 2 * (v a - v b) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih => rw [Finset.sum_Ico_succ_top ham, ih]; ring

/-- Freedman quadratic-variation tail sum bound $\sum_{s \ge n} \frac{1}{s \phi(s + 1)} \le
C_f / \phi(n)$ (with $C_f = 2$) for any edge-step function $f$. -/
theorem IsEdgeStepFun.exists_freedman_paPhi_sum_bound {f : ℝ → ℝ} (hf : IsEdgeStepFun f) :
    ∃ C_f > 0, ∀ n : ℕ, 1 ≤ n →
      Summable (fun s : ℕ ↦ if n ≤ s then 1 / ((s : ℝ) * paPhi f (s + 1)) else 0) ∧
        (∑' s : ℕ, if n ≤ s then 1 / ((s : ℝ) * paPhi f (s + 1)) else 0) ≤ C_f / paPhi f n := by
  refine ⟨2, two_pos, fun n hn ↦ summable_and_tsum_ite_le_of_Ico
    (div_nonneg two_pos.le (hf.paPhi_pos n).le)
    (fun s _ ↦ div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg s) (hf.paPhi_pos (s + 1)).le))
    fun M hnM ↦ ?_⟩
  have htele : ∀ s ∈ Finset.Ico n M,
      1 / ((s : ℝ) * paPhi f (s + 1)) ≤ 2 * (1 / paPhi f s - 1 / paPhi f (s + 1)) := fun s hs ↦ by
    have hs1 : 1 ≤ s := hn.trans (Finset.mem_Ico.mp hs).1; have hs_pos : (0 : ℝ) < s := by
      exact_mod_cast hs1
    have hp_s := hf.paPhi_pos s; have hp_s1 := hf.paPhi_pos (s + 1)
    calc 1 / ((s : ℝ) * paPhi f (s + 1))
        = 2 * ((paPhi f s / (2 * (s : ℝ))) / (paPhi f s * paPhi f (s + 1))) := by
          field_simp [hs_pos.ne', hp_s.ne', hp_s1.ne']
      _ ≤ 2 * ((paPhi f (s + 1) - paPhi f s) / (paPhi f s * paPhi f (s + 1))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hf.paPhi_step_ge hs1)
            (mul_pos hp_s hp_s1).le) two_pos.le
      _ = 2 * (1 / paPhi f s - 1 / paPhi f (s + 1)) := by field_simp [hp_s.ne', hp_s1.ne']
  exact (Finset.sum_le_sum htele).trans <|
    (sum_Ico_two_mul_sub (v := fun s ↦ 1 / paPhi f s) hnM.le).trans_le
      (by linarith [one_div_nonneg.mpr (hf.paPhi_pos M).le,
        show 2 * (1 / paPhi f n) = 2 / paPhi f n by ring])

/-- Squared reciprocal tail sum bound $\sum_{s \ge n} \frac{1}{\phi(s + 1)^2} \le
C_f n / \phi(n)^2$ for $n \ge 1$ whenever $f(x) \to 0$. -/
theorem IsEdgeStepFun.exists_paPhi_sq_tail_sum_bound {f : ℝ → ℝ} (hf : IsEdgeStepFun f)
    (htend : Tendsto f atTop (𝓝 0)) :
    ∃ C_f > 0, ∀ n : ℕ, 1 ≤ n →
      Summable (fun s : ℕ ↦ if n ≤ s then 1 / (paPhi f (s + 1)) ^ 2 else 0) ∧
        (∑' s : ℕ, if n ≤ s then 1 / (paPhi f (s + 1)) ^ 2 else 0) ≤
          C_f * (n : ℝ) / (paPhi f n) ^ 2 := by
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  let S₀ : ℕ := max 1 ⌈X₀⌉₊; have hS₀_1 : 1 ≤ S₀ := le_max_left 1 _
  have htail_Ico : ∀ {k m : ℕ}, S₀ ≤ k → k ≤ m →
      ∑ s ∈ Finset.Ico k m, 1 / (paPhi f (s + 1)) ^ 2 ≤ 2 * (k : ℝ) / (paPhi f k) ^ 2 :=
    fun {k m} hkS hkm ↦ by
      have htele : ∀ s ∈ Finset.Ico k m, 1 / (paPhi f (s + 1)) ^ 2 ≤
          2 * ((s : ℝ) / (paPhi f s) ^ 2 - ((s + 1 : ℕ) : ℝ) / (paPhi f (s + 1)) ^ 2) :=
        fun s hs ↦ by
          have hsS : S₀ ≤ s := hkS.trans (Finset.mem_Ico.mp hs).1
          have hs1 : 1 ≤ s := hS₀_1.trans hsS; have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
          have hfs_lt := hX₀ ((s : ℝ) + 1) ((Nat.le_ceil X₀).trans
            ((Nat.cast_le.mpr ((le_max_right 1 _).trans hsS)).trans (by linarith)))
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf.nonneg (by positivity))] at hfs_lt
          set p₀ := paPhi f s; set p₁ := paPhi f (s + 1)
          have hp₀ : 0 < p₀ := hf.paPhi_pos s; have hp₁ : 0 < p₁ := hf.paPhi_pos (s + 1)
          let a : ℝ := 1 - f ((s : ℝ) + 1) / 2
          have hp₁_eq : p₁ = p₀ * (1 + a / (s : ℝ)) := by
            dsimp only [p₁, p₀, a]; rw [paPhi_succ f hs1]; field_simp [hs_pos.ne']; ring
          have hident : (s : ℝ) * (p₀ * (1 + a / (s : ℝ))) ^ 2 - ((s + 1 : ℕ) : ℝ) * p₀ ^ 2 =
              p₀ ^ 2 * ((2 * a - 1) + a ^ 2 / (s : ℝ)) := by
            push_cast; field_simp [hs_pos.ne']; ring
          have hnum : p₀ ^ 2 ≤ 2 * ((s : ℝ) * p₁ ^ 2 - ((s + 1 : ℕ) : ℝ) * p₀ ^ 2) := by
            rw [hp₁_eq, hident]; have ha2 : 1 / 2 ≤ 2 * a - 1 := by dsimp only [a]; linarith
            nlinarith [sq_nonneg p₀, div_nonneg (sq_nonneg a) hs_pos.le]
          calc 1 / p₁ ^ 2 = p₀ ^ 2 / (p₀ ^ 2 * p₁ ^ 2) := by field_simp [hp₀.ne', hp₁.ne']
            _ ≤ 2 * ((s : ℝ) * p₁ ^ 2 - ((s + 1 : ℕ) : ℝ) * p₀ ^ 2) / (p₀ ^ 2 * p₁ ^ 2) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = 2 * ((s : ℝ) / p₀ ^ 2 - ((s + 1 : ℕ) : ℝ) / p₁ ^ 2) := by
                field_simp [hp₀.ne', hp₁.ne']
      exact (Finset.sum_le_sum htele).trans <| (sum_Ico_two_mul_sub
        (v := fun s : ℕ ↦ (s : ℝ) / (paPhi f s) ^ 2) hkm).trans_le <| by
          have hm_nn : 0 ≤ (m : ℝ) / (paPhi f m) ^ 2 := by positivity
          linarith [show 2 * ((k : ℝ) / (paPhi f k) ^ 2) = 2 * (k : ℝ) / (paPhi f k) ^ 2 by ring]
  refine ⟨3 * (S₀ : ℝ), by positivity, fun n hn ↦ summable_and_tsum_ite_le_of_Ico (by positivity)
    (fun s _ ↦ by positivity) fun M hnM ↦ ?_⟩
  have hn_1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; have hpn := hf.paPhi_pos n
  have hS₀_ge1 : (1 : ℝ) ≤ S₀ := Nat.one_le_cast.mpr hS₀_1
  rcases le_or_gt S₀ n with hSn | hnS
  · exact (htail_Ico hSn hnM.le).trans <| div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · let M' := max M S₀
    have hsub : ∑ s ∈ Finset.Ico n M, 1 / (paPhi f (s + 1)) ^ 2 ≤
        ∑ s ∈ Finset.Ico n S₀, 1 / (paPhi f (s + 1)) ^ 2 +
          ∑ s ∈ Finset.Ico S₀ M', 1 / (paPhi f (s + 1)) ^ 2 := by
      rw [Finset.sum_Ico_consecutive _ hnS.le (le_max_right M S₀)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right (le_max_left M S₀)) fun _ _ _ ↦ by positivity
    have hhead : ∑ s ∈ Finset.Ico n S₀, 1 / (paPhi f (s + 1)) ^ 2 ≤
        (S₀ : ℝ) * (n : ℝ) / (paPhi f n) ^ 2 := by
      have hterm : ∀ s ∈ Finset.Ico n S₀, 1 / (paPhi f (s + 1)) ^ 2 ≤ 1 / (paPhi f n) ^ 2 :=
        fun s hs ↦ one_div_le_one_div_of_le (sq_pos_of_pos hpn) <| pow_le_pow_left₀ hpn.le
          (hf.strictMonoOn_paPhi (mem_Ici.mpr hn) (mem_Ici.mpr (by omega : 1 ≤ s + 1))
            (Nat.lt_succ_of_le (Finset.mem_Ico.mp hs).1)).le 2
      refine (Finset.sum_le_sum hterm).trans ?_
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
      have hsub_le : ((S₀ - n : ℕ) : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast Nat.sub_le S₀ n
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hpS_ge : (paPhi f n) ^ 2 ≤ (paPhi f S₀) ^ 2 := pow_le_pow_left₀ hpn.le
      (hf.strictMonoOn_paPhi (mem_Ici.mpr hn) (mem_Ici.mpr hS₀_1) hnS).le 2
    have htail : ∑ s ∈ Finset.Ico S₀ M', 1 / (paPhi f (s + 1)) ^ 2 ≤
        2 * (S₀ : ℝ) * (n : ℝ) / (paPhi f n) ^ 2 := (htail_Ico le_rfl
      (le_max_right M S₀)).trans <| (div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos hpn) hpS_ge).trans <| div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    exact hsub.trans ((add_le_add hhead htail).trans_eq (by ring))

end Papers.arxiv_2307_03732
