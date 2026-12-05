module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2306_00847.Basic

/-!
# Hausdorff–Cantelli Lemma and Convergent Hausdorff Measure Bound for `arXiv:2306.00847v2`

This module formalizes the Hausdorff–Cantelli lemma and the convergent
Khintchine–Groshev type Hausdorff measure bound from Section 2 of Taehyeong Kim, *On a Kurzweil
type theorem via ubiquity* (`arXiv:2306.00847v2`).

## Main declarations

* `hausdorffMeasure_limsup_eq_zero_of_summable_diam`: the Hausdorff–Cantelli lemma,
  showing `μH[s] (limsup_{i → ∞} B_i) = 0` whenever `∑ i, diam(B_i)^s < ∞`.
* `hausdorffMeasure_torusPsiApproximableSet_eq_zero`: convergent `s`-dimensional Hausdorff measure
  bound for `ψ`-approximable targets on `(ℝ ⧸ ℤ)ᵐ`.
* `hausdorffMeasure_psiApproximableSet_eq_zero`: convergent `s`-dimensional Hausdorff measure
  bound for `ψ`-approximable targets in `[0, 1]ᵐ`.
-/

public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Topology
open Filter Function MeasureTheory Set

noncomputable section

/-! ### Hausdorff–Cantelli lemma and convergent Hausdorff measure bound -/

/-- The Hausdorff–Cantelli lemma: if `{B_i}_{i ∈ ℕ}` is a sequence of bounded subsets of a metric
space with `∑ i, diam(B_i)^s < ∞` for `s ≥ 0`, then `μH[s] (limsup_{i → ∞} B_i) = 0`. -/
theorem hausdorffMeasure_limsup_eq_zero_of_summable_diam
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {B : ℕ → Set X} {s : ℝ} (hs : 0 ≤ s)
    (hbdd : ∀ i, Bornology.IsBounded (B i))
    (hsum : Summable (fun i ↦ (Metric.diam (B i)) ^ s)) :
    μH[s] (Filter.limsup B Filter.atTop) = 0 := by
  rcases hs.eq_or_lt with rfl | hspos
  · exfalso
    have hconst : (fun i ↦ (Metric.diam (B i)) ^ (0 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext i
      exact Real.rpow_zero _
    have hlim := hsum.tendsto_atTop_zero
    rw [hconst] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  · have hediam_eq : ∀ i : ℕ, Metric.ediam (B i) = ENNReal.ofReal (Metric.diam (B i)) := by
      intro i
      change Metric.ediam (B i) = ENNReal.ofReal (Metric.ediam (B i)).toReal
      exact (ENNReal.ofReal_toReal (hbdd i).ediam_ne_top).symm
    have hediam_rpow : ∀ i : ℕ,
        Metric.ediam (B i) ^ s = ENNReal.ofReal ((Metric.diam (B i)) ^ s) := by
      intro i
      rw [hediam_eq i, ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs]
    have hdiam_tendsto : Tendsto (fun i ↦ Metric.diam (B i)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun i ↦ ((Metric.diam (B i)) ^ s) ^ s⁻¹) atTop (𝓝 ((0 : ℝ) ^ s⁻¹)) :=
        (Real.continuous_rpow_const (inv_nonneg.2 hs)).tendsto 0 |>.comp hsum.tendsto_atTop_zero
      rw [Real.zero_rpow (inv_ne_zero hspos.ne')] at h1
      refine h1.congr fun i ↦ ?_
      exact Real.rpow_rpow_inv Metric.diam_nonneg hspos.ne'
    have hediam_tendsto : Tendsto (fun i ↦ Metric.ediam (B i)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun i ↦ ENNReal.ofReal (Metric.diam (B i))) atTop
          (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp hdiam_tendsto
      rw [ENNReal.ofReal_zero] at h1
      refine h1.congr fun i ↦ ?_
      exact (hediam_eq i).symm
    let r : ℕ → ℝ≥0∞ := fun N ↦ ⨆ i : {i : ℕ // N ≤ i}, Metric.ediam (B i.1)
    have hr_tendsto : Tendsto r atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      rcases ENNReal.lt_iff_exists_nnreal_btwn.1 hε with ⟨δ, hδ0, hδε⟩
      have hev := (tendsto_order.1 hediam_tendsto).2 (δ : ℝ≥0∞) hδ0
      rw [eventually_atTop] at hev
      rcases hev with ⟨N, hN⟩
      refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      refine (iSup_le fun i ↦ ?_).trans hδε.le
      exact (hN i.1 (hn.trans i.2)).le
    let t : ∀ N : ℕ, {i : ℕ // N ≤ i} → Set X := fun _ i ↦ B i.1
    have ht : ∀ᶠ N in atTop, ∀ i : {i : ℕ // N ≤ i}, Metric.ediam (t N i) ≤ r N :=
      Eventually.of_forall fun N i ↦ le_iSup (fun j : {i : ℕ // N ≤ i} ↦ Metric.ediam (B j.1)) i
    have hst : ∀ᶠ N in atTop, Filter.limsup B atTop ⊆ ⋃ i : {i : ℕ // N ≤ i}, t N i := by
      refine Eventually.of_forall fun N x hx ↦ ?_
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion] at hx
      rcases hx N with ⟨i, hiN, hxi⟩
      exact mem_iUnion.2 ⟨⟨i, hiN⟩, hxi⟩
    have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum
      s (Filter.limsup B atTop) r hr_tendsto t ht hst
    let g : ℕ → ℝ := fun i ↦ (Metric.diam (B i)) ^ s
    have htail_tendsto : Tendsto (fun N : ℕ ↦ ∑' i : ℕ, g (i + N)) atTop (𝓝 0) := by
      have hsub_eq : (fun N : ℕ ↦ ∑' i : ℕ, g (i + N)) =
          fun N : ℕ ↦ (∑' i : ℕ, g i) - ∑ j ∈ Finset.range N, g j := by
        ext N
        exact eq_sub_of_add_eq' (hsum.sum_add_tsum_nat_add N)
      rw [hsub_eq]
      have h1 : Tendsto (fun N : ℕ ↦ (∑' i : ℕ, g i) - ∑ j ∈ Finset.range N, g j) atTop
          (𝓝 ((∑' i : ℕ, g i) - ∑' i : ℕ, g i)) :=
        tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
      have h0 : (∑' i : ℕ, g i) - ∑' i : ℕ, g i = 0 := sub_self _
      rwa [h0] at h1
    have htsum_tendsto :
        Tendsto (fun N : ℕ ↦ ∑' i : {i : ℕ // N ≤ i}, Metric.ediam (t N i) ^ s) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (∑' i : ℕ, g (i + N))) atTop
          (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp htail_tendsto
      rw [ENNReal.ofReal_zero] at h1
      refine h1.congr fun N ↦ ?_
      let eN : ℕ ≃ {i : ℕ // N ≤ i} :=
        { toFun := fun i ↦ ⟨i + N, Nat.le_add_left N i⟩
          invFun := fun j ↦ j.1 - N
          left_inv := fun i ↦ Nat.add_sub_cancel i N
          right_inv := fun j ↦ Subtype.ext (Nat.sub_add_cancel j.2) }
      have htsum_eq : (∑' i : ℕ, g (i + N)) = ∑' j : {i : ℕ // N ≤ i}, g j.1 :=
        eN.tsum_eq (fun j : {i : ℕ // N ≤ i} ↦ g j.1)
      simp only [t, hediam_rpow]
      rw [htsum_eq]
      dsimp [g]
      exact ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg Metric.diam_nonneg s)
        (hsum.subtype _)
    rw [htsum_tendsto.liminf_eq] at hle
    exact nonpos_iff_eq_zero.1 hle

private def intVecNatNorm {n : ℕ} (q : Fin n → ℤ) : ℕ :=
  Finset.univ.sup (fun j ↦ (q j).natAbs)

private lemma norm_intVec_eq_intVecNatNorm {n : ℕ} (q : Fin n → ℤ) :
    ‖q‖ = (intVecNatNorm q : ℝ) := by
  rw [Pi.norm_def, intVecNatNorm]
  have hsup : ∀ s : Finset (Fin n),
      ((s.sup fun j ↦ (q j).natAbs : ℕ) : ℝ≥0) = s.sup fun j ↦ ‖q j‖₊ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      simp only [Finset.sup_insert, Nat.cast_max, ih]
      congr 1
      ext
      simp [coe_nnNorm, Int.norm_eq_abs]
  exact (congr_arg NNReal.toReal (hsup Finset.univ)).symm

private lemma intVecNatNorm_eq_zero_iff {n : ℕ} (q : Fin n → ℤ) :
    intVecNatNorm q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hnorm : ‖q‖ = 0 := by rw [norm_intVec_eq_intVecNatNorm, h, Nat.cast_zero]
    exact norm_eq_zero.1 hnorm
  · rintro rfl
    simp [intVecNatNorm]

private def intVecShell (n r : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)).filter
    (fun q ↦ intVecNatNorm q = r)

private lemma mem_intVecShell_iff {n r : ℕ} (q : Fin n → ℤ) :
    q ∈ intVecShell n r ↔ intVecNatNorm q = r := by
  simp only [intVecShell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h j
  rw [← abs_le]
  have hle : (q j).natAbs ≤ intVecNatNorm q :=
    Finset.le_sup (f := fun i ↦ (q i).natAbs) (Finset.mem_univ j)
  rw [h] at hle
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.2 hle

private lemma card_intVecShell_le (k m : ℕ) :
    (intVecShell (k + 1) (m + 1)).card ≤ 2 * (k + 1) * 3 ^ k * (m + 1) ^ k := by
  let r : ℕ := m + 1
  let I : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)
  let Φ : Fin (k + 1) × Bool × (Fin k → I) → (Fin (k + 1) → ℤ) :=
    fun ⟨j₀, b, rest⟩ ↦ j₀.insertNth (if b then (r : ℤ) else -(r : ℤ)) (fun i ↦ (rest i).1)
  have hsub : (intVecShell (k + 1) r : Set (Fin (k + 1) → ℤ)) ⊆ Set.range Φ := by
    intro q hq
    rw [Finset.mem_coe, mem_intVecShell_iff] at hq
    have hsup_eq : Finset.univ.sup (fun j : Fin (k + 1) ↦ (q j).natAbs) = r := hq
    obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j : Fin (k + 1) ↦ (q j).natAbs)
    have hq_j₀_abs : (q j₀).natAbs = r := hj₀_eq.symm.trans hsup_eq
    have hq_j₀_cases : q j₀ = (r : ℤ) ∨ q j₀ = -(r : ℤ) :=
      Int.natAbs_eq_iff.mp hq_j₀_abs
    let b : Bool := decide (q j₀ = (r : ℤ))
    have hb_eq : (if b then (r : ℤ) else -(r : ℤ)) = q j₀ := by
      rcases hq_j₀_cases with hpos | hneg
      · simp [b, hpos]
      · simp [b, hneg]
    have hrest_mem : ∀ i : Fin k, j₀.removeNth q i ∈ I := by
      intro i
      rw [Finset.mem_Icc, ← abs_le]
      have hle_sup : (q (j₀.succAbove i)).natAbs ≤ r := by
        rw [← hsup_eq]
        exact Finset.le_sup (f := fun j ↦ (q j).natAbs) (Finset.mem_univ _)
      have habs_int : |q (j₀.succAbove i)| ≤ (r : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact Int.ofNat_le.2 hle_sup
      simpa [Fin.removeNth] using habs_int
    refine ⟨⟨j₀, b, fun i ↦ ⟨j₀.removeNth q i, hrest_mem i⟩⟩, ?_⟩
    dsimp [Φ]
    rw [hb_eq]
    have hins : j₀.insertNth (q j₀) (j₀.removeNth q) = Function.update q j₀ (q j₀) :=
      Fin.insertNth_removeNth j₀ (q j₀) q
    rw [hins, Function.update_eq_self]
  have hcard1 : (intVecShell (k + 1) r).card ≤
      Fintype.card (Fin (k + 1) × Bool × (Fin k → I)) := by
    let g : intVecShell (k + 1) r → Fin (k + 1) × Bool × (Fin k → I) :=
      fun x ↦ Classical.choose (hsub x.2)
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have hx : Φ (g x) = x.1 := Classical.choose_spec (hsub x.2)
      have hy : Φ (g y) = y.1 := Classical.choose_spec (hsub y.2)
      rw [hxy, hy] at hx
      exact Subtype.ext hx.symm
    simpa using Fintype.card_le_of_injective g hg_inj
  have hI_card : I.card = 2 * r + 1 := by
    simp only [I, Int.card_Icc]
    omega
  have h2r : 2 * r + 1 ≤ 3 * r := by
    dsimp [r]
    omega
  calc
    (intVecShell (k + 1) r).card ≤
        Fintype.card (Fin (k + 1) × Bool × (Fin k → I)) := hcard1
    _ = (k + 1) * (2 * (2 * r + 1) ^ k) := by
      simp [Fintype.card_prod, Fintype.card_fin, hI_card]
    _ = 2 * (k + 1) * (2 * r + 1) ^ k := by ring
    _ ≤ 2 * (k + 1) * (3 * r) ^ k := by
      gcongr
    _ = 2 * (k + 1) * 3 ^ k * r ^ k := by
      rw [mul_pow]
      ring

/-- The convergent Khintchine–Groshev type Hausdorff measure bound on the torus: for `1 ≤ n`,
any `A ∈ M_{m,n}(ℝ)`, any nonnegative decreasing weight `ψ`, and `s ≥ 0`, if
`∑_{q ≥ 1} q^(n - 1) ψ(q)^s < ∞`, then `μH[s] (torusPsiApproximableSet A ψ) = 0`. -/
theorem hausdorffMeasure_torusPsiApproximableSet_eq_zero
    {m n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {ψ : ℝ → ℝ} (hψ : IsNonnegDecreasingWeight ψ)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1) * (ψ ((q + 1 : ℕ) : ℝ)) ^ s)) :
    μH[s] (torusPsiApproximableSet A ψ) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rcases hs0.eq_or_lt with rfl | hspos
  · exfalso
    have hge1 : ∀ q : ℕ, 1 ≤ ((q + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1) *
        (ψ ((q + 1 : ℕ) : ℝ)) ^ (0 : ℝ) := by
      intro q
      rw [Real.rpow_zero, mul_one]
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
      have hexp : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by simp
      exact Real.one_le_rpow hq1 hexp
    have hconst_sum : Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) hge1 hsum
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst_sum.tendsto_atTop_zero)
  · let f : (Fin (k + 1) → ℤ) → ℝ := fun q ↦ (ψ ‖q‖) ^ s
    have hshell_ne : ∀ r : ℕ, ∀ q : intVecShell (k + 1) (r + 1), q.1 ≠ 0 := by
      intro r q h0
      have hnn := (mem_intVecShell_iff q.1).1 q.2
      rw [h0, (intVecNatNorm_eq_zero_iff 0).2 rfl] at hnn
      omega
    have hf_nonneg : ∀ r : ℕ, ∀ q : intVecShell (k + 1) (r + 1), 0 ≤ f q.1 := by
      intro r q
      have hqpos : 0 < ‖q.1‖ := norm_pos_iff.mpr (hshell_ne r q)
      exact Real.rpow_nonneg (hψ.2 ‖q.1‖ hqpos) s
    let C : ℝ := 2 * ((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k
    have hsum_shells : Summable (fun r : ℕ ↦ ∑' q : intVecShell (k + 1) (r + 1), f q.1) := by
      refine Summable.of_nonneg_of_le (fun r ↦ tsum_nonneg (hf_nonneg r))
        (fun r ↦ ?_) (hsum.mul_left C)
      rw [tsum_fintype]
      have hterm : ∀ q : intVecShell (k + 1) (r + 1),
          f q.1 = (ψ ((r + 1 : ℕ) : ℝ)) ^ s := by
        intro q
        have hq_nn : intVecNatNorm q.1 = r + 1 := (mem_intVecShell_iff q.1).1 q.2
        have hq_norm : ‖q.1‖ = ((r + 1 : ℕ) : ℝ) := by
          rw [norm_intVec_eq_intVecNatNorm, hq_nn]
        simp [f, hq_norm]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hcard_cast : ((intVecShell (k + 1) (r + 1)).card : ℝ) ≤
          C * ((r + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1) := by
        have hcard := card_intVecShell_le k r
        have hcard' : ((intVecShell (k + 1) (r + 1)).card : ℝ) ≤
            (2 * (k + 1) * 3 ^ k * (r + 1) ^ k : ℕ) := by exact_mod_cast hcard
        have hexp : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by simp
        rw [hexp, Real.rpow_natCast]
        push_cast at hcard'
        simpa [C, mul_assoc] using hcard'
      have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
      have hpsi_nonneg : 0 ≤ (ψ ((r + 1 : ℕ) : ℝ)) ^ s :=
        Real.rpow_nonneg (hψ.2 _ hr_pos) s
      calc
        ((intVecShell (k + 1) (r + 1)).card : ℝ) * (ψ ((r + 1 : ℕ) : ℝ)) ^ s ≤
            (C * ((r + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1)) *
              (ψ ((r + 1 : ℕ) : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_right hcard_cast hpsi_nonneg
        _ = C * (((r + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1) *
              (ψ ((r + 1 : ℕ) : ℝ)) ^ s) := by ring
    have hpsi_tendsto : Tendsto (fun N : ℕ ↦ ψ ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hpow_le : ∀ N : ℕ, (ψ ((N + 1 : ℕ) : ℝ)) ^ s ≤
          ((N + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1) * (ψ ((N + 1 : ℕ) : ℝ)) ^ s := by
        intro N
        have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
        have hexp : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by simp
        have hpsi_nn : 0 ≤ (ψ ((N + 1 : ℕ) : ℝ)) ^ s :=
          Real.rpow_nonneg (hψ.2 _ (zero_lt_one.trans_le hN1)) s
        calc
          (ψ ((N + 1 : ℕ) : ℝ)) ^ s = 1 * (ψ ((N + 1 : ℕ) : ℝ)) ^ s := (one_mul _).symm
          _ ≤ ((N + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1) *
                (ψ ((N + 1 : ℕ) : ℝ)) ^ s :=
            mul_le_mul_of_nonneg_right (Real.one_le_rpow hN1 hexp) hpsi_nn
      have hpow_summable : Summable (fun N : ℕ ↦ (ψ ((N + 1 : ℕ) : ℝ)) ^ s) :=
        Summable.of_nonneg_of_le (fun N ↦ Real.rpow_nonneg
          (hψ.2 _ (by exact_mod_cast Nat.succ_pos N)) s) hpow_le hsum
      have h1 : Tendsto (fun N : ℕ ↦ ((ψ ((N + 1 : ℕ) : ℝ)) ^ s) ^ s⁻¹) atTop
          (𝓝 ((0 : ℝ) ^ s⁻¹)) :=
        (Real.continuous_rpow_const (inv_nonneg.2 hspos.le)).tendsto 0 |>.comp
          hpow_summable.tendsto_atTop_zero
      rw [Real.zero_rpow (inv_ne_zero hspos.ne')] at h1
      refine h1.congr fun N ↦ ?_
      exact Real.rpow_rpow_inv (hψ.2 _ (by exact_mod_cast Nat.succ_pos N)) hspos.ne'
    let ι : ℕ → Type := fun N ↦ Σ r : ℕ, intVecShell (k + 1) (r + N + 1)
    let t : ∀ N : ℕ, ι N → Set (UnitAddTorus (Fin m)) := fun N p ↦
      Metric.ball (torusProj (A *ᵥ (fun j ↦ (p.2.1 j : ℝ)))) (ψ ‖p.2.1‖)
    let rad : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (2 * ψ ((N + 1 : ℕ) : ℝ))
    have hrad_tendsto : Tendsto rad atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (2 * ψ ((N + 1 : ℕ) : ℝ))) atTop
          (𝓝 (ENNReal.ofReal (2 * 0))) :=
        (ENNReal.continuous_ofReal.tendsto (2 * 0)).comp (tendsto_const_nhds.mul hpsi_tendsto)
      simpa [rad] using h1
    have ht : ∀ᶠ N in atTop, ∀ p : ι N, Metric.ediam (t N p) ≤ rad N := by
      refine Eventually.of_forall fun N p ↦ ?_
      have hq_nn : intVecNatNorm p.2.1 = p.1 + N + 1 := (mem_intVecShell_iff p.2.1).1 p.2.2
      have hq_norm : ‖p.2.1‖ = ((p.1 + N + 1 : ℕ) : ℝ) := by
        rw [norm_intVec_eq_intVecNatNorm, hq_nn]
      have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      have hq_pos : (0 : ℝ) < ‖p.2.1‖ := by
        rw [hq_norm]
        exact_mod_cast Nat.succ_pos (p.1 + N)
      have hle_norm : ((N + 1 : ℕ) : ℝ) ≤ ‖p.2.1‖ := by
        rw [hq_norm]
        exact_mod_cast (by omega : N + 1 ≤ p.1 + N + 1)
      have hpsi_le : ψ ‖p.2.1‖ ≤ ψ ((N + 1 : ℕ) : ℝ) :=
        hψ.1 hN_pos hq_pos hle_norm
      have hpsi_nn : 0 ≤ ψ ‖p.2.1‖ := hψ.2 _ hq_pos
      have hdiam : Metric.diam (t N p) ≤ 2 * ψ ((N + 1 : ℕ) : ℝ) :=
        (Metric.diam_ball hpsi_nn).trans (by linarith)
      have hediam : Metric.ediam (t N p) = ENNReal.ofReal (Metric.diam (t N p)) := by
        change Metric.ediam (t N p) = ENNReal.ofReal (Metric.ediam (t N p)).toReal
        exact (ENNReal.ofReal_toReal Metric.isBounded_ball.ediam_ne_top).symm
      rw [hediam]
      exact ENNReal.ofReal_le_ofReal hdiam
    have hst : ∀ᶠ N in atTop, torusPsiApproximableSet A ψ ⊆ ⋃ p : ι N, t N p := by
      refine Eventually.of_forall fun N x hx ↦ ?_
      let S_le : Set (Fin (k + 1) → ℤ) :=
        ↑(Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
      have hdiff : ({q : Fin (k + 1) → ℤ |
          dist (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) x < ψ ‖q‖} \ S_le).Infinite :=
        hx.sdiff (Finset.finite_toSet _)
      rcases hdiff.nonempty with ⟨q, hq_ball, hq_not_le⟩
      have hgt_N : N < intVecNatNorm q := by
        by_contra hle_N
        push Not at hle_N
        apply hq_not_le
        simp only [S_le, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        rw [← abs_le]
        have hj_le : (q j).natAbs ≤ intVecNatNorm q :=
          Finset.le_sup (f := fun i ↦ (q i).natAbs) (Finset.mem_univ j)
        rw [← Int.natCast_natAbs]
        exact Int.ofNat_le.2 (hj_le.trans hle_N)
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hgt_N
      have hr' : intVecNatNorm q = r + N + 1 := by omega
      have hq_shell : q ∈ intVecShell (k + 1) (r + N + 1) := (mem_intVecShell_iff q).2 hr'
      have hmem_ball : x ∈ t N ⟨r, ⟨q, hq_shell⟩⟩ := by
        rw [Metric.mem_ball, dist_comm]
        exact hq_ball
      exact mem_iUnion.2 ⟨⟨r, ⟨q, hq_shell⟩⟩, hmem_ball⟩
    have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum
      s (torusPsiApproximableSet A ψ) rad hrad_tendsto t ht hst
    have hsumm_sigma_f : ∀ N : ℕ,
        Summable (fun p : Σ r : ℕ, intVecShell (k + 1) (r + N + 1) ↦ f p.2.1) := by
      intro N
      have h1 : ∀ r : ℕ, Summable (fun q : intVecShell (k + 1) (r + N + 1) ↦ f q.1) := fun _ ↦
        (hasSum_fintype _).summable
      have h2 : Summable (fun r : ℕ ↦ ∑' q : intVecShell (k + 1) (r + N + 1), f q.1) := by
        have hshift := (summable_nat_add_iff N).2 hsum_shells
        simpa [Nat.add_right_comm] using hshift
      exact (summable_sigma_of_nonneg (β := fun r : ℕ ↦ intVecShell (k + 1) (r + N + 1))
        (fun p ↦ hf_nonneg (p.1 + N) p.2)).2 ⟨h1, h2⟩
    let tailSum : ℕ → ℝ := fun N ↦ ∑' p : Σ r : ℕ, intVecShell (k + 1) (r + N + 1), f p.2.1
    have htail_eq : ∀ N : ℕ, tailSum N =
        ∑' r : ℕ, ∑' q : intVecShell (k + 1) (r + N + 1), f q.1 := fun N ↦
      (hsumm_sigma_f N).tsum_sigma
    have htail_tendsto : Tendsto tailSum atTop (𝓝 0) := by
      let S : ℕ → ℝ := fun m ↦ ∑' q : intVecShell (k + 1) (m + 1), f q.1
      have hsub_eq : tailSum =
          fun N : ℕ ↦ (∑' m : ℕ, S m) - ∑ j ∈ Finset.range N, S j := by
        ext N
        have hadd : (∑ j ∈ Finset.range N, S j) + tailSum N = ∑' m : ℕ, S m := by
          rw [htail_eq N]
          simpa [S, Nat.add_right_comm] using hsum_shells.sum_add_tsum_nat_add N
        exact eq_sub_of_add_eq' hadd
      rw [hsub_eq]
      have h1 : Tendsto (fun N : ℕ ↦ (∑' m : ℕ, S m) - ∑ j ∈ Finset.range N, S j) atTop
          (𝓝 ((∑' m : ℕ, S m) - ∑' m : ℕ, S m)) :=
        tendsto_const_nhds.sub hsum_shells.hasSum.tendsto_sum_nat
      have h0 : (∑' m : ℕ, S m) - ∑' m : ℕ, S m = 0 := sub_self _
      rwa [h0] at h1
    have htsum_le : ∀ N : ℕ,
        (∑' p : Σ r : ℕ, intVecShell (k + 1) (r + N + 1), Metric.ediam (t N p) ^ s) ≤
          ENNReal.ofReal ((2 : ℝ) ^ s * tailSum N) := by
      intro N
      have h2s_nn : 0 ≤ (2 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) s
      have hterm_le : ∀ p : Σ r : ℕ, intVecShell (k + 1) (r + N + 1),
          Metric.ediam (t N p) ^ s ≤
            ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (f p.2.1) := by
        intro p
        have hediam : Metric.ediam (t N p) = ENNReal.ofReal (Metric.diam (t N p)) := by
          change Metric.ediam (t N p) = ENNReal.ofReal (Metric.ediam (t N p)).toReal
          exact (ENNReal.ofReal_toReal Metric.isBounded_ball.ediam_ne_top).symm
        have hq_pos : 0 < ‖p.2.1‖ := norm_pos_iff.mpr (hshell_ne (p.1 + N) p.2)
        have hpsi_nn : 0 ≤ ψ ‖p.2.1‖ := hψ.2 _ hq_pos
        have hdiam : Metric.diam (t N p) ≤ 2 * ψ ‖p.2.1‖ := Metric.diam_ball hpsi_nn
        have hpow : (Metric.diam (t N p)) ^ s ≤ (2 : ℝ) ^ s * f p.2.1 := by
          calc
            (Metric.diam (t N p)) ^ s ≤ (2 * ψ ‖p.2.1‖) ^ s :=
              Real.rpow_le_rpow Metric.diam_nonneg hdiam hspos.le
            _ = (2 : ℝ) ^ s * f p.2.1 := Real.mul_rpow (by norm_num) hpsi_nn
        rw [hediam, ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hspos.le,
          ← ENNReal.ofReal_mul h2s_nn]
        exact ENNReal.ofReal_le_ofReal hpow
      have hofReal_tsum :
          ENNReal.ofReal (tailSum N) =
            ∑' p : Σ r : ℕ, intVecShell (k + 1) (r + N + 1), ENNReal.ofReal (f p.2.1) :=
        ENNReal.ofReal_tsum_of_nonneg (fun p ↦ hf_nonneg (p.1 + N) p.2) (hsumm_sigma_f N)
      calc
        (∑' p : Σ r : ℕ, intVecShell (k + 1) (r + N + 1), Metric.ediam (t N p) ^ s) ≤
            ∑' p : Σ r : ℕ, intVecShell (k + 1) (r + N + 1),
              ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (f p.2.1) :=
          tsum_le_tsum hterm_le
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) *
              ∑' p : Σ r : ℕ, intVecShell (k + 1) (r + N + 1), ENNReal.ofReal (f p.2.1) :=
          ENNReal.tsum_mul_left
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (tailSum N) := by rw [← hofReal_tsum]
        _ = ENNReal.ofReal ((2 : ℝ) ^ s * tailSum N) := (ENNReal.ofReal_mul h2s_nn).symm
    have hbound_tendsto :
        Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ s * tailSum N)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ s * tailSum N)) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ s * 0))) :=
        (ENNReal.continuous_ofReal.tendsto ((2 : ℝ) ^ s * 0)).comp
          (tendsto_const_nhds.mul htail_tendsto)
      simpa using h1
    have hliminf_le : Filter.liminf (fun N : ℕ ↦ ∑' p : ι N, Metric.ediam (t N p) ^ s) atTop ≤ 0 :=
      (Filter.liminf_le_liminf (Eventually.of_forall htsum_le)).trans_eq hbound_tendsto.liminf_eq
    exact nonpos_iff_eq_zero.1 (hle.trans hliminf_le)

/-- Convergent Khintchine–Groshev type Hausdorff measure bound on `[0, 1]ᵐ`: for `1 ≤ n`,
any `A ∈ M_{m,n}(ℝ)`, any nonnegative decreasing weight `ψ`, and `s ≥ 0`, if
`∑_{q ≥ 1} q^(n - 1) ψ(q)^s < ∞`, then `μH[s] (psiApproximableSet A ψ) = 0`. -/
theorem hausdorffMeasure_psiApproximableSet_eq_zero
    {m n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {ψ : ℝ → ℝ} (hψ : IsNonnegDecreasingWeight ψ)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1) * (ψ ((q + 1 : ℕ) : ℝ)) ^ s)) :
    μH[s] (psiApproximableSet A ψ) = 0 := by
  rw [hausdorffMeasure_psiApproximableSet_eq_zero_iff A ψ hs0]
  exact hausdorffMeasure_torusPsiApproximableSet_eq_zero hn A hψ hs0 hsum

end

end Papers.arxiv_2306_00847
