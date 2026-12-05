module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wen Huang, Song Shao, and Xiangdong Ye,
"A counterexample on polynomial multiple convergence without commutativity",
arXiv:2301.12409 (staged post-referee revision; initial arXiv date 2023-01-29),
https://arxiv.org/abs/2301.12409. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2301_12409.GrowthSeries
public import Papers.arxiv_2301_12409.SkewProduct

import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Orbit-Separation Set and Base-Set Selection on `𝕋`

Formalization of Lemma 2.5 and Corollary 2.6 in Huang, Shao, and Ye (`arXiv:2301.12409`).

## Main declarations

- `Papers.arxiv_2301_12409.distinctNonzeroOrbitSet`,
  `Papers.arxiv_2301_12409.measurableSet_distinctNonzeroOrbitSet`,
  `Papers.arxiv_2301_12409.tendsto_circleMeas_distinctNonzeroOrbitSet`,
  `Papers.arxiv_2301_12409.tendsto_circleMeas_distinctNonzeroOrbitSet_poly`:
  asymptotic full measure of points `y ∈ 𝕋` whose cocycle values `f_{h(n)}(y)` (`n ≥ N`) are
  all nonzero and pairwise distinct.
- `Papers.arxiv_2301_12409.exists_baseSet_measure_eq`: existence of a measurable subset
  `B ⊆ 𝕋` of prescribed measure `η ∈ (0, 1)` on which both `{g_{h₁(n)}(y)}_{n ≥ M}` and
  `{g_{h₂(n)}(y)}_{n ≥ M}` (`g = 2 f`) are nonzero and pairwise distinct.

## Source correspondence

`main.tex`:
- Lemma 2.5 (`\label{lem-1}`, lines 577–630): `distinctNonzeroOrbitSet`,
  `measurableSet_distinctNonzeroOrbitSet`, `tendsto_circleMeas_distinctNonzeroOrbitSet`,
  `tendsto_circleMeas_distinctNonzeroOrbitSet_poly`.
- Corollary 2.6 (`\label{cor-1}`, lines 636–649): `exists_baseSet_measure_eq`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_2301_12409

section OrbitDistinction

/-- Set `E_N(h) ⊆ 𝕋` of circle points `y` for which the Birkhoff sums `f_{h(n)}(y)` (`n ≥ N`)
are all nonzero and pairwise distinct. -/
def distinctNonzeroOrbitSet (f : Circle → ℤ) (α : Circle) (h : ℕ → ℤ) (N : ℕ) : Set Circle :=
  {y : Circle | ∀ n ≥ N,
    birkhoffSum (· + α) f (h n).toNat y ≠ 0 ∧
      ∀ k ≥ 1, birkhoffSum (· + α) f (h n).toNat y ≠
        birkhoffSum (· + α) f (h (n + k)).toNat y}

@[simp, grind =]
lemma mem_distinctNonzeroOrbitSet_iff {f : Circle → ℤ} {α : Circle} {h : ℕ → ℤ} {N : ℕ}
    {y : Circle} :
    y ∈ distinctNonzeroOrbitSet f α h N ↔
      ∀ n ≥ N, birkhoffSum (· + α) f (h n).toNat y ≠ 0 ∧
        ∀ k ≥ 1, birkhoffSum (· + α) f (h n).toNat y ≠
          birkhoffSum (· + α) f (h (n + k)).toNat y := Iff.rfl

private lemma measurable_birkhoffSum_circle {f : Circle → ℤ} (hf : Measurable f) (α : Circle)
    (m : ℕ) : Measurable (fun y : Circle ↦ birkhoffSum (· + α) f m y) := by
  unfold birkhoffSum
  refine Finset.measurable_sum (Finset.range m) fun i _ ↦ hf.comp ?_
  exact (measurable_id.add measurable_const).iterate i

private lemma iterate_add_right_circle (α : Circle) (m : ℕ) (y : Circle) :
    ((· + α) : Circle → Circle)^[m] y = y + m • α := by
  induction m generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, succ_nsmul, add_assoc, add_comm α]

private lemma birkhoffSum_add_nat (T : Circle → Circle) (f : Circle → ℤ) (m n : ℕ) (y : Circle) :
    birkhoffSum T f (m + n) y = birkhoffSum T f m y + birkhoffSum T f n (T^[m] y) := by
  induction m generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, birkhoffSum_succ', birkhoffSum_succ']
    simp only [Pi.add_apply, Function.comp_apply]
    rw [ih, add_assoc]
    congr 2

/-- For every measurable `f : Circle → ℤ`, `distinctNonzeroOrbitSet f α h N` is measurable. -/
theorem measurableSet_distinctNonzeroOrbitSet {f : Circle → ℤ} (hf : Measurable f) (α : Circle)
    (h : ℕ → ℤ) (N : ℕ) : MeasurableSet (distinctNonzeroOrbitSet f α h N) := by
  have heq : distinctNonzeroOrbitSet f α h N =
      ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        ({y : Circle | birkhoffSum (· + α) f (h n).toNat y ≠ 0} ∩
          ⋂ k : ℕ, ⋂ (_ : 1 ≤ k),
            {y : Circle | birkhoffSum (· + α) f (h n).toNat y ≠
              birkhoffSum (· + α) f (h (n + k)).toNat y}) := by
    ext y; simp
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.inter ?_ ?_
  · exact ((measurable_birkhoffSum_circle hf α (h n).toNat) (measurableSet_singleton 0)).compl
  · refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (measurableSet_eq_fun (measurable_birkhoffSum_circle hf α (h n).toNat)
      (measurable_birkhoffSum_circle hf α (h (n + k)).toNat)).compl

private lemma circleMeas_real_birkhoffSum_eq {f : Circle → ℤ} (hf : Measurable f) (α : Circle)
    {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b ≠ a) :
    circleMeas.real {y : Circle |
        birkhoffSum (· + α) f a.toNat y = birkhoffSum (· + α) f b.toNat y} =
      circleMeas.real {y : Circle | birkhoffSum (· + α) f |b - a|.toNat y = 0} := by
  have hshift : ∀ {u v : ℤ}, 1 ≤ u → u < v →
      circleMeas.real {y : Circle |
          birkhoffSum (· + α) f u.toNat y = birkhoffSum (· + α) f v.toNat y} =
        circleMeas.real {y : Circle | birkhoffSum (· + α) f (v - u).toNat y = 0} := by
    intro u v hu huv
    let d : ℕ := (v - u).toNat
    have hv_eq : v.toNat = u.toNat + d := by omega
    have hpre : {y : Circle |
        birkhoffSum (· + α) f u.toNat y = birkhoffSum (· + α) f v.toNat y} =
        (· + u.toNat • α) ⁻¹' {y : Circle | birkhoffSum (· + α) f d y = 0} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [hv_eq, birkhoffSum_add_nat, iterate_add_right_circle]
      omega
    have hmp : MeasurePreserving (· + u.toNat • α) circleMeas circleMeas := by
      rw [circleMeas_def]; exact measurePreserving_add_right AddCircle.haarAddCircle _
    have hm : MeasurableSet {y : Circle | birkhoffSum (· + α) f d y = 0} :=
      (measurable_birkhoffSum_circle hf α d) (measurableSet_singleton 0)
    rw [hpre, hmp.measureReal_preimage hm.nullMeasurableSet]
  rcases lt_or_gt_of_ne hab with hba | hab'
  · have habs : |b - a| = a - b := by rw [abs_of_neg (sub_neg.mpr hba), neg_sub]
    have heq : {y : Circle | birkhoffSum (· + α) f a.toNat y = birkhoffSum (· + α) f b.toNat y} =
        {y : Circle | birkhoffSum (· + α) f b.toNat y = birkhoffSum (· + α) f a.toNat y} := by
      ext y; exact eq_comm
    rw [habs, heq]
    exact hshift hb hba
  · have habs : |b - a| = b - a := abs_of_pos (sub_pos.mpr hab')
    rw [habs]
    exact hshift ha hab'

private lemma tendsto_tsum_tail_zero {u : ℕ → ℝ} (hu_sum : Summable u) :
    Tendsto (fun N : ℕ ↦ ∑' n : {n : ℕ // N ≤ n}, u n.1) atTop (𝓝 0) := by
  have heq : ∀ N : ℕ, (∑' n : {n : ℕ // N ≤ n}, u n.1) = ∑' k : ℕ, u (k + N) := by
    intro N
    let e : ℕ ≃ {n : ℕ // N ≤ n} :=
      { toFun := fun k ↦ ⟨k + N, Nat.le_add_left N k⟩
        invFun := fun n ↦ n.1 - N
        left_inv := fun k ↦ Nat.add_sub_cancel k N
        right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.2) }
    exact (e.tsum_eq fun n ↦ u n.1).symm
  simp_rw [heq]
  have hpart : ∀ N : ℕ, (∑' k : ℕ, u (k + N)) = (∑' i : ℕ, u i) - ∑ i ∈ Finset.range N, u i := by
    intro N
    linarith [hu_sum.sum_add_tsum_nat_add N]
  simp_rw [hpart]
  have hlim : Tendsto (fun N : ℕ ↦ (∑' i : ℕ, u i) - ∑ i ∈ Finset.range N, u i) atTop
      (𝓝 ((∑' i : ℕ, u i) - ∑' i : ℕ, u i)) :=
    tendsto_const_nhds.sub hu_sum.tendsto_sum_tsum_nat
  simpa using hlim

private lemma summable_subtype_ge_iff_local (u : ℕ → ℝ) (M : ℕ) :
    Summable (fun n : {n : ℕ // M ≤ n} ↦ u n.1) ↔ Summable u := by
  let e : ℕ ≃ {n : ℕ // M ≤ n} :=
    { toFun := fun m ↦ ⟨m + M, Nat.le_add_left M m⟩
      invFun := fun n ↦ n.1 - M
      left_inv := fun m ↦ Nat.add_sub_cancel m M
      right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.2) }
  exact (Equiv.summable_iff e).symm.trans (summable_nat_add_iff M)

private lemma summable_sub_ge {u : ℕ → ℝ} {N₁ N : ℕ} (hN : N₁ ≤ N)
    (hu : Summable (fun n : {n : ℕ // N₁ ≤ n} ↦ u n.1)) :
    Summable (fun n : {n : ℕ // N ≤ n} ↦ u n.1) := by
  let emb : {n : ℕ // N ≤ n} ↪ {n : ℕ // N₁ ≤ n} :=
    ⟨fun n ↦ ⟨n.1, hN.trans n.2⟩, fun _ _ hnm ↦ Subtype.ext (Subtype.mk.inj hnm)⟩
  exact hu.comp_injective emb.injective

private lemma summable_prod_ge {u : ℕ → ℕ → ℝ} {N₁ N : ℕ} (hN : N₁ ≤ N)
    (hu : Summable (fun p : {n : ℕ // N₁ ≤ n} × {k : ℕ // 1 ≤ k} ↦ u p.1.1 p.2.1)) :
    Summable (fun p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k} ↦ u p.1.1 p.2.1) := by
  let emb : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k} ↪ {n : ℕ // N₁ ≤ n} × {k : ℕ // 1 ≤ k} :=
    ⟨fun p ↦ (⟨p.1.1, hN.trans p.1.2⟩, p.2), fun p q hpq ↦ by
      cases p; cases q
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hpq
      obtain ⟨h1, h2⟩ := hpq
      exact Prod.ext (Subtype.ext h1) (Subtype.ext (congrArg Subtype.val h2))⟩
  exact hu.comp_injective emb.injective

private lemma circleMeas_real_iUnion_le {ι : Type*} [Countable ι] (A : ι → Set Circle)
    {u : ι → ℝ} (hu_sum : Summable u) (hle : ∀ i, circleMeas.real (A i) ≤ u i) :
    circleMeas.real (⋃ i, A i) ≤ ∑' i, u i := by
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ le_trans measureReal_nonneg (hle i)
  have h1 : circleMeas (⋃ i, A i) ≤ ∑' i, circleMeas (A i) := measure_iUnion_le A
  have h2 : (∑' i, circleMeas (A i)) ≤ ∑' i, ENNReal.ofReal (u i) := by
    refine tsum_le_tsum fun i ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top circleMeas (A i))]
    exact ENNReal.ofReal_le_ofReal (hle i)
  have h3 : (∑' i, ENNReal.ofReal (u i)) = ENNReal.ofReal (∑' i, u i) :=
    (ENNReal.ofReal_tsum_of_nonneg hu_nn hu_sum).symm
  have h4 : circleMeas (⋃ i, A i) ≤ ENNReal.ofReal (∑' i, u i) := (h1.trans h2).trans_eq h3
  calc circleMeas.real (⋃ i, A i)
      ≤ (ENNReal.ofReal (∑' i, u i)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h4
    _ = ∑' i, u i := ENNReal.toReal_ofReal (tsum_nonneg hu_nn)

private lemma circleMeas_real_compl {s : Set Circle} (hs : MeasurableSet s) :
    circleMeas.real sᶜ = 1 - circleMeas.real s := by
  have hle : circleMeas s ≤ circleMeas Set.univ := measure_mono (Set.subset_univ s)
  simp only [Measure.real, measure_compl hs (measure_ne_top circleMeas s), measure_univ]
  rw [ENNReal.toReal_sub_of_le (by simpa using hle) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- **Lemma 2.5**: if `f : 𝕋 → ℤ` satisfies the lattice local CLT and
`h : ℕ → ℤ` has reciprocal-square-root difference summability, then
`lim_{N → ∞} m(E_N(h)) = 1`. -/
theorem tendsto_circleMeas_distinctNonzeroOrbitSet {f : Circle → ℤ} (hf : Measurable f)
    (α : Circle) {v : ℝ}
    (hCLT : SatisfiesLatticeLocalCLTWith circleMeas (fun n y ↦ birkhoffSum (· + α) f n y) v)
    {h : ℕ → ℤ} (hh : HasSqrtDiffSummability h) :
    Tendsto (fun N : ℕ ↦ circleMeas (distinctNonzeroOrbitSet f α h N)) atTop (𝓝 1) := by
  obtain ⟨N₁, hN₁, hpos, hdiff_ne, hsum_d, hsum_v⟩ := hh
  obtain ⟨N₂, hN₂, C, hC, hbound⟩ := measureReal_eq_le_const_div_sqrt_of_localCLT hCLT
  let ε : ℝ := (Real.sqrt (N₂ : ℝ))⁻¹
  have hε : 0 < ε := by positivity
  have hfin_v : {n : {n : ℕ // N₁ ≤ n} | ε ≤ (Real.sqrt (h n.1 : ℝ))⁻¹}.Finite := by
    have ht := hsum_v.tendsto_cofinite_zero
    rw [Metric.tendsto_nhds] at ht
    have ht' := ht ε hε
    simp only [Real.dist_eq, sub_zero, one_div] at ht'
    simpa [ε, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] using ht'
  have hfin_d : {p : {n : ℕ // N₁ ≤ n} × {k : ℕ // 1 ≤ k} |
      ε ≤ (Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|)⁻¹}.Finite := by
    have ht := hsum_d.tendsto_cofinite_zero
    rw [Metric.tendsto_nhds] at ht
    have ht' := ht ε hε
    simp only [Real.dist_eq, sub_zero, one_div] at ht'
    simpa [ε, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] using ht'
  let N₃ : ℕ := max N₁ (max (hfin_v.toFinset.sup (fun n ↦ n.1) + 1)
    (hfin_d.toFinset.sup (fun p ↦ p.1.1) + 1))
  have hN₃_ge : ∀ n ≥ N₃, N₂ ≤ (h n).toNat ∧ ∀ k ≥ 1, N₂ ≤ |h (n + k) - h n|.toNat := by
    intro n hn
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hnot_v : (⟨n, hn1⟩ : {n : ℕ // N₁ ≤ n}) ∉ hfin_v.toFinset := by
      intro hmem
      have hle : n ≤ hfin_v.toFinset.sup (fun m ↦ m.1) :=
        Finset.le_sup (f := fun m : {n : ℕ // N₁ ≤ n} ↦ m.1) hmem
      have : hfin_v.toFinset.sup (fun m ↦ m.1) + 1 ≤ n :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      omega
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hnot_v
    have hsqrt_v : Real.sqrt (N₂ : ℝ) < Real.sqrt (h n : ℝ) := by
      have hpos_v : 0 < Real.sqrt (h n : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le zero_lt_one (hpos n hn1))
      exact (inv_lt_inv₀ hpos_v (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))).mp hnot_v
    have hcast_v : (N₂ : ℝ) < (h n : ℝ) :=
      (Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg N₂)).mp hsqrt_v
    have hint_v : (N₂ : ℤ) ≤ h n := by exact_mod_cast hcast_v.le
    refine ⟨(Int.le_toNat (le_trans zero_le_one (hpos n hn1))).mpr hint_v, fun k hk ↦ ?_⟩
    have hnot_d : ((⟨n, hn1⟩, ⟨k, hk⟩) : {n : ℕ // N₁ ≤ n} × {k : ℕ // 1 ≤ k}) ∉
        hfin_d.toFinset := by
      intro hmem
      have hle : n ≤ hfin_d.toFinset.sup (fun p ↦ p.1.1) :=
        Finset.le_sup (f := fun p : {n : ℕ // N₁ ≤ n} × {k : ℕ // 1 ≤ k} ↦ p.1.1) hmem
      have : hfin_d.toFinset.sup (fun p ↦ p.1.1) + 1 ≤ n :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hn)
      omega
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hnot_d
    have hdiff_pos : (0 : ℝ) < |(h (n + k) : ℝ) - (h n : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hdiff_ne n hn1 k hk))
    have hsqrt_d : Real.sqrt (N₂ : ℝ) < Real.sqrt |(h (n + k) : ℝ) - (h n : ℝ)| :=
      (inv_lt_inv₀ (Real.sqrt_pos.mpr hdiff_pos)
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))).mp hnot_d
    have hcast_d : (N₂ : ℝ) < |(h (n + k) : ℝ) - (h n : ℝ)| :=
      (Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg N₂)).mp hsqrt_d
    have hint_d : (N₂ : ℤ) ≤ |h (n + k) - h n| := by exact_mod_cast hcast_d.le
    exact (Int.le_toNat (abs_nonneg _)).mpr hint_d
  let ud : ℕ → ℝ := fun n ↦
    if N₁ ≤ n then
      ∑' k : {k : ℕ // 1 ≤ k}, (1 : ℝ) / Real.sqrt |(h (n + k.1) : ℝ) - (h n : ℝ)|
    else 0
  let uv : ℕ → ℝ := fun n ↦
    if N₁ ≤ n then (1 : ℝ) / Real.sqrt (h n : ℝ) else 0
  have hud_sum : Summable ud := by
    rw [← summable_subtype_ge_iff_local ud N₁]
    have heq : (fun n : {n : ℕ // N₁ ≤ n} ↦ ud n.1) =
        fun n ↦ ∑' k : {k : ℕ // 1 ≤ k},
          (1 : ℝ) / Real.sqrt |(h (n.1 + k.1) : ℝ) - (h n.1 : ℝ)| := by
      ext n; simp [ud, n.2]
    rw [heq]
    exact hsum_d.prod
  have huv_sum : Summable uv := by
    rw [← summable_subtype_ge_iff_local uv N₁]
    have heq : (fun n : {n : ℕ // N₁ ≤ n} ↦ uv n.1) =
        fun n ↦ (1 : ℝ) / Real.sqrt (h n.1 : ℝ) := by
      ext n; simp [uv, n.2]
    rw [heq]
    exact hsum_v
  let bad : ℕ → Set Circle := fun N ↦
    (⋃ p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k},
      {y : Circle | birkhoffSum (· + α) f (h p.1.1).toNat y =
        birkhoffSum (· + α) f (h (p.1.1 + p.2.1)).toNat y}) ∪
    (⋃ n : {n : ℕ // N ≤ n}, {y : Circle | birkhoffSum (· + α) f (h n.1).toNat y = 0})
  have hcompl : ∀ N : ℕ, (distinctNonzeroOrbitSet f α h N)ᶜ = bad N := by
    intro N; ext y
    simp only [distinctNonzeroOrbitSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      not_and_or, not_ne_iff, ge_iff_le, exists_or, Set.mem_union, Set.mem_iUnion,
      Prod.exists, Subtype.exists, exists_prop, bad]
    exact or_comm
  have hbad_le : ∀ N ≥ N₃, circleMeas.real (bad N) ≤
      C * (∑' n : {n : ℕ // N ≤ n}, ud n.1) + C * (∑' n : {n : ℕ // N ≤ n}, uv n.1) := by
    intro N hN
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
    have hsum_dN := summable_prod_ge (u := fun n k ↦
      (1 : ℝ) / Real.sqrt |(h (n + k) : ℝ) - (h n : ℝ)|) hN1 hsum_d
    have hsum_vN := summable_sub_ge (u := fun n ↦ (1 : ℝ) / Real.sqrt (h n : ℝ)) hN1 hsum_v
    have hterm_d : ∀ p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k},
        circleMeas.real {y : Circle | birkhoffSum (· + α) f (h p.1.1).toNat y =
          birkhoffSum (· + α) f (h (p.1.1 + p.2.1)).toNat y} ≤
        C * ((1 : ℝ) / Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|) := by
      intro p
      obtain ⟨_, hd_ge⟩ := hN₃_ge p.1.1 (hN.trans p.1.2)
      have hn1 : N₁ ≤ p.1.1 := hN1.trans p.1.2
      have hnk1 : N₁ ≤ p.1.1 + p.2.1 := le_add_right hn1
      rw [circleMeas_real_birkhoffSum_eq hf α (hpos _ hn1) (hpos _ hnk1)
        (hdiff_ne _ hn1 _ p.2.2)]
      have hcast : ((|h (p.1.1 + p.2.1) - h p.1.1|.toNat : ℕ) : ℝ) =
          |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)| := by
        rw [← Int.cast_natCast, Int.ofNat_toNat, max_eq_left (abs_nonneg _), Int.cast_abs,
          Int.cast_sub]
      calc circleMeas.real {y : Circle |
            birkhoffSum (· + α) f |h (p.1.1 + p.2.1) - h p.1.1|.toNat y = 0}
          ≤ C / Real.sqrt (|h (p.1.1 + p.2.1) - h p.1.1|.toNat : ℝ) :=
            hbound _ (hd_ge _ p.2.2) 0
        _ = C * ((1 : ℝ) / Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|) := by
            rw [hcast, mul_one_div]
    have hterm_v : ∀ n : {n : ℕ // N ≤ n},
        circleMeas.real {y : Circle | birkhoffSum (· + α) f (h n.1).toNat y = 0} ≤
        C * ((1 : ℝ) / Real.sqrt (h n.1 : ℝ)) := by
      intro n
      obtain ⟨hv_ge, _⟩ := hN₃_ge n.1 (hN.trans n.2)
      have hn1 : N₁ ≤ n.1 := hN1.trans n.2
      have hcast : (((h n.1).toNat : ℕ) : ℝ) = (h n.1 : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_toNat, max_eq_left (le_trans zero_le_one (hpos _ hn1))]
      calc circleMeas.real {y : Circle | birkhoffSum (· + α) f (h n.1).toNat y = 0}
          ≤ C / Real.sqrt ((h n.1).toNat : ℝ) := hbound _ hv_ge 0
        _ = C * ((1 : ℝ) / Real.sqrt (h n.1 : ℝ)) := by rw [hcast, mul_one_div]
    have h1 := circleMeas_real_iUnion_le
      (fun p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k} ↦
        {y : Circle | birkhoffSum (· + α) f (h p.1.1).toNat y =
          birkhoffSum (· + α) f (h (p.1.1 + p.2.1)).toNat y})
      (hsum_dN.mul_left C) hterm_d
    have h2 := circleMeas_real_iUnion_le
      (fun n : {n : ℕ // N ≤ n} ↦ {y : Circle | birkhoffSum (· + α) f (h n.1).toNat y = 0})
      (hsum_vN.mul_left C) hterm_v
    have hprod_eq : (∑' p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k},
        (1 : ℝ) / Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|) =
        ∑' n : {n : ℕ // N ≤ n}, ud n.1 := by
      rw [hsum_dN.tsum_prod]
      refine tsum_congr fun n ↦ ?_
      simp [ud, hN1.trans n.2]
    have hv_eq : (∑' n : {n : ℕ // N ≤ n}, (1 : ℝ) / Real.sqrt (h n.1 : ℝ)) =
        ∑' n : {n : ℕ // N ≤ n}, uv n.1 := by
      refine tsum_congr fun n ↦ ?_
      simp [uv, hN1.trans n.2]
    calc circleMeas.real (bad N)
        ≤ circleMeas.real (⋃ p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k},
            {y : Circle | birkhoffSum (· + α) f (h p.1.1).toNat y =
              birkhoffSum (· + α) f (h (p.1.1 + p.2.1)).toNat y}) +
          circleMeas.real (⋃ n : {n : ℕ // N ≤ n},
            {y : Circle | birkhoffSum (· + α) f (h n.1).toNat y = 0}) :=
          measureReal_union_le _ _
      _ ≤ (∑' p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k},
            C * ((1 : ℝ) / Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|)) +
          (∑' n : {n : ℕ // N ≤ n}, C * ((1 : ℝ) / Real.sqrt (h n.1 : ℝ))) :=
          add_le_add h1 h2
      _ = C * (∑' n : {n : ℕ // N ≤ n}, ud n.1) + C * (∑' n : {n : ℕ // N ≤ n}, uv n.1) := by
          rw [tsum_mul_left, tsum_mul_left, hprod_eq, hv_eq]
  have hbad_real_tendsto : Tendsto (fun N : ℕ ↦ circleMeas.real (bad N)) atTop (𝓝 0) := by
    have ht_rhs : Tendsto (fun N : ℕ ↦
        C * (∑' n : {n : ℕ // N ≤ n}, ud n.1) + C * (∑' n : {n : ℕ // N ≤ n}, uv n.1))
        atTop (𝓝 0) := by
      have ht1 := (tendsto_tsum_tail_zero hud_sum).const_mul C
      have ht2 := (tendsto_tsum_tail_zero huv_sum).const_mul C
      simpa using ht1.add ht2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_rhs
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop N₃).mono fun N hN ↦ hbad_le N hN)
  have hreal_tendsto : Tendsto (fun N : ℕ ↦ circleMeas.real (distinctNonzeroOrbitSet f α h N))
      atTop (𝓝 1) := by
    have hprob : ∀ N : ℕ, circleMeas.real (distinctNonzeroOrbitSet f α h N) =
        1 - circleMeas.real (bad N) := by
      intro N
      rw [← hcompl N, circleMeas_real_compl (measurableSet_distinctNonzeroOrbitSet hf α h N),
        sub_sub_cancel]
    simp_rw [hprob]
    simpa using tendsto_const_nhds.sub hbad_real_tendsto
  have hofReal : (fun N : ℕ ↦ circleMeas (distinctNonzeroOrbitSet f α h N)) =
      fun N : ℕ ↦ ENNReal.ofReal (circleMeas.real (distinctNonzeroOrbitSet f α h N)) := by
    ext N; exact (ENNReal.ofReal_toReal (measure_ne_top circleMeas _)).symm
  rw [hofReal]
  simpa using ENNReal.tendsto_ofReal hreal_tendsto

/-- **Lemma 2.5** specialized to integer polynomials `p : Polynomial ℤ` of
degree at least `5` with positive leading coefficient. -/
theorem tendsto_circleMeas_distinctNonzeroOrbitSet_poly {f : Circle → ℤ} (hf : Measurable f)
    (α : Circle) {v : ℝ}
    (hCLT : SatisfiesLatticeLocalCLTWith circleMeas (fun n y ↦ birkhoffSum (· + α) f n y) v)
    {p : Polynomial ℤ} (hdeg : 5 ≤ p.natDegree) (hlc : 0 < p.leadingCoeff) :
    Tendsto (fun N : ℕ ↦
      circleMeas (distinctNonzeroOrbitSet f α (fun n : ℕ ↦ p.eval (n : ℤ)) N)) atTop (𝓝 1) :=
  tendsto_circleMeas_distinctNonzeroOrbitSet hf α hCLT (hasSqrtDiffSummability_poly hlc hdeg)

private lemma birkhoffSum_two_mul (f : Circle → ℤ) (α : Circle) (m : ℕ) (y : Circle) :
    birkhoffSum (· + α) (fun z ↦ 2 * f z) m y = 2 * birkhoffSum (· + α) f m y := by
  simp [birkhoffSum, Finset.mul_sum]

private lemma distinctNonzeroOrbitSet_two_mul (f : Circle → ℤ) (α : Circle) (h : ℕ → ℤ) (N : ℕ) :
    distinctNonzeroOrbitSet (fun z ↦ 2 * f z) α h N = distinctNonzeroOrbitSet f α h N := by
  ext y
  simp only [mem_distinctNonzeroOrbitSet_iff, birkhoffSum_two_mul]
  constructor <;> intro hy n hn <;> obtain ⟨h0, hk⟩ := hy n hn <;>
    exact ⟨by omega, fun k hk1 ↦ by have := hk k hk1; omega⟩

/-- **Corollary 2.6**: for any `η ∈ (0, 1)` and any two sequences `h₁, h₂` with
reciprocal-square-root difference summability, there exist a measurable subset `B ⊆ 𝕋` with
`m(B) = η` and an index `M ≥ 1` such that for all `y ∈ B` and `j ∈ {1, 2}`, the terms
`{g_{h_j(n)}(y)}_{n ≥ M}` (`g = 2 f`) are all nonzero and pairwise distinct. -/
theorem exists_baseSet_measure_eq {f : Circle → ℤ} (hf : Measurable f) (α : Circle) {v : ℝ}
    (hCLT : SatisfiesLatticeLocalCLTWith circleMeas (fun n y ↦ birkhoffSum (· + α) f n y) v)
    {h₁ h₂ : ℕ → ℤ} (hh₁ : HasSqrtDiffSummability h₁) (hh₂ : HasSqrtDiffSummability h₂)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ B : Set Circle, MeasurableSet B ∧ circleMeas.real B = η ∧ ∃ M : ℕ, 1 ≤ M ∧
      (∀ n ≥ M, 1 ≤ h₁ n ∧ 1 ≤ h₂ n) ∧
      ∀ y ∈ B,
        (∀ n ≥ M, birkhoffSum (· + α) (fun z ↦ 2 * f z) (h₁ n).toNat y ≠ 0 ∧
          ∀ k ≥ 1, birkhoffSum (· + α) (fun z ↦ 2 * f z) (h₁ n).toNat y ≠
            birkhoffSum (· + α) (fun z ↦ 2 * f z) (h₁ (n + k)).toNat y) ∧
        (∀ n ≥ M, birkhoffSum (· + α) (fun z ↦ 2 * f z) (h₂ n).toNat y ≠ 0 ∧
          ∀ k ≥ 1, birkhoffSum (· + α) (fun z ↦ 2 * f z) (h₂ n).toNat y ≠
            birkhoffSum (· + α) (fun z ↦ 2 * f z) (h₂ (n + k)).toNat y) := by
  let E₁ : ℕ → Set Circle := distinctNonzeroOrbitSet f α h₁
  let E₂ : ℕ → Set Circle := distinctNonzeroOrbitSet f α h₂
  have hE₁ : Tendsto (fun N ↦ circleMeas.real (E₁ N)) atTop (𝓝 1) := by
    simpa [Measure.real, Function.comp_def, E₁] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
        (tendsto_circleMeas_distinctNonzeroOrbitSet hf α hCLT hh₁)
  have hE₂ : Tendsto (fun N ↦ circleMeas.real (E₂ N)) atTop (𝓝 1) := by
    simpa [Measure.real, Function.comp_def, E₂] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
        (tendsto_circleMeas_distinctNonzeroOrbitSet hf α hCLT hh₂)
  have hcompl₁ : Tendsto (fun N ↦ circleMeas.real (E₁ N)ᶜ) atTop (𝓝 0) := by
    have heq : (fun N ↦ circleMeas.real (E₁ N)ᶜ) = fun N ↦ 1 - circleMeas.real (E₁ N) := by
      ext N; exact circleMeas_real_compl (measurableSet_distinctNonzeroOrbitSet hf α h₁ N)
    rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hE₁
  have hcompl₂ : Tendsto (fun N ↦ circleMeas.real (E₂ N)ᶜ) atTop (𝓝 0) := by
    have heq : (fun N ↦ circleMeas.real (E₂ N)ᶜ) = fun N ↦ 1 - circleMeas.real (E₂ N) := by
      ext N; exact circleMeas_real_compl (measurableSet_distinctNonzeroOrbitSet hf α h₂ N)
    rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hE₂
  have hinter_compl : Tendsto (fun N ↦ circleMeas.real (E₁ N ∩ E₂ N)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hcompl₁.add hcompl₂) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun N ↦ ?_)
    rw [Set.compl_inter]
    exact measureReal_union_le _ _
  have hinter : Tendsto (fun N ↦ circleMeas.real (E₁ N ∩ E₂ N)) atTop (𝓝 1) := by
    have heq : (fun N ↦ circleMeas.real (E₁ N ∩ E₂ N)) =
        fun N ↦ 1 - circleMeas.real (E₁ N ∩ E₂ N)ᶜ := by
      ext N
      have hm : MeasurableSet (E₁ N ∩ E₂ N) :=
        (measurableSet_distinctNonzeroOrbitSet hf α h₁ N).inter
          (measurableSet_distinctNonzeroOrbitSet hf α h₂ N)
      rw [circleMeas_real_compl hm, sub_sub_cancel]
    rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinter_compl
  obtain ⟨N₁, hN₁, hpos₁, _, _, _⟩ := hh₁
  obtain ⟨N₂, hN₂, hpos₂, _, _, _⟩ := hh₂
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hinter.eventually (eventually_gt_nhds hη1))
  let M : ℕ := max N₃ (max N₁ N₂)
  have hM_meas : MeasurableSet (E₁ M ∩ E₂ M) :=
    (measurableSet_distinctNonzeroOrbitSet hf α h₁ M).inter
      (measurableSet_distinctNonzeroOrbitSet hf α h₂ M)
  have hM_le : ENNReal.ofReal η ≤ circleMeas (E₁ M ∩ E₂ M) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top circleMeas (E₁ M ∩ E₂ M))]
    exact ENNReal.ofReal_le_ofReal (hN₃ M (le_max_left _ _)).le
  obtain ⟨B, hBsub, hBmeas, hBμ⟩ :=
    circleMeas.exists_subset_measure_eq_of_nullSingleton hM_meas (measure_ne_top circleMeas _) hM_le
  refine ⟨B, hBmeas, ?_, M, le_trans hN₁ ((le_max_left _ _).trans (le_max_right _ _)),
    fun n hn ↦ ⟨hpos₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)),
      hpos₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))⟩, fun y hy ↦ ?_⟩
  · simp [Measure.real, hBμ, ENNReal.toReal_ofReal hη0.le]
  · obtain ⟨hy₁, hy₂⟩ := hBsub hy
    dsimp only [E₁, E₂] at hy₁ hy₂
    rw [← distinctNonzeroOrbitSet_two_mul] at hy₁ hy₂
    exact ⟨hy₁, hy₂⟩

end OrbitDistinction

end Papers.arxiv_2301_12409
