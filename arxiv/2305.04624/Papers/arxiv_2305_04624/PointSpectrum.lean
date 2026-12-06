module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Patra, Jyoti Rani, Sanjay Kumar
   Mahto, "Spectral properties of the Rhaly operator on weighted null sequence spaces and
   associated operator ideals", arXiv:2305.04624, https://arxiv.org/abs/2305.04624. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.BanachDualSpectrum
public import Papers.arxiv_2305_04624.WeightedC0Rhaly

import Papers.arxiv_2305_04624.SpectralAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Point Spectrum and Transpose Point Spectrum of the Rhaly Operator on $c_0(s)$

Formalizes the spectral sets $S$, $A_1$, and $A_2$, the point spectrum of `rhalyOp` on
`SequenceSpace.WeightedC0 s hs ℂ`, the unconditional remarks and Cesàro specialization, and the
point spectrum and disk localization of `ContinuousLinearMap.precomp ℂ (rhalyOp ...)` from
`arXiv:2305.04624` (`arXiv:2305.04624v1`) under standard Lean axioms.

## Main declarations

* **Spectral sets**: `rhalyDiagSet`, `closure_rhalyDiagSet`, `rhalyPointSpecSet`,
  `rhalyDualPointSpecSet`, `tendsto_nat_mul_iff_succ_mul`, `re_inv_ofReal_eq`.
* **Point spectrum of $R_a$**: `pointSpectrum_rhalyOp_subset_rhalyDiagSet`,
  `zero_notMem_pointSpectrum_rhalyOp`, `mem_pointSpectrum_rhalyOp_iff_tailProd`,
  `pointSpectrum_rhalyOp_eq`, `rhalyDiagSet_gt_chi_subset_pointSpectrum`,
  `mem_pointSpectrum_rhalyOp_of_le`, `cesaro_unweighted_memMatrixClass`,
  `pointSpectrum_cesaro_unweighted_eq_empty`.
* **Transpose point spectrum**: `zero_notMem_pointSpectrum_precomp_rhalyOp`,
  `rhalyDiagSet_subset_pointSpectrum_precomp_rhalyOp`, `mem_pointSpectrum_precomp_rhalyOp_iff`,
  `pointSpectrum_precomp_rhalyOp_eq`, `pointSpectrum_precomp_rhalyOp_subset_openDisk_union`,
  `pointSpectrum_precomp_rhalyOp_subset_closedDisk_union`.

## Source correspondence & Formalization Notes

Corresponds to `Manuscript.tex:447-574` (Theorem 4.3, Remark 4.4(i)–(iii), Theorem 4.5, Remark 4.6,
and Lemma 4.7) and `Manuscript.tex:738-750` ($A_1$, $A_2$, Theorem 4.9(i)–(ii)). Power-weight
characterizations invoking Lemmas 4.1 or 4.2 carry the bounded partial-sum hypothesis `hpsum`
from `SpectralAsymptotics`; Remark 4.4(i)–(iii), Theorem 4.5(i)–(ii),
`mem_pointSpectrum_rhalyOp_iff_tailProd`, and
`pointSpectrum_precomp_rhalyOp_subset_closedDisk_union` hold unconditionally without `hpsum`.
-/

namespace Papers.arxiv_2305_04624

public section

open Filter Topology SequenceSpace
open scoped BigOperators

/-! ### Section 1: Spectral Sets `S`, `A₁`, `A₂` and Basic API -/

section SpectralSets

private lemma tendsto_ofReal_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (a n : ℂ)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp ha
  rw [Complex.ofReal_zero] at h; exact h.congr fun _ ↦ rfl

/-- Diagonal entry set `S = {(a n : ℂ) | n : ℕ}` of a real Rhaly sequence `a : ℕ → ℝ`. -/
def rhalyDiagSet (a : ℕ → ℝ) : Set ℂ := Set.range fun n : ℕ ↦ (a n : ℂ)

/-- Definitional unfolding of `rhalyDiagSet`. -/
theorem rhalyDiagSet_def (a : ℕ → ℝ) : rhalyDiagSet a = Set.range fun n : ℕ ↦ (a n : ℂ) := (rfl)

@[simp] theorem mem_rhalyDiagSet_iff (a : ℕ → ℝ) (lam : ℂ) :
    lam ∈ rhalyDiagSet a ↔ ∃ n : ℕ, (a n : ℂ) = lam := by rw [rhalyDiagSet_def, Set.mem_range]

/-- For a strictly positive sequence `a : ℕ → ℝ`, `0` does not belong to `rhalyDiagSet a`. -/
theorem zero_notMem_rhalyDiagSet {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) : (0 : ℂ) ∉ rhalyDiagSet a :=
  fun ⟨n, hn⟩ ↦ (ha_pos n).ne' (Complex.ofReal_eq_zero.mp hn)

/-- If `((n : ℝ) + 1) * a n → χ`, then `closure (rhalyDiagSet a) = insert 0 (rhalyDiagSet a)`. -/
theorem closure_rhalyDiagSet {a : ℕ → ℝ} {χ : ℝ}
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ)) :
    closure (rhalyDiagSet a) = insert (0 : ℂ) (rhalyDiagSet a) := by
  have ha_c := tendsto_ofReal_zero (tendsto_zero_of_mul_tendsto ha_lim); rw [rhalyDiagSet_def]
  exact subset_antisymm
    (closure_minimal (Set.subset_insert _ _) ha_c.isCompact_insert_range.isClosed)
    (Set.insert_subset_iff.mpr
      ⟨mem_closure_of_tendsto ha_c (Eventually.of_forall fun n ↦ ⟨n, rfl⟩), subset_closure⟩)

/-- Point-spectrum set `A₁` of `R_a` (`a n * s n * (n + 1) ^ ((lam⁻¹).re * χ) → 0`). -/
def rhalyPointSpecSet (a s : ℕ → ℝ) (χ : ℝ) : Set ℂ :=
  {lam ∈ rhalyDiagSet a |
    Tendsto (fun n : ℕ ↦ a n * s n * ((n : ℝ) + 1) ^ ((lam⁻¹).re * χ)) atTop (𝓝 0)}

/-- Definitional unfolding of `rhalyPointSpecSet`. -/
theorem rhalyPointSpecSet_def (a s : ℕ → ℝ) (χ : ℝ) :
    rhalyPointSpecSet a s χ = {lam ∈ rhalyDiagSet a |
      Tendsto (fun n : ℕ ↦ a n * s n * ((n : ℝ) + 1) ^ ((lam⁻¹).re * χ)) atTop (𝓝 0)} := (rfl)

@[simp] theorem mem_rhalyPointSpecSet_iff (a s : ℕ → ℝ) (χ : ℝ) (lam : ℂ) :
    lam ∈ rhalyPointSpecSet a s χ ↔ lam ∈ rhalyDiagSet a ∧
      Tendsto (fun n : ℕ ↦ a n * s n * ((n : ℝ) + 1) ^ ((lam⁻¹).re * χ)) atTop (𝓝 0) := Iff.rfl

/-- Every element of `rhalyPointSpecSet a s χ` lies in `rhalyDiagSet a`. -/
theorem rhalyPointSpecSet_subset_rhalyDiagSet (a s : ℕ → ℝ) (χ : ℝ) :
    rhalyPointSpecSet a s χ ⊆ rhalyDiagSet a := fun _ h ↦ h.1

/-- Off-diagonal transpose point-spectrum set `A₂` (`lam ∉ rhalyDiagSet a ∪ {0}`). -/
def rhalyDualPointSpecSet (a s : ℕ → ℝ) (χ : ℝ) : Set ℂ :=
  {lam ∈ (rhalyDiagSet a ∪ {(0 : ℂ)})ᶜ |
    Summable fun n : ℕ ↦ (s n * ((n : ℝ) + 1) ^ ((lam⁻¹).re * χ))⁻¹}

/-- Definitional unfolding of `rhalyDualPointSpecSet`. -/
theorem rhalyDualPointSpecSet_def (a s : ℕ → ℝ) (χ : ℝ) :
    rhalyDualPointSpecSet a s χ = {lam ∈ (rhalyDiagSet a ∪ {(0 : ℂ)})ᶜ |
      Summable fun n : ℕ ↦ (s n * ((n : ℝ) + 1) ^ ((lam⁻¹).re * χ))⁻¹} := (rfl)

@[simp] theorem mem_rhalyDualPointSpecSet_iff (a s : ℕ → ℝ) (χ : ℝ) (lam : ℂ) :
    lam ∈ rhalyDualPointSpecSet a s χ ↔ lam ∉ rhalyDiagSet a ∧ lam ≠ 0 ∧
      Summable fun n : ℕ ↦ (s n * ((n : ℝ) + 1) ^ ((lam⁻¹).re * χ))⁻¹ := by
  rw [rhalyDualPointSpecSet_def]; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union,
    Set.mem_singleton_iff, not_or, ne_eq, and_assoc]

/-- `rhalyDualPointSpecSet a s χ` and `rhalyDiagSet a` are disjoint. -/
theorem disjoint_rhalyDualPointSpecSet_rhalyDiagSet (a s : ℕ → ℝ) (χ : ℝ) :
    Disjoint (rhalyDualPointSpecSet a s χ) (rhalyDiagSet a) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ ((mem_rhalyDualPointSpecSet_iff a s χ _).mp h1).1 h2

/-- Equivalence between `n * a n → χ` and `((n : ℝ) + 1) * a n → χ` on `ℕ`. -/
theorem tendsto_nat_mul_iff_succ_mul {a : ℕ → ℝ} {χ : ℝ} :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 χ) ↔
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hshift : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * a (m + 1)) atTop (𝓝 χ) :=
      (h.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by dsimp; push_cast; rfl
    have ha0 := (tendsto_add_atTop_iff_nat 1).mp (tendsto_zero_of_mul_tendsto hshift)
    simpa only [add_zero] using (h.add ha0).congr fun n ↦ by ring
  · simpa only [sub_zero] using (h.sub (tendsto_zero_of_mul_tendsto h)).congr fun n ↦ by ring

/-- The real part of the complex reciprocal of a real scalar `r` equals `r⁻¹`. -/
theorem re_inv_ofReal_eq {r : ℝ} : ((r : ℂ)⁻¹).re = r⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.ofReal_re]

end SpectralSets

/-! ### Section 2: Point Spectrum of `rhalyOp` and Unconditional Remarks -/

section PointSpectrum

private lemma mem_pointSpectrum_clm_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (lam : ℂ) :
    lam ∈ ContinuousLinearMap.pointSpectrum ℂ T ↔ ∃ x : E, x ≠ 0 ∧ T x = lam • x := by
  rw [ContinuousLinearMap.mem_pointSpectrum_iff, Submodule.ne_bot_iff]
  refine ⟨fun ⟨x, hx, hx0⟩ ↦ ⟨x, hx0, ?_⟩, fun ⟨x, hx0, hx⟩ ↦ ⟨x, ?_, hx0⟩⟩
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
      one_apply_eq_self, sub_eq_zero] at hx; exact hx
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
      one_apply_eq_self, sub_eq_zero]; exact hx

private lemma one_sub_div_ne_zero {z lam : ℂ} (hlam : lam ≠ 0) (hne : z ≠ lam) :
    1 - z / lam ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ hne (by simpa [div_mul_cancel₀ _ hlam] using (congrArg (· * lam) h).symm)

private lemma norm_one_sub_div_pos {z lam : ℂ} (hlam : lam ≠ 0) (hne : z ≠ lam) :
    0 < ‖1 - z / lam‖ := norm_pos_iff.mpr (one_sub_div_ne_zero hlam hne)

private lemma exists_pos_bound_of_memLInftySeq {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs_bdd : MemLInftySeq s) : ∃ S : ℝ, 0 < S ∧ ∀ n : ℕ, s n ≤ S := by
  obtain ⟨S, hS⟩ := (memLInftySeq_def s).mp hs_bdd
  exact ⟨S, lt_of_lt_of_le (hs 0) (by simpa [Real.norm_of_nonneg (hs 0).le] using hS ⟨0, rfl⟩),
    fun n ↦ by simpa only [Real.norm_of_nonneg (hs n).le] using hS ⟨n, rfl⟩⟩

private lemma tendsto_div_zero_of_seqAsymp {w u v : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (huv : SeqAsymp u v)
    (ht : Tendsto (fun n ↦ w n / v n) atTop (𝓝 0)) : Tendsto (fun n ↦ w n / u n) atTop (𝓝 0) := by
  obtain ⟨c₁, _, hc₁, _, hbd⟩ := (seqAsymp_iff_pos_bounds hu hv).mp huv
  exact squeeze_zero (fun n ↦ div_nonneg (hw n) (hu n).le) (fun n ↦
    (div_le_div_of_nonneg_left (hw n) (mul_pos hc₁ (hv n)) (hbd n).1).trans_eq
      (show w n / (c₁ * v n) = c₁⁻¹ * (w n / v n) by ring))
    (by simpa only [mul_zero] using ht.const_mul c₁⁻¹)

private lemma summable_mul_of_seqAsymp {w u v : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (huv : SeqAsymp u v)
    (hs : Summable fun n ↦ w n * v n) : Summable fun n ↦ w n * u n := by
  obtain ⟨_, c₂, _, _, hbd⟩ := (seqAsymp_iff_pos_bounds hu hv).mp huv
  exact Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw n) (hu n).le) (fun n ↦
    (mul_le_mul_of_nonneg_left (hbd n).2 (hw n)).trans_eq
      (show w n * (c₂ * v n) = c₂ * (w n * v n) by ring)) (hs.mul_left c₂)

/-- Every eigenvalue of `rhalyOp` on `WeightedC0 s hs ℂ` belongs to `rhalyDiagSet a`. -/
theorem pointSpectrum_rhalyOp_subset_rhalyDiagSet {a s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) ⊆ rhalyDiagSet a := by
  intro lam hlam; obtain ⟨x, hx0, hx⟩ := (mem_pointSpectrum_clm_iff _ lam).mp hlam
  by_contra hnot; apply hx0; ext n; rw [WeightedC0.zero_apply]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := DFunLike.congr_fun hx n
    rw [rhalyOp_apply, WeightedC0.smul_apply, smul_eq_mul, Finset.sum_range_succ,
      Finset.sum_eq_zero fun k hk ↦ ih k (Finset.mem_range.mp hk), zero_add] at hn
    exact (mul_eq_zero.mp (by linear_combination hn : ((a n : ℂ) - lam) * x n = 0)).resolve_left
      (sub_ne_zero.mpr fun heq ↦ hnot ⟨n, heq⟩)

/-- For strictly positive `a : ℕ → ℝ`, `0` is never an eigenvalue of `rhalyOp`. -/
theorem zero_notMem_pointSpectrum_rhalyOp {a s : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (hs : ∀ n, 0 < s n) (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    (0 : ℂ) ∉ ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) :=
  fun h ↦ zero_notMem_rhalyDiagSet ha_pos (pointSpectrum_rhalyOp_subset_rhalyDiagSet hs hA h)

private lemma exists_last_eq_of_mem_rhalyDiagSet {a : ℕ → ℝ} {lam : ℂ}
    (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0)) (hlam : lam ∈ rhalyDiagSet a) :
    ∃ m : ℕ, (a m : ℂ) = lam ∧ ∀ k > m, (a k : ℂ) ≠ lam := by
  obtain ⟨k₀, hk₀⟩ := hlam
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha_zero.eventually (Iio_mem_nhds (ha_pos k₀)))
  let F : Finset ℕ := (Finset.range (max N (k₀ + 1))).filter fun k ↦ (a k : ℂ) = lam
  have hk₀_mem : k₀ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_max_right _ _)), hk₀⟩
  exact ⟨F.max' ⟨k₀, hk₀_mem⟩, (Finset.mem_filter.mp (Finset.max'_mem F ⟨k₀, hk₀_mem⟩)).2,
    fun k hkm heq ↦ not_le_of_gt hkm (Finset.le_max' F k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_lt_of_le (lt_of_not_ge fun hge ↦
        (hN k hge).ne (Complex.ofReal_injective (heq.trans hk₀.symm))) (le_max_left _ _)), heq⟩))⟩

private lemma rhaly_eigenvec_step {a : ℕ → ℝ} {lam : ℂ} {y : ℕ → ℂ}
    (hy : ∀ n : ℕ, (a n : ℂ) * ∑ i ∈ Finset.range (n + 1), y i = lam * y n) (k : ℕ) :
    (lam - (a (k + 1) : ℂ)) * (a k : ℂ) * y (k + 1) = (a (k + 1) : ℂ) * (lam * y k) := by
  have h1 := hy k; have h2 := hy (k + 1); rw [Finset.sum_range_succ, mul_add] at h2
  linear_combination (a (k + 1) : ℂ) * h1 - (a k : ℂ) * h2

private noncomputable def tailVec (a : ℕ → ℝ) (μ : ℂ) (m n : ℕ) : ℂ :=
  if n < m then 0 else ((a n / a m : ℝ) : ℂ) / ∏ j ∈ Finset.Ico (m + 1) (n + 1), (1 - (a j : ℂ) / μ)

private lemma tailVec_norm_ge {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (μ : ℂ) {m n : ℕ} (hn : m ≤ n) :
    ‖tailVec a μ m n‖ = (a n / a m) / ∏ j ∈ Finset.Ico (m + 1) (n + 1), ‖1 - (a j : ℂ) / μ‖ := by
  rw [tailVec, ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hn hlt).elim, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (div_nonneg (ha_pos n).le (ha_pos m).le), norm_prod]

private lemma tailVec_step {a : ℕ → ℝ} {μ : ℂ} {m : ℕ} (ha_pos : ∀ n, 0 < a n) (hμ : μ ≠ 0)
    (hm_gt : ∀ k > m, (a k : ℂ) ≠ μ) {k : ℕ} (hk : m ≤ k) :
    (μ - (a (k + 1) : ℂ)) * (a k : ℂ) * tailVec a μ m (k + 1) =
      (a (k + 1) : ℂ) * (μ * tailVec a μ m k) := by
  let P : ℂ := ∏ j ∈ Finset.Ico (m + 1) (k + 1), (1 - (a j : ℂ) / μ)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    one_sub_div_ne_zero hμ (hm_gt j (Finset.mem_Ico.mp hj).1)
  rw [tailVec, tailVec, ite_eq_right_iff.mpr fun h ↦ (by omega),
    ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hk h).elim,
    Finset.prod_Ico_succ_top (by omega : m + 1 ≤ k + 1),
    show (∏ j ∈ Finset.Ico (m + 1) (k + 1), (1 - (a j : ℂ) / μ)) = P from rfl]
  push_cast; field_simp [hμ, Complex.ofReal_ne_zero.mpr (ha_pos k).ne',
    Complex.ofReal_ne_zero.mpr (ha_pos m).ne', sub_ne_zero.mpr (hm_gt (k + 1) (by omega)).symm, hP]

private lemma rhaly_eigenvec_eq_mul_tailVec {a : ℕ → ℝ} {lam : ℂ} {y : ℕ → ℂ} {m : ℕ}
    (ha_pos : ∀ n, 0 < a n) (hlam : lam ≠ 0) (hm_gt : ∀ k > m, (a k : ℂ) ≠ lam)
    (hy : ∀ n : ℕ, (a n : ℂ) * ∑ i ∈ Finset.range (n + 1), y i = lam * y n) (d : ℕ) :
    y (m + d) = y m * tailVec a lam m (m + d) := by
  induction d with
  | zero => rw [Nat.add_zero, tailVec, ite_eq_right_iff.mpr (lt_irrefl m).elim, Finset.Ico_self,
      Finset.prod_empty, div_one, div_self (ha_pos m).ne', Complex.ofReal_one, mul_one]
  | succ d ih =>
    have h1 := rhaly_eigenvec_step hy (m + d); rw [ih] at h1
    have h2 := tailVec_step ha_pos hlam hm_gt (Nat.le_add_right m d)
    rw [show m + (d + 1) = m + d + 1 by omega]
    exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr (hm_gt (m + d + 1) (by omega)).symm)
      (Complex.ofReal_ne_zero.mpr (ha_pos (m + d)).ne')) (by linear_combination h1 - y m * h2)

/-- Unconditional exact point-spectrum characterization for `rhalyOp` in terms of the largest
matching index `m` with `(a m : ℂ) = lam` and the tail product (does not require `a → 0`). -/
theorem mem_pointSpectrum_rhalyOp_iff_tailProd {a s : ℕ → ℝ} {lam : ℂ} (ha_pos : ∀ n, 0 < a n)
    (hs : ∀ n, 0 < s n) (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    lam ∈ ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) ↔
      ∃ m : ℕ, (a m : ℂ) = lam ∧ (∀ k > m, (a k : ℂ) ≠ lam) ∧
        Tendsto (fun n ↦ s n * a n / ∏ j ∈ Finset.Ico (m + 1) (n + 1), ‖1 - (a j : ℂ) / lam‖)
          atTop (𝓝 0) := by
  classical
  refine ⟨fun hmem ↦ ?_, fun ⟨m, hm_eq, hm_gt, htend⟩ ↦ ?_⟩
  · obtain ⟨x, hx0, hx⟩ := (mem_pointSpectrum_clm_iff _ lam).mp hmem
    have hex : ∃ k : ℕ, x k ≠ 0 := by
      by_contra hall; push Not at hall; exact hx0 (WeightedC0.ext hall)
    let m : ℕ := Nat.find hex
    have hm_ne : x m ≠ 0 := Nat.find_spec hex
    have hy : ∀ n : ℕ, (a n : ℂ) * ∑ i ∈ Finset.range (n + 1), x i = lam * x n := fun n ↦ by
      simpa only [rhalyOp_apply, WeightedC0.smul_apply, smul_eq_mul] using DFunLike.congr_fun hx n
    have hm_eq : (a m : ℂ) = lam := by
      have hm0 := hy m; rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦
        not_not.mp (Nat.find_min hex (Finset.mem_range.mp hi)), zero_add] at hm0
      exact mul_right_cancel₀ hm_ne hm0
    have hlam0 : lam ≠ 0 := hm_eq ▸ Complex.ofReal_ne_zero.mpr (ha_pos m).ne'
    have hprop : ∀ d : ℕ, x (m + d) ≠ 0 ∧ (0 < d → (a (m + d) : ℂ) ≠ lam) := fun d ↦ by
      induction d with
      | zero => exact ⟨by simpa using hm_ne, fun h ↦ (lt_irrefl 0 h).elim⟩
      | succ d ih =>
        have hrhs : (a (m + d + 1) : ℂ) * (lam * x (m + d)) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (ha_pos _).ne') (mul_ne_zero hlam0 ih.1)
        rw [← rhaly_eigenvec_step hy (m + d)] at hrhs; rw [show m + (d + 1) = m + d + 1 by omega]
        exact ⟨(mul_ne_zero_iff.mp hrhs).2,
          fun _ heq ↦ (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hrhs).1).1 (sub_eq_zero.mpr heq.symm)⟩
    have hm_gt : ∀ k > m, (a k : ℂ) ≠ lam := fun k hkm ↦ by
      simpa [Nat.add_sub_of_le hkm.le] using (hprop (k - m)).2 (Nat.sub_pos_of_lt hkm)
    refine ⟨m, hm_eq, hm_gt, Tendsto.congr' ?_ (by simpa only [mul_zero] using
      ((Nat.cofinite_eq_atTop ▸ x.tendsto_mul_norm :
        Tendsto (fun n ↦ s n * ‖x n‖) atTop (𝓝 0))).const_mul (a m / ‖x m‖))⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    have hform := rhaly_eigenvec_eq_mul_tailVec ha_pos hlam0 hm_gt hy (n - m)
    rw [Nat.add_sub_of_le hn] at hform; rw [hform, norm_mul, tailVec_norm_ge ha_pos lam hn]
    field_simp [(ha_pos m).ne', (norm_pos_iff.mpr hm_ne).ne']
  · have hlam0 : lam ≠ 0 := hm_eq ▸ Complex.ofReal_ne_zero.mpr (ha_pos m).ne'
    have hy_tend : Tendsto (fun n : ℕ ↦ s n * ‖tailVec a lam m n‖) Filter.cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      refine Tendsto.congr' ?_ (by simpa only [mul_zero] using htend.const_mul (a m)⁻¹)
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [tailVec_norm_ge ha_pos lam hn]; field_simp [(ha_pos m).ne']
    let x : WeightedC0 s hs ℂ := WeightedC0.ofTendsto (hw := hs) (tailVec a lam m) hy_tend
    have hym : tailVec a lam m m = 1 := by
      rw [tailVec, ite_eq_right_iff.mpr (lt_irrefl m).elim, Finset.Ico_self, Finset.prod_empty,
        div_one, div_self (ha_pos m).ne', Complex.ofReal_one]
    refine (mem_pointSpectrum_clm_iff _ lam).mpr
      ⟨x, fun h0 ↦ by have := DFunLike.congr_fun h0 m; simp [x, hym] at this, ?_⟩
    ext n; simp only [rhalyOp_apply, WeightedC0.smul_apply, smul_eq_mul, x,
      WeightedC0.ofTendsto_apply]
    by_cases hnm : n < m
    · rw [tailVec, ite_eq_left_iff.mpr fun h ↦ (h hnm).elim, mul_zero, Finset.sum_eq_zero fun i hi ↦
        by rw [tailVec, ite_eq_left_iff.mpr fun h ↦
          (h (lt_of_lt_of_le (Finset.mem_range.mp hi) hnm)).elim], mul_zero]
    · obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, (Nat.add_sub_of_le (le_of_not_gt hnm)).symm⟩
      clear hnm; induction d with
      | zero =>
        rw [Nat.add_zero, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
          rw [tailVec, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hi)).elim],
          zero_add, hym, mul_one, mul_one, hm_eq]
      | succ d ih =>
        have hrel := tailVec_step ha_pos hlam0 hm_gt (Nat.le_add_right m d)
        rw [show m + (d + 1) = m + d + 1 by omega, Finset.sum_range_succ, mul_add]
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ha_pos (m + d)).ne')
          (by linear_combination (a (m + d + 1) : ℂ) * ih - hrel)

/-- Exact characterization of the point spectrum of `rhalyOp` on `c₀(s)` under `(n + 1) * a n → χ`
and bounded partial sums `∑_{k < n} (a k - χ / (k + 1))`; boundedness of `s` is not needed. -/
theorem pointSpectrum_rhalyOp_eq {a s : ℕ → ℝ} {χ : ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hpsum : MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hs : ∀ n, 0 < s n) (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) = rhalyPointSpecSet a s χ := by
  ext lam; by_cases hdiag : lam ∈ rhalyDiagSet a
  · obtain ⟨m, hm_eq, hm_gt⟩ :=
      exists_last_eq_of_mem_rhalyDiagSet ha_pos (tendsto_zero_of_mul_tendsto ha_lim) hdiag
    have hlam0 : lam ≠ 0 := hm_eq ▸ Complex.ofReal_ne_zero.mpr (ha_pos m).ne'
    let P : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.Ico (m + 1) (n + 1), ‖1 - (a j : ℂ) / lam‖
    let R : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-((lam⁻¹).re * χ))
    have hP : ∀ n, 0 < P n := fun n ↦
      Finset.prod_pos fun j hj ↦ norm_one_sub_div_pos hlam0 (hm_gt j (Finset.mem_Ico.mp hj).1)
    have hR : ∀ n, 0 < R n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
    have hasymp : SeqAsymp P R :=
      lemmaeq1_repaired (m := m + 1) ha_lim hpsum hlam0 fun k hk ↦ hm_gt k hk
    have hfn : (fun n : ℕ ↦ a n * s n * ((n : ℝ) + 1) ^ ((lam⁻¹).re * χ)) =
        fun n ↦ (s n * a n) / R n := by
      ext n; dsimp [R]; rw [Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm (a n) (s n)]
    rw [mem_pointSpectrum_rhalyOp_iff_tailProd ha_pos hs hA, mem_rhalyPointSpecSet_iff]
    refine ⟨fun ⟨m', hm'_eq, hm'_gt, htend⟩ ↦ ?_, fun ⟨_, htend⟩ ↦ ?_⟩
    · obtain rfl : m' = m := (lt_trichotomy m' m).resolve_left (fun h ↦ hm'_gt m h hm_eq)
        |>.resolve_right (fun h ↦ hm_gt m' h hm'_eq)
      rw [hfn]; exact ⟨hdiag, tendsto_div_zero_of_seqAsymp
        (fun n ↦ mul_nonneg (hs n).le (ha_pos n).le) hR hP (seqAsymp_symm hasymp) htend⟩
    · rw [hfn] at htend; exact ⟨m, hm_eq, hm_gt, tendsto_div_zero_of_seqAsymp
        (fun n ↦ mul_nonneg (hs n).le (ha_pos n).le) hP hR hasymp htend⟩
  · exact iff_of_false (fun h ↦ hdiag (pointSpectrum_rhalyOp_subset_rhalyDiagSet hs hA h))
      (fun h ↦ hdiag (rhalyPointSpecSet_subset_rhalyDiagSet a s χ h))

/-- Unconditional inclusion `{lam ∈ S | lam > χ} ⊆ pointSpectrum (R_a)` for bounded positive `s`. -/
theorem rhalyDiagSet_gt_chi_subset_pointSpectrum {a s : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hχ : χ ≠ 0) (hs : ∀ n, 0 < s n) (hs_bdd : MemLInftySeq s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    {lam : ℂ | ∃ k : ℕ, (a k : ℂ) = lam ∧ χ < a k} ⊆
      ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) := by
  rintro lam ⟨k, hk_eq, hk_gt⟩
  obtain ⟨m, hm_eq, hm_gt⟩ := exists_last_eq_of_mem_rhalyDiagSet ha_pos
    (tendsto_zero_of_mul_tendsto ha_lim) ⟨k, hk_eq⟩
  have hm_chi : χ < a m := (Complex.ofReal_injective (hm_eq.trans hk_eq.symm)) ▸ hk_gt
  have hdiv_lt : χ / a m < 1 := (div_lt_one (ha_pos m)).mpr hm_chi
  let δ : ℝ := (χ / a m + 1) / 2
  obtain ⟨c, hc, hprod⟩ := prod_ge_rpow_of_gt_chi (m := m + 1) (δ := δ) ha_pos ha_lim hχ hm_chi
    (fun j hj hjeq ↦ hm_gt j hj (hm_eq ▸ congrArg Complex.ofReal hjeq)) (by dsimp [δ]; linarith)
  obtain ⟨S, _, hS⟩ := exists_pos_bound_of_memLInftySeq hs hs_bdd
  refine (mem_pointSpectrum_rhalyOp_iff_tailProd ha_pos hs hA).mpr ⟨m, hm_eq, hm_gt, ?_⟩
  rw [← hm_eq]
  have hrpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (δ - 1)) atTop (𝓝 0) :=
    (show δ - 1 = -(1 - δ) by ring) ▸ (tendsto_rpow_neg_atTop (by dsimp [δ]; linarith)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero (fun n ↦ div_nonneg (mul_nonneg (hs n).le (ha_pos n).le) (lt_of_lt_of_le
    (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) (hprod n)).le) (fun n ↦ ?_)
    (by simpa only [mul_zero] using (ha_lim.const_mul (c⁻¹ * S)).mul hrpow)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc s n * a n / ∏ j ∈ Finset.Ico (m + 1) (n + 1), ‖1 - (a j : ℂ) / (a m : ℂ)‖
      ≤ s n * a n / (c * ((n : ℝ) + 1) ^ (-δ)) := div_le_div_of_nonneg_left
        (mul_nonneg (hs n).le (ha_pos n).le) (mul_pos hc (Real.rpow_pos_of_pos hn _)) (hprod n)
    _ ≤ c⁻¹ * S * (a n * ((n : ℝ) + 1) ^ δ) := by
        rw [div_mul_eq_div_div, Real.rpow_neg hn.le, div_inv_eq_mul, div_eq_inv_mul,
          show c⁻¹ * (s n * a n) * ((n : ℝ) + 1) ^ δ = c⁻¹ * s n * (a n * ((n : ℝ) + 1) ^ δ) by
            ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS n) (inv_nonneg.mpr hc.le))
          (mul_nonneg (ha_pos n).le (Real.rpow_pos_of_pos hn δ).le)
    _ = (c⁻¹ * S) * (((n : ℝ) + 1) * a n) * ((n : ℝ) + 1) ^ (δ - 1) := by
        rw [show ((n : ℝ) + 1) ^ δ = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (δ - 1) by
          rw [mul_comm, ← Real.rpow_add_one hn.ne', sub_add_cancel]]; ring

/-- Unconditional order-upward closure of `pointSpectrum (R_a)` along `rhalyDiagSet a`. -/
theorem mem_pointSpectrum_rhalyOp_of_le {a s : ℕ → ℝ} {χ : ℝ} {k l : ℕ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hs : ∀ n, 0 < s n) (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)))
    (hmem : (a k : ℂ) ∈ ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA))
    (hle : a k ≤ a l) :
    (a l : ℂ) ∈ ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) := by
  obtain ⟨m₁, _, hm₁_gt, htend₁⟩ := (mem_pointSpectrum_rhalyOp_iff_tailProd ha_pos hs hA).mp hmem
  obtain ⟨m₂, hm₂_eq, hm₂_gt⟩ := exists_last_eq_of_mem_rhalyDiagSet ha_pos
    (tendsto_zero_of_mul_tendsto ha_lim) ⟨l, rfl⟩
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (prod_le_prod_of_le ha_pos ha_lim (ha_pos k) hle)
  let N : ℕ := max J₀ (max (m₁ + 1) (m₂ + 1))
  let f₁ : ℕ → ℝ := fun j ↦ ‖1 - (a j : ℂ) / (a k : ℂ)‖
  let f₂ : ℕ → ℝ := fun j ↦ ‖1 - (a j : ℂ) / (a l : ℂ)‖
  have hf₁ : ∀ j ≥ m₁ + 1, 0 < f₁ j := fun j hj ↦
    norm_one_sub_div_pos (Complex.ofReal_ne_zero.mpr (ha_pos k).ne') (hm₁_gt j hj)
  have hf₂ : ∀ j ≥ m₂ + 1, 0 < f₂ j := fun j hj ↦
    norm_one_sub_div_pos (Complex.ofReal_ne_zero.mpr (ha_pos l).ne') (hm₂_gt j hj)
  let C₁ : ℝ := ∏ j ∈ Finset.Ico (m₁ + 1) N, f₁ j
  let C₂ : ℝ := ∏ j ∈ Finset.Ico (m₂ + 1) N, f₂ j
  have hC₁ : 0 < C₁ := Finset.prod_pos fun j hj ↦ hf₁ j (Finset.mem_Ico.mp hj).1
  have hC₂ : 0 < C₂ := Finset.prod_pos fun j hj ↦ hf₂ j (Finset.mem_Ico.mp hj).1
  refine (mem_pointSpectrum_rhalyOp_iff_tailProd ha_pos hs hA).mpr
    ⟨m₂, hm₂_eq, hm₂_gt, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using htend₁.const_mul (C₁ / C₂))
      (Eventually.of_forall fun n ↦ div_nonneg (mul_nonneg (hs n).le (ha_pos n).le)
        (Finset.prod_pos fun j hj ↦ hf₂ j (Finset.mem_Ico.mp hj).1).le) ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hm₁N : m₁ + 1 ≤ N := le_trans (le_max_left _ _) (le_max_right J₀ _)
  have hm₂N : m₂ + 1 ≤ N := le_trans (le_max_right _ _) (le_max_right J₀ _)
  have htail₁ : 0 < ∏ j ∈ Finset.Ico N (n + 1), f₁ j :=
    Finset.prod_pos fun j hj ↦ hf₁ j (le_trans hm₁N (Finset.mem_Ico.mp hj).1)
  change s n * a n / (∏ j ∈ Finset.Ico (m₂ + 1) (n + 1), f₂ j) ≤
    C₁ / C₂ * (s n * a n / (∏ j ∈ Finset.Ico (m₁ + 1) (n + 1), f₁ j))
  rw [← Finset.prod_Ico_consecutive f₁ hm₁N (by omega),
    ← Finset.prod_Ico_consecutive f₂ hm₂N (by omega),
    show (∏ j ∈ Finset.Ico (m₁ + 1) N, f₁ j) = C₁ from rfl,
    show (∏ j ∈ Finset.Ico (m₂ + 1) N, f₂ j) = C₂ from rfl]
  exact (div_le_div_of_nonneg_left (mul_nonneg (hs n).le (ha_pos n).le) (mul_pos hC₂ htail₁)
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun j hj ↦ (hf₁ j (le_trans hm₁N (Finset.mem_Ico.mp hj).1)).le)
      fun j hj ↦ hJ₀ j (le_trans (le_max_left J₀ _) (Finset.mem_Ico.mp hj).1)) hC₂.le)).trans_eq
    (by field_simp [hC₁.ne', hC₂.ne', htail₁.ne'])

/-- The unweighted Cesàro matrix (`a n = (n + 1)⁻¹`, `s n = 1`) belongs to `(c₀, c₀)`. -/
theorem cesaro_unweighted_memMatrixClass :
    MemMatrixClass (rhalyMatrix fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ (w := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one))
      (Set.range (weightedC0ToSeqLM ℂ (w := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one)) := by
  rw [rhaly_memMatrixClass_unweighted_iff, memLInftySeq_def]
  refine ⟨1, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  rw [show ((n + 1 : ℝ) : ℂ) * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) = 1 by
    push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)], norm_one]

/-- The unweighted Cesàro operator on `c₀` (`a n = (n + 1)⁻¹`, `s n = 1`) has empty point
spectrum. -/
theorem pointSpectrum_cesaro_unweighted_eq_empty :
    ContinuousLinearMap.pointSpectrum ℂ
      (rhalyOp (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) cesaro_unweighted_memMatrixClass) = ∅ := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ by dsimp [a]; exact (mul_inv_cancel₀ (by positivity)).symm
  rw [pointSpectrum_rhalyOp_eq (fun n ↦ by dsimp [a]; positivity) ha_lim
    ((memLInftySeq_def _).mpr ⟨0, Set.forall_mem_range.mpr fun n ↦ by simp [a, one_div]⟩)
    (fun _ ↦ zero_lt_one) cesaro_unweighted_memMatrixClass]
  ext lam; simp only [mem_rhalyPointSpecSet_iff, mem_rhalyDiagSet_iff, Set.mem_empty_iff_false,
    iff_false, not_and]; rintro ⟨k, rfl⟩ htend
  rw [show (((a k : ℂ)⁻¹).re) * 1 = (k : ℝ) + 1 by
    dsimp [a]; rw [re_inv_ofReal_eq, inv_inv, mul_one]] at htend
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ a n * 1 * ((n : ℝ) + 1) ^ ((k : ℝ) + 1) := fun n ↦ by
    dsimp [a]; rw [mul_one, show ((n : ℝ) + 1) ^ ((k : ℝ) + 1) =
        ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (k : ℝ) by
      rw [mul_comm, ← Real.rpow_add_one (by positivity)],
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.cast_nonneg k)
  linarith [ge_of_tendsto htend (Eventually.of_forall hge1)]

end PointSpectrum

/-! ### Section 3: Point Spectrum of the Banach Transpose `R_a^*` and Disk Bounds -/

section TransposePointSpectrum

private noncomputable def dualEigenSeq (a : ℕ → ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - (a j : ℂ) / lam)

private lemma dualEigenSeq_recurrence (a : ℕ → ℝ) {lam : ℂ} (hlam : lam ≠ 0) (k : ℕ) :
    (a k : ℂ) * dualEigenSeq a lam k = lam * (dualEigenSeq a lam k - dualEigenSeq a lam (k + 1)) :=
  by dsimp [dualEigenSeq]; rw [Finset.prod_range_succ]; field_simp [hlam]; ring

section DualHelpers

variable {a s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
  (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)))

private lemma mem_pointSpectrum_precomp_of_dualEigenSeq {lam : ℂ} (hlam : lam ≠ 0)
    (hx_sum : Summable fun k ↦ (s k)⁻¹ * ‖dualEigenSeq a lam k‖)
    (hx_lim : Tendsto (dualEigenSeq a lam) atTop (𝓝 0)) :
    lam ∈ ContinuousLinearMap.pointSpectrum ℂ
      (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
        StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) := by
  obtain ⟨hact, hφ0⟩ := rhalyTransposeAction_eq_of_recurrence hs hA hx_sum hx_lim
    (dualEigenSeq_recurrence a hlam)
  refine (mem_pointSpectrum_clm_iff _ lam).mpr ⟨_, fun hzero ↦ ?_, hact⟩
  have : (0 : StrongDual ℂ (WeightedC0 s hs ℂ)) (WeightedC0.single 0 (1 : ℂ)) =
      dualEigenSeq a lam 0 := hzero ▸ hφ0
  simp [dualEigenSeq] at this

private lemma apply_single_eq_mul_dualEigenSeq
    {φ : StrongDual ℂ (WeightedC0 s hs ℂ)} {lam : ℂ} (hlam : lam ≠ 0)
    (hφ : ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) φ = lam • φ) (n : ℕ) :
    φ (WeightedC0.single n (1 : ℂ)) = φ (WeightedC0.single 0 (1 : ℂ)) * dualEigenSeq a lam n := by
  induction n with
  | zero => simp [dualEigenSeq]
  | succ n ih =>
    have hrec := precomp_rhalyOp_recurrence hs hA hφ n
    have h1 : lam * (φ (WeightedC0.single n (1 : ℂ)) * (1 - (a n : ℂ) / lam)) =
        lam * φ (WeightedC0.single n (1 : ℂ)) - (a n : ℂ) * φ (WeightedC0.single n (1 : ℂ)) := by
      field_simp [hlam]
    rw [mul_left_cancel₀ hlam (by linear_combination hrec - h1 :
      lam * φ (WeightedC0.single (n + 1) (1 : ℂ)) =
        lam * (φ (WeightedC0.single n (1 : ℂ)) * (1 - (a n : ℂ) / lam))), ih, mul_assoc]
    dsimp [dualEigenSeq]; rw [Finset.prod_range_succ]

private lemma apply_single_zero_ne_zero {φ : StrongDual ℂ (WeightedC0 s hs ℂ)} {lam : ℂ}
    (hlam : lam ≠ 0) (hφ0 : φ ≠ 0)
    (hφ : ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) φ = lam • φ) :
    φ (WeightedC0.single 0 (1 : ℂ)) ≠ 0 := fun h0 ↦
  hφ0 <| strongDual_ext_single hs fun n ↦ by
    rw [apply_single_eq_mul_dualEigenSeq hs hA hlam hφ n, h0, zero_mul]; rfl

end DualHelpers

private lemma one_lt_of_summable_weight_inv {s u : ℕ → ℝ} {q c : ℝ}
    (hs : ∀ n, 0 < s n) (hs_bdd : MemLInftySeq s) (hc : 0 < c)
    (hsum : Summable fun n ↦ (s n)⁻¹ * u n)
    (hlb : ∀ n : ℕ, c * (((n : ℝ) + 1) ^ q)⁻¹ ≤ u n) : 1 < q := by
  obtain ⟨S, hS_pos, hS⟩ := exists_pos_bound_of_memLInftySeq hs hs_bdd
  have hsum_q : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ q)⁻¹ :=
    Summable.of_nonneg_of_le (fun n ↦ inv_nonneg.mpr (Real.rpow_pos_of_pos (by positivity) q).le)
      (fun n ↦ (show (((n : ℝ) + 1) ^ q)⁻¹ = (S * c⁻¹) * (S⁻¹ * (c * (((n : ℝ) + 1) ^ q)⁻¹)) by
        field_simp [hS_pos.ne', hc.ne']).trans_le (mul_le_mul_of_nonneg_left
          (mul_le_mul ((inv_le_inv₀ hS_pos (hs n)).mpr (hS n)) (hlb n)
            (mul_nonneg hc.le (inv_nonneg.mpr (Real.rpow_pos_of_pos (by positivity) q).le))
            (inv_nonneg.mpr (hs n).le)) (mul_nonneg hS_pos.le (inv_nonneg.mpr hc.le))))
      (hsum.mul_left (S * c⁻¹))
  exact Real.summable_nat_rpow_inv.mp ((summable_nat_add_iff 1).mp
    (hsum_q.congr fun n ↦ by push_cast; rfl))

/-- Unconditional non-membership `0 ∉ pointSpectrum (R_a^*)` for strictly positive `a`. -/
theorem zero_notMem_pointSpectrum_precomp_rhalyOp {a s : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (hs : ∀ n, 0 < s n) (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    (0 : ℂ) ∉ ContinuousLinearMap.pointSpectrum ℂ
      (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
        StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) := by
  intro h0; obtain ⟨φ, hφ0, hφ⟩ := (mem_pointSpectrum_clm_iff _ 0).mp h0
  refine hφ0 (strongDual_ext_single hs fun n ↦ ?_)
  have hrec := precomp_rhalyOp_recurrence hs hA hφ n; rw [zero_mul] at hrec
  simpa using (mul_eq_zero.mp hrec).resolve_left (Complex.ofReal_ne_zero.mpr (ha_pos n).ne')

/-- Unconditional inclusion `rhalyDiagSet a ⊆ pointSpectrum (R_a^*)` via finitely supported
functionals in `ℓ₁(s⁻¹)`. -/
theorem rhalyDiagSet_subset_pointSpectrum_precomp_rhalyOp {a s : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (hs : ∀ n, 0 < s n) (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    rhalyDiagSet a ⊆ ContinuousLinearMap.pointSpectrum ℂ
      (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
        StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) := by
  intro lam hlam; obtain ⟨l, hl⟩ := (mem_rhalyDiagSet_iff a lam).mp hlam
  have hlam0 : lam ≠ 0 := hl ▸ Complex.ofReal_ne_zero.mpr (ha_pos l).ne'
  have hx_vanish : ∀ n ≥ l + 1, dualEigenSeq a lam n = 0 := fun n hn ↦
    Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by rw [hl, div_self hlam0, sub_self])
  exact mem_pointSpectrum_precomp_of_dualEigenSeq hs hA hlam0
    (summable_of_ne_finset_zero (s := Finset.range (l + 1)) fun k hk ↦ by
      rw [hx_vanish k (not_lt.mp fun hlt ↦ hk (Finset.mem_range.mpr hlt)), norm_zero, mul_zero])
    (tendsto_const_nhds.congr' <| (eventually_ge_atTop (l + 1)).mono fun n hn ↦
      (hx_vanish n hn).symm)

/-- Off-diagonal transpose point-spectrum criterion: for `lam ∉ closure (rhalyDiagSet a)`,
`lam ∈ pointSpectrum (R_a^*)` iff `∑_n (s n * (n + 1) ^ ((lam⁻¹).re * χ))⁻¹ < ∞`. -/
theorem mem_pointSpectrum_precomp_rhalyOp_iff {a s : ℕ → ℝ} {χ : ℝ} {lam : ℂ}
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hpsum : MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hs : ∀ n, 0 < s n) (hs_bdd : MemLInftySeq s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)))
    (hlam : lam ∉ closure (rhalyDiagSet a)) :
    lam ∈ ContinuousLinearMap.pointSpectrum ℂ
      (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
        StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) ↔
      Summable fun n : ℕ ↦ (s n * ((n : ℝ) + 1) ^ ((lam⁻¹).re * χ))⁻¹ := by
  rw [closure_rhalyDiagSet ha_lim, Set.mem_insert_iff, not_or] at hlam
  obtain ⟨hlam0, hnmem⟩ := hlam
  have havoid : ∀ k : ℕ, (a k : ℂ) ≠ lam := fun k hk ↦ hnmem ⟨k, hk⟩
  let f : ℕ → ℝ := fun k ↦ ‖1 - (a k : ℂ) / lam‖
  let P : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range (n + 1), f k
  let x : ℕ → ℂ := dualEigenSeq a lam
  have hf_pos : ∀ k, 0 < f k := fun k ↦ norm_one_sub_div_pos hlam0 (havoid k)
  have hx_pos : ∀ n, 0 < ‖x n‖ := fun n ↦ by
    dsimp [x, dualEigenSeq]; rw [norm_prod]; exact Finset.prod_pos fun k _ ↦ hf_pos k
  have hP_pos : ∀ n, 0 < P n := fun n ↦ Finset.prod_pos fun k _ ↦ hf_pos k
  have hR_pos : ∀ n : ℕ, 0 < ((n : ℝ) + 1) ^ (-((lam⁻¹).re * χ)) :=
    fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hf_tend : Tendsto f atTop (𝓝 1) := by
    have ha_c := tendsto_ofReal_zero (tendsto_zero_of_mul_tendsto ha_lim)
    simpa using (tendsto_const_nhds.sub (ha_c.div_const lam) :
      Tendsto (fun k ↦ (1 : ℂ) - (a k : ℂ) / lam) atTop (𝓝 (1 - 0 / lam))).norm
  have hP_eq : ∀ n, P n = ‖x n‖ * f n := fun n ↦ by
    dsimp [P, x, dualEigenSeq, f]; rw [norm_prod, Finset.prod_range_succ]
  have hf_inv : Tendsto (fun n ↦ (f n)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hf_tend.inv₀ one_ne_zero
  have hasymp : SeqAsymp (fun n ↦ ‖x n‖) (fun n ↦ ((n : ℝ) + 1) ^ (-((lam⁻¹).re * χ))) :=
    seqAsymp_trans (fun n ↦ (hP_pos n).ne') ((seqAsymp_def _ _).mpr
      ⟨MemConvergentSeq.memLInftySeq ((memConvergentSeq_def _).mpr
        ⟨1, hf_inv.congr fun n ↦ by rw [hP_eq n]; field_simp [(hx_pos n).ne']⟩),
      MemConvergentSeq.memLInftySeq ((memConvergentSeq_def _).mpr
        ⟨1, hf_tend.congr fun n ↦ by rw [hP_eq n, mul_div_cancel_left₀ _ (hx_pos n).ne']⟩)⟩)
      (eq1_repaired ha_lim hpsum hlam0 havoid)
  rw [show (fun n : ℕ ↦ (s n * ((n : ℝ) + 1) ^ ((lam⁻¹).re * χ))⁻¹) =
      fun n ↦ (s n)⁻¹ * ((n : ℝ) + 1) ^ (-((lam⁻¹).re * χ)) from funext fun n ↦ by
    rw [mul_inv, Real.rpow_neg (by positivity)]]
  refine ⟨fun hmem ↦ ?_, fun hsum ↦ ?_⟩
  · obtain ⟨φ, hφ0, hφ⟩ := (mem_pointSpectrum_clm_iff _ lam).mp hmem
    have hu₀ : 0 < ‖φ (WeightedC0.single 0 (1 : ℂ))‖ :=
      norm_pos_iff.mpr (apply_single_zero_ne_zero hs hA hlam0 hφ0 hφ)
    exact summable_mul_of_seqAsymp (fun n ↦ inv_nonneg.mpr (hs n).le) hR_pos hx_pos
      (seqAsymp_symm hasymp) (((WeightedC0.summable_inv_mul_norm_apply_single_one φ).mul_left
        ‖φ (WeightedC0.single 0 (1 : ℂ))‖⁻¹).congr fun n ↦ by
        rw [apply_single_eq_mul_dualEigenSeq hs hA hlam0 hφ n, norm_mul]
        dsimp only [x]; field_simp [hu₀.ne'])
  · have hx_sum : Summable fun n ↦ (s n)⁻¹ * ‖x n‖ :=
      summable_mul_of_seqAsymp (fun n ↦ inv_nonneg.mpr (hs n).le) hx_pos hR_pos hasymp hsum
    obtain ⟨S, _, hS⟩ := exists_pos_bound_of_memLInftySeq hs hs_bdd
    refine mem_pointSpectrum_precomp_of_dualEigenSeq hs hA hlam0 hx_sum
      (tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [mul_zero] using hx_sum.tendsto_atTop_zero.const_mul S))
    calc ‖x n‖ = s n * ((s n)⁻¹ * ‖x n‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hs n).ne', one_mul]
      _ ≤ S * ((s n)⁻¹ * ‖x n‖) :=
          mul_le_mul_of_nonneg_right (hS n) (mul_nonneg (inv_nonneg.mpr (hs n).le) (norm_nonneg _))

/-- Full characterization of the point spectrum of the Banach transpose `R_a^*` on `c₀(s)^*`:
`pointSpectrum ℂ (precomp ℂ R_a) = rhalyDualPointSpecSet a s χ ∪ rhalyDiagSet a`. -/
theorem pointSpectrum_precomp_rhalyOp_eq {a s : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hpsum : MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hs : ∀ n, 0 < s n) (hs_bdd : MemLInftySeq s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ContinuousLinearMap.pointSpectrum ℂ
      (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
        StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) =
      rhalyDualPointSpecSet a s χ ∪ rhalyDiagSet a := by
  ext lam; by_cases hdiag : lam ∈ rhalyDiagSet a
  · exact iff_of_true (rhalyDiagSet_subset_pointSpectrum_precomp_rhalyOp ha_pos hs hA hdiag)
      (Or.inr hdiag)
  · by_cases h0 : lam = 0
    · subst h0
      exact iff_of_false (zero_notMem_pointSpectrum_precomp_rhalyOp ha_pos hs hA) (by simp [hdiag])
    · have hcl : lam ∉ closure (rhalyDiagSet a) := by
        rw [closure_rhalyDiagSet ha_lim, Set.mem_insert_iff, not_or]; exact ⟨h0, hdiag⟩
      rw [mem_pointSpectrum_precomp_rhalyOp_iff ha_lim hpsum hs hs_bdd hA hcl,
        Set.mem_union, mem_rhalyDualPointSpecSet_iff]; simp [hdiag, h0]

/-- Open-disk localization of `pointSpectrum (R_a^*)` under bounded partial sums of
`a k - χ / (k + 1)` and bounded weight `s`. -/
theorem pointSpectrum_precomp_rhalyOp_subset_openDisk_union {a s : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hχ : χ ≠ 0) (hpsum : MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hs : ∀ n, 0 < s n) (hs_bdd : MemLInftySeq s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ContinuousLinearMap.pointSpectrum ℂ
      (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
        StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) ⊆
      {lam : ℂ | ‖lam - (χ / 2 : ℂ)‖ < χ / 2} ∪ rhalyDiagSet a := by
  intro lam hmem; rw [pointSpectrum_precomp_rhalyOp_eq ha_pos ha_lim hpsum hs hs_bdd hA] at hmem
  rcases hmem with hdual | hdiag
  · obtain ⟨_, hlam0, hsum⟩ := (mem_rhalyDualPointSpecSet_iff a s χ lam).mp hdual
    have hχ_pos : 0 < χ := chi_pos_of_tendsto ha_pos ha_lim hχ
    have hp_gt : 1 < (lam⁻¹).re * χ := one_lt_of_summable_weight_inv hs hs_bdd one_pos
      (hsum.congr fun n ↦ mul_inv _ _) fun n ↦ by rw [one_mul]
    exact Or.inl (Set.mem_ofPred_eq.mpr ((norm_sub_half_lt_iff_re_inv_gt hlam0 hχ_pos).mpr
      (by rw [← one_div, div_lt_iff₀ hχ_pos]; exact hp_gt)))
  · exact Or.inr hdiag

/-- Unconditional closed-disk localization of `pointSpectrum (R_a^*)` for bounded positive `s`
(requires no partial-sum hypothesis on `a k - χ / (k + 1)`). -/
theorem pointSpectrum_precomp_rhalyOp_subset_closedDisk_union {a s : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hχ : χ ≠ 0) (hs : ∀ n, 0 < s n) (hs_bdd : MemLInftySeq s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ContinuousLinearMap.pointSpectrum ℂ
      (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
        StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) ⊆
      {lam : ℂ | ‖lam - (χ / 2 : ℂ)‖ ≤ χ / 2} ∪ rhalyDiagSet a := by
  intro lam hmem; by_cases hdiag : lam ∈ rhalyDiagSet a
  · exact Or.inr hdiag
  · refine Or.inl (Set.mem_ofPred_eq.mpr (le_of_not_gt fun hgt ↦ ?_))
    have hlam0 : lam ≠ 0 := fun h0 ↦
      zero_notMem_pointSpectrum_precomp_rhalyOp ha_pos hs hA (h0 ▸ hmem)
    have havoid : ∀ k : ℕ, (a k : ℂ) ≠ lam := fun k hk ↦ hdiag ⟨k, hk⟩
    have hχ_pos : 0 < χ := chi_pos_of_tendsto ha_pos ha_lim hχ
    have hre_lt : (lam⁻¹).re * χ < 1 := by
      simpa only [inv_mul_cancel₀ hχ_pos.ne'] using
        mul_lt_mul_of_pos_right ((norm_sub_half_gt_iff_re_inv_lt hlam0 hχ_pos).mp hgt) hχ_pos
    let δ : ℝ := ((lam⁻¹).re * χ + 1) / 2
    obtain ⟨C, hC, hbound⟩ := prod_inv_le_rpow_of_re_inv_mul_lt (δ := δ)
      ha_lim hlam0 havoid (by dsimp [δ]; linarith)
    obtain ⟨φ, hφ0, hφ⟩ := (mem_pointSpectrum_clm_iff _ lam).mp hmem
    have hu₀ : 0 < ‖φ (WeightedC0.single 0 (1 : ℂ))‖ :=
      norm_pos_iff.mpr (apply_single_zero_ne_zero hs hA hlam0 hφ0 hφ)
    obtain ⟨S, hS⟩ := (memLInftySeq_def s).mp hs_bdd
    have hδ_gt : 1 < δ := one_lt_of_summable_weight_inv (fun n ↦ hs (n + 1))
      ((memLInftySeq_def _).mpr ⟨S, Set.forall_mem_range.mpr fun n ↦ hS ⟨n + 1, rfl⟩⟩)
      (mul_pos hu₀ (inv_pos.mpr hC))
      ((summable_nat_add_iff 1).mpr (WeightedC0.summable_inv_mul_norm_apply_single_one φ))
      fun n ↦ by
        have hb0 := hbound 0 n (Nat.zero_le n); simp only [Nat.cast_zero, zero_add, div_one] at hb0
        have hinv := inv_anti₀ (inv_pos.mpr (Finset.prod_pos fun j _ ↦
          norm_one_sub_div_pos hlam0 (havoid j))) hb0
        rw [inv_inv, mul_inv, show Finset.Icc 0 n = Finset.range (n + 1) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega] at hinv
        rw [apply_single_eq_mul_dualEigenSeq hs hA hlam0 hφ (n + 1), norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa [dualEigenSeq, norm_prod] using hinv) hu₀.le
    dsimp [δ] at hδ_gt; linarith

end TransposePointSpectrum

end

end Papers.arxiv_2305_04624
