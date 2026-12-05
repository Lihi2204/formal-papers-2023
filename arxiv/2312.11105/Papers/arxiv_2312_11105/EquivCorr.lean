module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Christian Weiß, "Weak
   Poissonian box correlations of higher order", arXiv:2312.11105 (v1),
   https://arxiv.org/abs/2312.11105. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11105.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Equivalent Characterizations of Higher-Order Poissonian Correlations

Equivalent formulations of $(k, \beta)$-Poissonian correlations via adjacent-difference test
averages and closed axis-aligned rectangle indicators, the implication from $(k, \beta)$-Poissonian
correlations to $(k, \beta)$-Poissonian box correlations, and the equivalence of classical
Poissonian pair correlations with $(2, 1)$-Poissonian correlations from Fiedler and Weiß,
*"Weak Poissonian box correlations of higher order"* (`arXiv:2312.11105v1`), formalized under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.11105».hasPoissonianCorr_iff_adj`: equivalence between $(k, \beta)$-Poissonian
  correlations and adjacent-difference averages `corrAdjAvg` for $k \ge 2$ and $\beta > 0$.
* `Papers.«arxiv-2312.11105».hasPoissonianCorr_iff_box`: equivalence between $(k, \beta)$-Poissonian
  correlations and convergence of rectangle-indicator averages for $k \ge 2$.
* `Papers.«arxiv-2312.11105».tfae_hasPoissonianCorr`: unified `List.TFAE` equivalence of
  conditions `(i)`, `(ii)`, and `(iii)` for $k \ge 2$ and $\beta > 0$.
* `Papers.«arxiv-2312.11105».boxCorr_eq_corrAvg_Icc`,
  `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_of_hasPoissonianCorr`: every sequence with
  $(k, \beta)$-Poissonian correlations ($k \ge 2$) also has $(k, \beta)$-Poissonian box
  correlations.
* `Papers.«arxiv-2312.11105».hasPoissonianPairCorr_iff_hasPoissonianCorr`: equivalence between
  classical Poissonian pair correlations and $(2, 1)$-Poissonian correlations.

## Source correspondence

* `main.tex` (`arXiv:2312.11105v1`, Sections 1–2):
  - Lines 84–88 and 259: `hasPoissonianPairCorr_iff_hasPoissonianCorr`.
  - `\label{prop:equiv_def_poiss_corr}` (lines 212–251): `hasPoissonianCorr_iff_adj`,
    `hasPoissonianCorr_iff_box`, `tfae_hasPoissonianCorr`.
  - Lines 114 and 259: `boxCorr_eq_corrAvg_Icc`, `hasPoissonianBoxCorr_of_hasPoissonianCorr`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators CompactlySupported Topology

namespace Papers.arxiv_2312_11105

private lemma mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p (fun _ ↦ Classical.propDecidable _) s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p (fun _ ↦ Classical.propDecidable _) s a

private lemma cfilter_subset {α : Type*} {p : α → Prop} {s : Finset α} :
    @Finset.filter α p (fun _ ↦ Classical.propDecidable _) s ⊆ s :=
  @Finset.filter_subset α p (fun _ ↦ Classical.propDecidable _) s

private lemma indicator_pi_univ_one {ι : Type*} [Fintype ι] (s : ι → Set ℝ) (t : ι → ℝ) :
    (Set.pi Set.univ s).indicator (1 : (ι → ℝ) → ℝ) t =
      ∏ i : ι, (s i).indicator (1 : ℝ → ℝ) (t i) := by
  by_cases ht : t ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem ht]
    exact (Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (ht i (Set.mem_univ i)) _).symm
  · rw [Set.indicator_of_notMem ht]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at ht
    obtain ⟨i₀, hi₀⟩ := ht
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm

/-! ### 1. Equivalence of Functional, Adjacent-Difference, and Box Correlations -/

private lemma signedDistInt_sub_int (z : ℝ) : ∃ m : ℤ, z - signedDistInt z = m := by
  rw [signedDistInt_def]; split_ifs
  · exact ⟨⌊z⌋, by rw [Int.fract]; ring⟩
  · exact ⟨⌊z⌋ + 1, by rw [Int.fract]; push_cast; ring⟩

private lemma signedDistInt_eq_self_of_abs_lt_half {s : ℝ} (hs : |s| < 1 / 2) :
    signedDistInt s = s := by
  rw [abs_lt] at hs; rw [signedDistInt_def]
  by_cases h0 : 0 ≤ s
  · rw [Int.fract_eq_self.mpr ⟨h0, by linarith⟩,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : s ≤ 1 / 2) h)]
  · push Not at h0
    have hfl : ⌊s⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; exact h0⟩
    rw [Int.fract, hfl, Int.cast_neg, Int.cast_one, sub_neg_eq_add,
      ite_eq_right_iff.mpr (fun h ↦ by linarith)]; ring

private lemma signedDistInt_eq_of_sub_int_of_abs_lt_half {z s : ℝ}
    (hm : ∃ m : ℤ, z - s = m) (hs : |s| < 1 / 2) : signedDistInt z = s := by
  obtain ⟨m, hm⟩ := hm
  rw [show z = s + m by linarith, signedDistInt_add_intCast,
    signedDistInt_eq_self_of_abs_lt_half hs]

private noncomputable def adjDiffLinearEquiv (m : ℕ) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun u l := if h : l.val + 1 < m then u l - u ⟨l.val + 1, h⟩ else u l
  invFun v l := ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.val ≤ j.val), v j
  map_add' u₁ u₂ := by
    ext l
    by_cases h : l.val + 1 < m
    · simp [h]; ring
    · simp [h]
  map_smul' c u := by
    ext l
    by_cases h : l.val + 1 < m
    · simp [h]; ring
    · simp [h]
  left_inv u := by
    have hrec : ∀ d : ℕ, ∀ l : Fin m, m - l.val = d + 1 →
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ l.val ≤ j.val),
          (if h : j.val + 1 < m then u j - u ⟨j.val + 1, h⟩ else u j)) = u l := by
      intro d; induction d with
      | zero =>
        intro l hl
        have hsing : Finset.univ.filter (fun j : Fin m ↦ l.val ≤ j.val) = {l} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hsing, Finset.sum_singleton]
        have hnot : ¬ l.val + 1 < m := by omega
        simp [hnot]
      | succ d ih =>
        intro l hl; have hlt : l.val + 1 < m := by omega
        let l' : Fin m := ⟨l.val + 1, hlt⟩
        have hsplit : Finset.univ.filter (fun j : Fin m ↦ l.val ≤ j.val) =
            insert l (Finset.univ.filter (fun j : Fin m ↦ l'.val ≤ j.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Fin.ext_iff, l']; omega
        rw [hsplit, Finset.sum_insert (by simp [l'])]
        simp only [hlt, ↓reduceDIte]
        rw [ih l' (by simp [l']; omega)]; ring
    ext l; exact hrec (m - l.val - 1) l (by omega)
  right_inv v := by
    ext l; dsimp only
    by_cases hlt : l.val + 1 < m
    · simp only [hlt, ↓reduceDIte]
      let l' : Fin m := ⟨l.val + 1, hlt⟩
      have hsplit : Finset.univ.filter (fun j : Fin m ↦ l.val ≤ j.val) =
          insert l (Finset.univ.filter (fun j : Fin m ↦ l'.val ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.ext_iff, l']; omega
      rw [hsplit, Finset.sum_insert (by simp [l'])]; ring
    · simp only [hlt, ↓reduceDIte]
      have hsing : Finset.univ.filter (fun j : Fin m ↦ l.val ≤ j.val) = {l} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hsing, Finset.sum_singleton]

private lemma det_adjDiffLinearEquiv (m : ℕ) :
    LinearMap.det (adjDiffLinearEquiv m : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = 1 := by
  let b := Pi.basisFun ℝ (Fin m)
  let M := LinearMap.toMatrix b b (adjDiffLinearEquiv m : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
  have hM (i j : Fin m) :
      M i j = if h : i.val + 1 < m then
        (Pi.single j (1 : ℝ) : Fin m → ℝ) i -
          (Pi.single j (1 : ℝ) : Fin m → ℝ) ⟨i.val + 1, h⟩
      else (Pi.single j (1 : ℝ) : Fin m → ℝ) i := by
    simp only [M, LinearMap.toMatrix_apply, b, Pi.basisFun_repr, Pi.basisFun_apply]; rfl
  have htri : M.IsUpperTriangular := by
    intro i j hij; rw [hM i j]; have hji : i ≠ j := ne_of_gt hij
    have hjlt : j.val < i.val := hij
    split_ifs with h1
    · have hne2 : (⟨i.val + 1, h1⟩ : Fin m) ≠ j := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      simp [hji, hne2]
    · simp [hji]
  rw [← LinearMap.det_toMatrix b, Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_; rw [hM i i]
  split_ifs with h1
  · have hne2 : (⟨i.val + 1, h1⟩ : Fin m) ≠ i := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    simp [hne2]
  · simp

private lemma integral_comp_adjDiffLinearEquiv (m : ℕ) (f : (Fin m → ℝ) → ℝ) :
    ∫ u : Fin m → ℝ, f (adjDiffLinearEquiv m u) = ∫ v : Fin m → ℝ, f v := by
  let A := (adjDiffLinearEquiv m).toContinuousLinearEquiv
  have hdet : LinearMap.det (adjDiffLinearEquiv m : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) ≠ 0 := by
    rw [det_adjDiffLinearEquiv m]; exact one_ne_zero
  have hmap : Measure.map (A.toHomeomorph.toMeasurableEquiv) volume = volume := by
    change Measure.map (adjDiffLinearEquiv m : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
      det_adjDiffLinearEquiv m, inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  exact MeasurePreserving.integral_comp' (f := A.toHomeomorph.toMeasurableEquiv)
    ⟨A.continuous.measurable, hmap⟩ f

private lemma exists_bound_of_hasCompactSupport {m : ℕ} (f : C_c(Fin m → ℝ, ℝ)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ w : Fin m → ℝ, f w ≠ 0 → ∀ l : Fin m, |w l| ≤ M := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, le_max_right R 1, fun w hw l ↦ ?_⟩
  have hwmem := hR (subset_tsupport f (Function.mem_support.mpr hw))
  rw [Metric.mem_closedBall, dist_zero_right] at hwmem
  exact ((norm_le_pi_norm w l).trans hwmem).trans (le_max_left R 1)

private lemma telescope_sub_sum {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ) (l : Fin (k - 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (k - 1) ↦ l.val ≤ j.val),
        (y ⟨j.val, by omega⟩ - y ⟨j.val + 1, by omega⟩) =
      y ⟨l.val, by omega⟩ - y ⟨k - 1, by omega⟩ := by
  have hrec : ∀ d : ℕ, ∀ l : Fin (k - 1), (k - 1) - l.val = d + 1 →
      (∑ j ∈ Finset.univ.filter (fun j : Fin (k - 1) ↦ l.val ≤ j.val),
        (y ⟨j.val, by omega⟩ - y ⟨j.val + 1, by omega⟩)) =
        y ⟨l.val, by omega⟩ - y ⟨k - 1, by omega⟩ := by
    intro d; induction d with
    | zero =>
      intro l hl
      have hsing : Finset.univ.filter (fun j : Fin (k - 1) ↦ l.val ≤ j.val) = {l} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hsing, Finset.sum_singleton, show (⟨l.val + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩
        from Fin.ext (by dsimp; omega)]
    | succ d ih =>
      intro l hl; have hlt : l.val + 1 < k - 1 := by omega
      let l' : Fin (k - 1) := ⟨l.val + 1, hlt⟩
      have hsplit : Finset.univ.filter (fun j : Fin (k - 1) ↦ l.val ≤ j.val) =
          insert l (Finset.univ.filter (fun j : Fin (k - 1) ↦ l'.val ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.ext_iff, l']; omega
      rw [hsplit, Finset.sum_insert (by simp [l']), ih l' (by simp [l']; omega),
        show (⟨l'.val, by omega⟩ : Fin k) = ⟨l.val + 1, by omega⟩ from rfl]; ring
  exact hrec ((k - 1) - l.val - 1) l (by omega)

private noncomputable def compCLE {m : ℕ} (f : C_c(Fin m → ℝ, ℝ))
    (e : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) : C_c(Fin m → ℝ, ℝ) :=
  ⟨⟨fun u ↦ f (e u), f.continuous.comp e.continuous⟩,
    f.hasCompactSupport.comp_homeomorph e.toHomeomorph⟩

private lemma corrAdjAvg_eq_corrAvg_comp (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 0 < β)
    (f : C_c(Fin (k - 1) → ℝ, ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop, corrAdjAvg x k β f N =
      corrAvg x k β (compCLE f (adjDiffLinearEquiv (k - 1)).toContinuousLinearEquiv) N := by
  let A := (adjDiffLinearEquiv (k - 1)).toContinuousLinearEquiv
  obtain ⟨M, hM1, hM⟩ := exists_bound_of_hasCompactSupport f
  have hNβ : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ β) Filter.atTop Filter.atTop :=
    (_root_.tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hNβ.eventually (Filter.eventually_gt_atTop (2 * ((k - 1 : ℕ) : ℝ) * M))]
    with N hN
  have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hNpos : (0 : ℝ) < (N : ℝ) ^ β := lt_trans (by nlinarith) hN
  have hk0 : k ≠ 0 := by omega
  rw [corrAdjAvg_def, corrAvg_def]
  simp only [hk0, ↓reduceDIte]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  let u : Fin (k - 1) → ℝ := fun l ↦
    (N : ℝ) ^ β * signedDistInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩))
  let v : Fin (k - 1) → ℝ := fun l ↦
    (N : ℝ) ^ β * signedDistInt (x (i ⟨l.val, by omega⟩) - x (i ⟨l.val + 1, by omega⟩))
  change f v = f (A u)
  have hEq_of_fv : f v ≠ 0 → v = A u := fun hfv ↦ by
    have hv_bd := hM v hfv
    have hu_eq : u = A.symm v := by
      ext l
      have hm : ∃ m : ℤ, (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k - 1) ↦ l.val ≤ j.val),
            signedDistInt (x (i ⟨j.val, by omega⟩) - x (i ⟨j.val + 1, by omega⟩)) = m := by
        choose mj hmj using fun j : Fin (k - 1) ↦
          signedDistInt_sub_int (x (i ⟨j.val, by omega⟩) - x (i ⟨j.val + 1, by omega⟩))
        refine ⟨∑ j ∈ Finset.univ.filter (fun j : Fin (k - 1) ↦ l.val ≤ j.val), mj j, ?_⟩
        rw [← telescope_sub_sum hk (fun r ↦ x (i r)) l, ← Finset.sum_sub_distrib]
        push_cast; exact Finset.sum_congr rfl fun j _ ↦ hmj j
      have habs : |∑ j ∈ Finset.univ.filter (fun j : Fin (k - 1) ↦ l.val ≤ j.val),
          signedDistInt (x (i ⟨j.val, by omega⟩) - x (i ⟨j.val + 1, by omega⟩))| < 1 / 2 := calc
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (k - 1) ↦ l.val ≤ j.val),
            |signedDistInt (x (i ⟨j.val, by omega⟩) - x (i ⟨j.val + 1, by omega⟩))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin (k - 1) ↦ l.val ≤ j.val), (M / (N : ℝ) ^ β) :=
          Finset.sum_le_sum fun j _ ↦ (le_div_iff₀ hNpos).mpr (by
            simpa [v, abs_mul, abs_of_pos hNpos, mul_comm] using hv_bd j)
        _ ≤ ((k - 1 : ℕ) : ℝ) * (M / (N : ℝ) ^ β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
            (by simp))) (div_nonneg (by linarith) hNpos.le)
        _ < 1 / 2 := by rw [mul_div_assoc', div_lt_iff₀ hNpos]; linarith
      have hsdi := signedDistInt_eq_of_sub_int_of_abs_lt_half hm habs
      change u l = ∑ j ∈ Finset.univ.filter (fun j : Fin (k - 1) ↦ l.val ≤ j.val), v j
      dsimp only [u, v]
      rw [← Finset.mul_sum, hsdi]
    rw [hu_eq, A.apply_symm_apply]
  have hEq_of_fAu : f (A u) ≠ 0 → v = A u := fun hfAu ↦ by
    have hAu_bd := hM (A u) hfAu; ext l
    by_cases hlt : l.val + 1 < k - 1
    · have hAul : A u l = u l - u ⟨l.val + 1, hlt⟩ := by
        change (if h : l.val + 1 < k - 1 then u l - u ⟨l.val + 1, h⟩ else u l) = _
        simp [hlt]
      let s := (A u l) / (N : ℝ) ^ β
      have hm : ∃ m : ℤ,
          (x (i ⟨l.val, by omega⟩) - x (i ⟨l.val + 1, by omega⟩)) - s = m := by
        obtain ⟨m₁, hm₁⟩ := signedDistInt_sub_int
          (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩))
        obtain ⟨m₂, hm₂⟩ := signedDistInt_sub_int
          (x (i ⟨l.val + 1, by omega⟩) - x (i ⟨k - 1, by omega⟩))
        refine ⟨m₁ - m₂, ?_⟩
        have hs_eq : s = signedDistInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)) -
            signedDistInt (x (i ⟨l.val + 1, by omega⟩) - x (i ⟨k - 1, by omega⟩)) := by
          dsimp only [s]; rw [hAul]; dsimp only [u]; field_simp [hNpos.ne']
        rw [hs_eq]; push_cast; linarith
      have habs : |s| < 1 / 2 := by
        have hk1pos : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
        have hM_lt : 2 * M < (N : ℝ) ^ β := by nlinarith
        dsimp only [s]; rw [abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]; linarith [hAu_bd l]
      rw [show v l = (N : ℝ) ^ β * signedDistInt _ from rfl,
        signedDistInt_eq_of_sub_int_of_abs_lt_half hm habs]
      dsimp only [s]; field_simp [hNpos.ne']
    · have hAul : A u l = u l := by
        change (if h : l.val + 1 < k - 1 then u l - u ⟨l.val + 1, h⟩ else u l) = _
        simp [hlt]
      have hlast : (⟨l.val + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hAul]; dsimp only [u, v]; rw [hlast]
  by_cases hfv : f v = 0
  · by_cases hfAu : f (A u) = 0 <;> [rw [hfv, hfAu]; exact congrArg f (hEq_of_fAu hfAu)]
  · exact congrArg f (hEq_of_fv hfv)

/-- Equivalence between $(k, \beta)$-Poissonian correlations and adjacent-difference functional
averages for $k \ge 2$ and $\beta > 0$. -/
theorem hasPoissonianCorr_iff_adj (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 0 < β) :
    HasPoissonianCorr x k β ↔
      ∀ f : C_c(Fin (k - 1) → ℝ, ℝ),
        Filter.Tendsto (fun N ↦ corrAdjAvg x k β f N) Filter.atTop (nhds (∫ u, f u)) := by
  let A := (adjDiffLinearEquiv (k - 1)).toContinuousLinearEquiv
  constructor
  · intro h f
    have htend := (hasPoissonianCorr_def x k β ▸ h) (compCLE f A)
    change Filter.Tendsto (fun N ↦ corrAvg x k β (compCLE f A) N) Filter.atTop
      (nhds (∫ u : Fin (k - 1) → ℝ, f (adjDiffLinearEquiv (k - 1) u))) at htend
    rw [integral_comp_adjDiffLinearEquiv (k - 1) f] at htend
    exact htend.congr' ((corrAdjAvg_eq_corrAvg_comp x hk hβ f).mono fun _ hN ↦ hN.symm)
  · intro h; rw [hasPoissonianCorr_def]; intro g
    let f := compCLE g A.symm
    have hfA : compCLE f A = g := by ext u; exact congrArg g (A.symm_apply_apply u)
    have hint : ∫ v : Fin (k - 1) → ℝ, f v = ∫ u : Fin (k - 1) → ℝ, g u := by
      rw [← integral_comp_adjDiffLinearEquiv (k - 1) (f : (Fin (k - 1) → ℝ) → ℝ)]
      congr 1; ext u; exact congrArg g (A.symm_apply_apply u)
    have hcongr := corrAdjAvg_eq_corrAvg_comp x hk hβ f
    rw [hfA] at hcongr; exact (hint ▸ h f).congr' hcongr

private lemma corrAvg_add (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (f g : (Fin (k - 1) → ℝ) → ℝ) (N : ℕ) :
    corrAvg x k β (fun u ↦ f u + g u) N = corrAvg x k β f N + corrAvg x k β g N := by
  rw [corrAvg_def, corrAvg_def, corrAvg_def]
  split_ifs <;> [simp; rw [Finset.sum_add_distrib, add_div]]

private lemma corrAvg_sub (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (f g : (Fin (k - 1) → ℝ) → ℝ) (N : ℕ) :
    corrAvg x k β (fun u ↦ f u - g u) N = corrAvg x k β f N - corrAvg x k β g N := by
  rw [corrAvg_def, corrAvg_def, corrAvg_def]
  split_ifs <;> [simp; rw [Finset.sum_sub_distrib, sub_div]]

private lemma corrAvg_smul (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (c : ℝ) (f : (Fin (k - 1) → ℝ) → ℝ)
    (N : ℕ) : corrAvg x k β (fun u ↦ c * f u) N = c * corrAvg x k β f N := by
  rw [corrAvg_def, corrAvg_def]; split_ifs <;> [simp; rw [← Finset.mul_sum, mul_div_assoc]]

private lemma corrAvg_sum {ι : Type*} (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (s : Finset ι)
    (f : ι → (Fin (k - 1) → ℝ) → ℝ) (N : ℕ) :
    corrAvg x k β (fun u ↦ ∑ j ∈ s, f j u) N = ∑ j ∈ s, corrAvg x k β (f j) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [corrAvg_def]
  | @insert a s has ih => simp_rw [Finset.sum_insert has]; rw [corrAvg_add, ih]

private lemma abs_corrAvg_le (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (f : (Fin (k - 1) → ℝ) → ℝ) (N : ℕ) :
    |corrAvg x k β f N| ≤ corrAvg x k β (fun u ↦ |f u|) N := by
  rw [corrAvg_def, corrAvg_def]; split_ifs
  · simp
  · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)

private noncomputable def trapBump (a b δ : ℝ) : ℝ → ℝ :=
  fun t ↦ max 0 (min 1 (min ((t - a) / δ) ((b - t) / δ)))

private lemma continuous_trapBump (a b δ : ℝ) : Continuous (trapBump a b δ) := by
  unfold trapBump; fun_prop

private lemma indicator_Icc_le_trapBump {a b δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (Set.Icc (a + δ) (b - δ)).indicator (1 : ℝ → ℝ) t ≤ trapBump a b δ t := by
  by_cases ht : t ∈ Set.Icc (a + δ) (b - δ)
  · rw [Set.indicator_of_mem ht, Pi.one_apply]
    exact (le_max_right _ _).trans' (le_min le_rfl (le_min
      ((one_le_div hδ).mpr (by linarith [ht.1]))
      ((one_le_div hδ).mpr (by linarith [ht.2]))))
  · rw [Set.indicator_of_notMem ht]; exact le_max_left _ _

private lemma trapBump_le_indicator_Icc {a b δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    trapBump a b δ t ≤ (Set.Icc a b).indicator (1 : ℝ → ℝ) t := by
  by_cases ht : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem ht, Pi.one_apply]; exact max_le zero_le_one (min_le_left _ _)
  · rw [Set.indicator_of_notMem ht]; simp only [Set.mem_Icc, not_and, not_le] at ht
    by_cases h1 : t < a
    · exact max_le le_rfl ((min_le_right _ _).trans ((min_le_left _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)))
    · exact max_le le_rfl ((min_le_right _ _).trans ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith [ht (not_lt.mp h1)]) hδ.le)))

private noncomputable def trapBumpBox {m : ℕ} (a b : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    C_c(Fin m → ℝ, ℝ) :=
  ⟨⟨fun u ↦ ∏ l : Fin m, trapBump (a l) (b l) δ (u l),
    continuous_finsetProd _ fun l _ ↦ (continuous_trapBump _ _ _).comp (continuous_apply l)⟩,
   HasCompactSupport.of_support_subset_isCompact
    (K := Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l))
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) fun u hu l _ ↦ by
      by_contra hnot
      have h0 : trapBump (a l) (b l) δ (u l) = 0 :=
        le_antisymm ((trapBump_le_indicator_Icc hδ (u l)).trans_eq
          (Set.indicator_of_notMem hnot _)) (le_max_left _ _)
      exact Function.mem_support.mp hu (Finset.prod_eq_zero (Finset.mem_univ l) h0)⟩

private lemma integrable_indicator_pi_Icc {m : ℕ} (a b : Fin m → ℝ) :
    Integrable ((Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)).indicator
      (1 : (Fin m → ℝ) → ℝ)) := by
  have hfin : volume (Set.pi Set.univ fun l : Fin m ↦ Set.Icc (a l) (b l)) < ⊤ := by
    rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  exact (integrableOn_const hfin.ne).integrable_indicator
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

private lemma integral_indicator_pi_Icc {m : ℕ} (a b : Fin m → ℝ) :
    ∫ u : Fin m → ℝ, (Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)).indicator
      (1 : (Fin m → ℝ) → ℝ) u = ∏ l : Fin m, max 0 (b l - a l) := by
  rw [integral_indicator_one (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc), measureReal_def,
    Set.pi_univ_Icc, Real.volume_Icc_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  by_cases h : a l ≤ b l
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr h)]
  · push Not at h
    rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero, max_eq_left (by linarith)]

private lemma corrAvg_box_of_hasPoissonianCorr (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (h : HasPoissonianCorr x k β) (a b : Fin (k - 1) → ℝ) (hab : ∀ l, a l ≤ b l) :
    Filter.Tendsto
      (fun N ↦ corrAvg x k β
        ((Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)).indicator
          (1 : (Fin (k - 1) → ℝ) → ℝ)) N)
      Filter.atTop (nhds (∏ l : Fin (k - 1), (b l - a l))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let L : ℝ := ∏ l : Fin (k - 1), (b l - a l)
  have hup_tend : Filter.Tendsto
      (fun δ : ℝ ↦ ∏ l : Fin (k - 1), max 0 (b l - a l + 2 * δ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds L) := by
    have h0 : (∏ l : Fin (k - 1), max 0 (b l - a l + 2 * 0)) = L :=
      Finset.prod_congr rfl fun l _ ↦ by simp [max_eq_right (sub_nonneg.mpr (hab l))]
    exact h0 ▸ (Continuous.continuousWithinAt (by fun_prop))
  have hlo_tend : Filter.Tendsto
      (fun δ : ℝ ↦ ∏ l : Fin (k - 1), max 0 (b l - a l - 2 * δ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds L) := by
    have h0 : (∏ l : Fin (k - 1), max 0 (b l - a l - 2 * 0)) = L :=
      Finset.prod_congr rfl fun l _ ↦ by simp [max_eq_right (sub_nonneg.mpr (hab l))]
    exact h0 ▸ (Continuous.continuousWithinAt (by fun_prop))
  have hmem0 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ := self_mem_nhdsWithin
  have hev_up : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∏ l : Fin (k - 1), max 0 (b l - a l + 2 * δ)) < L + ε / 2 :=
    hup_tend.eventually (Iio_mem_nhds (by linarith))
  have hev_lo : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      L - ε / 2 < ∏ l : Fin (k - 1), max 0 (b l - a l - 2 * δ) :=
    hlo_tend.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hup_lt, hlo_gt⟩ := (hmem0.and (hev_up.and hev_lo)).exists
  let fUp := trapBumpBox (fun l ↦ a l - δ) (fun l ↦ b l + δ) hδ
  let fDown := trapBumpBox a b hδ
  have hfDown_le (u : Fin (k - 1) → ℝ) : fDown u ≤
      (Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)).indicator (1 : (Fin (k - 1) → ℝ) → ℝ) u := by
    change (∏ l : Fin (k - 1), trapBump (a l) (b l) δ (u l)) ≤ _
    rw [indicator_pi_univ_one]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ le_max_left _ _) fun l _ ↦
      trapBump_le_indicator_Icc hδ (u l)
  have hle_fUp (u : Fin (k - 1) → ℝ) :
      (Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)).indicator (1 : (Fin (k - 1) → ℝ) → ℝ) u ≤
        fUp u := by
    change _ ≤ ∏ l : Fin (k - 1), trapBump (a l - δ) (b l + δ) δ (u l)
    rw [indicator_pi_univ_one]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      fun l _ ↦ by simpa [sub_add_cancel, add_sub_cancel_right] using
        indicator_Icc_le_trapBump (a := a l - δ) (b := b l + δ) hδ (u l)
  have hint_up : ∫ u, fUp u ≤ ∏ l : Fin (k - 1), max 0 (b l - a l + 2 * δ) := by
    calc ∫ u, fUp u ≤ ∫ u, (Set.pi Set.univ fun l ↦ Set.Icc (a l - δ) (b l + δ)).indicator
          (1 : (Fin (k - 1) → ℝ) → ℝ) u := integral_mono
            (fUp.continuous.integrable_of_hasCompactSupport fUp.hasCompactSupport)
            (integrable_indicator_pi_Icc _ _) fun u ↦ by
              change (∏ l : Fin (k - 1), trapBump (a l - δ) (b l + δ) δ (u l)) ≤ _
              rw [indicator_pi_univ_one]
              exact Finset.prod_le_prod₀ (fun _ _ ↦ le_max_left _ _) fun l _ ↦
                trapBump_le_indicator_Icc hδ (u l)
      _ = ∏ l : Fin (k - 1), max 0 (b l - a l + 2 * δ) := by
        rw [integral_indicator_pi_Icc]; exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf
  have hint_down : ∏ l : Fin (k - 1), max 0 (b l - a l - 2 * δ) ≤ ∫ u, fDown u := by
    calc ∏ l : Fin (k - 1), max 0 (b l - a l - 2 * δ)
        = ∫ u, (Set.pi Set.univ fun l ↦ Set.Icc (a l + δ) (b l - δ)).indicator
            (1 : (Fin (k - 1) → ℝ) → ℝ) u := by
          rw [integral_indicator_pi_Icc]; exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf
      _ ≤ ∫ u, fDown u := integral_mono (integrable_indicator_pi_Icc _ _)
          (fDown.continuous.integrable_of_hasCompactSupport fDown.hasCompactSupport) fun u ↦ by
            change _ ≤ ∏ l : Fin (k - 1), trapBump (a l) (b l) δ (u l)
            rw [indicator_pi_univ_one]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
              fun l _ ↦ indicator_Icc_le_trapBump hδ (u l)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ((hasPoissonianCorr_def x k β ▸ h) fUp))
    (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ((hasPoissonianCorr_def x k β ▸ h) fDown))
    (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := abs_lt.mp (hN₁ N ((le_max_left N₁ N₂).trans hN))
  have h2 := abs_lt.mp (hN₂ N ((le_max_right N₁ N₂).trans hN))
  have hmono1 := corrAvg_le_corrAvg x k β hfDown_le N
  have hmono2 := corrAvg_le_corrAvg x k β hle_fUp N
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma hasPoissonianCorr_of_box (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (hbox : ∀ a b : Fin (k - 1) → ℝ, (∀ l, a l ≤ b l) →
      Filter.Tendsto
        (fun N ↦ corrAvg x k β
          ((Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)).indicator
            (1 : (Fin (k - 1) → ℝ) → ℝ)) N)
        Filter.atTop (nhds (∏ l : Fin (k - 1), (b l - a l)))) :
    HasPoissonianCorr x k β := by
  rw [hasPoissonianCorr_def]; intro f; rw [Metric.tendsto_atTop]; intro ε hε
  let m := k - 1
  obtain ⟨R, _, hfR⟩ := exists_bound_of_hasCompactSupport f
  obtain ⟨Bf, hBf0, hBf⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |f u| ≤ B := by
    obtain ⟨B, hB⟩ := (f.hasCompactSupport.isCompact_range f.continuous).isBounded.subset_closedBall
      (0 : ℝ)
    refine ⟨max B 0, le_max_right B 0, fun u ↦ ?_⟩
    have hu := hB (Set.mem_range_self u); rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hu
    exact hu.trans (le_max_left B 0)
  let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-R) R
  have hK_cmp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let η : ℝ := ε / (4 * (2 * R) ^ m)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_cmp.uniformContinuousOn_of_continuous f.continuous.continuousOn) η hη
  obtain ⟨M, hMpos, hM⟩ : ∃ M : ℕ, 1 ≤ M ∧ 2 * R / (M : ℝ) < δ := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * R / δ); refine ⟨max M 1, le_max_right M 1, ?_⟩
    have hM1 : (0 : ℝ) < (max M 1 : ℕ) := by exact_mod_cast (by omega : 0 < max M 1)
    have hlt : 2 * R / δ < (max M 1 : ℕ) := lt_of_lt_of_le hM (by exact_mod_cast le_max_left M 1)
    rw [div_lt_iff₀ hM1]; rw [div_lt_iff₀ hδ] at hlt; linarith
  have hMR : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let h : ℝ := 2 * R / (M : ℝ); have hhpos : 0 < h := by positivity
  let aBox : (Fin m → Fin M) → (Fin m → ℝ) := fun α l ↦ -R + (α l : ℝ) * h
  let bBox : (Fin m → Fin M) → (Fin m → ℝ) := fun α l ↦ -R + ((α l : ℝ) + 1) * h
  let B : (Fin m → Fin M) → Set (Fin m → ℝ) := fun α ↦
    Set.pi Set.univ fun l ↦ Set.Icc (aBox α l) (bBox α l)
  have hc_mem (α : Fin m → Fin M) : aBox α ∈ B α := fun l _ ↦ ⟨le_rfl, by linarith⟩
  have hB_sub (α : Fin m → Fin M) : B α ⊆ K := fun u hu l _ ↦ by
    have hα_le : ((α l : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast (α l).isLt
    have hl1 : -R ≤ aBox α l := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hhpos.le)
    have hl2 : bBox α l ≤ R := calc -R + ((α l : ℝ) + 1) * (2 * R / (M : ℝ))
        ≤ -R + (M : ℝ) * (2 * R / (M : ℝ)) := by gcongr
      _ = R := by field_simp [hMR.ne']; ring
    exact ⟨hl1.trans (hu l (Set.mem_univ l)).1, (hu l (Set.mem_univ l)).2.trans hl2⟩
  let aH : Fin m → Fin (M + 1) → Fin m → ℝ := fun l j r ↦ if r = l then -R + (j : ℝ) * h else -R
  let bH : Fin m → Fin (M + 1) → Fin m → ℝ := fun l j r ↦ if r = l then -R + (j : ℝ) * h else R
  let H : Fin m → Fin (M + 1) → Set (Fin m → ℝ) := fun l j ↦
    Set.pi Set.univ fun r ↦ Set.Icc (aH l j r) (bH l j r)
  let Cbdry : ℝ := (1 + ((M : ℝ) ^ m)) * Bf; have hCbdry : 0 ≤ Cbdry := by positivity
  let approx : (Fin m → ℝ) → ℝ := fun u ↦
    ∑ α : Fin m → Fin M, f (aBox α) * (B α).indicator (1 : (Fin m → ℝ) → ℝ) u
  let errBound : (Fin m → ℝ) → ℝ := fun u ↦
    η * K.indicator (1 : (Fin m → ℝ) → ℝ) u +
      Cbdry * ∑ l : Fin m, ∑ j : Fin (M + 1), (H l j).indicator (1 : (Fin m → ℝ) → ℝ) u
  have herr_pt : ∀ u : Fin m → ℝ, |f u - approx u| ≤ errBound u := fun u ↦ by
    by_cases huK : u ∈ K
    · by_cases huH : ∃ l : Fin m, ∃ j : Fin (M + 1), u ∈ H l j
      · obtain ⟨l₀, j₀, huH0⟩ := huH
        have hsum1 : 1 ≤ ∑ l : Fin m, ∑ j : Fin (M + 1),
            (H l j).indicator (1 : (Fin m → ℝ) → ℝ) u := by
          have hmem1 : (1 : ℝ) = (H l₀ j₀).indicator (1 : (Fin m → ℝ) → ℝ) u := by
            rw [Set.indicator_of_mem huH0]; rfl
          rw [hmem1]
          exact (Finset.single_le_sum (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Finset.mem_univ j₀)).trans (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg
              fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Finset.mem_univ l₀))
        have hleft : |f u - approx u| ≤ Cbdry := calc
          |f u - approx u| ≤ |f u| + |approx u| := abs_sub _ _
          _ ≤ Bf + ∑ α : Fin m → Fin M, |f (aBox α) * (B α).indicator (1 : (Fin m → ℝ) → ℝ) u| :=
            add_le_add (hBf u) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ Bf + ∑ _ : Fin m → Fin M, Bf :=
            add_le_add le_rfl (Finset.sum_le_sum fun α _ ↦ by
              rw [abs_mul]; by_cases hα : u ∈ B α <;> simp [hα, hBf (aBox α), hBf0])
          _ = Cbdry := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
              Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, Cbdry]; ring
        exact le_add_of_nonneg_of_le
          (mul_nonneg hη.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (hleft.trans (le_mul_of_one_le_right hCbdry hsum1))
      · push Not at huH
        have hne_grid (l : Fin m) (j : ℕ) (hj : j ≤ M) : u l ≠ -R + (j : ℝ) * h := fun heq ↦
          huH l ⟨j, Nat.lt_succ_of_le hj⟩ fun r _ ↦ by
            dsimp only [aH, bH]; split_ifs with hr <;> [subst hr; exact huK r (Set.mem_univ r)]
            simp [heq]
        have hlt_R (l : Fin m) : -R < u l ∧ u l < R := by
          have hl := huK l (Set.mem_univ l)
          have h0 : u l ≠ -R := by simpa using hne_grid l 0 (Nat.zero_le M)
          have hM_eq : -R + (M : ℝ) * h = R := by dsimp only [h]; field_simp [hMR.ne']; ring
          exact ⟨lt_of_le_of_ne hl.1 h0.symm,
            lt_of_le_of_ne hl.2 (by rw [← hM_eq]; exact hne_grid l M le_rfl)⟩
        have hex_uniq (l : Fin m) :
            ∃! j : Fin M, u l ∈ Set.Icc (-R + (j : ℝ) * h) (-R + ((j : ℝ) + 1) * h) := by
          have hdiv0 : 0 ≤ (u l + R) / h := div_nonneg (by linarith [(hlt_R l).1]) hhpos.le
          have hdivM : (u l + R) / h < (M : ℝ) := by
            rw [div_lt_iff₀ hhpos]
            have : (M : ℝ) * h = 2 * R := by dsimp only [h]; field_simp [hMR.ne']
            linarith [(hlt_R l).2]
          refine ⟨⟨Nat.floor ((u l + R) / h), by
            rw [← @Nat.cast_lt ℝ]; exact (Nat.floor_le hdiv0).trans_lt hdivM⟩, ?_, fun j hj ↦ ?_⟩
          · have h1 := Nat.floor_le hdiv0; have h2 := Nat.lt_floor_add_one ((u l + R) / h)
            rw [le_div_iff₀ hhpos] at h1; rw [div_lt_iff₀ hhpos] at h2
            exact ⟨by linarith, by linarith⟩
          · have hlt1 := lt_of_le_of_ne hj.1 (hne_grid l j.val j.isLt.le).symm
            have hlt2 := lt_of_le_of_ne hj.2 (by
              simpa [Nat.cast_add, Nat.cast_one] using hne_grid l (j.val + 1) j.isLt)
            exact Fin.ext (((Nat.floor_eq_iff hdiv0).mpr
              ⟨(le_div_iff₀ hhpos).mpr (by linarith),
               (div_lt_iff₀ hhpos).mpr (by linarith)⟩).symm)
        choose α₀ hα₀_mem hα₀_uniq using hex_uniq
        have happrox_eq : approx u = f (aBox α₀) := by
          dsimp only [approx]; rw [Finset.sum_eq_single α₀]
          · rw [Set.indicator_of_mem (fun l _ ↦ hα₀_mem l), Pi.one_apply, mul_one]
          · intro α _ hne
            refine mul_eq_zero_of_right _ (Set.indicator_of_notMem (fun huα ↦ hne ?_) _)
            ext l; exact congrArg Fin.val (hα₀_uniq l (α l) (huα l (Set.mem_univ l)))
          · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
        have hdist : dist u (aBox α₀) < δ := by
          rw [dist_pi_lt_iff hδ]; intro l
          have hul := hα₀_mem l; have hcl := hc_mem α₀ l (Set.mem_univ l)
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hul.1, hcl.2], by linarith [hul.2, hcl.1]⟩
        have hdiff : |f u - f (aBox α₀)| ≤ η := by
          have hd := (hucδ u huK (aBox α₀) (hB_sub α₀ (hc_mem α₀)) hdist).le
          rwa [Real.dist_eq] at hd
        have hnonneg : 0 ≤ Cbdry * ∑ l : Fin m, ∑ j : Fin (M + 1),
            (H l j).indicator (1 : (Fin m → ℝ) → ℝ) u :=
          mul_nonneg hCbdry (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        rw [happrox_eq]; dsimp only [errBound]; rw [Set.indicator_of_mem huK, Pi.one_apply, mul_one]
        linarith
    · have hfu0 : f u = 0 := by by_contra hne; exact huK (fun l _ ↦ abs_le.mp (hfR u hne l))
      have happrox0 : approx u = 0 := Finset.sum_eq_zero fun α _ ↦ by
        rw [Set.indicator_of_notMem (fun huα ↦ huK (hB_sub α huα)), mul_zero]
      rw [hfu0, happrox0, sub_self, abs_zero]
      exact add_nonneg (mul_nonneg hη.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        (mul_nonneg hCbdry (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hint_err :
      |(∫ u, f u) - ∑ α : Fin m → Fin M, f (aBox α) * ∏ l : Fin m, (bBox α l - aBox α l)| ≤
        η * (2 * R) ^ m := by
    have happrox_int : Integrable approx :=
      integrable_finsetSum _ fun α _ ↦ (integrable_indicator_pi_Icc _ _).const_mul _
    have hH_sum_int : Integrable (fun u ↦ ∑ l : Fin m, ∑ j : Fin (M + 1),
        (H l j).indicator (1 : (Fin m → ℝ) → ℝ) u) := integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ integrable_indicator_pi_Icc _ _
    have happrox_eval : ∫ u, approx u =
        ∑ α : Fin m → Fin M, f (aBox α) * ∏ l : Fin m, (bBox α l - aBox α l) := by
      dsimp only [approx]
      rw [integral_finsetSum _ fun _ _ ↦ (integrable_indicator_pi_Icc _ _).const_mul _]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_const_mul, integral_indicator_pi_Icc]
      congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hsub_eq : bBox α l - aBox α l = h := by dsimp only [aBox, bBox]; ring
      rw [hsub_eq, max_eq_right hhpos.le]
    have herr_eval : ∫ u, errBound u = η * (2 * R) ^ m := by
      dsimp only [errBound]
      rw [integral_add ((integrable_indicator_pi_Icc _ _).const_mul _) (hH_sum_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator_pi_Icc]
      have hH_sum : ∫ u, ∑ l : Fin m, ∑ j : Fin (M + 1),
          (H l j).indicator (1 : (Fin m → ℝ) → ℝ) u = 0 := by
        rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
          integrable_indicator_pi_Icc _ _]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [integral_finsetSum _ fun _ _ ↦ integrable_indicator_pi_Icc _ _]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [integral_indicator_pi_Icc]
        exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [aH, bH])
      rw [hH_sum, mul_zero, add_zero]
      simp [show R - -R = 2 * R by ring, max_eq_right (by linarith : (0 : ℝ) ≤ 2 * R)]
    have hf_int : Integrable (f : (Fin m → ℝ) → ℝ) volume :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    calc |(∫ u, f u) - ∑ α : Fin m → Fin M, f (aBox α) * ∏ l : Fin m, (bBox α l - aBox α l)|
        = |∫ u, (f u - approx u)| := by rw [← happrox_eval, integral_sub hf_int happrox_int]
      _ ≤ ∫ u, |f u - approx u| := abs_integral_le_integral_abs
      _ ≤ ∫ u, errBound u := integral_mono (hf_int.sub happrox_int).abs
          (((integrable_indicator_pi_Icc _ _).const_mul _).add (hH_sum_int.const_mul _)) herr_pt
      _ = η * (2 * R) ^ m := herr_eval
  have hη_val : η * (2 * R) ^ m = ε / 4 := by
    have h2R : (2 * R) ^ m ≠ 0 := pow_ne_zero _ (by linarith); dsimp only [η]; field_simp [h2R]
  have hcorr_approx_bound (N : ℕ) :
      |corrAvg x k β f N -
          ∑ α : Fin m → Fin M, f (aBox α) * corrAvg x k β ((B α).indicator 1) N| ≤
        corrAvg x k β errBound N := by
    have hlin : corrAvg x k β (fun u ↦ f u - approx u) N =
        corrAvg x k β f N -
          ∑ α : Fin m → Fin M, f (aBox α) * corrAvg x k β ((B α).indicator 1) N := by
      rw [corrAvg_sub]; congr 1; dsimp only [approx]; rw [corrAvg_sum]
      exact Finset.sum_congr rfl fun α _ ↦ corrAvg_smul x k β _ _ N
    exact hlin ▸ (abs_corrAvg_le x k β _ N).trans (corrAvg_le_corrAvg x k β herr_pt N)
  have herr_tend : Filter.Tendsto (fun N ↦ corrAvg x k β errBound N) Filter.atTop
      (nhds (η * (2 * R) ^ m)) := by
    have heq (N : ℕ) : corrAvg x k β errBound N =
        η * corrAvg x k β (K.indicator 1) N +
          Cbdry * ∑ l : Fin m, ∑ j : Fin (M + 1), corrAvg x k β ((H l j).indicator 1) N := by
      dsimp only [errBound]; rw [corrAvg_add, corrAvg_smul, corrAvg_smul, corrAvg_sum]
      congr 2; exact Finset.sum_congr rfl fun l _ ↦ corrAvg_sum x k β _ _ N
    simp_rw [heq]
    have hK_tend : Filter.Tendsto (fun N ↦ corrAvg x k β (K.indicator 1) N) Filter.atTop
        (nhds ((2 * R) ^ m)) := by
      have ht := hbox (fun _ ↦ -R) (fun _ ↦ R) (fun _ ↦ by linarith)
      rwa [show (∏ _ : Fin (k - 1), (R - -R)) = (2 * R) ^ m by
        simp [m, show R - -R = 2 * R by ring]] at ht
    have hH_tend (l : Fin m) (j : Fin (M + 1)) :
        Filter.Tendsto (fun N ↦ corrAvg x k β ((H l j).indicator 1) N) Filter.atTop (nhds 0) := by
      have ht := hbox (aH l j) (bH l j) fun r ↦ by dsimp only [aH, bH]; split_ifs <;> linarith
      have hp0 : (∏ r : Fin (k - 1), (bH l j r - aH l j r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) (by simp [aH, bH])
      rwa [hp0] at ht
    have hcomb := (hK_tend.const_mul η).add
      ((tendsto_finsetSum Finset.univ fun l _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦ hH_tend l j).const_mul Cbdry)
    rwa [show η * (2 * R) ^ m + Cbdry * ∑ _ : Fin m, ∑ _ : Fin (M + 1), (0 : ℝ) =
      η * (2 * R) ^ m by simp] at hcomb
  have hsum_tend : Filter.Tendsto
      (fun N ↦ ∑ α : Fin m → Fin M, f (aBox α) * corrAvg x k β ((B α).indicator 1) N)
      Filter.atTop
      (nhds (∑ α : Fin m → Fin M, f (aBox α) * ∏ l : Fin m, (bBox α l - aBox α l))) :=
    tendsto_finsetSum _ fun α _ ↦
      (hbox (aBox α) (bBox α) fun l ↦ by dsimp only [aBox, bBox]; linarith).const_mul _
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp herr_tend) (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hsum_tend) (ε / 4) (by linarith)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := abs_lt.mp (hN₁ N ((le_max_left N₁ N₂).trans hN))
  have h2 := abs_lt.mp (hN₂ N ((le_max_right N₁ N₂).trans hN))
  have herr_lt : corrAvg x k β errBound N < ε / 2 := by linarith [hη_val]
  have h3 := abs_lt.mp ((hcorr_approx_bound N).trans_lt herr_lt)
  have h4 := abs_le.mp (show
    |(∑ α : Fin m → Fin M, f (aBox α) * ∏ l : Fin m, (bBox α l - aBox α l)) - ∫ u, f u| ≤ ε / 4 by
      rw [abs_sub_comm]; exact hint_err.trans_eq hη_val)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Equivalence between $(k, \beta)$-Poissonian correlations and convergence of the normalized
correlation average on closed axis-aligned boxes. -/
theorem hasPoissonianCorr_iff_box (x : ℕ → ℝ) (k : ℕ) (β : ℝ) :
    HasPoissonianCorr x k β ↔
      ∀ a b : Fin (k - 1) → ℝ, (∀ l, a l ≤ b l) →
        Filter.Tendsto
          (fun N ↦ corrAvg x k β
            ((Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)).indicator
              (1 : (Fin (k - 1) → ℝ) → ℝ)) N)
          Filter.atTop (nhds (∏ l : Fin (k - 1), (b l - a l))) :=
  ⟨fun h a b hab ↦ corrAvg_box_of_hasPoissonianCorr x k β h a b hab,
   fun h ↦ hasPoissonianCorr_of_box x k β h⟩

/-- Unified three-way equivalence of functional, adjacent-difference, and rectangle-indicator
characterizations of $(k, \beta)$-Poissonian correlations for $k \ge 2$ and $\beta > 0$. -/
theorem tfae_hasPoissonianCorr (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 0 < β) :
    List.TFAE
      [HasPoissonianCorr x k β,
       ∀ f : C_c(Fin (k - 1) → ℝ, ℝ),
         Filter.Tendsto (fun N ↦ corrAdjAvg x k β f N) Filter.atTop (nhds (∫ u, f u)),
       ∀ a b : Fin (k - 1) → ℝ, (∀ l, a l ≤ b l) →
         Filter.Tendsto
           (fun N ↦ corrAvg x k β
             ((Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)).indicator
               (1 : (Fin (k - 1) → ℝ) → ℝ)) N)
           Filter.atTop (nhds (∏ l : Fin (k - 1), (b l - a l)))] := by
  tfae_have 1 ↔ 2 := hasPoissonianCorr_iff_adj x hk hβ
  tfae_have 1 ↔ 3 := hasPoissonianCorr_iff_box x k β
  tfae_finish

/-! ### 2. Box Correlations and Classical Pair Correlations -/

/-- Exact identification of `boxCorr` with the symmetric box indicator `corrAvg` on
`∏ l, [-s l, s l]` when `1 ≤ k`. -/
theorem boxCorr_eq_corrAvg_Icc (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ)
    (s : Fin (k - 1) → ℝ) (N : ℕ) :
    boxCorr x k β s N =
      corrAvg x k β
        ((Set.pi Set.univ fun l ↦ Set.Icc (-s l) (s l)).indicator
          (1 : (Fin (k - 1) → ℝ) → ℝ)) N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [boxCorr_zero x hk, corrAvg_zero x hk]
  · have hNpos : (0 : ℝ) < (N : ℝ) ^ β := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) β
    have hk0 : k ≠ 0 := by omega
    rw [boxCorr_of_pos x hk, corrAvg_def]
    simp only [hk0, ↓reduceDIte]
    congr 1
    let F := @Finset.filter (Fin k → ℕ)
      (fun i ↦ ∀ l : Fin (k - 1),
        Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)) ≤ s l / (N : ℝ) ^ β)
      (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset k N)
    change (F.card : ℝ) = _
    have hiff (i : Fin k → ℕ) :
        (∀ l : Fin (k - 1),
          Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)) ≤ s l / (N : ℝ) ^ β) ↔
        (fun l : Fin (k - 1) ↦ (N : ℝ) ^ β *
          signedDistInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩))) ∈
            Set.pi Set.univ fun l ↦ Set.Icc (-s l) (s l) := by
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
      refine forall_congr' fun l ↦ ?_
      rw [← abs_le, abs_mul, abs_of_pos hNpos, abs_signedDistInt, mul_comm, le_div_iff₀ hNpos]
    calc (F.card : ℝ) = ∑ _ ∈ F, (1 : ℝ) := by simp
      _ = ∑ i ∈ F, (Set.pi Set.univ fun l ↦ Set.Icc (-s l) (s l)).indicator
            (1 : (Fin (k - 1) → ℝ) → ℝ) (fun l ↦ (N : ℝ) ^ β *
              signedDistInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩))) :=
          Finset.sum_congr rfl fun i hiF ↦
            (Set.indicator_of_mem ((hiff i).mp (mem_cfilter.mp hiF).2)
              (1 : (Fin (k - 1) → ℝ) → ℝ)).symm
      _ = ∑ i ∈ distinctTupleFinset k N, _ :=
          Finset.sum_subset cfilter_subset fun i hi hnot ↦
            Set.indicator_of_notMem (fun hm ↦ hnot (mem_cfilter.mpr ⟨hi, (hiff i).mpr hm⟩))
              (1 : (Fin (k - 1) → ℝ) → ℝ)

/-- Every sequence with `(k, β)`-Poissonian correlations (`k ≥ 2`) also has `(k, β)`-Poissonian
box correlations. -/
theorem hasPoissonianBoxCorr_of_hasPoissonianCorr (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β : ℝ)
    (h : HasPoissonianCorr x k β) : HasPoissonianBoxCorr x k β := by
  rw [hasPoissonianBoxCorr_def]; intro s hs
  have hbox := (hasPoissonianCorr_iff_box x k β).mp h (-s) s
    (fun l ↦ by change -s l ≤ s l; linarith [hs l])
  rw [show (∏ l : Fin (k - 1), (s l - (-s) l)) = ∏ l : Fin (k - 1), 2 * s l from
    Finset.prod_congr rfl fun l _ ↦ by change s l - (-s l) = 2 * s l; ring] at hbox
  exact hbox.congr fun N ↦ (boxCorr_eq_corrAvg_Icc x (by omega : 1 ≤ k) β s N).symm

private lemma sum_distinctTupleFinset_two_swap (x : ℕ → ℝ) (g : ℝ → ℝ) (N : ℕ) :
    ∑ t ∈ distinctTupleFinset 2 N, g ((N : ℝ) * signedDistInt (x (t 0) - x (t 1))) =
      ∑ t ∈ distinctTupleFinset 2 N, g ((N : ℝ) * signedDistInt (x (t 1) - x (t 0))) := by
  refine Finset.sum_bij (fun t _ ↦ ![t 1, t 0]) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t ht; rw [mem_distinctTupleFinset] at ht ⊢
    refine ⟨fun r ↦ by fin_cases r <;> simp [ht.1 0, ht.1 1], fun r₁ r₂ h ↦ ?_⟩
    fin_cases r₁ <;> fin_cases r₂
    · rfl
    · exact absurd (ht.2 (by simpa using h.symm)) Fin.zero_ne_one
    · exact absurd (ht.2 (by simpa using h.symm)) Fin.zero_ne_one.symm
    · rfl
  · intro _ _ _ _ h; ext r; fin_cases r <;> [exact congrFun h 1; exact congrFun h 0]
  · intro t ht; rw [mem_distinctTupleFinset] at ht
    refine ⟨![t 1, t 0], mem_distinctTupleFinset.mpr ⟨fun r ↦ by
        fin_cases r <;> simp [ht.1 0, ht.1 1],
      fun r₁ r₂ h ↦ by
        fin_cases r₁ <;> fin_cases r₂
        · rfl
        · exact absurd (ht.2 (by simpa using h.symm)) Fin.zero_ne_one
        · exact absurd (ht.2 (by simpa using h.symm)) Fin.zero_ne_one.symm
        · rfl⟩,
      by ext r; fin_cases r <;> rfl⟩

private lemma corrAvg_two_one_symm_eq (x : ℕ → ℝ) (A B : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      2 * corrAvg x 2 1 (fun u ↦ (Set.Icc A B).indicator (1 : ℝ → ℝ) (u 0)) N =
        corrAvg x 2 1 (fun u ↦ (Set.Icc A B).indicator (1 : ℝ → ℝ) (u 0) +
          (Set.Icc A B).indicator (1 : ℝ → ℝ) (-u 0)) N := by
  let M := max (|A|) (|B|)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Filter.eventually_gt_atTop (2 * M))] with N hN
  have hNpos : (0 : ℝ) < N := by linarith [abs_nonneg A, le_max_left (|A|) (|B|)]
  have hexp : ((2 : ℕ) : ℝ) - ((2 - 1 : ℕ) : ℝ) * (1 : ℝ) = 1 := by norm_num
  have h2ne0 : (2 : ℕ) ≠ 0 := by omega
  have hcorr_eq : corrAvg x 2 1 (fun u ↦ (Set.Icc A B).indicator (1 : ℝ → ℝ) (u 0)) N =
      (∑ t ∈ distinctTupleFinset 2 N,
        (Set.Icc A B).indicator (1 : ℝ → ℝ) ((N : ℝ) * signedDistInt (x (t 0) - x (t 1)))) /
          (N : ℝ) := by
    rw [corrAvg_def, dite_eq_right h2ne0, hexp, Real.rpow_one]; rfl
  have hcorr_sym : corrAvg x 2 1 (fun u ↦ (Set.Icc A B).indicator (1 : ℝ → ℝ) (u 0) +
        (Set.Icc A B).indicator (1 : ℝ → ℝ) (-u 0)) N =
      (∑ t ∈ distinctTupleFinset 2 N,
        ((Set.Icc A B).indicator (1 : ℝ → ℝ) ((N : ℝ) * signedDistInt (x (t 0) - x (t 1))) +
          (Set.Icc A B).indicator (1 : ℝ → ℝ)
            (-((N : ℝ) * signedDistInt (x (t 0) - x (t 1)))))) / (N : ℝ) := by
    rw [corrAvg_def, dite_eq_right h2ne0, hexp, Real.rpow_one]; rfl
  rw [hcorr_eq, hcorr_sym, two_mul]
  conv_lhs =>
    rhs
    rw [sum_distinctTupleFinset_two_swap x (fun z ↦ (Set.Icc A B).indicator (1 : ℝ → ℝ) z) N]
  rw [← add_div, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show x (t 1) - x (t 0) = -(x (t 0) - x (t 1)) by ring]
  by_cases hlt : Real.distInt (x (t 0) - x (t 1)) < 1 / 2
  · rw [signedDistInt_neg_of_distInt_lt_half hlt, mul_neg]
  · push Not at hlt
    have hnot (z : ℝ) (hz : M < |z|) : z ∉ Set.Icc A B := fun hm ↦ by
      have h1 : -M ≤ A := by linarith [neg_abs_le A, le_max_left (|A|) (|B|)]
      have h2 : B ≤ M := by linarith [le_abs_self B, le_max_right (|A|) (|B|)]
      linarith [abs_le.mpr ⟨h1.trans hm.1, hm.2.trans h2⟩]
    have h1 : M < |(N : ℝ) * signedDistInt (x (t 0) - x (t 1))| := by
      rw [abs_mul, abs_of_pos hNpos, abs_signedDistInt]; nlinarith
    have h2 : M < |(N : ℝ) * signedDistInt (-(x (t 0) - x (t 1)))| := by
      rw [abs_mul, abs_of_pos hNpos, abs_signedDistInt, Real.distInt_neg]; nlinarith
    rw [Set.indicator_of_notMem (hnot _ h1), Set.indicator_of_notMem (hnot _ h2),
      Set.indicator_of_notMem (hnot _ (by simpa [abs_neg] using h1))]

private lemma fin_one_forall_iff (P : Fin (2 - 1) → Prop) : (∀ l, P l) ↔ P 0 :=
  ⟨fun h ↦ h 0, fun h l ↦ (Fin.ext (by omega : l.val = (0 : Fin (2 - 1)).val)) ▸ h⟩

private lemma corrAvg_two_one_symm_interval_tendsto (x : ℕ → ℝ) (h : HasPoissonianPairCorr x)
    {r : ℝ} (hr : 0 ≤ r) :
    Filter.Tendsto
      (fun N ↦ corrAvg x 2 1 (fun u ↦ (Set.Icc (-r) r).indicator (1 : ℝ → ℝ) (u 0)) N)
      Filter.atTop (nhds (2 * r)) := by
  have hbox_eq (s : ℝ) (N : ℕ) :
      boxCorr x 2 1 (fun _ ↦ s) N =
        corrAvg x 2 1 (fun u ↦ (Set.Icc (-s) s).indicator (1 : ℝ → ℝ) (u 0)) N := by
    rw [boxCorr_eq_corrAvg_Icc x (by omega : 1 ≤ 2) 1 (fun _ ↦ s) N]
    congr 1; ext u
    let S : Set (Fin (2 - 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-s) s
    change S.indicator (1 : (Fin (2 - 1) → ℝ) → ℝ) u = _
    by_cases hu : u 0 ∈ Set.Icc (-s) s
    · have hm : u ∈ S :=
        fun l _ ↦ (fin_one_forall_iff (fun l ↦ -s ≤ u l ∧ u l ≤ s)).mpr hu l
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hu]; rfl
    · have hnm : u ∉ S := fun hm ↦ hu (hm 0 (Set.mem_univ _))
      rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hu]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [mul_zero, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (h (fun _ ↦ ε / 4) (fun _ ↦ by linarith)))
      (ε / 2) (by linarith)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hbd := hN₀ N hN
    have hprod : (∏ _ : Fin (2 - 1), 2 * (ε / 4)) = ε / 2 := by simp; ring
    rw [Real.dist_eq, hprod] at hbd
    have hbd2 : boxCorr x 2 1 (fun _ ↦ ε / 4) N < ε := by linarith [(abs_lt.mp hbd).2]
    rw [Real.dist_eq, sub_zero, ← hbox_eq 0 N, abs_of_nonneg (boxCorr_nonneg x 2 1 _ N)]
    exact (boxCorr_mono x 2 1 (fun _ ↦ by linarith) N).trans_lt hbd2
  · have h1 := h (fun _ ↦ r) (fun _ ↦ hrpos)
    have hprod : (∏ _ : Fin (2 - 1), 2 * r) = 2 * r := by simp
    rw [hprod] at h1
    exact h1.congr fun N ↦ hbox_eq r N

private lemma corrAvg_two_one_symm_nonneg_tendsto (x : ℕ → ℝ) (h : HasPoissonianPairCorr x)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    Filter.Tendsto
      (fun N ↦ corrAvg x 2 1 (fun u ↦ (Set.Icc A B).indicator (1 : ℝ → ℝ) (u 0) +
        (Set.Icc A B).indicator (1 : ℝ → ℝ) (-u 0)) N)
      Filter.atTop (nhds (2 * (B - A))) := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · have heq (N : ℕ) :
        corrAvg x 2 1 (fun u ↦ (Set.Icc 0 B).indicator (1 : ℝ → ℝ) (u 0) +
            (Set.Icc 0 B).indicator (1 : ℝ → ℝ) (-u 0)) N =
          corrAvg x 2 1 (fun u ↦ (Set.Icc (-B) B).indicator (1 : ℝ → ℝ) (u 0)) N +
          corrAvg x 2 1 (fun u ↦ (Set.Icc (-0) 0).indicator (1 : ℝ → ℝ) (u 0)) N := by
      rw [← corrAvg_add]; congr 1; ext u
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_Icc, neg_zero]
      rcases lt_trichotomy (u 0) 0 with ht | ht | ht
      · have h4 : -B ≤ u 0 ↔ -u 0 ≤ B := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        by_cases hb : -u 0 ≤ B <;> simp [ht.le, not_le.mpr ht, show 0 ≤ -u 0 by linarith,
          show u 0 ≤ B by linarith, h4, hb]
      · simp [ht, hAB]
      · by_cases hb : u 0 ≤ B <;> simp [ht, not_le.mpr (by linarith : -u 0 < 0), ht.le,
          show -B ≤ u 0 by linarith, hb]
    simp_rw [heq]
    simpa [sub_zero] using (corrAvg_two_one_symm_interval_tendsto x h hAB).add
      (corrAvg_two_one_symm_interval_tendsto x h le_rfl)
  · rw [Metric.tendsto_atTop]; intro ε hε
    let δ := min (A / 2) (ε / 4)
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
    have hAδ : 0 ≤ A - δ := by linarith [min_le_left (A / 2) (ε / 4)]
    have hsym_abs (t : ℝ) :
        (Set.Icc A B).indicator (1 : ℝ → ℝ) t + (Set.Icc A B).indicator (1 : ℝ → ℝ) (-t) =
          if A ≤ |t| ∧ |t| ≤ B then 1 else 0 := by
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_Icc]
      rcases le_total 0 t with ht | ht
      · have hneg : ¬ A ≤ -t := by linarith
        rw [abs_of_nonneg ht]; split_ifs <;> simp_all
      · have hpos : ¬ A ≤ t := by linarith
        rw [abs_of_nonpos ht]; split_ifs <;> simp_all
    have hlo_pt (t : ℝ) :
        (Set.Icc (-B) B).indicator (1 : ℝ → ℝ) t - (Set.Icc (-A) A).indicator (1 : ℝ → ℝ) t ≤
          (Set.Icc A B).indicator (1 : ℝ → ℝ) t + (Set.Icc A B).indicator (1 : ℝ → ℝ) (-t) := by
      rw [hsym_abs]; simp only [Set.indicator_apply, Pi.one_apply, Set.mem_Icc, ← abs_le]
      by_cases h1 : |t| ≤ A <;> by_cases h2 : |t| ≤ B <;> by_cases h3 : A ≤ |t| <;>
        simp [h1, h2, h3]; linarith
    have hup_pt (t : ℝ) :
        (Set.Icc A B).indicator (1 : ℝ → ℝ) t + (Set.Icc A B).indicator (1 : ℝ → ℝ) (-t) ≤
          (Set.Icc (-B) B).indicator (1 : ℝ → ℝ) t -
            (Set.Icc (-(A - δ)) (A - δ)).indicator (1 : ℝ → ℝ) t := by
      rw [hsym_abs]; simp only [Set.indicator_apply, Pi.one_apply, Set.mem_Icc, ← abs_le]
      by_cases h1 : A ≤ |t| <;> by_cases h2 : |t| ≤ B <;> by_cases h3 : |t| ≤ A - δ <;>
        simp [h1, h2, h3] <;> linarith
    have hlo_tend : Filter.Tendsto
        (fun N ↦ corrAvg x 2 1 (fun u ↦ (Set.Icc (-B) B).indicator (1 : ℝ → ℝ) (u 0)) N -
          corrAvg x 2 1 (fun u ↦ (Set.Icc (-A) A).indicator (1 : ℝ → ℝ) (u 0)) N)
        Filter.atTop (nhds (2 * (B - A))) := by
      simpa [mul_sub] using (corrAvg_two_one_symm_interval_tendsto x h (hApos.le.trans hAB)).sub
        (corrAvg_two_one_symm_interval_tendsto x h hApos.le)
    have hup_tend : Filter.Tendsto
        (fun N ↦ corrAvg x 2 1 (fun u ↦ (Set.Icc (-B) B).indicator (1 : ℝ → ℝ) (u 0)) N -
          corrAvg x 2 1 (fun u ↦ (Set.Icc (-(A - δ)) (A - δ)).indicator (1 : ℝ → ℝ) (u 0)) N)
        Filter.atTop (nhds (2 * (B - A) + 2 * δ)) := by
      simpa [show 2 * B - 2 * (A - δ) = 2 * (B - A) + 2 * δ by ring] using
        (corrAvg_two_one_symm_interval_tendsto x h (hApos.le.trans hAB)).sub
          (corrAvg_two_one_symm_interval_tendsto x h hAδ)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlo_tend) (ε / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hup_tend) (ε / 4) (by linarith)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    have h1 := abs_lt.mp (hN₁ N ((le_max_left N₁ N₂).trans hN))
    have h2 := abs_lt.mp (hN₂ N ((le_max_right N₁ N₂).trans hN))
    have hle1 : _ ≤ corrAvg x 2 1 (fun u ↦ (Set.Icc A B).indicator (1 : ℝ → ℝ) (u 0) +
        (Set.Icc A B).indicator (1 : ℝ → ℝ) (-u 0)) N :=
      (corrAvg_sub _ _ _ _ _ _).symm ▸ corrAvg_le_corrAvg x 2 1 (fun u ↦ hlo_pt (u 0)) N
    have hle2 : corrAvg x 2 1 (fun u ↦ (Set.Icc A B).indicator (1 : ℝ → ℝ) (u 0) +
        (Set.Icc A B).indicator (1 : ℝ → ℝ) (-u 0)) N ≤ _ :=
      (corrAvg_sub _ _ _ _ _ _).symm ▸ corrAvg_le_corrAvg x 2 1 (fun u ↦ hup_pt (u 0)) N
    have h2δ : 2 * δ ≤ ε / 2 := by linarith [min_le_right (A / 2) (ε / 4)]
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Classical Poissonian pair correlations (`k = 2, β = 1`) are equivalent to
`(2, 1)`-Poissonian correlations. -/
theorem hasPoissonianPairCorr_iff_hasPoissonianCorr (x : ℕ → ℝ) :
    HasPoissonianPairCorr x ↔ HasPoissonianCorr x 2 1 := by
  constructor
  · intro h; rw [hasPoissonianCorr_iff_box x 2 1]; intro a b hab
    let A : ℝ := a 0; let B : ℝ := b 0; have hAB : A ≤ B := hab 0
    have hbox_eq (N : ℕ) :
        corrAvg x 2 1 ((Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)).indicator
            (1 : (Fin (2 - 1) → ℝ) → ℝ)) N =
          corrAvg x 2 1 (fun u ↦ (Set.Icc A B).indicator (1 : ℝ → ℝ) (u 0)) N := by
      congr 1; ext u
      let S : Set (Fin (2 - 1) → ℝ) := Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)
      change S.indicator (1 : (Fin (2 - 1) → ℝ) → ℝ) u = _
      by_cases hu : u 0 ∈ Set.Icc A B
      · have hm : u ∈ S :=
          fun l _ ↦ (fin_one_forall_iff (fun l ↦ a l ≤ u l ∧ u l ≤ b l)).mpr hu l
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hu]; rfl
      · have hnm : u ∉ S := fun hm ↦ hu (hm 0 (Set.mem_univ _))
        rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hu]
    rw [show (∏ l : Fin (2 - 1), (b l - a l)) = B - A by simp [A, B]]; simp_rw [hbox_eq]
    have hsym_tend : Filter.Tendsto
        (fun N ↦ corrAvg x 2 1 (fun u ↦ (Set.Icc A B).indicator (1 : ℝ → ℝ) (u 0) +
          (Set.Icc A B).indicator (1 : ℝ → ℝ) (-u 0)) N)
        Filter.atTop (nhds (2 * (B - A))) := by
      rcases le_or_gt 0 A with hA0 | hAneg
      · exact corrAvg_two_one_symm_nonneg_tendsto x h hA0 hAB
      · rcases le_or_gt 0 B with hB0 | hBneg
        · have heq (N : ℕ) :
              corrAvg x 2 1 (fun u ↦ (Set.Icc A B).indicator (1 : ℝ → ℝ) (u 0) +
                  (Set.Icc A B).indicator (1 : ℝ → ℝ) (-u 0)) N =
                corrAvg x 2 1 (fun u ↦
                  (Set.Icc (-max (-A) B) (max (-A) B)).indicator (1 : ℝ → ℝ) (u 0)) N +
                corrAvg x 2 1 (fun u ↦
                  (Set.Icc (-min (-A) B) (min (-A) B)).indicator (1 : ℝ → ℝ) (u 0)) N := by
            rw [← corrAvg_add]; congr 1; ext u
            simp only [Set.indicator_apply, Pi.one_apply, Set.mem_Icc, ← abs_le]
            rcases le_total 0 (u 0) with ht | ht
            · rw [abs_of_nonneg ht]
              by_cases hA' : u 0 ≤ -A <;> by_cases hB' : u 0 ≤ B <;>
                simp [show A ≤ u 0 by linarith, show -u 0 ≤ B by linarith, hA', hB', le_max_iff,
                  le_min_iff, show A ≤ -u 0 ↔ u 0 ≤ -A by constructor <;> intro <;> linarith]
            · rw [abs_of_nonpos ht]
              by_cases hA' : -u 0 ≤ -A <;> by_cases hB' : -u 0 ≤ B <;>
                simp [show u 0 ≤ B by linarith, show A ≤ -u 0 by linarith, hA', hB', le_max_iff,
                  le_min_iff, show A ≤ u 0 ↔ -u 0 ≤ -A by constructor <;> intro <;> linarith]
          simp_rw [heq]
          rw [← show 2 * max (-A) B + 2 * min (-A) B = 2 * (B - A) by
            linarith [max_add_min (-A) B]]
          exact (corrAvg_two_one_symm_interval_tendsto x h (le_max_of_le_right hB0)).add
            (corrAvg_two_one_symm_interval_tendsto x h (le_min (by linarith) hB0))
        · rw [← show 2 * ((-A) - (-B)) = 2 * (B - A) by ring]
          refine (corrAvg_two_one_symm_nonneg_tendsto x h (by linarith) (by linarith)).congr
            fun N ↦ ?_
          congr 1; ext u
          have hmem (z : ℝ) : z ∈ Set.Icc (-B) (-A) ↔ -z ∈ Set.Icc A B := by
            simp only [Set.mem_Icc]; constructor <;> intro hz <;> constructor <;> linarith
          simp only [Set.indicator_apply, Pi.one_apply, hmem, neg_neg]; ring
    have h2 := hsym_tend.congr' ((corrAvg_two_one_symm_eq x A B).mono fun _ hN ↦ hN.symm)
    simpa using h2.const_mul (1 / 2 : ℝ)
  · intro h; rw [hasPoissonianPairCorr_def]
    exact hasPoissonianBoxCorr_of_hasPoissonianCorr x (by omega : 2 ≤ 2) 1 h

end Papers.arxiv_2312_11105
