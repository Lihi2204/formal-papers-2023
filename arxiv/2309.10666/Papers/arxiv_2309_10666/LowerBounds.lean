module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotaro Takazawa, "Precomputable Trade-off
   Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions",
   arXiv:2309.10666, https://arxiv.org/abs/2309.10666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10666.ErrorBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lower Bounds on the Number of Breakpoints (Section 5)

Formalization of Section 5 (`main.tex:818-954`) of Takazawa (2023), `arXiv:2309.10666`:
* Discrete lower-bound measure `discreteLowerMeasure a b N` placing equal probability $1/N$ at
  each equispaced grid point $x_k = a + \frac{b - a}{N} (k + 1)$ ($k \in \{0, \dots, N - 1\}$).
* Continuous lower-bound measure `continuousLowerMeasure a b N w` placing uniform density
  $1 / (N w)$ on the disjoint union $\bigcup_{k=0}^{N-1} (x_k - w, x_k]$ (`0 < w < (b - a)/N`).
* Repaired Lemma 5.1 (`lemma:low_discrete`, `discreteLower_intervalError_gt`) and repaired
  Discrete Lower Bound Theorem (`discreteLower_breakpoints_ge`).
* Repaired Lemma 5.2 (`lemma:low_cont`, `continuousLower_intervalError_gt`) and
  Continuous Lower Bound Theorem (`continuousLower_breakpoints_gt_half`).

## Main declarations

* `gridPt`, `discreteLowerMeasure`: equally spaced points $x_k$ and discrete law of Section 5.1.
* `discreteLower_isProbabilityMeasure`, `discreteLower_integrable`: measure properties.
* `discreteLower_intervalError_gt`: repaired Lemma 5.1 under
  $2 \le N$ and $\varepsilon < \frac{b - a}{2 N^2}$.
* `discreteLower_breakpoints_ge`: repaired Discrete Lower Bound Theorem (`N ≤ n`).
* `continuousLowerMeasure`, `continuousLower_isProbabilityMeasure`, `continuousLower_integrable`,
  `continuousLower_nullSingletonClass`: continuous law of Section 5.2.
* `continuousLower_intervalError_gt`: repaired Lemma 5.2 under
  $2 \le N$, $0 < w < (b - a)/N$, and $\varepsilon < \frac{b - a}{2 N^2}$.
* `continuousLower_breakpoints_gt_half`: Continuous Lower Bound Theorem (`(N : ℝ) / 2 < n`) under
  $2 \le N$, $0 < w < (b - a)/N$, and $\varepsilon < \frac{b - a}{2 N^2}$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2309.10666`):
* Section 5, Eq. `\label{def:N}` & grid points (`main.tex:835-843`): `gridPt`.
* Section 5.1, Lemma `\label{lemma:low_discrete}` & Theorem (`main.tex:863-895`):
  `discreteLowerMeasure`, `discreteLower_intervalError_gt`, `discreteLower_breakpoints_ge`.
* Section 5.2, Lemma `\label{lemma:low_cont}` & Theorem (`main.tex:897-953`):
  `continuousLowerMeasure`, `continuousLower_intervalError_gt`,
  `continuousLower_breakpoints_gt_half`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2309_10666/ErrataCounterexamples.lean`:
1. In Eq. `\label{def:N}` (`main.tex:837`), choosing
   $N = \lceil \frac{\sqrt{2}}{2} \sqrt{W/\varepsilon} \rceil + 1$ gives
   $W / (2 N^2) \le \varepsilon$ (reversed inequality from `main.tex:879`, `937`). The theorems
   here require the valid hypothesis $2 \le N$ and $\varepsilon < W / (2 N^2)$ (i.e.
   $N < \frac{\sqrt{2}}{2}\sqrt{W/\varepsilon}$).
2. In Section 5.1 (`main.tex:887`), `approxError μ P ≤ ε` implies $N \le n$, not strict
   $N < n$: the $N$-interval partition at the support points attains `approxError = 0 ≤ ε` with
   $n = N$.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_10666

/-! ### Grid points and discrete lower bound (Section 5.1) -/

section DiscreteLower

/-- Equally spaced grid point $x_k = a + \frac{b - a}{N} (k + 1)$ (`k : Fin N`, corresponding to
$x_1, \dots, x_N$ in `main.tex:841`). -/
noncomputable def gridPt (a b : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  a + (b - a) / (N : ℝ) * ((k.1 : ℝ) + 1)

/-- Definitional expansion of `gridPt`. -/
theorem gridPt_def (a b : ℝ) (N : ℕ) (k : Fin N) :
    gridPt a b N k = a + (b - a) / (N : ℝ) * ((k.1 : ℝ) + 1) := by
  unfold gridPt; rfl

/-- Evaluation lemma for `gridPt`. -/
@[simp, grind =]
theorem gridPt_apply (a b : ℝ) (N : ℕ) (k : Fin N) :
    gridPt a b N k = a + (b - a) / (N : ℝ) * ((k.1 : ℝ) + 1) := by
  unfold gridPt; rfl

/-- Strict monotonicity of `gridPt a b N` when `a < b`. -/
theorem strictMono_gridPt {a b : ℝ} (hab : a < b) (N : ℕ) :
    StrictMono (gridPt a b N) := by
  intro i j hij
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hstep : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN
  have hcast : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
  rw [gridPt_def, gridPt_def]
  nlinarith

/-- Adjacent spacing `gridPt a b N (k + 1) - gridPt a b N k = (b - a) / N`. -/
theorem gridPt_succ_sub {a b : ℝ} (N : ℕ) (k : ℕ) (hk : k + 1 < N) :
    gridPt a b N ⟨k + 1, hk⟩ - gridPt a b N ⟨k, Nat.lt_of_succ_lt hk⟩ = (b - a) / (N : ℝ) := by
  rw [gridPt_def, gridPt_def]
  push_cast
  ring

/-- Range inclusion: `gridPt a b N k ∈ Set.Ioc a b` for `a < b`. -/
theorem gridPt_mem_Ioc {a b : ℝ} (hab : a < b) {N : ℕ} (k : Fin N) :
    gridPt a b N k ∈ Set.Ioc a b := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) k.isLt)
  have hstep : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN
  have h1 : (1 : ℝ) ≤ (k.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.1]
  have h2 : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by
    have hkN : k.1 + 1 ≤ N := k.isLt
    exact_mod_cast hkN
  rw [gridPt_def]
  refine ⟨by nlinarith, ?_⟩
  have hmul : (b - a) / (N : ℝ) * ((k.1 : ℝ) + 1) ≤ (b - a) / (N : ℝ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_left h2 hstep.le
  rw [div_mul_cancel₀ _ hN.ne'] at hmul
  linarith

/-- Uniform discrete lower-bound measure $\mu = \frac{1}{N} \sum_{k=0}^{N-1} \delta_{x_k}$
(`main.tex:849`). -/
noncomputable def discreteLowerMeasure (a b : ℝ) (N : ℕ) : Measure ℝ :=
  ∑ k : Fin N, ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (gridPt a b N k)

/-- Definitional expansion of `discreteLowerMeasure`. -/
theorem discreteLowerMeasure_def (a b : ℝ) (N : ℕ) :
    discreteLowerMeasure a b N =
      ∑ k : Fin N, ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (gridPt a b N k) := by
  unfold discreteLowerMeasure; rfl

private theorem finset_sum_measure_apply_lb {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ)
    (E : Set ℝ) : (∑ j ∈ s, m j) E = ∑ j ∈ s, m j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem integrable_finset_sum_lb {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ)
    (g : ℝ → ℝ) (hg : ∀ j ∈ s, Integrable g (m j)) : Integrable g (∑ j ∈ s, m j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add_measure
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- `discreteLowerMeasure a b N` is a probability measure whenever `1 ≤ N`. -/
theorem discreteLower_isProbabilityMeasure (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (discreteLowerMeasure a b N) := by
  refine ⟨?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [discreteLowerMeasure_def, finset_sum_measure_apply_lb]
  have hterm : ∀ k : Fin N,
      (ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (gridPt a b N k)) Set.univ =
        ENNReal.ofReal (1 / (N : ℝ)) := by
    intro k
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_one_div_cancel hN_pos.ne', ENNReal.ofReal_one]

/-- Integrability of `id` under `discreteLowerMeasure a b N`. -/
theorem discreteLower_integrable (a b : ℝ) (N : ℕ) :
    Integrable id (discreteLowerMeasure a b N) := by
  rw [discreteLowerMeasure_def]
  exact integrable_finset_sum_lb _ _ _ fun k _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Measure of a Borel set `s` under `discreteLowerMeasure a b N` is
`#{k : gridPt a b N k ∈ s} / N`. -/
theorem discreteLowerMeasure_real_eq {a b : ℝ} (_hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (discreteLowerMeasure a b N).real s =
      ({k : Fin N | gridPt a b N k ∈ s}.ncard : ℝ) / (N : ℝ) := by
  classical
  have : IsProbabilityMeasure (discreteLowerMeasure a b N) :=
    discreteLower_isProbabilityMeasure a b hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [measureReal_def, discreteLowerMeasure_def, finset_sum_measure_apply_lb,
    ENNReal.toReal_sum (fun k _ ↦ by
      rw [smul_apply]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top (Measure.dirac (gridPt a b N k)) s))]
  have hterm : ∀ k : Fin N,
      ((ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (gridPt a b N k)) s).toReal =
        if gridPt a b N k ∈ s then 1 / (N : ℝ) else 0 := by
    intro k
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply]
    split_ifs with hk
    · rw [Pi.one_apply, mul_one, ENNReal.toReal_ofReal (by positivity)]
    · rw [mul_zero, ENNReal.toReal_zero]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one_div]
  congr 2
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext k
  simp

/-- Repaired Lemma 5.1 (`\label{lemma:low_discrete}`, `main.tex:863-882`): if $N \ge 2$ and
$\varepsilon < (b - a) / (2 N^2)$, then every subinterval $(a', b'] \subseteq (a, b]$ with
$P(X \in (a', b']) > 1/N$ satisfies $\Delta_X((a', b']) > \varepsilon$. -/
theorem discreteLower_intervalError_gt {a b ε : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    (hε : ε < (b - a) / (2 * (N : ℝ) ^ 2)) {a' b' : ℝ} (_ha' : a ≤ a') (_hb' : b' ≤ b)
    (hprob : 1 / (N : ℝ) < (discreteLowerMeasure a b N).real (Set.Ioc a' b')) :
    ε < intervalError (discreteLowerMeasure a b N) a' b' := by
  classical
  have : IsProbabilityMeasure (discreteLowerMeasure a b N) :=
    discreteLower_isProbabilityMeasure a b (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcard_gt : 1 <
      (Finset.univ.filter (fun k : Fin N ↦ gridPt a b N k ∈ Set.Ioc a' b')).card := by
    have hreal := discreteLowerMeasure_real_eq hab (N := N) (by omega)
      (Set.Ioc a' b') measurableSet_Ioc
    rw [hreal, Set.ncard_eq_toFinset_card'] at hprob
    have htofin : {k : Fin N | gridPt a b N k ∈ Set.Ioc a' b'}.toFinset =
        Finset.univ.filter (fun k : Fin N ↦ gridPt a b N k ∈ Set.Ioc a' b') := by
      ext k; simp
    rw [htofin] at hprob
    have hlt_real : (1 : ℝ) <
        ((Finset.univ.filter (fun k : Fin N ↦ gridPt a b N k ∈ Set.Ioc a' b')).card : ℝ) :=
      (div_lt_div_iff_of_pos_right hN_pos).mp hprob
    exact_mod_cast hlt_real
  set S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ gridPt a b N k ∈ Set.Ioc a' b')
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let k0 : Fin N := S.min' hS_ne
  have hk0_mem : gridPt a b N k0 ∈ Set.Ioc a' b' := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  have hk0_succ_lt : k0.1 + 1 < N := by
    by_contra hge
    have hlast : k0 = (⟨N - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin N) := by
      apply Fin.ext
      change k0.1 = N - 1
      have hk0_lt : k0.1 < N := k0.isLt
      omega
    have hsub : S ⊆ {k0} := by
      intro k hk
      rw [Finset.mem_singleton]
      have hle1 := S.min'_le k hk
      have hle2 : k ≤ k0 := by
        rw [hlast, Fin.le_def]; exact Nat.le_sub_one_of_lt k.isLt
      exact le_antisymm hle2 hle1
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard_le
    omega
  let k1 : Fin N := ⟨k0.1 + 1, hk0_succ_lt⟩
  have hk1_mem : gridPt a b N k1 ∈ Set.Ioc a' b' := by
    obtain ⟨ka, hka_mem, kb, hkb_mem, hkab_ne⟩ := Finset.one_lt_card.mp hcard_gt
    have hex_gt : ∃ k2 ∈ S, k0 < k2 := by
      by_cases hka_eq : k0 = ka
      · refine ⟨kb, hkb_mem, lt_of_le_of_ne (S.min'_le kb hkb_mem) ?_⟩
        intro h; exact hkab_ne (hka_eq.symm.trans h)
      · exact ⟨ka, hka_mem, lt_of_le_of_ne (S.min'_le ka hka_mem) hka_eq⟩
    obtain ⟨k2, hk2_mem, hk0_lt_k2⟩ := hex_gt
    have hk1_le_k2 : k1 ≤ k2 := by
      rw [Fin.le_def]; exact Nat.succ_le_of_lt (Fin.lt_def.mp hk0_lt_k2)
    have hpts_le : gridPt a b N k0 < gridPt a b N k1 ∧ gridPt a b N k1 ≤ gridPt a b N k2 :=
      ⟨strictMono_gridPt hab N (Fin.lt_def.mpr (by dsimp [k1]; omega)),
       (strictMono_gridPt hab N).monotone hk1_le_k2⟩
    have hk2_Ioc := (Finset.mem_filter.mp hk2_mem).2
    exact ⟨hk0_mem.1.trans hpts_le.1, hpts_le.2.trans hk2_Ioc.2⟩
  let ν : Measure ℝ :=
    ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (gridPt a b N k0) +
      ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (gridPt a b N k1)
  have hle_meas : ν ≤ discreteLowerMeasure a b N := by
    rw [discreteLowerMeasure_def]
    have hne : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega
    have hsplit : (Finset.univ : Finset (Fin N)) =
        insert k0 (insert k1 ((Finset.univ.erase k0).erase k1)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
      tauto
    have hk0_not : k0 ∉ insert k1 ((Finset.univ.erase k0).erase k1) := by simp [hne]
    have hk1_not : k1 ∉ (Finset.univ.erase k0).erase k1 := by simp
    rw [hsplit, Finset.sum_insert hk0_not, Finset.sum_insert hk1_not, ← add_assoc]
    exact le_add_of_nonneg_right (Measure.zero_le _)
  have hint_pos_mono : ∀ s : ℝ,
      ∫ x in Set.Ioc a' b', max (x - s) 0 ∂ν ≤
        ∫ x in Set.Ioc a' b', max (x - s) 0 ∂discreteLowerMeasure a b N := by
    intro s
    have hfi : Integrable (fun x : ℝ ↦ max (x - s) 0) (discreteLowerMeasure a b N) :=
      (((discreteLower_integrable a b N).sub (integrable_const s)).sup (integrable_zero _ _ _))
    exact integral_mono_measure (Measure.restrict_mono_measure hle_meas (Set.Ioc a' b'))
      (ae_of_all _ fun _ ↦ le_max_right _ _) hfi.integrableOn
  have hint_neg_mono : ∀ s : ℝ,
      ∫ x in Set.Ioc a' b', max (s - x) 0 ∂ν ≤
        ∫ x in Set.Ioc a' b', max (s - x) 0 ∂discreteLowerMeasure a b N := by
    intro s
    have hfi : Integrable (fun x : ℝ ↦ max (s - x) 0) (discreteLowerMeasure a b N) :=
      (((integrable_const s).sub (discreteLower_integrable a b N)).sup (integrable_zero _ _ _))
    exact integral_mono_measure (Measure.restrict_mono_measure hle_meas (Set.Ioc a' b'))
      (ae_of_all _ fun _ ↦ le_max_right _ _) hfi.integrableOn
  have hlt01 : gridPt a b N k0 < gridPt a b N k1 :=
    strictMono_gridPt hab N (Fin.lt_def.mpr (by dsimp [k1]; omega))
  let mid : ℝ := (gridPt a b N k0 + gridPt a b N k1) / 2
  have hmid_mem : mid ∈ Set.Ioc a' b' := by
    dsimp [mid]
    exact ⟨by linarith [hk0_mem.1, hk1_mem.1], by linarith [hk0_mem.2, hk1_mem.2]⟩
  have heval_ν : ∀ g : ℝ → ℝ, StronglyMeasurable g → ∫ x in Set.Ioc a' b', g x ∂ν =
      (1 / (N : ℝ)) * g (gridPt a b N k0) + (1 / (N : ℝ)) * g (gridPt a b N k1) := by
    intro g hg
    dsimp [ν]
    have hinv_nn : 0 ≤ 1 / (N : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg N)
    rw [Measure.restrict_add, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).integrableOn
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).integrableOn]
    simp only [Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal hinv_nn, smul_eq_mul,
      setIntegral_dirac' hg (gridPt a b N k0) measurableSet_Ioc,
      setIntegral_dirac' hg (gridPt a b N k1) measurableSet_Ioc,
      hk0_mem, hk1_mem, ↓reduceIte]
  have hgap : gridPt a b N k1 - gridPt a b N k0 = (b - a) / (N : ℝ) :=
    gridPt_succ_sub N k0.1 hk0_succ_lt
  have hν_pos : ∫ x in Set.Ioc a' b', max (x - mid) 0 ∂ν = (b - a) / (2 * (N : ℝ) ^ 2) := by
    rw [heval_ν _ (by continuity : Continuous fun x : ℝ ↦ max (x - mid) 0).stronglyMeasurable]
    have h1 : max (gridPt a b N k0 - mid) 0 = 0 := max_eq_right (by dsimp [mid]; linarith)
    have h2 : max (gridPt a b N k1 - mid) 0 = (gridPt a b N k1 - gridPt a b N k0) / 2 := by
      rw [max_eq_left (by dsimp [mid]; linarith)]
      dsimp [mid]; ring
    rw [h1, h2, hgap, mul_zero, zero_add]
    field_simp [hN_pos.ne']
  have hν_neg : ∫ x in Set.Ioc a' b', max (mid - x) 0 ∂ν = (b - a) / (2 * (N : ℝ) ^ 2) := by
    rw [heval_ν _ (by continuity : Continuous fun x : ℝ ↦ max (mid - x) 0).stronglyMeasurable]
    have h1 : max (mid - gridPt a b N k0) 0 = (gridPt a b N k1 - gridPt a b N k0) / 2 := by
      rw [max_eq_left (by dsimp [mid]; linarith)]
      dsimp [mid]; ring
    have h2 : max (mid - gridPt a b N k1) 0 = 0 := max_eq_right (by dsimp [mid]; linarith)
    rw [h1, h2, hgap, mul_zero, add_zero]
    field_simp [hN_pos.ne']
  have hpt_lb : (b - a) / (2 * (N : ℝ) ^ 2) ≤
      (discreteLowerMeasure a b N).real (Set.Ioc a' b') *
          min mid (cellMean (discreteLowerMeasure a b N) (Set.Ioc a' b')) -
        ∫ x in Set.Ioc a' b', min mid x ∂discreteLowerMeasure a b N := by
    rw [prob_mul_min_cellMean_sub_setIntegral_min_eq_min
      (discreteLower_integrable a b N) (Set.Ioc a' b') mid]
    exact le_min (hν_pos ▸ hint_pos_mono mid) (hν_neg ▸ hint_neg_mono mid)
  have hbdd : BddAbove ((fun s ↦ (discreteLowerMeasure a b N).real (Set.Ioc a' b') *
        min s (cellMean (discreteLowerMeasure a b N) (Set.Ioc a' b')) -
      ∫ x in Set.Ioc a' b', min s x ∂discreteLowerMeasure a b N) '' Set.Ioc a' b') := by
    have hhint := discreteLower_integrable a b N
    refine ⟨(discreteLowerMeasure a b N).real (Set.Ioc a' b') *
        (|b'| + |cellMean (discreteLowerMeasure a b N) (Set.Ioc a' b')|) +
      ∫ x in Set.Ioc a' b', (|a'| + |b'| + |x|) ∂discreteLowerMeasure a b N, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h1 : (discreteLowerMeasure a b N).real (Set.Ioc a' b') *
          min s (cellMean (discreteLowerMeasure a b N) (Set.Ioc a' b')) ≤
        (discreteLowerMeasure a b N).real (Set.Ioc a' b') *
          (|b'| + |cellMean (discreteLowerMeasure a b N) (Set.Ioc a' b')|) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
        (le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _))) measureReal_nonneg
    have h2 : -(∫ x in Set.Ioc a' b', min s x ∂discreteLowerMeasure a b N) ≤
        ∫ x in Set.Ioc a' b', (|a'| + |b'| + |x|) ∂discreteLowerMeasure a b N := by
      rw [← integral_neg]
      refine setIntegral_mono_on (integrable_min_const hhint s).neg.integrableOn
        ((integrable_const (|a'| + |b'|)).add hhint.abs).integrableOn measurableSet_Ioc
        fun x _ ↦ ?_
      have hmin_ge : -(|a'| + |b'| + |x|) ≤ min s x := le_min
        (by linarith [neg_abs_le a', hs.1, abs_nonneg b', abs_nonneg x])
        (by linarith [neg_abs_le x, abs_nonneg a', abs_nonneg b'])
      linarith
    linarith
  have hle_err :
      (b - a) / (2 * (N : ℝ) ^ 2) ≤ intervalError (discreteLowerMeasure a b N) a' b' := by
    rw [intervalError_def]
    exact hpt_lb.trans (le_csSup hbdd ⟨mid, hmid_mem, rfl⟩)
  exact hε.trans_le hle_err

/-- Repaired Discrete Lower Bound Theorem (`main.tex:884-895`): for the discrete uniform measure
`discreteLowerMeasure a b N` with $N \ge 2$ and $\varepsilon < (b - a) / (2 N^2)$, any partition
`P` with `approxError (discreteLowerMeasure a b N) P ≤ ε` requires `N ≤ n`. -/
theorem discreteLower_breakpoints_ge {a b ε : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    (hε : ε < (b - a) / (2 * (N : ℝ) ^ 2)) {n : ℕ} (P : IntervalPartition a b n)
    (herr : approxError (discreteLowerMeasure a b N) P ≤ ε) :
    N ≤ n := by
  have : IsProbabilityMeasure (discreteLowerMeasure a b N) :=
    discreteLower_isProbabilityMeasure a b (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcell_le : ∀ k : Fin n,
      (discreteLowerMeasure a b N).real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) ≤ 1 / (N : ℝ) := by
    intro k
    by_contra hgt
    push Not at hgt
    have herr_gt := discreteLower_intervalError_gt hab hN hε
      (P.left_le_leftEnd k) (P.rightEnd_le_right k) hgt
    have hsup : intervalError (discreteLowerMeasure a b N) (P.leftEnd k) (P.rightEnd k) ≤
        approxError (discreteLowerMeasure a b N) P := by
      rw [approxError_eq_max_intervalError (discreteLower_integrable a b N) P]
      exact Finset.le_sup' (fun j : Fin n ↦ intervalError (discreteLowerMeasure a b N)
        (P.leftEnd j) (P.rightEnd j)) (Finset.mem_univ k)
    linarith
  have hIoc_one : (discreteLowerMeasure a b N).real (Set.Ioc a b) = 1 := by
    rw [discreteLowerMeasure_real_eq hab (N := N) (by omega) (Set.Ioc a b) measurableSet_Ioc]
    have hfilt : {k : Fin N | gridPt a b N k ∈ Set.Ioc a b} = Set.univ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact gridPt_mem_Ioc hab k
    rw [hfilt, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, div_self hN_pos.ne']
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun k ↦ P.innerInterval k) := by
    intro i _ j _ hij
    have hfull := pairwiseDisjoint_fullInterval P (i := i.succ.castSucc) (j := j.succ.castSucc)
      (by
        intro heq; apply hij; ext
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_succ] at hval
        omega)
    rw [Function.onFun, P.fullInterval_succ_castSucc, P.fullInterval_succ_castSucc] at hfull
    exact hfull
  have hunion : (⋃ k : Fin n, P.innerInterval k) = Set.Ioc a b := by
    ext x
    simp only [mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨k, hk⟩
      exact P.innerInterval_subset_Ioc k hk
    · rintro ⟨hxa, hxb⟩
      have hx_univ : x ∈ ⋃ j : Fin (n + 2), P.fullInterval j := by
        rw [iUnion_fullInterval]; trivial
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx_univ
      rw [P.fullInterval_def] at hj
      split_ifs at hj with hj0 hjn
      · linarith [show x ≤ a from hj]
      · exact ⟨⟨j.1 - 1, by omega⟩, hj⟩
      · linarith [show b < x from hj]
  have hsum_eq : ∑ k : Fin n,
      (discreteLowerMeasure a b N).real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) = 1 := by
    have h1 : ∀ k : Fin n, Set.Ioc (P.leftEnd k) (P.rightEnd k) = P.innerInterval k :=
      fun k ↦ (P.innerInterval_def k).symm
    simp_rw [h1]
    rw [← measureReal_biUnion_finset hdisj
      (fun k _ ↦ by rw [P.innerInterval_def]; exact measurableSet_Ioc)]
    have hunion' : (⋃ k ∈ (Finset.univ : Finset (Fin n)), P.innerInterval k) = Set.Ioc a b := by
      simpa using hunion
    rw [hunion', hIoc_one]
  have hsum_le : (1 : ℝ) ≤ (n : ℝ) * (1 / (N : ℝ)) := by
    calc
      (1 : ℝ) = ∑ k : Fin n,
          (discreteLowerMeasure a b N).real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) :=
            hsum_eq.symm
      _ ≤ ∑ _ : Fin n, (1 / (N : ℝ)) := Finset.sum_le_sum (fun k _ ↦ hcell_le k)
      _ = (n : ℝ) * (1 / (N : ℝ)) := by simp
  have hN_le : (N : ℝ) ≤ (n : ℝ) := by
    rw [mul_one_div, le_div_iff₀ hN_pos, one_mul] at hsum_le
    exact hsum_le
  exact_mod_cast hN_le

end DiscreteLower

/-! ### Continuous lower-bound measure and lower bound (Section 5.2) -/

section ContinuousLower

/-- Continuous lower-bound measure
$\mu = \frac{1}{N w} \sum_{k=0}^{N-1} \lambda|_{(x_k - w, x_k]}$ of Section 5.2
(`main.tex:898-906`), for $0 < w < (b - a)/N$. -/
noncomputable def continuousLowerMeasure (a b : ℝ) (N : ℕ) (w : ℝ) : Measure ℝ :=
  ∑ k : Fin N, ENNReal.ofReal (1 / ((N : ℝ) * w)) •
    volume.restrict (Set.Ioc (gridPt a b N k - w) (gridPt a b N k))

/-- Definitional expansion of `continuousLowerMeasure`. -/
theorem continuousLowerMeasure_def (a b : ℝ) (N : ℕ) (w : ℝ) :
    continuousLowerMeasure a b N w =
      ∑ k : Fin N, ENNReal.ofReal (1 / ((N : ℝ) * w)) •
        volume.restrict (Set.Ioc (gridPt a b N k - w) (gridPt a b N k)) := by
  unfold continuousLowerMeasure; rfl

/-- `continuousLowerMeasure a b N w` is a probability measure for `1 ≤ N` and `0 < w`. -/
theorem continuousLower_isProbabilityMeasure (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (continuousLowerMeasure a b N w) := by
  refine ⟨?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [continuousLowerMeasure_def, finset_sum_measure_apply_lb]
  have hterm : ∀ k : Fin N,
      (ENNReal.ofReal (1 / ((N : ℝ) * w)) •
        volume.restrict (Set.Ioc (gridPt a b N k - w) (gridPt a b N k))) Set.univ =
        ENNReal.ofReal (1 / (N : ℝ)) := by
    intro k
    rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
      show gridPt a b N k - (gridPt a b N k - w) = w by ring,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hN_pos.ne', hw.ne']
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_one_div_cancel hN_pos.ne', ENNReal.ofReal_one]

/-- Integrability of `id` under `continuousLowerMeasure a b N w`. -/
theorem continuousLower_integrable (a b : ℝ) (N : ℕ) (w : ℝ) :
    Integrable id (continuousLowerMeasure a b N w) := by
  rw [continuousLowerMeasure_def]
  refine integrable_finset_sum_lb _ _ _ fun k _ ↦ ?_
  have hint : IntegrableOn id (Set.Ioc (gridPt a b N k - w) (gridPt a b N k)) volume :=
    continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  exact hint.smul_measure ENNReal.ofReal_ne_top

/-- `continuousLowerMeasure a b N w` is atomless (`NullSingletonClass`). -/
theorem continuousLower_nullSingletonClass (a b : ℝ) (N : ℕ) (w : ℝ) :
    NullSingletonClass (continuousLowerMeasure a b N w) := by
  refine ⟨fun x ↦ ?_⟩
  rw [continuousLowerMeasure_def, finset_sum_measure_apply_lb]
  refine Finset.sum_eq_zero (fun k _ ↦ ?_)
  rw [smul_apply, Measure.restrict_apply (measurableSet_singleton x),
    measure_mono_null Set.inter_subset_left (Real.volume_singleton), smul_zero]

private lemma cell_interval_subset_Ioc {a b : ℝ} (hab : a < b) {N : ℕ} {w : ℝ} (hw : 0 < w)
    (hw_lt : w ≤ (b - a) / (N : ℝ)) (k : Fin N) :
    Set.Ioc (gridPt a b N k - w) (gridPt a b N k) ⊆ Set.Ioc a b := by
  intro x hx
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) k.isLt)
  have hk0 : a + (b - a) / (N : ℝ) ≤ gridPt a b N k := by
    rw [gridPt_def]
    have h1 : (1 : ℝ) ≤ (k.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.1]
    have hstep : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN
    nlinarith
  have ha_le : a ≤ gridPt a b N k - w := by linarith
  exact ⟨lt_of_le_of_lt ha_le hx.1, hx.2.trans (gridPt_mem_Ioc hab k).2⟩

/-- Probability of `(a, b]` under `continuousLowerMeasure a b N w` equals `1`. -/
theorem continuousLowerMeasure_real_Ioc_eq_one {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {w : ℝ} (hw : 0 < w) (hw_le : w ≤ (b - a) / (N : ℝ)) :
    (continuousLowerMeasure a b N w).real (Set.Ioc a b) = 1 := by
  have : IsProbabilityMeasure (continuousLowerMeasure a b N w) :=
    continuousLower_isProbabilityMeasure a b hN hw
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [measureReal_def, continuousLowerMeasure_def, finset_sum_measure_apply_lb]
  have hterm : ∀ k : Fin N,
      (ENNReal.ofReal (1 / ((N : ℝ) * w)) •
        volume.restrict (Set.Ioc (gridPt a b N k - w) (gridPt a b N k))) (Set.Ioc a b) =
        ENNReal.ofReal (1 / (N : ℝ)) := by
    intro k
    rw [smul_apply, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_right.mpr (cell_interval_subset_Ioc hab hw hw_le k),
      Real.volume_Ioc, smul_eq_mul,
      show gridPt a b N k - (gridPt a b N k - w) = w by ring,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hN_pos.ne', hw.ne']
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_one_div_cancel hN_pos.ne', ENNReal.ofReal_one, ENNReal.toReal_one]

private lemma integral_Ioc_abs_sub_volume {u v s : ℝ} (huv : u ≤ v) :
    ∫ x in Set.Ioc u v, |x - s| ∂volume =
      if v ≤ s then (v - u) * (s - (u + v) / 2)
      else if s ≤ u then (v - u) * ((u + v) / 2 - s)
      else ((s - u) ^ 2 + (v - s) ^ 2) / 2 := by
  rw [← intervalIntegral.integral_of_le huv]
  split_ifs with hvs hsu
  · have hcongr : EqOn (fun x : ℝ ↦ |x - s|) (fun x : ℝ ↦ s - x) (Set.uIcc u v) := by
      intro x hx
      rw [Set.uIcc_of_le huv] at hx
      obtain ⟨_, hx2⟩ := Set.mem_Icc.mp hx
      dsimp only
      rw [abs_of_nonpos (show x - s ≤ 0 by linarith)]
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (f := fun _ ↦ s) (g := fun x ↦ x)
        intervalIntegrable_const (continuous_id.intervalIntegrable u v),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  · have hcongr : EqOn (fun x : ℝ ↦ |x - s|) (fun x : ℝ ↦ x - s) (Set.uIcc u v) := by
      intro x hx
      rw [Set.uIcc_of_le huv] at hx
      obtain ⟨hx1, _⟩ := Set.mem_Icc.mp hx
      exact abs_of_nonneg (show 0 ≤ x - s by linarith)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (f := fun x ↦ x) (g := fun _ ↦ s)
        (continuous_id.intervalIntegrable u v) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · push Not at hvs hsu
    have habs_int : Continuous (fun x : ℝ ↦ |x - s|) := by continuity
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (habs_int.intervalIntegrable u s) (habs_int.intervalIntegrable s v) (b := s)]
    have hcongr1 : EqOn (fun x : ℝ ↦ |x - s|) (fun x : ℝ ↦ s - x) (Set.uIcc u s) := by
      intro x hx
      rw [Set.uIcc_of_le hsu.le] at hx
      obtain ⟨_, hx2⟩ := Set.mem_Icc.mp hx
      dsimp only
      rw [abs_of_nonpos (show x - s ≤ 0 by linarith)]
      ring
    have hcongr2 : EqOn (fun x : ℝ ↦ |x - s|) (fun x : ℝ ↦ x - s) (Set.uIcc s v) := by
      intro x hx
      rw [Set.uIcc_of_le hvs.le] at hx
      obtain ⟨hx1, _⟩ := Set.mem_Icc.mp hx
      exact abs_of_nonneg (show 0 ≤ x - s by linarith)
    rw [intervalIntegral.integral_congr hcongr1, intervalIntegral.integral_congr hcongr2,
      intervalIntegral.integral_sub (f := fun _ ↦ s) (g := fun x ↦ x)
        intervalIntegrable_const (continuous_id.intervalIntegrable u s),
      intervalIntegral.integral_sub (f := fun x ↦ x) (g := fun _ ↦ s)
        (continuous_id.intervalIntegrable s v) intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      integral_id, integral_id, smul_eq_mul, smul_eq_mul]
    ring

private lemma extended_blocks_window_props {a b w s : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    (hw : 0 < w) (hw_lt : w < (b - a) / (N : ℝ)) (hs : s ∈ Set.Ioc a b) :
    let step : ℝ := (b - a) / (N : ℝ)
    let extMeas : Measure ℝ := ∑ m : Fin (N + 2),
      ENNReal.ofReal (1 / ((N : ℝ) * w)) •
        volume.restrict (Set.Ioc (a + step * (m.1 : ℝ) - w) (a + step * (m.1 : ℝ)))
    let I_s : Set ℝ := Set.Ioc (s - step) (s + step)
    extMeas.real I_s = 2 / (N : ℝ) ∧
      ∫ x in I_s, |x - s| ∂extMeas = (b - a) / (N : ℝ) ^ 2 := by
  intro step extMeas I_s
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab) hN_pos
  have hNstep : step * (N : ℝ) = b - a := div_mul_cancel₀ _ hN_pos.ne'
  -- Find j ∈ {0, ..., N - 1} with a + step * j < s ≤ a + step * (j + 1)
  have hex_j : ∃ j : ℕ, j < N ∧ a + step * (j : ℝ) < s ∧ s ≤ a + step * ((j : ℝ) + 1) := by
    let idxSet : Finset ℕ := (Finset.range N).filter (fun k ↦ a + step * (k : ℝ) < s)
    have h0_mem : 0 ∈ idxSet := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by simpa using hs.1⟩
    let j := idxSet.max' ⟨0, h0_mem⟩
    have hj_mem := Finset.max'_mem idxSet ⟨0, h0_mem⟩
    have hj_lt : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hj_gt : a + step * (j : ℝ) < s := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, hj_lt, hj_gt, ?_⟩
    by_cases hj1 : j + 1 < N
    · by_contra hgt
      push Not at hgt
      have hmem1 : j + 1 ∈ idxSet := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hj1, by push_cast; exact hgt⟩
      have hle := Finset.le_max' idxSet (j + 1) hmem1
      omega
    · have hjN : (j : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (show j + 1 = N by omega)
      rw [hjN, hNstep]
      linarith [hs.2]
  obtain ⟨j, hj_lt, hj_gt, hj_le⟩ := hex_j
  let blk : Fin (N + 2) → Set ℝ := fun m ↦
    Set.Ioc (a + step * (m.1 : ℝ) - w) (a + step * (m.1 : ℝ))
  let term : Fin (N + 2) → Measure ℝ := fun m ↦
    ENNReal.ofReal (1 / ((N : ℝ) * w)) • volume.restrict (blk m)
  have hext_eq : extMeas = ∑ m : Fin (N + 2), term m := rfl
  have hterm_int : ∀ m : Fin (N + 2), IntegrableOn (fun x : ℝ ↦ |x - s|) I_s (term m) := by
    intro m
    dsimp [term, blk]
    have hi : IntegrableOn (fun x : ℝ ↦ |x - s|)
        (Set.Ioc (a + step * (m.1 : ℝ) - w) (a + step * (m.1 : ℝ))) volume :=
      (continuous_id.sub continuous_const).abs.continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    exact (hi.smul_measure ENNReal.ofReal_ne_top).mono_measure Measure.restrict_le_self
  have hdisj_other : ∀ m : Fin (N + 2),
      m.1 ≠ j → m.1 ≠ j + 1 → m.1 ≠ j + 2 → Disjoint I_s (blk m) := by
    intro m hm0 hm1 hm2
    rw [Set.disjoint_left]
    intro x hxI hxb
    dsimp [I_s, blk] at hxI hxb
    rcases (show m.1 + 1 ≤ j ∨ j + 3 ≤ m.1 by omega) with hlo | hhi
    · have hlo_r : (m.1 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlo
      have h1 : a + step * (m.1 : ℝ) ≤ a + step * ((j : ℝ) - 1) := by nlinarith
      linarith [hxI.1, hxb.2]
    · have hhi_r : (j : ℝ) + 3 ≤ (m.1 : ℝ) := by exact_mod_cast hhi
      have h1 : a + step * ((j : ℝ) + 3) - w ≤ a + step * (m.1 : ℝ) - w := by nlinarith
      linarith [hxI.2, hxb.1, hw_lt]
  have hterm_zero_other : ∀ m : Fin (N + 2),
      m.1 ≠ j → m.1 ≠ j + 1 → m.1 ≠ j + 2 →
      (term m).real I_s = 0 ∧ ∫ x in I_s, |x - s| ∂term m = 0 := by
    intro m hm0 hm1 hm2
    have hdisj := hdisj_other m hm0 hm1 hm2
    have hinter : I_s ∩ blk m = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
    refine ⟨?_, ?_⟩
    · dsimp [term]
      rw [measureReal_def, smul_apply, Measure.restrict_apply measurableSet_Ioc, hinter,
        measure_empty, smul_zero, ENNReal.toReal_zero]
    · dsimp [term]
      rw [Measure.restrict_smul, integral_smul_measure,
        Measure.restrict_restrict measurableSet_Ioc, hinter, setIntegral_empty, smul_zero]
  let m0 : Fin (N + 2) := ⟨j, by omega⟩
  let m1 : Fin (N + 2) := ⟨j + 1, by omega⟩
  let m2 : Fin (N + 2) := ⟨j + 2, by omega⟩
  have hsum_reduce_real : extMeas.real I_s =
      (term m0).real I_s + (term m1).real I_s + (term m2).real I_s := by
    rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def,
      hext_eq, finset_sum_measure_apply_lb,
      ENNReal.toReal_sum (fun m _ ↦ by
        dsimp [term, blk]
        rw [smul_apply]
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
        rw [Measure.restrict_apply measurableSet_Ioc]
        refine (lt_of_le_of_lt (measure_mono Set.inter_subset_right) ?_).ne
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top)]
    have hm01 : m0 ≠ m1 := by intro h; have := congrArg Fin.val h; dsimp [m0, m1] at this; omega
    have hm02 : m0 ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m0, m2] at this; omega
    have hm12 : m1 ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m1, m2] at this; omega
    have hsplit : (Finset.univ : Finset (Fin (N + 2))) =
        insert m0 (insert m1 (insert m2 (((Finset.univ.erase m0).erase m1).erase m2))) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]; tauto
    rw [hsplit, Finset.sum_insert (by simp [hm01, hm02]),
      Finset.sum_insert (by simp [hm12]), Finset.sum_insert (by simp)]
    have hrest0 : ∑ m ∈ ((Finset.univ.erase m0).erase m1).erase m2, ((term m) I_s).toReal = 0 := by
      refine Finset.sum_eq_zero (fun m hm ↦ ?_)
      simp only [Finset.mem_erase] at hm
      have h0 : m.1 ≠ j := fun h ↦ hm.2.2.1 (Fin.ext h)
      have h1 : m.1 ≠ j + 1 := fun h ↦ hm.2.1 (Fin.ext h)
      have h2 : m.1 ≠ j + 2 := fun h ↦ hm.1 (Fin.ext h)
      exact (hterm_zero_other m h0 h1 h2).1
    rw [hrest0, add_zero, ← add_assoc]
  have hsum_reduce_int : ∫ x in I_s, |x - s| ∂extMeas =
      (∫ x in I_s, |x - s| ∂term m0) + (∫ x in I_s, |x - s| ∂term m1) +
        (∫ x in I_s, |x - s| ∂term m2) := by
    rw [hext_eq]
    have hfin_int : ∀ s' : Finset (Fin (N + 2)),
        (∀ m ∈ s', IntegrableOn (fun x : ℝ ↦ |x - s|) I_s (term m)) →
        ∫ x in I_s, |x - s| ∂(∑ m ∈ s', term m) = ∑ m ∈ s', ∫ x in I_s, |x - s| ∂term m := by
      classical
      intro s'
      induction s' using Finset.induction_on with
      | empty => intro _; simp [Measure.restrict_zero]
      | insert a s' ha ih =>
        intro h
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add,
          integral_add_measure (h a (Finset.mem_insert_self a s'))
            (by
              have hsum_m : Measure.restrict (∑ m ∈ s', term m) I_s =
                  ∑ m ∈ s', (term m).restrict I_s := by
                clear ih h ha
                induction s' using Finset.induction_on with
                | empty => simp
                | insert b t hb ih2 => simp [Finset.sum_insert hb, Measure.restrict_add, ih2]
              rw [hsum_m]
              exact integrable_finset_sum_lb s' _ _ (fun m hm ↦ h m (Finset.mem_insert_of_mem hm))),
          ih (fun m hm ↦ h m (Finset.mem_insert_of_mem hm))]
    rw [hfin_int Finset.univ (fun m _ ↦ hterm_int m)]
    have hm01 : m0 ≠ m1 := by intro h; have := congrArg Fin.val h; dsimp [m0, m1] at this; omega
    have hm02 : m0 ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m0, m2] at this; omega
    have hm12 : m1 ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m1, m2] at this; omega
    have hsplit : (Finset.univ : Finset (Fin (N + 2))) =
        insert m0 (insert m1 (insert m2 (((Finset.univ.erase m0).erase m1).erase m2))) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]; tauto
    rw [hsplit, Finset.sum_insert (by simp [hm01, hm02]),
      Finset.sum_insert (by simp [hm12]), Finset.sum_insert (by simp)]
    have hrest0 : ∑ m ∈ ((Finset.univ.erase m0).erase m1).erase m2,
        ∫ x in I_s, |x - s| ∂term m = 0 := by
      refine Finset.sum_eq_zero (fun m hm ↦ ?_)
      simp only [Finset.mem_erase] at hm
      have h0 : m.1 ≠ j := fun h ↦ hm.2.2.1 (Fin.ext h)
      have h1 : m.1 ≠ j + 1 := fun h ↦ hm.2.1 (Fin.ext h)
      have h2 : m.1 ≠ j + 2 := fun h ↦ hm.1 (Fin.ext h)
      exact (hterm_zero_other m h0 h1 h2).2
    rw [hrest0, add_zero, ← add_assoc]
  have heval_block_real : ∀ (m : Fin (N + 2)) {u v : ℝ},
      I_s ∩ blk m = Set.Ioc u v → u ≤ v →
      (term m).real I_s = (v - u) / ((N : ℝ) * w) := by
    intro m u v hinter huv
    dsimp [term]
    rw [measureReal_def, smul_apply, Measure.restrict_apply measurableSet_Ioc, hinter,
      Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have heval_block_int : ∀ (m : Fin (N + 2)) {u v : ℝ},
      I_s ∩ blk m = Set.Ioc u v → u ≤ v →
      ∫ x in I_s, |x - s| ∂term m =
        (1 / ((N : ℝ) * w)) * ∫ x in Set.Ioc u v, |x - s| ∂volume := by
    intro m u v hinter _huv
    dsimp [term]
    rw [Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict measurableSet_Ioc,
      hinter, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hsq_eq : step / (N : ℝ) = (b - a) / (N : ℝ) ^ 2 := by
    dsimp [step]; ring
  by_cases hgap_case : s ≤ a + step * ((j : ℝ) + 1) - w
  · have hm0_inter : I_s ∩ blk m0 =
        Set.Ioc (a + step * (j : ℝ) - w) (a + step * (j : ℝ)) := by
      ext x; dsimp [I_s, blk, m0]; simp only [mem_inter_iff, mem_Ioc]; constructor
      · exact fun h ↦ h.2
      · intro h; refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩
    have hm1_inter : I_s ∩ blk m1 =
        Set.Ioc (a + step * ((j : ℝ) + 1) - w) (a + step * ((j : ℝ) + 1)) := by
      ext x; dsimp [I_s, blk, m1]; push_cast; simp only [mem_inter_iff, mem_Ioc]; constructor
      · exact fun h ↦ h.2
      · intro h; refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩
    have hm2_inter : I_s ∩ blk m2 = ∅ := by
      ext x
      dsimp [I_s, blk, m2]
      push_cast
      simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h1b⟩, ⟨h2a, _⟩⟩
      linarith
    have hm2_r : (term m2).real I_s = 0 := by
      dsimp [term]; rw [measureReal_def, smul_apply, Measure.restrict_apply measurableSet_Ioc,
        hm2_inter, measure_empty, smul_zero, ENNReal.toReal_zero]
    have hm2_i : ∫ x in I_s, |x - s| ∂term m2 = 0 := by
      dsimp [term]; rw [Measure.restrict_smul, integral_smul_measure,
        Measure.restrict_restrict measurableSet_Ioc, hm2_inter, setIntegral_empty, smul_zero]
    rw [hsum_reduce_real, heval_block_real m0 hm0_inter (by linarith),
      heval_block_real m1 hm1_inter (by linarith), hm2_r]
    rw [hsum_reduce_int, heval_block_int m0 hm0_inter (by linarith),
      heval_block_int m1 hm1_inter (by linarith), hm2_i,
      integral_Ioc_abs_sub_volume (by linarith), integral_Ioc_abs_sub_volume (by linarith)]
    have hc0 : a + step * (j : ℝ) ≤ s := by linarith
    have hc1 : ¬ (a + step * ((j : ℝ) + 1) ≤ s) := by linarith
    have hc1' : s ≤ a + step * ((j : ℝ) + 1) - w := hgap_case
    simp only [hc0, hc1, hc1', ↓reduceIte]
    refine ⟨?_, ?_⟩
    · field_simp [hN_pos.ne', hw.ne']; ring
    · rw [← hsq_eq]; field_simp [hN_pos.ne', hw.ne']; ring
  · push Not at hgap_case
    have hm0_inter : I_s ∩ blk m0 =
        Set.Ioc (s - step) (a + step * (j : ℝ)) := by
      ext x; dsimp [I_s, blk, m0]; simp only [mem_inter_iff, mem_Ioc]; constructor
      · intro h; exact ⟨h.1.1, h.2.2⟩
      · intro h; refine ⟨⟨h.1, by linarith [h.2]⟩, ⟨by linarith [h.1], h.2⟩⟩
    have hm1_inter : I_s ∩ blk m1 =
        Set.Ioc (a + step * ((j : ℝ) + 1) - w) (a + step * ((j : ℝ) + 1)) := by
      ext x; dsimp [I_s, blk, m1]; push_cast; simp only [mem_inter_iff, mem_Ioc]; constructor
      · exact fun h ↦ h.2
      · intro h; refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩
    have hm2_inter : I_s ∩ blk m2 =
        Set.Ioc (a + step * ((j : ℝ) + 2) - w) (s + step) := by
      ext x; dsimp [I_s, blk, m2]; push_cast; simp only [mem_inter_iff, mem_Ioc]; constructor
      · intro h; exact ⟨h.2.1, h.1.2⟩
      · intro h; refine ⟨⟨by linarith [h.1], h.2⟩, ⟨h.1, by linarith [h.2]⟩⟩
    have h0_le : s - step ≤ a + step * (j : ℝ) := by linarith
    have h2_le : a + step * ((j : ℝ) + 2) - w ≤ s + step := by linarith
    rw [hsum_reduce_real, heval_block_real m0 hm0_inter h0_le,
      heval_block_real m1 hm1_inter (by linarith), heval_block_real m2 hm2_inter h2_le]
    rw [hsum_reduce_int, heval_block_int m0 hm0_inter h0_le,
      heval_block_int m1 hm1_inter (by linarith), heval_block_int m2 hm2_inter h2_le,
      integral_Ioc_abs_sub_volume h0_le, integral_Ioc_abs_sub_volume (by linarith),
      integral_Ioc_abs_sub_volume h2_le]
    have hc0 : a + step * (j : ℝ) ≤ s := by linarith
    have hc1b : ¬ (s ≤ a + step * ((j : ℝ) + 1) - w) := by linarith
    have hc2a : ¬ (s + step ≤ s) := by linarith
    have hc2b : s ≤ a + step * ((j : ℝ) + 2) - w := by linarith
    by_cases hc1a : a + step * ((j : ℝ) + 1) ≤ s
    · have hs_eq : s = a + step * ((j : ℝ) + 1) := le_antisymm hj_le hc1a
      simp only [hc0, hc1a, hc2a, hc2b, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · field_simp [hN_pos.ne', hw.ne']; ring
      · rw [← hsq_eq, hs_eq]; field_simp [hN_pos.ne', hw.ne']; ring
    · simp only [hc0, hc1a, hc1b, hc2a, hc2b, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · field_simp [hN_pos.ne', hw.ne']; ring
      · rw [← hsq_eq]; field_simp [hN_pos.ne', hw.ne']; ring

/-- Repaired Lemma 5.2 (`\label{lemma:low_cont}`, `main.tex:916-940`): if $N \ge 2$,
$0 < w < (b - a)/N$, and $\varepsilon < (b - a) / (2 N^2)$, then every subinterval
$(a', b'] \subseteq (a, b]$ with $P(X \in (a', b']) \ge 2/N$ satisfies
$\Delta_X((a', b']) > \varepsilon$. -/
theorem continuousLower_intervalError_gt {a b ε : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    {w : ℝ} (hw : 0 < w) (hw_lt : w < (b - a) / (N : ℝ))
    (hε : ε < (b - a) / (2 * (N : ℝ) ^ 2)) {a' b' : ℝ} (ha' : a ≤ a') (hb' : b' ≤ b)
    (hprob : 2 / (N : ℝ) ≤ (continuousLowerMeasure a b N w).real (Set.Ioc a' b')) :
    ε < intervalError (continuousLowerMeasure a b N w) a' b' := by
  classical
  let μ := continuousLowerMeasure a b N w
  have : IsProbabilityMeasure μ := continuousLower_isProbabilityMeasure a b (by omega) hw
  have hμ : Integrable id μ := continuousLower_integrable a b N w
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hpos : 0 < μ.real (Set.Ioc a' b') := lt_of_lt_of_le (by positivity) hprob
  have ha'b' : a' < b' := by
    by_contra hle
    rw [Set.Ioc_eq_empty hle, measureReal_empty] at hpos
    linarith
  let s := cellMean μ (Set.Ioc a' b')
  have hs_mem : s ∈ Set.Ioc a' b' := lt_cellMean_Ioc_and_le hμ hpos
  have hs_Ioc : s ∈ Set.Ioc a b := ⟨lt_of_le_of_lt ha' hs_mem.1, hs_mem.2.trans hb'⟩
  -- Express intervalError μ a' b' = (1 / 2) * ∫ x in Set.Ioc a' b', |x - s| ∂μ
  have herr_eq : intervalError μ a' b' =
      (1 / 2 : ℝ) * ∫ x in Set.Ioc a' b', |x - s| ∂μ := by
    have herr1 := (intervalError_eq_and_le_quarter hμ ha'b' hpos).1
    have herr1' : intervalError μ a' b' = ∫ x in Set.Ioc a' s, (s - x) ∂μ := by
      rw [herr1, partExpectation_def]
    rw [herr1']
    have hsplit := (Set.Ioc_union_Ioc_eq_Ioc hs_mem.1.le hs_mem.2).symm
    have hdisj : Disjoint (Set.Ioc a' s) (Set.Ioc s b') := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have habs_int : IntegrableOn (fun x : ℝ ↦ |x - s|) (Set.Ioc a' b') μ :=
      (hμ.sub (integrable_const s)).abs.integrableOn
    have hbal : ∫ x in Set.Ioc a' s, (s - x) ∂μ = ∫ x in Set.Ioc s b', (x - s) ∂μ := by
      have hsub_int : Integrable (fun x : ℝ ↦ s - x) μ := (integrable_const s).sub hμ
      have htot : ∫ x in Set.Ioc a' b', (s - x) ∂μ = 0 := by
        rw [integral_sub (f := fun _ : ℝ ↦ s) (g := fun x : ℝ ↦ x)
          (integrableOn_const (hs := measure_ne_top μ _)) hμ.integrableOn,
          setIntegral_const, smul_eq_mul]
        dsimp [s]
        rw [cellMean_def, mul_inv_cancel_left₀ hpos.ne', sub_self]
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
        hsub_int.integrableOn hsub_int.integrableOn] at htot
      have hneg : ∫ x in Set.Ioc s b', (s - x) ∂μ = -∫ x in Set.Ioc s b', (x - s) ∂μ := by
        rw [← integral_neg]; congr 1 with x; ring
      linarith
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (habs_int.mono_set (Set.Ioc_subset_Ioc_right hs_mem.2))
      (habs_int.mono_set (Set.Ioc_subset_Ioc_left hs_mem.1.le)),
      setIntegral_congr_fun measurableSet_Ioc
        (fun x (hx : x ∈ Set.Ioc a' s) ↦ abs_of_nonpos (sub_nonpos.mpr hx.2)),
      setIntegral_congr_fun measurableSet_Ioc
        (fun x (hx : x ∈ Set.Ioc s b') ↦ abs_of_nonneg (sub_nonneg.mpr hx.1.le))]
    simp only [neg_sub]
    linarith
  let step : ℝ := (b - a) / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab) hN_pos
  let extMeas : Measure ℝ := ∑ m : Fin (N + 2),
    ENNReal.ofReal (1 / ((N : ℝ) * w)) •
      volume.restrict (Set.Ioc (a + step * (m.1 : ℝ) - w) (a + step * (m.1 : ℝ)))
  have hμ_le_ext : μ ≤ extMeas := by
    dsimp [μ, continuousLowerMeasure, extMeas]
    have hinj : ∀ k : Fin N,
        ENNReal.ofReal (1 / ((N : ℝ) * w)) •
          volume.restrict (Set.Ioc (gridPt a b N k - w) (gridPt a b N k)) =
        ENNReal.ofReal (1 / ((N : ℝ) * w)) •
          volume.restrict (Set.Ioc (a + step * ((k.succ.castSucc).1 : ℝ) - w)
            (a + step * ((k.succ.castSucc).1 : ℝ))) := by
      intro k
      have hpt : gridPt a b N k = a + step * ((k.succ.castSucc).1 : ℝ) := by
        rw [gridPt_def]; dsimp [step]; push_cast; ring
      rw [hpt]
    simp_rw [hinj]
    have hsub_univ : Finset.image (fun k : Fin N ↦ k.succ.castSucc) Finset.univ ⊆
        (Finset.univ : Finset (Fin (N + 2))) := Finset.subset_univ _
    have hsum_img : ∑ k : Fin N,
        ENNReal.ofReal (1 / ((N : ℝ) * w)) •
          volume.restrict (Set.Ioc (a + step * ((k.succ.castSucc).1 : ℝ) - w)
            (a + step * ((k.succ.castSucc).1 : ℝ))) =
        ∑ m ∈ Finset.image (fun k : Fin N ↦ k.succ.castSucc) Finset.univ,
          ENNReal.ofReal (1 / ((N : ℝ) * w)) •
            volume.restrict (Set.Ioc (a + step * (m.1 : ℝ) - w) (a + step * (m.1 : ℝ))) := by
      rw [Finset.sum_image (fun i _ j _ hij ↦ by
        ext; have := congrArg Fin.val hij; simp at this; omega)]
    have hcompl : ∑ m ∈ (Finset.univ : Finset (Fin (N + 2))),
        ENNReal.ofReal (1 / ((N : ℝ) * w)) •
          volume.restrict (Set.Ioc (a + step * (m.1 : ℝ) - w) (a + step * (m.1 : ℝ))) =
        (∑ m ∈ (Finset.univ : Finset (Fin (N + 2))) \
            Finset.image (fun k : Fin N ↦ k.succ.castSucc) Finset.univ,
          ENNReal.ofReal (1 / ((N : ℝ) * w)) •
            volume.restrict (Set.Ioc (a + step * (m.1 : ℝ) - w) (a + step * (m.1 : ℝ)))) +
        (∑ m ∈ Finset.image (fun k : Fin N ↦ k.succ.castSucc) Finset.univ,
          ENNReal.ofReal (1 / ((N : ℝ) * w)) •
            volume.restrict (Set.Ioc (a + step * (m.1 : ℝ) - w) (a + step * (m.1 : ℝ)))) :=
      (Finset.sum_sdiff hsub_univ).symm
    rw [hsum_img, hcompl]
    exact le_add_of_nonneg_left (Measure.zero_le _)
  have hext_eq_on_Ioc : ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Set.Ioc a b → extMeas A = μ A := by
    intro A hA hA_sub
    dsimp [μ, continuousLowerMeasure, extMeas]
    rw [finset_sum_measure_apply_lb, finset_sum_measure_apply_lb]
    have h0_zero : (ENNReal.ofReal (1 / ((N : ℝ) * w)) •
        volume.restrict (Set.Ioc (a + step * ((0 : Fin (N + 2)).1 : ℝ) - w)
          (a + step * ((0 : Fin (N + 2)).1 : ℝ)))) A = 0 := by
      rw [smul_apply, Measure.restrict_apply hA]
      have hemp : A ∩ Set.Ioc (a + step * ((0 : Fin (N + 2)).1 : ℝ) - w)
          (a + step * ((0 : Fin (N + 2)).1 : ℝ)) = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioc, Fin.val_zero, Nat.cast_zero,
          mem_empty_iff_false, iff_false, not_and]
        intro hxA _ hle
        have := (hA_sub hxA).1
        linarith
      rw [hemp, measure_empty, smul_zero]
    have hlast_zero : (ENNReal.ofReal (1 / ((N : ℝ) * w)) •
        volume.restrict (Set.Ioc (a + step * (((Fin.last N).succ).1 : ℝ) - w)
          (a + step * (((Fin.last N).succ).1 : ℝ)))) A = 0 := by
      rw [smul_apply, Measure.restrict_apply hA]
      have hemp : A ∩ Set.Ioc (a + step * (((Fin.last N).succ).1 : ℝ) - w)
          (a + step * (((Fin.last N).succ).1 : ℝ)) = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioc, Fin.val_succ, Fin.val_last,
          mem_empty_iff_false, iff_false, not_and]
        intro hxA hgt _
        have hNstep : step * (N : ℝ) = b - a := div_mul_cancel₀ _ hN_pos.ne'
        have hxb := (hA_sub hxA).2
        push_cast at hgt
        linarith [hw_lt]
      rw [hemp, measure_empty, smul_zero]
    rw [Fin.sum_univ_succ, h0_zero, zero_add, Fin.sum_univ_castSucc, hlast_zero, add_zero]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    have hpt : a + step * ((k.castSucc.succ).1 : ℝ) = gridPt a b N k := by
      rw [gridPt_def]; dsimp [step]; push_cast; ring
    rw [hpt]
  have hext_restrict_eq : ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Set.Ioc a b →
      extMeas.restrict A = μ.restrict A := by
    intro A hA hA_sub
    ext B hB
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
    exact hext_eq_on_Ioc (hB.inter hA) (Set.inter_subset_right.trans hA_sub)
  obtain ⟨hext_win_prob, hext_win_int⟩ :=
    extended_blocks_window_props hab hN hw hw_lt hs_Ioc
  let E := Set.Ioc a' b'
  let I_s := Set.Ioc (s - step) (s + step)
  let E_in := E ∩ I_s
  let E_out := E \ I_s
  let M := I_s \ E_in
  have hE_in_sub : E_in ⊆ Set.Ioc a b :=
    Set.inter_subset_left.trans (Set.Ioc_subset_Ioc ha' hb')
  have hE_in_meas : MeasurableSet E_in := measurableSet_Ioc.inter measurableSet_Ioc
  have hE_out_meas : MeasurableSet E_out := measurableSet_Ioc.diff measurableSet_Ioc
  have hM_meas : MeasurableSet M := measurableSet_Ioc.diff hE_in_meas
  have hfin_ext_I : extMeas I_s ≠ ⊤ := by
    have hrealI := hext_win_prob
    rw [measureReal_def] at hrealI
    intro htop
    rw [htop, ENNReal.toReal_top] at hrealI
    linarith [show 0 < 2 / (N : ℝ) by positivity]
  have hfin_ext_sub : ∀ {A : Set ℝ}, A ⊆ I_s → extMeas A ≠ ⊤ :=
    fun hsubA ↦ ne_top_of_le_ne_top hfin_ext_I (measure_mono hsubA)
  have hprob_in_eq : extMeas.real E_in = μ.real E_in := by
    rw [measureReal_def, measureReal_def, hext_eq_on_Ioc hE_in_meas hE_in_sub]
  have hdisj_E : Disjoint E_in E_out := Set.disjoint_left.mpr (fun _ h1 h2 ↦ h2.2 h1.2)
  have hunion_E : E_in ∪ E_out = E := Set.inter_union_sdiff E I_s
  have hE_split_prob : μ.real E_in + μ.real E_out = μ.real E := by
    rw [← measureReal_union hdisj_E hE_out_meas
      (measure_ne_top μ _) (measure_ne_top μ _), hunion_E]
  have hI_split_prob : extMeas.real E_in + extMeas.real M = extMeas.real I_s := by
    have hsub : E_in ⊆ I_s := Set.inter_subset_right
    rw [← measureReal_union disjoint_sdiff_self_right hM_meas
      (hfin_ext_sub hsub) (hfin_ext_sub Set.sdiff_subset), Set.union_sdiff_cancel hsub]
  have hM_le_out : extMeas.real M ≤ μ.real E_out := by
    have h1 : extMeas.real I_s = 2 / (N : ℝ) := hext_win_prob
    linarith [hprob_in_eq, hE_split_prob, hI_split_prob, hprob]
  have hintI_ext : IntegrableOn (fun x : ℝ ↦ |x - s|) I_s extMeas := by
    rw [IntegrableOn]
    let T : Fin (N + 2) → Measure ℝ := fun m ↦
      (ENNReal.ofReal (1 / ((N : ℝ) * w)) •
        volume.restrict (Set.Ioc (a + step * (m.1 : ℝ) - w)
          (a + step * (m.1 : ℝ)))).restrict I_s
    have hsum_r : extMeas.restrict I_s = ∑ m ∈ (Finset.univ : Finset (Fin (N + 2))), T m := by
      dsimp [extMeas, T]
      induction (Finset.univ : Finset (Fin (N + 2))) using Finset.induction_on with
      | empty => simp
      | insert b t hb ih =>
        simp only [Finset.sum_insert hb, Measure.restrict_add]
        rw [ih]
    rw [hsum_r]
    refine integrable_finset_sum_lb Finset.univ _ _ (fun m _ ↦ ?_)
    dsimp [T]
    have hi : IntegrableOn (fun x : ℝ ↦ |x - s|)
        (Set.Ioc (a + step * (m.1 : ℝ) - w) (a + step * (m.1 : ℝ))) volume :=
      (continuous_id.sub continuous_const).abs.continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    exact (hi.smul_measure ENNReal.ofReal_ne_top).mono_measure Measure.restrict_le_self
  have hM_int_le : ∫ x in M, |x - s| ∂extMeas ≤ step * extMeas.real M := by
    have hfinM : extMeas M ≠ ⊤ := hfin_ext_sub Set.sdiff_subset
    have hint_absM : IntegrableOn (fun x : ℝ ↦ |x - s|) M extMeas :=
      hintI_ext.mono_set Set.sdiff_subset
    calc
      ∫ x in M, |x - s| ∂extMeas ≤ ∫ _ in M, step ∂extMeas :=
        setIntegral_mono_on hint_absM (integrableOn_const (hs := hfinM)) hM_meas fun x hx ↦ by
          have hxI : x ∈ I_s := hx.1
          rw [abs_le]
          exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
      _ = step * extMeas.real M := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hout_int_ge : step * μ.real E_out ≤ ∫ x in E_out, |x - s| ∂μ := by
    have hint_absO : IntegrableOn (fun x : ℝ ↦ |x - s|) E_out μ :=
      (hμ.sub (integrable_const s)).abs.integrableOn
    calc
      step * μ.real E_out = ∫ _ in E_out, step ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in E_out, |x - s| ∂μ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _)) hint_absO
          hE_out_meas fun x hx ↦ by
            have hx_not : ¬ (s - step < x ∧ x ≤ s + step) := hx.2
            rcases le_or_gt x (s - step) with hlo | hhi
            · exact le_trans (by linarith) (neg_le_abs _)
            · have hhi' : s + step < x := by
                by_contra hle; push Not at hle; exact hx_not ⟨hhi, hle⟩
              exact le_trans (by linarith) (le_abs_self _)
  have hin_int_eq : ∫ x in E_in, |x - s| ∂extMeas = ∫ x in E_in, |x - s| ∂μ := by
    rw [hext_restrict_eq hE_in_meas hE_in_sub]
  have hI_int_split : ∫ x in I_s, |x - s| ∂extMeas =
      (∫ x in E_in, |x - s| ∂extMeas) + (∫ x in M, |x - s| ∂extMeas) := by
    have hsub : E_in ⊆ I_s := Set.inter_subset_right
    rw [← setIntegral_union disjoint_sdiff_self_right hM_meas
      (hintI_ext.mono_set hsub) (hintI_ext.mono_set Set.sdiff_subset),
      Set.union_sdiff_cancel hsub]
  have hE_int_split : ∫ x in E, |x - s| ∂μ =
      (∫ x in E_in, |x - s| ∂μ) + (∫ x in E_out, |x - s| ∂μ) := by
    have hintE : IntegrableOn (fun x : ℝ ↦ |x - s|) E μ :=
      (hμ.sub (integrable_const s)).abs.integrableOn
    rw [← setIntegral_union hdisj_E hE_out_meas
      (hintE.mono_set Set.inter_subset_left) (hintE.mono_set Set.sdiff_subset), hunion_E]
  have hmain_lb : (b - a) / (N : ℝ) ^ 2 ≤ ∫ x in Set.Ioc a' b', |x - s| ∂μ := by
    have h1 : (b - a) / (N : ℝ) ^ 2 = ∫ x in I_s, |x - s| ∂extMeas := hext_win_int.symm
    have h2 : step * extMeas.real M ≤ step * μ.real E_out :=
      mul_le_mul_of_nonneg_left hM_le_out hstep_pos.le
    change (b - a) / (N : ℝ) ^ 2 ≤ ∫ x in E, |x - s| ∂μ
    linarith [h1, hI_int_split, hin_int_eq, hM_int_le, h2, hout_int_ge, hE_int_split]
  have hdiv2 : 1 / 2 * ((b - a) / (N : ℝ) ^ 2) = (b - a) / (2 * (N : ℝ) ^ 2) := by ring
  rw [herr_eq]
  linarith

/-- Continuous Lower Bound Theorem (`main.tex:942-953`): for the continuous uniform law
`continuousLowerMeasure a b N w` with $N \ge 2$, $0 < w < (b - a)/N$, and
$\varepsilon < (b - a) / (2 N^2)$, any partition `P` with
`approxError (continuousLowerMeasure a b N w) P ≤ ε` requires `(N : ℝ) / 2 < (n : ℝ)`. -/
theorem continuousLower_breakpoints_gt_half {a b ε : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    {w : ℝ} (hw : 0 < w) (hw_lt : w < (b - a) / (N : ℝ))
    (hε : ε < (b - a) / (2 * (N : ℝ) ^ 2)) {n : ℕ} (P : IntervalPartition a b n)
    (herr : approxError (continuousLowerMeasure a b N w) P ≤ ε) :
    (N : ℝ) / 2 < (n : ℝ) := by
  let μ := continuousLowerMeasure a b N w
  have : IsProbabilityMeasure μ := continuousLower_isProbabilityMeasure a b (by omega) hw
  have hμ : Integrable id μ := continuousLower_integrable a b N w
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcell_lt : ∀ k : Fin n,
      μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) < 2 / (N : ℝ) := by
    intro k
    by_contra hge
    push Not at hge
    have herr_gt := continuousLower_intervalError_gt hab hN hw hw_lt hε
      (P.left_le_leftEnd k) (P.rightEnd_le_right k) hge
    have hsup : intervalError μ (P.leftEnd k) (P.rightEnd k) ≤ approxError μ P := by
      rw [approxError_eq_max_intervalError hμ P]
      exact Finset.le_sup'
        (fun j : Fin n ↦ intervalError μ (P.leftEnd j) (P.rightEnd j)) (Finset.mem_univ k)
    linarith
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun k ↦ P.innerInterval k) := by
    intro i _ j _ hij
    have hfull := pairwiseDisjoint_fullInterval P (i := i.succ.castSucc) (j := j.succ.castSucc)
      (by
        intro heq; apply hij; ext
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_succ] at hval
        omega)
    rw [Function.onFun, P.fullInterval_succ_castSucc, P.fullInterval_succ_castSucc] at hfull
    exact hfull
  have hunion : (⋃ k : Fin n, P.innerInterval k) = Set.Ioc a b := by
    ext x
    simp only [mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨k, hk⟩; exact P.innerInterval_subset_Ioc k hk
    · rintro ⟨hxa, hxb⟩
      have hx_univ : x ∈ ⋃ j : Fin (n + 2), P.fullInterval j := by
        rw [iUnion_fullInterval]; trivial
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx_univ
      rw [P.fullInterval_def] at hj
      split_ifs at hj with hj0 hjn
      · linarith [show x ≤ a from hj]
      · exact ⟨⟨j.1 - 1, by omega⟩, hj⟩
      · linarith [show b < x from hj]
  have hsum_eq : ∑ k : Fin n, μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) = 1 := by
    have h1 : ∀ k : Fin n, Set.Ioc (P.leftEnd k) (P.rightEnd k) = P.innerInterval k :=
      fun k ↦ (P.innerInterval_def k).symm
    simp_rw [h1]
    rw [← measureReal_biUnion_finset hdisj
      (fun k _ ↦ by rw [P.innerInterval_def]; exact measurableSet_Ioc)]
    have hunion' : (⋃ k ∈ (Finset.univ : Finset (Fin n)), P.innerInterval k) = Set.Ioc a b := by
      simpa using hunion
    rw [hunion', continuousLowerMeasure_real_Ioc_eq_one hab (by omega) hw hw_lt.le]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one P.one_le⟩⟩
  have hsum_lt : (1 : ℝ) < (n : ℝ) * (2 / (N : ℝ)) := by
    calc
      (1 : ℝ) = ∑ k : Fin n, μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) := hsum_eq.symm
      _ < ∑ _ : Fin n, (2 / (N : ℝ)) := Finset.sum_lt_sum_of_nonempty hne (fun k _ ↦ hcell_lt k)
      _ = (n : ℝ) * (2 / (N : ℝ)) := by simp
  rw [mul_div_assoc', lt_div_iff₀ hN_pos, one_mul] at hsum_lt
  linarith

/-- Intended-domain non-vacuity witness for `discreteLower_breakpoints_ge`: at `a = 0`, `b = 1`,
`N = 2`, and `ε = 1 / 16 < 1 / 8`, the 2-interval partition at the support atoms satisfies
`approxError (discreteLowerMeasure 0 1 2) P ≤ 1 / 16` with `2 ≤ 2`. -/
theorem discreteLower_breakpoints_ge_nonvacuous :
    let P : IntervalPartition 0 1 2 :=
      { one_le := by decide
        breakpoints := ![0, 1 / 2, 1]
        strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
        left_eq := rfl
        right_eq := rfl }
    (0 : ℝ) < 1 ∧ (2 : ℕ) ≤ 2 ∧
      (1 / 16 : ℝ) < (1 - 0) / (2 * (2 : ℝ) ^ 2) ∧
      approxError (discreteLowerMeasure 0 1 2) P ≤ 1 / 16 ∧
      2 ≤ 2 := by
  intro P
  have : IsProbabilityMeasure (discreteLowerMeasure 0 1 2) :=
    discreteLower_isProbabilityMeasure 0 1 (by decide)
  have herr : approxError (discreteLowerMeasure 0 1 2) P ≤ 1 / 16 := by
    rw [approxError_eq_max_intervalError (discreteLower_integrable 0 1 2) P,
      Finset.sup'_le_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · intro _
      have hpr0 :
          (discreteLowerMeasure 0 1 2).real (Set.Ioc (P.leftEnd 0) (P.rightEnd 0)) = 1 / 2 := by
        rw [discreteLowerMeasure_real_eq zero_lt_one (N := 2) (by decide) _ measurableSet_Ioc]
        have hset0 :
            {k : Fin 2 | gridPt 0 1 2 k ∈ Set.Ioc (P.leftEnd 0) (P.rightEnd 0)} = {0} := by
          ext k
          fin_cases k
          · simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_singleton_iff]
            dsimp only [P]
            rw [IntervalPartition.leftEnd_def, IntervalPartition.rightEnd_def, gridPt_def]
            norm_num
          · simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_singleton_iff]
            constructor
            · rintro ⟨_, h2⟩
              dsimp only [P] at h2
              rw [IntervalPartition.rightEnd_def, gridPt_def] at h2
              norm_num at h2
            · intro h; cases h
        rw [hset0, Set.ncard_singleton]
        norm_num
      have hq := (intervalError_eq_and_le_quarter (discreteLower_integrable 0 1 2)
        (P.leftEnd_lt_rightEnd 0) (by rw [hpr0]; norm_num)).2
      have hlen : P.rightEnd 0 - P.leftEnd 0 = 1 / 2 := by
        dsimp only [P]
        rw [IntervalPartition.rightEnd_def, IntervalPartition.leftEnd_def]
        norm_num
      rw [hpr0, hlen] at hq
      linarith
    · intro _
      have hpr1 :
          (discreteLowerMeasure 0 1 2).real (Set.Ioc (P.leftEnd 1) (P.rightEnd 1)) = 1 / 2 := by
        rw [discreteLowerMeasure_real_eq zero_lt_one (N := 2) (by decide) _ measurableSet_Ioc]
        have hset1 :
            {k : Fin 2 | gridPt 0 1 2 k ∈ Set.Ioc (P.leftEnd 1) (P.rightEnd 1)} = {1} := by
          ext k
          fin_cases k
          · simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_singleton_iff]
            constructor
            · rintro ⟨h1, _⟩
              dsimp only [P] at h1
              rw [IntervalPartition.leftEnd_def, gridPt_def] at h1
              norm_num at h1
            · intro h; cases h
          · simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_singleton_iff]
            dsimp only [P]
            rw [IntervalPartition.leftEnd_def, IntervalPartition.rightEnd_def, gridPt_def]
            norm_num
        rw [hset1, Set.ncard_singleton]
        norm_num
      have hq := (intervalError_eq_and_le_quarter (discreteLower_integrable 0 1 2)
        (P.leftEnd_lt_rightEnd 1) (by rw [hpr1]; norm_num)).2
      have hlen : P.rightEnd 1 - P.leftEnd 1 = 1 / 2 := by
        dsimp only [P]
        rw [IntervalPartition.rightEnd_def, IntervalPartition.leftEnd_def]
        norm_num
      rw [hpr1, hlen] at hq
      linarith
  exact ⟨zero_lt_one, le_rfl, by norm_num, herr, le_rfl⟩

/-- Intended-domain non-vacuity witness for `continuousLower_breakpoints_gt_half`: at `a = 0`,
`b = 1`, `N = 2`, `w = 1 / 8`, and `ε = 1 / 12 < 1 / 8`, the 2-interval partition `![0, 1 / 2, 1]`
satisfies `approxError (continuousLowerMeasure 0 1 2 (1 / 8)) P ≤ 1 / 12` with `2 / 2 < 2`. -/
theorem continuousLower_breakpoints_gt_half_nonvacuous :
    let P : IntervalPartition 0 1 2 :=
      { one_le := by decide
        breakpoints := ![0, 1 / 2, 1]
        strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
        left_eq := rfl
        right_eq := rfl }
    (0 : ℝ) < 1 ∧ (2 : ℕ) ≤ 2 ∧ (0 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) < (1 - 0) / (2 : ℝ) ∧
      (1 / 12 : ℝ) < (1 - 0) / (2 * (2 : ℝ) ^ 2) ∧
      approxError (continuousLowerMeasure 0 1 2 (1 / 8)) P ≤ 1 / 12 ∧
      (2 : ℝ) / 2 < (2 : ℝ) := by
  intro P
  let μ := continuousLowerMeasure 0 1 2 (1 / 8)
  have : IsProbabilityMeasure μ :=
    continuousLower_isProbabilityMeasure 0 1 (by decide) (by norm_num)
  have hcell0 : μ.real (Set.Ioc 0 (1 / 2)) = 1 / 2 := by
    dsimp [μ]
    rw [measureReal_def, continuousLowerMeasure_def, finset_sum_measure_apply_lb,
      Fin.sum_univ_two]
    simp only [smul_apply, Measure.restrict_apply measurableSet_Ioc, smul_eq_mul, gridPt_def,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    have h0 : Set.Ioc (0 : ℝ) (1 / 2) ∩
        Set.Ioc (0 + (1 - 0) / (2 : ℕ) * (0 + 1) - 1 / 8)
          (0 + (1 - 0) / (2 : ℕ) * (0 + 1)) = Set.Ioc (3 / 8) (1 / 2) := by
      ext x; simp only [mem_inter_iff, mem_Ioc, Nat.cast_ofNat]; constructor
      · rintro ⟨⟨_, _⟩, ⟨h2a, h2b⟩⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨ha, hb⟩; exact ⟨⟨by linarith, hb⟩, ⟨by linarith, by linarith⟩⟩
    have h1 : Set.Ioc (0 : ℝ) (1 / 2) ∩
        Set.Ioc (0 + (1 - 0) / (2 : ℕ) * (1 + 1) - 1 / 8)
          (0 + (1 - 0) / (2 : ℕ) * (1 + 1)) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioc, Nat.cast_ofNat, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h1b⟩, ⟨h2a, _⟩⟩; linarith
    rw [h0, h1, Real.volume_Ioc, measure_empty, mul_zero, add_zero,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hcell1 : μ.real (Set.Ioc (1 / 2) 1) = 1 / 2 := by
    dsimp [μ]
    rw [measureReal_def, continuousLowerMeasure_def, finset_sum_measure_apply_lb,
      Fin.sum_univ_two]
    simp only [smul_apply, Measure.restrict_apply measurableSet_Ioc, smul_eq_mul, gridPt_def,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    have h0 : Set.Ioc (1 / 2 : ℝ) 1 ∩
        Set.Ioc (0 + (1 - 0) / (2 : ℕ) * (0 + 1) - 1 / 8)
          (0 + (1 - 0) / (2 : ℕ) * (0 + 1)) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioc, Nat.cast_ofNat, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1a, _⟩, ⟨_, h2b⟩⟩; linarith
    have h1 : Set.Ioc (1 / 2 : ℝ) 1 ∩
        Set.Ioc (0 + (1 - 0) / (2 : ℕ) * (1 + 1) - 1 / 8)
          (0 + (1 - 0) / (2 : ℕ) * (1 + 1)) = Set.Ioc (7 / 8) 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioc, Nat.cast_ofNat]; constructor
      · rintro ⟨⟨_, h1b⟩, ⟨h2a, _⟩⟩; exact ⟨by linarith, h1b⟩
      · rintro ⟨ha, hb⟩; exact ⟨⟨by linarith, hb⟩, ⟨by linarith, by linarith⟩⟩
    rw [h0, h1, measure_empty, mul_zero, zero_add, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have herr : approxError μ P ≤ 1 / 12 := by
    rw [approxError_eq_max_intervalError (continuousLower_integrable 0 1 2 (1 / 8)) P,
      Finset.sup'_le_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · intro _
      have heq0 : Set.Ioc (P.leftEnd 0) (P.rightEnd 0) = Set.Ioc 0 (1 / 2) := by
        dsimp only [P]
        rw [IntervalPartition.leftEnd_def, IntervalPartition.rightEnd_def]
        norm_num
      have hpos0 : 0 < μ.real (Set.Ioc (P.leftEnd 0) (P.rightEnd 0)) := by
        rw [heq0, hcell0]; norm_num
      have hq := (intervalError_eq_and_le_quarter (continuousLower_integrable 0 1 2 (1 / 8))
        (P.leftEnd_lt_rightEnd 0) hpos0).2
      have hlen : P.rightEnd 0 - P.leftEnd 0 = 1 / 2 := by
        dsimp only [P]
        rw [IntervalPartition.rightEnd_def, IntervalPartition.leftEnd_def]
        norm_num
      rw [heq0, hcell0, hlen] at hq
      linarith
    · intro _
      have heq1 : Set.Ioc (P.leftEnd 1) (P.rightEnd 1) = Set.Ioc (1 / 2) 1 := by
        dsimp only [P]
        rw [IntervalPartition.leftEnd_def, IntervalPartition.rightEnd_def]
        norm_num
      have hpos1 : 0 < μ.real (Set.Ioc (P.leftEnd 1) (P.rightEnd 1)) := by
        rw [heq1, hcell1]; norm_num
      have hq := (intervalError_eq_and_le_quarter (continuousLower_integrable 0 1 2 (1 / 8))
        (P.leftEnd_lt_rightEnd 1) hpos1).2
      have hlen : P.rightEnd 1 - P.leftEnd 1 = 1 / 2 := by
        dsimp only [P]
        rw [IntervalPartition.rightEnd_def, IntervalPartition.leftEnd_def]
        norm_num
      rw [heq1, hcell1, hlen] at hq
      linarith
  exact ⟨zero_lt_one, le_rfl, by norm_num, by norm_num, by norm_num, herr, by norm_num⟩

end ContinuousLower

end Papers.arxiv_2309_10666
