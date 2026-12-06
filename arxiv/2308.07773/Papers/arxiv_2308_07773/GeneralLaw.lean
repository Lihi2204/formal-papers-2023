module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex E. Kossovsky, Wayne M. Lawton, "A
   Mathematical Analysis of Benford's Law and its Generalization", arXiv:2308.07773 (v1),
   https://arxiv.org/abs/2308.07773. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Benford.Basic
public import PaperLib.Probability.Distributions.Benford.FirstDigit
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The General Law of Relative Quantities
Formalization of Sections 1–2 of Kossovsky and Lawton (`arXiv:2308.07773v1`) under standard Lean
axioms on `Real.mantissa`, `benfordMeasure`, and `benfordDigitProb`. Appendix 1 (Kossovsky's
partition and George Andrews' limit theorem) is formalized in `KossovskyPartition.lean`.
## Source correspondence (`Benf_11_Aug.tex`, arXiv:2308.07773v1)
- Sections 1--2, Equations (1)--(9) (lines 212--274): `variabilityRatio`,
  `sortedSeq`, `truncCount`, `truncatedSeq`, `truncatedVariabilityRatio`,
  `MeetsVariabilityThreshold`, `mantissaBin`, `sigmaFD`, `rankFD`, `rankFreq`, `glorqProb`,
  `glorqSSD`.
- Definition 1, Lemmas 1--2, Remark 1, Equations (10)--(14) (lines 279--338): `IsFDFlat`,
  `mul_glorqSSD_of_isFDFlat`, `glorqS`, `abs_mul_sum_glorqProb_sq_sub_glorqS_le`,
  `counterexample_limD2_paper_bound`, `mul_glorqSSD_le_of_dvd`.
-/
public section
namespace Papers.arxiv_2308_07773
open MeasureTheory Filter Topology Finset ProbabilityTheory Real
open PaperLib.Real PaperLib.ProbabilityTheory
open scoped BigOperators
/-! ### Section 1: Variability Ratio and Compliance Threshold -/
/-- The max-to-min variability ratio $\max(T) / \min(T)$ on a nonempty finite set $T$. -/
noncomputable def variabilityRatio (s : Finset ℝ) (hs : s.Nonempty) : ℝ := s.max' hs / s.min' hs
theorem variabilityRatio_def (s : Finset ℝ) (hs : s.Nonempty) :
    variabilityRatio s hs = s.max' hs / s.min' hs := by rfl
/-- For a nonempty finite set of positive reals, `variabilityRatio` is strictly positive. -/
theorem variabilityRatio_pos {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ x ∈ s, 0 < x) :
    0 < variabilityRatio s hs := div_pos (hpos _ (s.max'_mem hs)) (hpos _ (s.min'_mem hs))
/-- For a nonempty finite set of positive reals, `1 ≤ variabilityRatio s hs`. -/
theorem one_le_variabilityRatio {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ x ∈ s, 0 < x) : 1 ≤
    variabilityRatio s hs := (one_le_div (hpos _ (s.min'_mem hs))).mpr (s.min'_le _ (s.max'_mem hs))
/-- Scale invariance of `variabilityRatio` under multiplication by a positive constant $c > 0$. -/
theorem variabilityRatio_image_const_mul {s : Finset ℝ} (hs : s.Nonempty) {c : ℝ} (hc : 0 < c) :
    variabilityRatio (s.image (c * ·)) (hs.image _) = variabilityRatio s hs := by
  have hmax : (s.image (c * ·)).max' (hs.image _) = c * s.max' hs := le_antisymm
    (max'_le _ _ _ fun y hy ↦ by
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (s.le_max' x hx) hc.le)
    (le_max' _ _ (mem_image_of_mem _ (s.max'_mem hs)))
  have hmin : (s.image (c * ·)).min' (hs.image _) = c * s.min' hs := le_antisymm
    (min'_le _ _ (mem_image_of_mem _ (s.min'_mem hs))) (le_min' _ _ _ fun y hy ↦ by
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (s.min'_le x hx) hc.le)
  rw [variabilityRatio_def, variabilityRatio_def, hmax, hmin, mul_div_mul_left _ _ hc.ne']
/-- The nondecreasing rearrangement of a finite real sequence `s : Fin n → ℝ`. -/
noncomputable def sortedSeq {n : ℕ} (s : Fin n → ℝ) : Fin n → ℝ := s ∘ Tuple.sort s
theorem sortedSeq_def {n : ℕ} (s : Fin n → ℝ) : sortedSeq s = s ∘ Tuple.sort s := by rfl
/-- The sorted sequence `sortedSeq s` is monotone (nondecreasing). -/
theorem monotone_sortedSeq {n : ℕ} (s : Fin n → ℝ) : Monotone (sortedSeq s) :=
  Tuple.monotone_sort s
/-- Sorting a permuted finite sequence yields the same sorted sequence. -/
theorem sortedSeq_comp_perm {n : ℕ} (s : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sortedSeq (s ∘ σ) = sortedSeq s :=
  Tuple.comp_perm_comp_sort_eq_comp_sort
private lemma sortedSeq_const_mul {n : ℕ} (s : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    sortedSeq (fun j ↦ c * s j) = fun i ↦ c * sortedSeq s i := by
  have hmono : Monotone ((fun j ↦ c * s j) ∘ Tuple.sort s) := fun _ _ hij ↦
    mul_le_mul_of_nonneg_left (monotone_sortedSeq s hij) hc
  exact Tuple.unique_monotone (Tuple.monotone_sort (fun j ↦ c * s j)) hmono
/-- Number $\lfloor \delta n \rfloor$ of terms discarded from each end in $T_\delta(s)$. -/
noncomputable def truncCount (δ : ℝ) (n : ℕ) : ℕ := ⌊δ * (n : ℝ)⌋₊
theorem truncCount_def (δ : ℝ) (n : ℕ) : truncCount δ n = ⌊δ * (n : ℝ)⌋₊ := by rfl
/-- The $\delta$-truncated sequence $T_\delta(s)$ obtained by discarding the $\lfloor \delta n
\rfloor$ smallest and $\lfloor \delta n \rfloor$ largest terms of $s$. -/
noncomputable def truncatedSeq {n : ℕ} (δ : ℝ) (s : Fin n → ℝ) :
    Fin (n - 2 * truncCount δ n) → ℝ :=
  fun i ↦ sortedSeq s ⟨truncCount δ n + i.1, by omega⟩
theorem truncatedSeq_def {n : ℕ} (δ : ℝ) (s : Fin n → ℝ) :
    truncatedSeq δ s = fun i ↦ sortedSeq s ⟨truncCount δ n + i.1, by omega⟩ := by rfl
/-- The $\delta$-truncated sequence `truncatedSeq δ s` is monotone (nondecreasing). -/
theorem monotone_truncatedSeq {n : ℕ} (δ : ℝ) (s : Fin n → ℝ) :
    Monotone (truncatedSeq δ s) := fun _ _ hij ↦
  monotone_sortedSeq s (Nat.add_le_add_left hij _)
/-- The $\delta$-truncated variability ratio $R_\delta(s) = \max(T_\delta(s)) / \min(T_\delta(s))$
on a finite sequence $s$ when $2 \lfloor \delta n \rfloor < n$. -/
noncomputable def truncatedVariabilityRatio {n : ℕ} (δ : ℝ) (s : Fin n → ℝ) : ℝ :=
  if h : 2 * truncCount δ n < n then
    sortedSeq s ⟨n - 1 - truncCount δ n, by omega⟩ / sortedSeq s ⟨truncCount δ n, by omega⟩
  else 0
theorem truncatedVariabilityRatio_def {n : ℕ} (δ : ℝ) (s : Fin n → ℝ) :
    truncatedVariabilityRatio δ s =
      if h : 2 * truncCount δ n < n then
        sortedSeq s ⟨n - 1 - truncCount δ n, by omega⟩ / sortedSeq s ⟨truncCount δ n, by omega⟩
      else 0 := by rfl
/-- When $2 \lfloor \delta n \rfloor < n$, `truncatedVariabilityRatio δ s` equals
`variabilityRatio` on the image Finset of `truncatedSeq δ s`. -/
theorem truncatedVariabilityRatio_eq_variabilityRatio {n : ℕ} {δ : ℝ} {s : Fin n → ℝ}
    (h : 2 * truncCount δ n < n) :
    truncatedVariabilityRatio δ s =
      variabilityRatio (univ.image (truncatedSeq δ s))
        (Finset.image_nonempty.mpr ⟨⟨0, by omega⟩, mem_univ _⟩) := by
  rw [truncatedVariabilityRatio_def, dite_eq_left h, variabilityRatio_def]
  set k := truncCount δ n
  set m := n - 2 * k
  have hm : 0 < m := by omega
  let i₀ : Fin m := ⟨0, hm⟩
  let i₁ : Fin m := ⟨m - 1, by omega⟩
  have hne : (univ.image (truncatedSeq δ s)).Nonempty :=
    ⟨truncatedSeq δ s i₀, mem_image_of_mem _ (mem_univ _)⟩
  have hmax : (univ.image (truncatedSeq δ s)).max' hne =
      sortedSeq s ⟨n - 1 - k, by omega⟩ := by
    have htop : truncatedSeq δ s i₁ = sortedSeq s ⟨n - 1 - k, by omega⟩ := by
      simp only [truncatedSeq_def]
      congr 1; ext; dsimp [i₁, m]; omega
    rw [← htop]
    refine le_antisymm (max'_le _ _ _ fun y hy ↦ ?_)
      (le_max' _ _ (mem_image_of_mem _ (mem_univ i₁)))
    rcases mem_image.mp hy with ⟨i, _, rfl⟩
    exact monotone_truncatedSeq δ s (show i.1 ≤ i₁.1 by dsimp [i₁]; omega)
  have hmin : (univ.image (truncatedSeq δ s)).min' hne =
      sortedSeq s ⟨k, by omega⟩ := by
    have hbot : truncatedSeq δ s i₀ = sortedSeq s ⟨k, by omega⟩ := by
      simp only [truncatedSeq_def]
      congr 1
    rw [← hbot]
    refine le_antisymm (min'_le _ _ (mem_image_of_mem _ (mem_univ i₀)))
      (le_min' _ _ _ fun y hy ↦ ?_)
    rcases mem_image.mp hy with ⟨i, _, rfl⟩
    exact monotone_truncatedSeq δ s (Nat.zero_le i.1)
  rw [hmax, hmin]
/-- For a positive sequence $s$ with $2 \lfloor \delta n \rfloor < n$, $R_\delta(s) > 0$. -/
theorem truncatedVariabilityRatio_pos {n : ℕ} {δ : ℝ} {s : Fin n → ℝ}
    (h : 2 * truncCount δ n < n) (hs : ∀ j, 0 < s j) :
    0 < truncatedVariabilityRatio δ s := by
  simp only [truncatedVariabilityRatio_def, h, ↓reduceDIte]
  exact div_pos (hs _) (hs _)
/-- For a positive sequence $s$ with $2 \lfloor \delta n \rfloor < n$, $1 \le R_\delta(s)$. -/
theorem one_le_truncatedVariabilityRatio {n : ℕ} {δ : ℝ} {s : Fin n → ℝ}
    (h : 2 * truncCount δ n < n) (hs : ∀ j, 0 < s j) :
    1 ≤ truncatedVariabilityRatio δ s := by
  simp only [truncatedVariabilityRatio_def, h, ↓reduceDIte]
  exact (one_le_div (hs _)).mpr
    (monotone_sortedSeq s (show truncCount δ n ≤ n - 1 - truncCount δ n by omega))
/-- Permutation invariance of the $\delta$-truncated variability ratio $R_\delta(s)$. -/
theorem truncatedVariabilityRatio_comp_perm {n : ℕ} (δ : ℝ) (s : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    truncatedVariabilityRatio δ (s ∘ σ) = truncatedVariabilityRatio δ s := by
  simp only [truncatedVariabilityRatio_def, sortedSeq_comp_perm]
/-- Scale invariance of $R_\delta(s)$ under multiplication by a positive constant $c > 0$. -/
theorem truncatedVariabilityRatio_const_mul {n : ℕ} (δ : ℝ) (s : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    truncatedVariabilityRatio δ (fun j ↦ c * s j) = truncatedVariabilityRatio δ s := by
  simp only [truncatedVariabilityRatio_def, sortedSeq_const_mul s hc.le]
  split_ifs
  · exact mul_div_mul_left _ _ hc.ne'
  · rfl
/-- Monotonicity of $R_\delta(s)$ in the truncation fraction $\delta$: heavier truncation yields
a smaller variability ratio on positive sequences. -/
theorem truncatedVariabilityRatio_antitone {n : ℕ} {δ₁ δ₂ : ℝ} {s : Fin n → ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) (h2 : 2 * truncCount δ₂ n < n) (hs : ∀ j, 0 < s j) :
    truncatedVariabilityRatio δ₂ s ≤ truncatedVariabilityRatio δ₁ s := by
  have hk : truncCount δ₁ n ≤ truncCount δ₂ n :=
    (Nat.le_floor_iff (mul_nonneg (hδ₁.trans hδ) (Nat.cast_nonneg n))).mpr
      ((Nat.floor_le (mul_nonneg hδ₁ (Nat.cast_nonneg n))).trans
        (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n)))
  have h1 : 2 * truncCount δ₁ n < n := by omega
  simp only [truncatedVariabilityRatio_def, h1, h2, ↓reduceDIte]
  refine div_le_div₀ (hs _).le
    (monotone_sortedSeq s (show n - 1 - truncCount δ₂ n ≤ n - 1 - truncCount δ₁ n by omega))
    (hs _)
    (monotone_sortedSeq s (show truncCount δ₁ n ≤ truncCount δ₂ n from hk))
/-- Kossovsky's logarithmic variability threshold $\log_F R \ge 3$ for strong GLORQ compliance. -/
def MeetsVariabilityThreshold (F R : ℝ) : Prop := 3 ≤ logb F R
theorem meetsVariabilityThreshold_def (F R : ℝ) :
    MeetsVariabilityThreshold F R = (3 ≤ logb F R) := by
  rfl
@[simp, grind =]
theorem meetsVariabilityThreshold_iff (F R : ℝ) : MeetsVariabilityThreshold F R ↔ 3 ≤ logb F R := by
  rfl
/-- For $F > 1$ and $R > 0$, `MeetsVariabilityThreshold F R` is equivalent to $F^3 \le R$. -/
theorem meetsVariabilityThreshold_iff_pow_le {F R : ℝ} (hF : 1 < F) (hR : 0 < R) :
    MeetsVariabilityThreshold F R ↔ F ^ (3 : ℕ) ≤ R := by
  rw [meetsVariabilityThreshold_iff, le_logb_iff_rpow_le hF hR,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
/-! ### Section 2: Kossovsky's Generalized Partition and Rank Function -/
private noncomputable def gNode (F : ℝ) (D k : ℕ) : ℝ := 1 + (k : ℝ) * (F - 1) / (D : ℝ)
private lemma gNode_zero (F : ℝ) (D : ℕ) : gNode F D 0 = 1 := by simp [gNode]
private lemma gNode_self {F : ℝ} {D : ℕ} (hD : 1 ≤ D) : gNode F D D = F := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold gNode; rw [mul_div_cancel_left₀ _ hD0]; ring
private lemma gNode_sub_one {F : ℝ} {D d : ℕ} (hd : 1 ≤ d) : gNode F D (d - 1) = 1 + ((d :
    ℝ) - 1) * (F - 1) / (D : ℝ) := by simp [gNode, Nat.cast_sub hd]
private lemma gNode_sub_pred (F : ℝ) (D d : ℕ) (hd : 1 ≤ d) : gNode F D d - gNode F D (d
    - 1) = (F - 1) / (D : ℝ) := by rw [gNode_sub_one hd, gNode]; ring
private lemma one_le_gNode {F : ℝ} (hF : 1 ≤ F) (D k : ℕ) : 1 ≤ gNode F D k := by
  unfold gNode
  linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hF)) (Nat.cast_nonneg D)]
private lemma gNode_pos {F : ℝ} (hF : 1 ≤ F) (D k : ℕ) : 0 < gNode F D k := zero_lt_one.trans_le
    (one_le_gNode hF D k)
private lemma gNode_strictMono {F : ℝ} {D : ℕ} (hF : 1 < F) (hD : 1 ≤ D) :
    StrictMono (gNode F D) := fun _ _ hij ↦ by
  unfold gNode; have := Nat.cast_pos (α := ℝ).mpr hD; have := sub_pos.mpr hF; gcongr
private lemma gNode_le_base {F : ℝ} {D k : ℕ} (hF : 1 < F) (hD : 1 ≤ D) (hk : k ≤ D) : gNode F D k ≤
    F := ((gNode_strictMono hF hD).monotone hk).trans_eq (gNode_self hD)
/-- The $d$-th fundamental mantissa subinterval $[1 + (d - 1)(F - 1)/D,\, 1 + d(F - 1)/D)$. -/
noncomputable def mantissaBin (F : ℝ) (D d : ℕ) : Set ℝ := Set.Ico (1 + ((d : ℝ) - 1) * (F - 1) / (D
    : ℝ)) (1 + (d : ℝ) * (F - 1) / (D : ℝ))
theorem mantissaBin_def (F : ℝ) (D d : ℕ) : mantissaBin F D d = Set.Ico (1 + ((d : ℝ) - 1) * (F - 1)
    / (D : ℝ)) (1 + (d : ℝ) * (F - 1) / (D : ℝ)) := by rfl
private lemma mantissaBin_eq_gNode {F : ℝ} {D d : ℕ} (hd : 1 ≤ d) : mantissaBin F D d = Set.Ico
    (gNode F D (d - 1)) (gNode F D d) := by rw [mantissaBin_def, gNode_sub_one hd, gNode]
/-- For $F > 1$ and $d \in \{1, \dots, D\}$, `mantissaBin F D d ⊆ Set.Ico 1 F`. -/
theorem mantissaBin_subset_Ico {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : d ∈ Icc 1 D) : mantissaBin F D d
    ⊆ Set.Ico 1 F := by
  rw [mem_Icc] at hd; rw [mantissaBin_eq_gNode hd.1]
  exact fun _ hu ↦ ⟨(one_le_gNode hF.le D (d - 1)).trans hu.1,
    hu.2.trans_le (gNode_le_base hF (hd.1.trans hd.2) hd.2)⟩
/-- Kossovsky's generalized partition set $\Sigma_{F,D}(d)$ of $(0, \infty)$. -/
noncomputable def sigmaFD (F : ℝ) (D d : ℕ) : Set ℝ :=
  if 1 ≤ d ∧ d ≤ D then ⋃ j : ℤ, (fun u : ℝ ↦ u * F ^ j) '' mantissaBin F D d else ∅
theorem sigmaFD_def (F : ℝ) (D d : ℕ) :
    sigmaFD F D d = if 1 ≤ d ∧ d ≤ D then ⋃ j : ℤ, (fun u : ℝ ↦ u * F ^ j) '' mantissaBin F D d else
      ∅ := by rfl
/-- For $F > 1$, $x > 0$, and $d \in \{1, \dots, D\}$, $x \in \Sigma_{F,D}(d)$ via `mantissa`. -/
theorem mem_sigmaFD_iff_mantissa {F x : ℝ} {D d : ℕ} (hF : 1 < F) (hx : 0 < x) (hd : d ∈ Icc 1 D) :
    x ∈ sigmaFD F D d ↔ mantissa F x ∈ mantissaBin F D d := by
  have hd' := mem_Icc.mp hd
  simp only [sigmaFD_def, hd'.1, hd'.2, and_self, ↓reduceIte, Set.mem_iUnion, Set.mem_image]
  refine ⟨fun ⟨j, u, hu, hxu⟩ ↦ ?_, fun hm ↦ ⟨⌊logb F x⌋, mantissa F x, hm,
    mantissa_mul_zpow_floor_logb hF hx⟩⟩
  rwa [← hxu, mantissa_mul_zpow hF, mantissa_of_mem_Ico hF (mantissaBin_subset_Ico hF hd hu)]
/-- Kossovsky's rank function $R_{F,D} : \mathbb{R} \to \mathbb{N}$ on $(0, \infty)$. -/
noncomputable def rankFD (F : ℝ) (D : ℕ) (x : ℝ) : ℕ := if 1 < F ∧ 1 ≤ D ∧ 0 < x then ⌊(mantissa F x
    - 1) / (F - 1) * (D : ℝ)⌋.toNat + 1 else 0
theorem rankFD_def (F : ℝ) (D : ℕ) (x : ℝ) : rankFD F D x = if 1 < F ∧ 1 ≤ D ∧ 0 < x then ⌊(mantissa
    F x - 1) / (F - 1) * (D : ℝ)⌋.toNat + 1 else 0 := by rfl
private lemma mantissa_bounds {F : ℝ} (hF : 1 < F) {D : ℕ} (hD : 1 ≤ D) (x : ℝ) : 0 ≤ (mantissa F x
    - 1) / (F - 1) * (D : ℝ) ∧ (mantissa F x - 1) / (F - 1) * (D : ℝ) < (D : ℝ) := by
  have hD0 : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hlt : (mantissa F x - 1) / (F - 1) < 1 :=
    (div_lt_one (sub_pos.mpr hF)).mpr (by linarith [mantissa_lt_base hF x])
  exact ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr (one_le_mantissa hF.le x)) (sub_pos.mpr hF).le)
    hD0.le, by simpa using mul_lt_mul_of_pos_right hlt hD0⟩
/-- For $F > 1$, $D \ge 1$, and $x > 0$, `rankFD F D x ∈ Finset.Icc 1 D`. -/
theorem rankFD_mem_Icc {F x : ℝ} {D : ℕ} (hF : 1 < F) (hD : 1 ≤ D) (hx : 0 < x) : rankFD F D x ∈ Icc
    1 D := by
  simp only [rankFD_def, hF, hD, hx, and_self, ↓reduceIte, mem_Icc]
  have hb := mantissa_bounds hF hD x
  have := Int.floor_nonneg.mpr hb.1; have := Int.floor_lt.mpr hb.2; omega
private lemma mem_mantissaBin_iff {F u : ℝ} {D d : ℕ} (hF : 1 < F) (hD : 1 ≤ D) : u ∈ mantissaBin F
    D d ↔ ⌊(u - 1) / (F - 1) * (D : ℝ)⌋ = (d : ℤ) - 1 := by
  have hF1 : 0 < F - 1 := sub_pos.mpr hF; have hD0 : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [mantissaBin_def, Set.mem_Ico, Int.floor_eq_iff]; push_cast
  rw [sub_add_cancel, ← le_sub_iff_add_le', div_le_iff₀ hD0, ← le_div_iff₀ hF1, div_mul_eq_mul_div,
    ← sub_lt_iff_lt_add', lt_div_iff₀ hD0, ← div_lt_iff₀ hF1]
/-- For $F > 1$, $D \ge 1$, and $x > 0$, `rankFD F D x = d` iff `x ∈ sigmaFD F D d`. -/
theorem rankFD_eq_iff_mem_sigmaFD {F x : ℝ} {D d : ℕ} (hF : 1 < F) (hD : 1 ≤ D) (hx : 0 < x) :
    rankFD F D x = d ↔ x ∈ sigmaFD F D d := by
  have hy0 := Int.floor_nonneg.mpr (mantissa_bounds hF hD x).1; refine ⟨?_, fun hxmem ↦ ?_⟩
  · rintro rfl
    rw [mem_sigmaFD_iff_mantissa hF hx (rankFD_mem_Icc hF hD hx), mem_mantissaBin_iff hF hD]
    simp only [rankFD_def, hF, hD, hx, and_self, ↓reduceIte]; omega
  · by_cases hd : d ∈ Icc 1 D
    · rw [mem_sigmaFD_iff_mantissa hF hx hd, mem_mantissaBin_iff hF hD] at hxmem
      simp only [rankFD_def, hF, hD, hx, and_self, ↓reduceIte]; omega
    · rw [mem_Icc] at hd; simp only [sigmaFD_def, hd, ↓reduceIte, Set.mem_empty_iff_false] at hxmem
/-- Every $x > 0$ belongs to $\Sigma_{F,D}(R_{F,D}(x))$ for $F > 1$ and $D \ge 1$. -/
theorem mem_sigmaFD_rankFD {F x : ℝ} {D : ℕ} (hF : 1 < F) (hD : 1 ≤ D) (hx : 0 < x) : x ∈ sigmaFD F
    D (rankFD F D x) := (rankFD_eq_iff_mem_sigmaFD hF hD hx).mp rfl
/-- The sets $\Sigma_{F,D}(d)$ for $d \in \{1, \dots, D\}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_sigmaFD (F : ℝ) (D : ℕ) : Set.PairwiseDisjoint (↑(Icc 1 D) : Set ℕ)
    (sigmaFD F D) := by
  intro d₁ hd₁ d₂ _ hne; rw [Function.onFun, Set.disjoint_iff]; rintro x ⟨hx₁, hx₂⟩
  have hd₁' := mem_Icc.mp hd₁; have hD : 1 ≤ D := hd₁'.1.trans hd₁'.2
  by_cases hF : 1 < F
  · have hx₁_orig := hx₁
    simp only [sigmaFD_def, hd₁'.1, hd₁'.2, and_self, ↓reduceIte, Set.mem_iUnion, Set.mem_image]
      at hx₁
    rcases hx₁ with ⟨j, u, hu, rfl⟩
    have hx0 := mul_pos (zero_lt_one.trans_le (mantissaBin_subset_Ico hF hd₁ hu).1) (zpow_pos
      (zero_lt_one.trans hF) j)
    exact hne (((rankFD_eq_iff_mem_sigmaFD hF hD hx0).mpr hx₁_orig).symm.trans
      ((rankFD_eq_iff_mem_sigmaFD hF hD hx0).mpr hx₂))
  · push Not at hF
    simp only [sigmaFD_def, hd₁'.1, hd₁'.2, and_self, ↓reduceIte, Set.mem_iUnion, Set.mem_image]
      at hx₁
    rcases hx₁ with ⟨_, u, hu, _⟩; rw [mantissaBin_eq_gNode hd₁'.1, Set.mem_Ico] at hu
    have := gNode_sub_pred F D d₁ hd₁'.1
    have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hF) (Nat.cast_nonneg (α := ℝ) D)
    linarith
/-- For $F > 1$ and $D \ge 1$, the union $\bigcup_{d=1}^D \Sigma_{F,D}(d)$ equals $(0, \infty)$. -/
theorem biUnion_sigmaFD_eq_Ioi {F : ℝ} {D : ℕ} (hF : 1 < F) (hD : 1 ≤ D) : (⋃ d ∈ Icc 1 D, sigmaFD F
    D d) = Set.Ioi 0 := by
  ext x; simp only [Set.mem_iUnion, Set.mem_Ioi]
  refine ⟨fun ⟨d, hd, hx⟩ ↦ ?_, fun hx ↦
    ⟨rankFD F D x, rankFD_mem_Icc hF hD hx, mem_sigmaFD_rankFD hF hD hx⟩⟩; have hd' := mem_Icc.mp hd
  simp only [sigmaFD_def, hd'.1, hd'.2, and_self, ↓reduceIte, Set.mem_iUnion, Set.mem_image] at hx
  rcases hx with ⟨j, u, hu, rfl⟩
  exact mul_pos (zero_lt_one.trans_le (mantissaBin_subset_Ico hF hd hu).1) (zpow_pos
    (zero_lt_one.trans hF) j)
/-- Measurability of `rankFD F D` for every real $F$ and natural $D$. -/
@[fun_prop]
theorem measurable_rankFD (F : ℝ) (D : ℕ) : Measurable (rankFD F D) := by
  by_cases h : 1 < F ∧ 1 ≤ D
  · rw [show rankFD F D = (Set.Ioi (0 : ℝ)).indicator ((fun k : ℤ ↦ k.toNat + 1) ∘ Int.floor ∘
        fun x ↦ (mantissa F x - 1) / (F - 1) * (D : ℝ)) from funext fun x ↦ by
      by_cases hx : 0 < x <;> simp [rankFD_def, h.1, h.2, hx]]
    exact Measurable.indicator (Measurable.of_discrete.comp (Int.measurable_floor.comp
      (((measurable_mantissa F).sub_const 1).div_const (F - 1) |>.mul_const (D : ℝ))))
      measurableSet_Ioi
  · rw [show rankFD F D = fun _ ↦ 0 from funext fun x ↦ by
      rw [rankFD_def]; split_ifs with h' <;> [exact False.elim (h ⟨h'.1, h'.2.1⟩); rfl]]
    exact measurable_const
/-- At $F = D + 1$, `rankFD ((D : ℝ) + 1) D x` is the base-$(D + 1)$ first digit of $x > 0$. -/
theorem rankFD_add_one_eq_floor_mantissa {D : ℕ} {x : ℝ} (hD : 1 ≤ D) (hx : 0 < x) : rankFD ((D : ℝ)
    + 1) D x = ⌊mantissa ((D : ℝ) + 1) x⌋.toNat := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD; have hF : 1 < (D : ℝ) + 1 := by linarith
  simp only [rankFD_def, hF, hD, hx, and_self, ↓reduceIte, add_sub_cancel_right, div_mul_cancel₀ _
    hDpos.ne']
  rw [show mantissa ((D : ℝ) + 1) x - 1 =
    mantissa ((D : ℝ) + 1) x - ((1 : ℤ) : ℝ) by simp, Int.floor_sub_intCast]
  have : 1 ≤ ⌊mantissa ((D : ℝ) + 1) x⌋ :=
    Int.le_floor.mpr (by simpa using one_le_mantissa hF.le x); omega
/-! ### Section 2: Rank Frequencies, GLORQ Distribution, and Sum of Squares Deviation -/
/-- Empirical rank frequency $\mathrm{Freq}(R_{F,D}(s) = d)$ on a finite sequence $s$. -/
noncomputable def rankFreq {n : ℕ} (F : ℝ) (D : ℕ) (s : Fin n → ℝ) (d : ℕ) : ℝ :=
  ((univ.filter fun j : Fin n ↦ rankFD F D (s j) = d).card : ℝ) / (n : ℝ)
theorem rankFreq_def {n : ℕ} (F : ℝ) (D : ℕ) (s : Fin n → ℝ) (d : ℕ) : rankFreq F D s d =
    ((univ.filter fun j : Fin n ↦ rankFD F D (s j) = d).card : ℝ) / (n : ℝ) := by rfl
/-- Nonnegativity of `rankFreq`. -/
theorem rankFreq_nonneg {n : ℕ} (F : ℝ) (D : ℕ) (s : Fin n → ℝ) (d : ℕ) : 0 ≤ rankFreq F D s d :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Upper bound `rankFreq F D s d ≤ 1`. -/
theorem rankFreq_le_one {n : ℕ} (F : ℝ) (D : ℕ) (s : Fin n → ℝ) (d : ℕ) : rankFreq F D s d ≤ 1 := by
  rw [rankFreq_def]; rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
      (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n))
/-- For $F > 1$, $D \ge 1$, $n > 0$, and positive $s$, the rank frequencies sum to $1$. -/
theorem sum_rankFreq_Icc {n : ℕ} {F : ℝ} {D : ℕ} {s : Fin n → ℝ} (hF : 1 < F) (hD : 1 ≤ D) (hn : 0 <
    n) (hs : ∀ j, 0 < s j) : ∑ d ∈ Icc 1 D, rankFreq F D s d = 1 := by
  simp_rw [rankFreq_def, ← sum_div, ← Nat.cast_sum]
  rw [← card_biUnion (fun _ _ _ _ hne ↦ disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)),
    show (Icc 1 D).biUnion (fun d ↦ univ.filter fun j : Fin n ↦ rankFD F D (s j) = d) = univ by
      ext j; simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨rankFD F D (s j), rankFD_mem_Icc hF hD (hs j), rfl⟩,
    card_univ, Fintype.card_fin, div_self (Nat.cast_ne_zero.mpr hn.ne')]
/-- The GLORQ theoretical rank probability $L_{F,D}(d)$. -/
noncomputable def glorqProb (F : ℝ) (D d : ℕ) : ℝ := logb F ((1 + (d : ℝ) * (F - 1) / (D : ℝ)) / (1
    + ((d : ℝ) - 1) * (F - 1) / (D : ℝ)))
theorem glorqProb_def (F : ℝ) (D d : ℕ) : glorqProb F D d = logb F ((1 + (d : ℝ) * (F - 1) / (D :
    ℝ)) / (1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ))) := by rfl
private lemma glorqProb_eq_logb_div {F : ℝ} {D d : ℕ} (hd : 1 ≤ d) : glorqProb F D d = logb F (gNode
    F D d / gNode F D (d - 1)) := by rw [glorqProb_def, gNode_sub_one hd, gNode]
private lemma glorqProb_eq_sub_logb {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : 1 ≤ d) : glorqProb F D d =
    logb F (gNode F D d) - logb F (gNode F D (d - 1)) := by
  rw [glorqProb_eq_logb_div hd, logb_div (gNode_pos hF.le D d).ne' (gNode_pos hF.le D (d - 1)).ne']
/-- Strict positivity $L_{F,D}(d) > 0$ for $F > 1$ and $d \in \{1, \dots, D\}$. -/
theorem glorqProb_pos {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : d ∈ Icc 1 D) : 0 < glorqProb F D d := by
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1; rw [glorqProb_eq_logb_div hd1]
  exact logb_pos hF ((one_lt_div (gNode_pos hF.le D (d - 1))).mpr (gNode_strictMono hF (hd1.trans
    (mem_Icc.mp hd).2) (by omega : d - 1 < d)))
private lemma sum_Icc_sub_pred (f : ℕ → ℝ) (D : ℕ) : ∑ d ∈ Icc 1 D, (f d - f (d - 1)) = f D - f 0 :=
  by induction D with
  | zero => simp
  | succ D ih => rw [sum_Icc_succ_top (Nat.le_add_left 1 D), ih, Nat.add_sub_cancel]; ring
private lemma sum_Icc_pred_sub (f : ℕ → ℝ) (D : ℕ) : ∑ d ∈ Icc 1 D, (f (d - 1) - f d) = f 0 - f D :=
  by simpa [sum_neg_distrib] using congrArg Neg.neg (sum_Icc_sub_pred f D)
/-- The GLORQ probabilities $L_{F,D}(d)$ sum to $1$ over $d \in \{1, \dots, D\}$. -/
theorem sum_glorqProb_Icc {F : ℝ} {D : ℕ} (hF : 1 < F) (hD : 1 ≤ D) : ∑ d ∈ Icc 1 D, glorqProb F D d
    = 1 := by
  rw [sum_congr rfl fun d hd ↦ glorqProb_eq_sub_logb hF (mem_Icc.mp hd).1, sum_Icc_sub_pred (fun k ↦
    logb F (gNode F D k)) D, gNode_self hD, gNode_zero, logb_self_eq_one hF, logb_one, sub_zero]
/-- At $F = D + 1$, `glorqProb ((D : ℝ) + 1) D d` equals `benfordDigitProb ((D : ℝ) + 1) d`. -/
theorem glorqProb_add_one_eq_benfordDigitProb {D d : ℕ} (hD : 1 ≤ D) (hd : d ∈ Icc 1 D) : glorqProb
    ((D : ℝ) + 1) D d = benfordDigitProb ((D : ℝ) + 1) d := by
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1; have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [glorqProb_def, benfordDigitProb_eq_logb_div (by omega)]
  congr 1; rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hD0, mul_div_cancel_right₀ _ hD0]; ring
/-- `benfordMeasure F` assigns mass `glorqProb F D d` to `mantissaBin F D d`. -/
theorem benfordMeasure_real_mantissaBin_eq_glorqProb {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : d ∈ Icc 1
    D) : (benfordMeasure F).real (mantissaBin F D d) = glorqProb F D d := by
  have hd1 := (mem_Icc.mp hd).1; have hdD := (mem_Icc.mp hd).2; have hD := hd1.trans hdD
  rw [mantissaBin_eq_gNode hd1, glorqProb_eq_sub_logb hF hd1]
  have ha1 := one_le_gNode hF.le D (d - 1); have hbF := gNode_le_base hF hD hdD
  have hab := (gNode_strictMono hF hD).monotone (by omega : d - 1 ≤ d)
  have hmeas := measure_union (μ := benfordMeasure F) (Set.Ico_disjoint_Ico_same (a := 1) (b :=
    gNode F D (d - 1)) (c := gNode F D d)) measurableSet_Ico
  rw [Set.Ico_union_Ico_eq_Ico ha1 hab, benfordMeasure_apply_Ico hF (ha1.trans hab) hbF,
    benfordMeasure_apply_Ico hF ha1 (hab.trans hbF)] at hmeas
  have hreal := congrArg ENNReal.toReal hmeas
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _), ENNReal.toReal_ofReal
    (logb_nonneg hF (ha1.trans hab)), ENNReal.toReal_ofReal (logb_nonneg hF ha1)] at hreal
  exact eq_sub_of_add_eq' hreal.symm
/-- Sum of squares deviation $E_{F,D}(s)$ between empirical rank frequencies and $L_{F,D}$. -/
noncomputable def glorqSSD {n : ℕ} (F : ℝ) (D : ℕ) (s : Fin n → ℝ) : ℝ := ∑ d ∈ Icc 1 D, (rankFreq F
    D s d - glorqProb F D d) ^ 2
theorem glorqSSD_def {n : ℕ} (F : ℝ) (D : ℕ) (s : Fin n → ℝ) : glorqSSD F D s = ∑ d ∈ Icc 1 D,
    (rankFreq F D s d - glorqProb F D d) ^ 2 := by rfl
/-- Nonnegativity of `glorqSSD`. -/
theorem glorqSSD_nonneg {n : ℕ} (F : ℝ) (D : ℕ) (s : Fin n → ℝ) : 0 ≤ glorqSSD F D s :=
  sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `glorqSSD F D s = 0` iff `rankFreq F D s d = glorqProb F D d` on $\{1, \dots, D\}$. -/
theorem glorqSSD_eq_zero_iff {n : ℕ} (F : ℝ) (D : ℕ) (s : Fin n → ℝ) : glorqSSD F D s = 0 ↔ ∀ d ∈
    Icc 1 D, rankFreq F D s d = glorqProb F D d := by
  rw [glorqSSD_def, sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact forall₂_congr fun _ _ ↦ by rw [sq_eq_zero_iff, sub_eq_zero]
/-! ### Section 2: Flat Sequences, Logarithmic Bounds, Asymptotics, and Refinement -/
/-- A finite sequence $s$ is $(F, D)$-flat if all rank frequencies equal $1 / D$. -/
def IsFDFlat {n : ℕ} (F : ℝ) (D : ℕ) (s : Fin n → ℝ) : Prop := ∀ d ∈ Icc 1 D, rankFreq F D s d = 1 /
    (D : ℝ)
theorem isFDFlat_def {n : ℕ} (F : ℝ) (D : ℕ) (s : Fin n → ℝ) : IsFDFlat F D s = (∀ d ∈ Icc 1 D,
    rankFreq F D s d = 1 / (D : ℝ)) := by rfl
@[simp, grind =]
theorem isFDFlat_iff {n : ℕ} (F : ℝ) (D : ℕ) (s : Fin n → ℝ) : IsFDFlat F D s ↔ ∀ d ∈ Icc 1 D,
    rankFreq F D s d = 1 / (D : ℝ) := by rfl
/-- For an $(F, D)$-flat sequence $s$, $D \cdot E_{F,D}(s) = D \sum_{d=1}^D L_{F,D}(d)^2 - 1$. -/
theorem mul_glorqSSD_of_isFDFlat {n : ℕ} {F : ℝ} {D : ℕ} {s : Fin n → ℝ} (hF : 1 < F) (hD : 1 ≤ D)
    (hflat : IsFDFlat F D s) : (D : ℝ) * glorqSSD F D s = (D : ℝ) * (∑ d ∈ Icc 1 D, glorqProb F D d
    ^ 2) - 1 := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [glorqSSD_def, sum_congr rfl (fun d hd ↦ by
      rw [hflat d hd]
      ring : ∀ d ∈ Icc 1 D, (rankFreq F D s d - glorqProb F D d) ^ 2 = glorqProb F D d ^ 2 - 2 / (D
        : ℝ) * glorqProb F D d + (1 / (D : ℝ)) ^ 2),
    sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_glorqProb_Icc hF hD,
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; field_simp [hD0]; ring
/-- Non-vacuity witness: for every $F > 1$ and $D \ge 1$, there exists a positive finite sequence
of length $D$ that is $(F, D)$-flat. -/
theorem exists_isFDFlat {F : ℝ} {D : ℕ} (hF : 1 < F) (hD : 1 ≤ D) :
    ∃ s : Fin D → ℝ, (∀ j, 0 < s j) ∧ IsFDFlat F D s := by
  refine ⟨fun j ↦ gNode F D j.1, fun j ↦ gNode_pos hF.le D j.1, fun d hd ↦ ?_⟩
  have hd' := mem_Icc.mp hd
  have hrank : ∀ j : Fin D, rankFD F D (gNode F D j.1) = j.1 + 1 := by
    intro j
    have hmem : gNode F D j.1 ∈ mantissaBin F D (j.1 + 1) := by
      rw [mantissaBin_eq_gNode (by omega), Nat.add_sub_cancel]
      exact ⟨le_rfl, gNode_strictMono hF hD (Nat.lt_succ_self j.1)⟩
    have hjIcc : j.1 + 1 ∈ Icc 1 D := mem_Icc.mpr ⟨by omega, j.2⟩
    have hIco := mantissaBin_subset_Ico hF hjIcc hmem
    rw [rankFD_eq_iff_mem_sigmaFD hF hD (gNode_pos hF.le D j.1),
      mem_sigmaFD_iff_mantissa hF (gNode_pos hF.le D j.1) hjIcc,
      mantissa_of_mem_Ico hF hIco]
    exact hmem
  have hfilt : (univ.filter fun j : Fin D ↦ rankFD F D (gNode F D j.1) = d) =
      {⟨d - 1, by omega⟩} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, hrank, mem_singleton, Fin.ext_iff]
    omega
  rw [rankFreq_def, hfilt, card_singleton, Nat.cast_one]
private lemma div_lt_log_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) : (b - a) / b < log (b / a) ∧ log
    (b / a) < (b - a) / a := by
  have hba : 0 < b := ha.trans hab
  have h1 := add_one_lt_exp (log_neg (div_pos ha hba) ((div_lt_one hba).mpr hab)).ne
  have h2 := add_one_lt_exp (log_pos ((one_lt_div ha).mpr hab)).ne'
  rw [exp_log (div_pos ha hba), log_div ha.ne' hba.ne'] at h1; rw [exp_log (div_pos hba ha)] at h2
  exact ⟨by rw [log_div hba.ne' ha.ne', sub_div, div_self hba.ne']; linarith,
    by rw [sub_div, div_self ha.ne']; linarith⟩
/-- Strict lower logarithmic derivative bound on $D \cdot L_{F,D}(d)$. -/
theorem glorqProb_lower_bound_lt {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : d ∈ Icc 1 D) : ((F - 1) / log
    F) / (1 + (d : ℝ) * (F - 1) / (D : ℝ)) < (D : ℝ) * glorqProb F D d := by
  have hd1 := (mem_Icc.mp hd).1; have hD := hd1.trans (mem_Icc.mp hd).2
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD; have hlogF : 0 < log F := log_pos hF
  have hlo := (div_lt_log_lt (gNode_pos hF.le D (d - 1))
    (gNode_strictMono hF hD (by omega : d - 1 < d))).1; rw [gNode_sub_pred F D d hd1] at hlo
  rw [glorqProb_eq_logb_div hd1, logb, ← gNode]
  have hmul := mul_lt_mul_of_pos_left hlo (div_pos hDpos hlogF)
  exact (by field_simp [hDpos.ne', hlogF.ne'] : ((F - 1) / log F) / gNode F D d = ((D : ℝ) / log F)
    * ((F - 1) / (D : ℝ) / gNode F D d)).trans_lt (hmul.trans_eq (by ring))
/-- Lower bound $\frac{(F-1)/\ln F}{1 + d(F-1)/D} \le D \cdot L_{F,D}(d)$. -/
theorem glorqProb_lower_bound {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : d ∈ Icc 1 D) : ((F - 1) / log F)
    / (1 + (d : ℝ) * (F - 1) / (D : ℝ)) ≤ (D : ℝ) * glorqProb F D d := (glorqProb_lower_bound_lt hF
    hd).le
/-- Strict upper bound $D \cdot L_{F,D}(d) < \frac{(F-1)/\ln F}{1 + (d-1)(F-1)/D}$. -/
theorem glorqProb_upper_bound {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : d ∈ Icc 1 D) : (D : ℝ) *
    glorqProb F D d < ((F - 1) / log F) / (1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ)) := by
  have hd1 := (mem_Icc.mp hd).1; have hD := hd1.trans (mem_Icc.mp hd).2
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD; have hlogF : 0 < log F := log_pos hF
  have hhi := (div_lt_log_lt (gNode_pos hF.le D (d - 1))
    (gNode_strictMono hF hD (by omega : d - 1 < d))).2; rw [gNode_sub_pred F D d hd1] at hhi
  rw [glorqProb_eq_logb_div hd1, logb, ← gNode_sub_one hd1]
  have hmul := mul_lt_mul_of_pos_left hhi (div_pos hDpos hlogF)
  exact (by ring : (D : ℝ) * (log (gNode F D d / gNode F D (d - 1)) / log F) = ((D : ℝ) / log F) *
    log (gNode F D d / gNode F D (d - 1))).trans_lt (hmul.trans_eq (by field_simp [hDpos.ne',
    hlogF.ne']))
/-- For $F > 1$, $d \mapsto L_{F,D}(d)$ is strictly decreasing on $\{1, \dots, D\}$. -/
theorem glorqProb_strictAntiOn {F : ℝ} {D : ℕ} (hF : 1 < F) : StrictAntiOn (glorqProb F D) (Set.Icc
    1 D) := by
  intro d₁ hd₁ d₂ hd₂ hlt; have hD : 1 ≤ D := hd₁.1.trans hd₁.2
  have hc := div_pos (sub_pos.mpr hF) (log_pos hF)
  have hhi := glorqProb_upper_bound hF (mem_Icc.mpr hd₂)
  have hlo := glorqProb_lower_bound_lt hF (mem_Icc.mpr hd₁)
  rw [← gNode_sub_one hd₂.1] at hhi; rw [← gNode] at hlo
  have hmid := div_le_div_of_nonneg_left hc.le (gNode_pos hF.le D d₁) ((gNode_strictMono hF
    hD).monotone (by omega : d₁ ≤ d₂ - 1))
  exact lt_of_mul_lt_mul_left (hhi.trans_le (hmid.trans_lt hlo).le) (Nat.cast_nonneg D)
/-- Asymptotic last-to-first bin ratio $\lim_{D \to \infty} L_{F,D}(D)/L_{F,D}(1) = 1/F$. -/
theorem tendsto_glorqProb_last_div_first {F : ℝ} (hF : 1 < F) :
    Tendsto (fun D : ℕ ↦ glorqProb F D D / glorqProb F D 1) atTop (nhds (1 / F)) := by
  have hinv : Tendsto (fun D : ℕ ↦ (D : ℝ)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    tendsto_natCast_atTop_atTop; have hc := div_ne_zero (sub_pos.mpr hF).ne' (log_pos hF).ne'
  have hF0 : F ≠ 0 := (zero_lt_one.trans hF).ne'; have hlogF := (log_pos hF).ne'
  have hden1 : Tendsto (fun D : ℕ ↦ F - (F - 1) * (D : ℝ)⁻¹) atTop (nhds F) := by
    simpa using (tendsto_const_nhds (x := F)).sub ((tendsto_const_nhds (x := F - 1)).mul hinv)
  have hlast : Tendsto (fun D : ℕ ↦ (D : ℝ) * glorqProb F D D) atTop
      (nhds (((F - 1) / log F) / F)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_nhds.div hden1 hF0)
      (by filter_upwards [eventually_ge_atTop 1] with D hD
          have h := glorqProb_lower_bound hF (right_mem_Icc.mpr hD)
          rwa [← gNode, gNode_self hD] at h)
      (by filter_upwards [eventually_ge_atTop 1] with D hD
          have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h := (glorqProb_upper_bound hF (right_mem_Icc.mpr hD)).le
          rwa [show 1 + ((D : ℝ) - 1) * (F - 1) / (D : ℝ) = F - (F - 1) * (D : ℝ)⁻¹ by
            field_simp [hD0]; ring] at h)
  have hden2 : Tendsto (fun D : ℕ ↦ 1 + (F - 1) * (D : ℝ)⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := F - 1)).mul hinv)
  have hfirst : Tendsto (fun D : ℕ ↦ (D : ℝ) * glorqProb F D 1) atTop (nhds ((F - 1) / log F)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (F - 1) / log F)).div hden2 one_ne_zero)
      tendsto_const_nhds
      (by filter_upwards [eventually_ge_atTop 1] with D hD
          simpa [div_eq_mul_inv] using glorqProb_lower_bound hF (left_mem_Icc.mpr hD))
      (by filter_upwards [eventually_ge_atTop 1] with D hD
          simpa using (glorqProb_upper_bound hF (left_mem_Icc.mpr hD)).le)
  have hdiv := hlast.div hfirst hc
  rw [show (((F - 1) / log F) / F) / ((F - 1) / log F) = 1 / F by field_simp [hc, hF0, hlogF]]
    at hdiv
  refine hdiv.congr' ?_; filter_upwards [eventually_ge_atTop 1] with D hD
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))
/-- Asymptotic flat-SSD scaling function $S(F) = \frac{(F - 1)^2}{F (\ln F)^2}$. -/
noncomputable def glorqS (F : ℝ) : ℝ := (F - 1) ^ 2 / (F * (log F) ^ 2)
theorem glorqS_def (F : ℝ) : glorqS F = (F - 1) ^ 2 / (F * (log F) ^ 2) := by rfl
/-- Repaired integral-comparison bound on $|D \sum_{d=1}^D L_{F,D}(d)^2 - S(F)|$. -/
theorem abs_mul_sum_glorqProb_sq_sub_glorqS_le {F : ℝ} {D : ℕ} (hF : 1 < F) (hD : 1 ≤ D) : |(D : ℝ)
    * (∑ d ∈ Icc 1 D, glorqProb F D d ^ 2) - glorqS F| ≤ (1 / (D : ℝ)) * ((F - 1) / log F) ^ 2 * (1
    - 1 / F ^ 2) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD; have hF1 : 0 < F - 1 := sub_pos.mpr hF
  have hF0 : F ≠ 0 := (zero_lt_one.trans hF).ne'; have hlogF : log F ≠ 0 := (log_pos hF).ne'
  set c : ℝ := (F - 1) / log F; have hc : 0 < c := div_pos hF1 (log_pos hF)
  let lo (d : ℕ) := c ^ 2 / gNode F D d ^ 2; let hi (d : ℕ) := c ^ 2 / gNode F D (d - 1) ^ 2
  let mid (d : ℕ) := c ^ 2 / (gNode F D (d - 1) * gNode F D d)
  let term (d : ℕ) := ((D : ℝ) * glorqProb F D d) ^ 2
  have hterm_lo : ∀ d ∈ Icc 1 D, lo d ≤ term d := fun d hd ↦ by
    have h := glorqProb_lower_bound hF hd; rw [← gNode] at h
    exact (div_pow c (gNode F D d) 2).symm.trans_le (pow_le_pow_left₀ (div_nonneg hc.le (gNode_pos
      hF.le D d).le) h 2)
  have hterm_hi : ∀ d ∈ Icc 1 D, term d ≤ hi d := fun d hd ↦ by
    have h := (glorqProb_upper_bound hF hd).le; rw [← gNode_sub_one (mem_Icc.mp hd).1] at h
    exact (pow_le_pow_left₀ (mul_nonneg hDpos.le (glorqProb_pos hF hd).le) h 2).trans_eq (div_pow c
      (gNode F D (d - 1)) 2)
  have hmid_lo : ∀ d ∈ Icc 1 D, lo d ≤ mid d := fun d _ ↦ by
    have hp1 := gNode_pos hF.le D (d - 1); have hp2 := gNode_pos hF.le D d
    dsimp [lo, mid]; rw [sq (gNode F D d)]
    exact div_le_div_of_nonneg_left (sq_nonneg c) (mul_pos hp1 hp2) (mul_le_mul_of_nonneg_right
      ((gNode_strictMono hF hD).monotone (by omega : d - 1 ≤ d)) hp2.le)
  have hmid_hi : ∀ d ∈ Icc 1 D, mid d ≤ hi d := fun d _ ↦ by
    have hp1 := gNode_pos hF.le D (d - 1); dsimp [hi, mid]; rw [sq (gNode F D (d - 1))]
    exact div_le_div_of_nonneg_left (sq_nonneg c) (mul_pos hp1 hp1) (mul_le_mul_of_nonneg_left
      ((gNode_strictMono hF hD).monotone (by omega : d - 1 ≤ d)) hp1.le)
  have hsum_mid : ∑ d ∈ Icc 1 D, mid d = (D : ℝ) * glorqS F := by
    rw [sum_congr rfl fun d hd ↦ ?_, sum_Icc_pred_sub (fun k ↦ c ^ 2 * ((D : ℝ) / (F - 1)) * (1 /
      gNode F D k)) D, gNode_zero, gNode_self hD, glorqS_def]
    · dsimp [c]; field_simp [hF1.ne', hF0, hlogF]
    · have hp1 := (gNode_pos hF.le D (d - 1)).ne'; have hp2 := (gNode_pos hF.le D d).ne'
      have hdiff := gNode_sub_pred F D d (mem_Icc.mp hd).1; dsimp [mid]
      rw [← mul_sub, show 1 / gNode F D (d - 1) - 1 / gNode F D d =
        ((F - 1) / (D : ℝ)) / (gNode F D (d - 1) * gNode F D d) by
        rw [← hdiff]; field_simp [hp1, hp2]]; field_simp [hDpos.ne', hF1.ne', hp1, hp2]
  have hsum_diff : (∑ d ∈ Icc 1 D, hi d) - ∑ d ∈ Icc 1 D, lo d = c ^ 2 * (1 - 1 / F ^ 2) := by
    rw [← sum_sub_distrib]
    change ∑ d ∈ Icc 1 D, (c ^ 2 / gNode F D (d - 1) ^ 2 - c ^ 2 / gNode F D d ^ 2) = _
    rw [sum_Icc_pred_sub (fun k ↦ c ^ 2 / gNode F D k ^ 2) D, gNode_zero, gNode_self hD]; ring
  have hsum_term : ∑ d ∈ Icc 1 D, term d =
      (D : ℝ) * ((D : ℝ) * ∑ d ∈ Icc 1 D, glorqProb F D d ^ 2) := by
    dsimp [term]; simp_rw [mul_pow, ← mul_sum, sq (D : ℝ), mul_assoc]
  have habs : |(D : ℝ) * ((D : ℝ) * ∑ d ∈ Icc 1 D, glorqProb F D d ^ 2) - (D : ℝ) * glorqS F| ≤
      c ^ 2 * (1 - 1 / F ^ 2) := by
    rw [← hsum_term, ← hsum_mid, abs_le]
    exact ⟨by linarith [sum_le_sum hterm_lo, sum_le_sum hmid_hi],
      by linarith [sum_le_sum hterm_hi, sum_le_sum hmid_lo]⟩
  rw [← mul_sub, abs_mul, abs_of_pos hDpos] at habs; have hdiv := (le_div_iff₀' hDpos).mpr habs
  linarith [show c ^ 2 * (1 - 1 / F ^ 2) / (D : ℝ) =
    (1 / (D : ℝ)) * ((F - 1) / log F) ^ 2 * (1 - 1 / F ^ 2) by dsimp [c]; ring]
/-- Asymptotic convergence $\lim_{D \to \infty} D \sum_{d=1}^D L_{F,D}(d)^2 = S(F)$ for $F > 1$. -/
theorem tendsto_mul_sum_glorqProb_sq {F : ℝ} (hF : 1 < F) :
    Tendsto (fun D : ℕ ↦ (D : ℝ) * ∑ d ∈ Icc 1 D, glorqProb F D d ^ 2) atTop (nhds (glorqS F)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hinv : Tendsto (fun D : ℕ ↦ 1 / (D : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine squeeze_zero_norm' ?_ (by simpa using hinv.mul_const (((F - 1) / log F) ^ 2 * (1 - 1 / F ^
    2)))
  filter_upwards [eventually_ge_atTop 1] with D hD
  simpa [norm_eq_abs, mul_assoc] using abs_mul_sum_glorqProb_sq_sub_glorqS_le hF hD
/-- Counterexample at $(F, D) = (8, 2)$ to the printed $(F - 1)/(D F \ln F)$ error bound. -/
theorem counterexample_limD2_paper_bound : 1 < (8 : ℝ) ∧ 2 ≤ (2 : ℕ) ∧ (1 / (2 : ℝ)) * ((8 - 1) / (8
    * log 8)) < |(2 : ℝ) * (∑ d ∈ Icc 1 2, glorqProb 8 2 d ^ 2) - glorqS 8| := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  rw [show Icc 1 2 = ({1, 2} : Finset ℕ) from rfl, sum_pair (by decide)]
  have hlog8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]; norm_num
  have hL1 : glorqProb 8 2 1 = (2 * log 3 - log 2) / (3 * log 2) := by
    rw [glorqProb_def, logb, hlog8, show (1 + ((1 : ℕ) : ℝ) * (8 - 1) / ((2 : ℕ) : ℝ)) /
      (1 + (((1 : ℕ) : ℝ) - 1) * (8 - 1) / ((2 : ℕ) : ℝ)) = 3 ^ 2 / 2 by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]; norm_num
  have hL2 : glorqProb 8 2 2 = (4 * log 2 - 2 * log 3) / (3 * log 2) := by
    rw [glorqProb_def, logb, hlog8, show (1 + ((2 : ℕ) : ℝ) * (8 - 1) / ((2 : ℕ) : ℝ)) /
      (1 + (((2 : ℕ) : ℝ) - 1) * (8 - 1) / ((2 : ℕ) : ℝ)) = 2 ^ 4 / 3 ^ 2 by norm_num,
      log_div (by norm_num) (by norm_num), log_pow, log_pow]; norm_num
  rw [hL1, hL2, glorqS_def, hlog8, abs_sub_comm]; refine lt_of_lt_of_le ?_ (le_abs_self _)
  have h2lo := log_two_gt_d9; have h2hi := log_two_lt_d9
  have h3lo := log_three_gt_d9; have h3hi := log_three_lt_d9
  have hsq : ((2 * log 3 - log 2) ^ 2 + (4 * log 2 - 2 * log 3) ^ 2) < (25934 : ℝ) / 10000 := by
    have : 2 * log 3 - log 2 < 15041 / 10000 := by linarith
    have : 0 < 2 * log 3 - log 2 := by linarith
    have : 4 * log 2 - 2 * log 3 < 5754 / 10000 := by linarith
    have : 0 < 4 * log 2 - 2 * log 3 := by linarith
    nlinarith
  have hne : log 2 ≠ 0 := by linarith
  rw [div_pow, div_pow, ← add_div, lt_sub_iff_add_lt', ← lt_sub_iff_add_lt, show (8 - 1 : ℝ) ^ 2 /
    (8 * (3 * log 2) ^ 2) - 1 / 2 * ((8 - 1) / (8 * (3 * log 2))) = (98 - 21 * log 2) / (16 * (3 *
    log 2) ^ 2) by field_simp [hne]; ring, mul_div_assoc', div_lt_div_iff₀ (by positivity)
    (by positivity)]; nlinarith
private lemma tendsto_sub_one_div_log :
    Tendsto (fun F : ℝ ↦ (F - 1) / log F) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hderiv : HasDerivAt log 1 1 := by simpa using hasDerivAt_log one_ne_zero
  have hsub : Set.Ioi (1 : ℝ) ⊆ ({1}ᶜ : Set ℝ) := fun _ (hx : 1 < _) ↦ hx.ne'
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono 1 hsub)
  have hlog : Tendsto (fun F : ℝ ↦ log F / (F - 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    hslope.congr fun F ↦ by simp [slope_def_field, log_one]
  simpa using hlog.inv₀ one_ne_zero
/-- Flat-limit property $\lim_{F \to 1^+} L_{F,D}(d) = 1 / D$. -/
theorem tendsto_glorqProb_nhdsGT_one {D d : ℕ} (hD : 1 ≤ D) (hd : d ∈ Icc 1 D) :
    Tendsto (fun F : ℝ ↦ glorqProb F D d) (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 / (D : ℝ))) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hbound (c : ℝ) : Tendsto (fun F : ℝ ↦ ((F - 1) / log F) / (1 + c * (F - 1) / (D : ℝ)) /
      (D : ℝ)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 / (D : ℝ))) := by
    have hcont : Continuous (fun F : ℝ ↦ 1 + c * (F - 1) / (D : ℝ)) := by fun_prop
    have hc1 : Tendsto (fun F : ℝ ↦ 1 + c * (F - 1) / (D : ℝ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhds 1) := by simpa using hcont.tendsto 1 |>.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_sub_one_div_log.div hc1 one_ne_zero).div_const (D : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hbound (d : ℝ)) (hbound ((d : ℝ) - 1)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with F (hF : 1 < F)
    exact (div_le_iff₀ hDpos).mpr (by simpa [mul_comm (D : ℝ)] using glorqProb_lower_bound hF hd)
  · filter_upwards [self_mem_nhdsWithin] with F (hF : 1 < F)
    exact (le_div_iff₀ hDpos).mpr (by
      simpa [mul_comm (D : ℝ)] using (glorqProb_upper_bound hF hd).le)
/-- Flat-limit property for $S(F)$: $\lim_{F \to 1^+} (S(F) - 1) = 0$. -/
theorem tendsto_glorqS_sub_one_nhdsGT_one :
    Tendsto (fun F : ℝ ↦ glorqS F - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hid : Tendsto (fun F : ℝ ↦ F) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    continuous_id.tendsto 1 |>.mono_left nhdsWithin_le_nhds
  have hS : Tendsto (fun F : ℝ ↦ ((F - 1) / log F) ^ 2 / F - 1) (nhdsWithin 1 (Set.Ioi 1))
      (nhds 0) := by
    simpa using ((tendsto_sub_one_div_log.pow 2).div hid one_ne_zero).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  exact hS.congr fun F ↦ by rw [glorqS_def]; ring
private lemma gNode_mul_eq {F : ℝ} {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hdvd : D₁ ∣ D₂) (k :
    ℕ) : gNode F D₂ ((D₂ / D₁) * k) = gNode F D₁ k := by
  have hD₁0 : (D₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmD : (D₂ / D₁) * D₁ = D₂ := Nat.div_mul_cancel hdvd
  have hm0 : ((D₂ / D₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ by simp [h] at hmD; omega
  have hm : ((D₂ / D₁ : ℕ) : ℝ) * (D₁ : ℝ) = (D₂ : ℝ) := by exact_mod_cast hmD
  unfold gNode; rw [← hm, Nat.cast_mul]; field_simp [hD₁0, hm0]
private lemma sum_block_sub (f : ℕ → ℝ) (a m : ℕ) : ∑ d ∈ Icc (a + 1) (a + m), (f d - f (d - 1)) = f
    (a + m) - f a := by induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
private lemma biUnion_blocks (D₁ m : ℕ) :
    (Icc 1 D₁).biUnion (fun d₁ ↦ Icc (m * (d₁ - 1) + 1) (m * d₁)) = Icc 1 (m * D₁) := by
  induction D₁ with
  | zero => simp
  | succ D₁ ih =>
    rw [show Icc 1 (D₁ + 1) = Insert.insert (D₁ + 1) (Icc 1 D₁) by
      ext x; simp only [mem_Icc, mem_insert]; omega,
      biUnion_insert, ih, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
    ext x; simp only [mem_union, mem_Icc]; omega
private lemma disjoint_blocks (D₁ m : ℕ) :
    Set.PairwiseDisjoint (↑(Icc 1 D₁) : Set ℕ) (fun d₁ ↦ Icc (m * (d₁ - 1) + 1) (m * d₁)) := by
  intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_iff_ne]; intro a ha b hb _
  rw [mem_Icc] at ha hb; rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := Nat.mul_le_mul_left m (by omega : i ≤ j - 1); omega
  · have := Nat.mul_le_mul_left m (by omega : j ≤ i - 1); omega
private lemma glorqProb_sum_blocks {F : ℝ} {D₁ D₂ d₁ : ℕ} (hF : 1 < F) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hdvd : D₁ ∣ D₂) (hd₁ : d₁ ∈ Icc 1 D₁) : glorqProb F D₁ d₁ = ∑ d₂ ∈ Icc ((D₂ / D₁) * (d₁ - 1) +
    1) ((D₂ / D₁) * d₁), glorqProb F D₂ d₂ := by
  have hd₁_ge : 1 ≤ d₁ := (mem_Icc.mp hd₁).1; set m := D₂ / D₁
  have htop : m * d₁ = m * (d₁ - 1) + m := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hd₁_ge]
  rw [htop, sum_congr rfl fun d₂ hd₂ ↦ glorqProb_eq_sub_logb hF ((mem_Icc.mp hd₂).1.trans'
    (Nat.le_add_left 1 _)), sum_block_sub (fun k ↦ logb F (gNode F D₂ k)), ← htop, gNode_mul_eq hD₁
    hD₂ hdvd d₁, gNode_mul_eq hD₁ hD₂ hdvd (d₁ - 1), glorqProb_eq_sub_logb hF hd₁_ge]
/-- General refinement inequality for block-summed distributions when $D_1 \mid D_2$. -/
theorem mul_sum_sq_sub_glorqProb_le_of_dvd {F : ℝ} {D₁ D₂ : ℕ} {p₁ p₂ : ℕ → ℝ} (hF : 1 < F) (hD₁ : 1
    ≤ D₁) (hD₂ : 1 ≤ D₂) (hdvd : D₁ ∣ D₂) (hp : ∀ d₁ ∈ Icc 1 D₁, p₁ d₁ = ∑ d₂ ∈ Icc ((D₂ / D₁) * (d₁
    - 1) + 1) ((D₂ / D₁) * d₁), p₂ d₂) : (D₁ : ℝ) * (∑ d₁ ∈ Icc 1 D₁, (p₁ d₁ - glorqProb F D₁ d₁) ^
    2) ≤ (D₂ : ℝ) * (∑ d₂ ∈ Icc 1 D₂, (p₂ d₂ - glorqProb F D₂ d₂) ^ 2) := by
  set m := D₂ / D₁; have hmD : m * D₁ = D₂ := Nat.div_mul_cancel hdvd
  have hcard_Icc (a k : ℕ) : (Icc (a + 1) (a + k)).card = k := by rw [Nat.card_Icc]; omega
  have hblock (d₁ : ℕ) (hd₁ : d₁ ∈ Icc 1 D₁) :
      (p₁ d₁ - glorqProb F D₁ d₁) ^ 2 ≤ (m : ℝ) *
        ∑ d₂ ∈ Icc (m * (d₁ - 1) + 1) (m * d₁), (p₂ d₂ - glorqProb F D₂ d₂) ^ 2 := by
    rw [hp d₁ hd₁, glorqProb_sum_blocks hF hD₁ hD₂ hdvd hd₁, ← sum_sub_distrib]
    have hcs := sum_mul_sq_le_sq_mul_sq (Icc (m * (d₁ - 1) + 1) (m * d₁)) (fun _ ↦ (1 : ℝ)) (fun d₂
      ↦ p₂ d₂ - glorqProb F D₂ d₂)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
    have htop : m * d₁ = m * (d₁ - 1) + m := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (mem_Icc.mp hd₁).1]
    rwa [htop, hcard_Icc, ← htop] at hcs
  have h1 := mul_le_mul_of_nonneg_left (sum_le_sum hblock) (Nat.cast_nonneg D₁)
  rwa [← mul_sum, ← mul_assoc, mul_comm (D₁ : ℝ) (m : ℝ), ← Nat.cast_mul, ← sum_biUnion
    (disjoint_blocks D₁ m), biUnion_blocks, hmD] at h1
private lemma rankFD_mem_block {F x : ℝ} {D₁ D₂ d₁ : ℕ} (hF : 1 < F) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hdvd : D₁ ∣ D₂) (hx : 0 < x) (hd₁ : d₁ ∈ Icc 1 D₁) : rankFD F D₁ x = d₁ ↔ rankFD F D₂ x ∈ Icc
    ((D₂ / D₁) * (d₁ - 1) + 1) ((D₂ / D₁) * d₁) := by
  have hd₁_ge := (mem_Icc.mp hd₁).1; have hd₂_mem := rankFD_mem_Icc hF hD₂ hx
  have hd₂_ge := (mem_Icc.mp hd₂_mem).1
  have hm₂ := (mem_sigmaFD_iff_mantissa hF hx hd₂_mem).mp (mem_sigmaFD_rankFD hF hD₂ hx)
  rw [mantissaBin_eq_gNode hd₂_ge, Set.mem_Ico] at hm₂
  rw [rankFD_eq_iff_mem_sigmaFD hF hD₁ hx, mem_sigmaFD_iff_mantissa hF hx hd₁, mantissaBin_eq_gNode
    hd₁_ge, ← gNode_mul_eq hD₁ hD₂ hdvd (d₁ - 1), ← gNode_mul_eq hD₁ hD₂ hdvd d₁, Set.mem_Ico,
    mem_Icc]; have hmono := gNode_strictMono hF hD₂
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨(hmono.monotone (by omega : (D₂ / D₁) * (d₁ - 1) ≤
    rankFD F D₂ x - 1)).trans hm₂.1, hm₂.2.trans_le (hmono.monotone h2)⟩⟩
  have := hmono.lt_iff_lt.mp (h1.trans_lt hm₂.2); have := hmono.lt_iff_lt.mp (hm₂.1.trans_lt h2)
  omega
/-- Partition refinement inequality $D_1 E_{F,D_1}(s) \le D_2 E_{F,D_2}(s)$ for $D_1 \mid D_2$. -/
theorem mul_glorqSSD_le_of_dvd {n : ℕ} {F : ℝ} {D₁ D₂ : ℕ} {s : Fin n → ℝ} (hF : 1 < F) (hD₁ : 1 ≤
    D₁) (hD₂ : 1 ≤ D₂) (hdvd : D₁ ∣ D₂) (hs : ∀ j, 0 < s j) : (D₁ : ℝ) * glorqSSD F D₁ s ≤ (D₂ : ℝ)
    * glorqSSD F D₂ s := by
  refine mul_sum_sq_sub_glorqProb_le_of_dvd hF hD₁ hD₂ hdvd fun d₁ hd₁ ↦ ?_
  simp_rw [rankFreq_def, ← sum_div, ← Nat.cast_sum]
  rw [← card_biUnion (fun _ _ _ _ hne ↦ disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)),
    show (univ.filter fun j : Fin n ↦ rankFD F D₁ (s j) = d₁) = (Icc ((D₂ / D₁) * (d₁ - 1) + 1)
      ((D₂ / D₁) * d₁)).biUnion (fun d₂ ↦ univ.filter fun j : Fin n ↦ rankFD F D₂ (s j) = d₂) by
      ext j; simp [rankFD_mem_block hF hD₁ hD₂ hdvd (hs j) hd₁]]
end Papers.arxiv_2308_07773
