module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishwam Khapre, Kang Lyu, Andrew Yu, "Sharp
   bound for embedded eigenvalues of Dirac operators with decaying potentials",
   arXiv:2312.15866, https://arxiv.org/abs/2312.15866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2312_15866.PiecewiseBlock
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Construction of Dirac Potentials with Finite or Countably Many Embedded Eigenvalues

Formalizes Theorems 1.3 and 1.4 (`\label{3}` and `\label{4}`) of `arXiv:2312.15866`,
constructing smooth potentials $p, q \in C^\infty(\mathbb{R}) \cap L^2(0, \infty)$ whose
canonical Dirac operator $L_{p,q}$ admits any prescribed finite or countable set of eigenvalues
$\{\lambda_j\}$ with prescribed boundary conditions $\{\theta_j\} \subset [0, \pi)$ and sharp
decay bounds $\sqrt{p(x)^2 + q(x)^2} \le C / (1 + x)$ (Theorem 1.3) and
$\sqrt{p(x)^2 + q(x)^2} \le h(x) / (1 + x)$ (Theorem 1.4), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2312.15866».theorem_1_3`: Theorem 1.3 (`\label{3}`), finite prescribed set of
  eigenvalues and boundary conditions with $O((1 + x)^{-1})$ potential decay depending only on
  the eigenvalue set.
- `Papers.«arxiv-2312.15866».theorem_1_4`: Theorem 1.4 (`\label{4}`), countable prescribed set
  of eigenvalues and boundary conditions with potential decay $h(x) / (1 + x)$ for any positive
  function $h(x) \to \infty$.

## Source correspondence

- Theorems 1.3 (`\label{3}`) and 1.4 (`\label{4}`), and the iterative block-gluing proof in
  Section 3 of `arXiv:2312.15866`.
-/

public section

namespace Papers.arxiv_2312_15866

open MeasureTheory Set Filter
open scoped Topology

/-! ### Principal Boundary Angle and Local ODE Uniqueness -/

private noncomputable def principalAngle (a b : ℝ) : ℝ :=
  if b = 0 then 0
  else if 0 < b then Real.arccos (a / Real.sqrt (a ^ 2 + b ^ 2))
  else Real.arccos (-a / Real.sqrt (a ^ 2 + b ^ 2))

private lemma principalAngle_mem_Ico (a b : ℝ) : principalAngle a b ∈ Ico 0 Real.pi := by
  by_cases hb : b = 0
  · simp [principalAngle, hb, Real.pi_pos]
  · set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have ha_lt_r : |a| < r := by
      have hsq : |a| ^ 2 < r ^ 2 := by rw [sq_abs, hr2]; linarith
      nlinarith [abs_nonneg a]
    have hc1_lt : -1 < a / r := by rw [lt_div_iff₀ hr_pos]; linarith [(abs_lt.mp ha_lt_r).1]
    have hc2_lt : -1 < -a / r := by rw [lt_div_iff₀ hr_pos]; linarith [(abs_lt.mp ha_lt_r).2]
    by_cases hbp : 0 < b
    · simp only [principalAngle, hb, ↓reduceIte, hbp]
      exact ⟨Real.arccos_nonneg _, Real.arccos_lt_pi.mpr hc1_lt⟩
    · simp only [principalAngle, hb, ↓reduceIte, hbp]
      exact ⟨Real.arccos_nonneg _, Real.arccos_lt_pi.mpr hc2_lt⟩

private lemma principalAngle_bc (a b : ℝ) :
    a * Real.sin (principalAngle a b) - b * Real.cos (principalAngle a b) = 0 := by
  by_cases hb : b = 0
  · simp [principalAngle, hb]
  · set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have ha_le_r : |a| ≤ r := by
      have hsq : |a| ^ 2 ≤ r ^ 2 := by rw [sq_abs, hr2]; linarith [sq_nonneg b]
      nlinarith [abs_nonneg a]
    have hc1_ge : -1 ≤ a / r := by rw [le_div_iff₀ hr_pos]; linarith [(abs_le.mp ha_le_r).1]
    have hc1_le : a / r ≤ 1 := by rw [div_le_iff₀ hr_pos]; linarith [(abs_le.mp ha_le_r).2]
    have hc2_ge : -1 ≤ -a / r := by rw [le_div_iff₀ hr_pos]; linarith [(abs_le.mp ha_le_r).2]
    have hc2_le : -a / r ≤ 1 := by rw [div_le_iff₀ hr_pos]; linarith [(abs_le.mp ha_le_r).1]
    have h1sub1 : 1 - (a / r) ^ 2 = (b / r) ^ 2 := by field_simp [hr_pos.ne']; linarith [hr2]
    have h1sub2 : 1 - (-a / r) ^ 2 = (b / r) ^ 2 := by field_simp [hr_pos.ne']; linarith [hr2]
    have hsqrt_br : Real.sqrt ((b / r) ^ 2) = |b| / r := by
      rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr_pos]
    by_cases hbp : 0 < b
    · simp only [principalAngle, hb, ↓reduceIte, hbp]
      rw [Real.sin_arccos, Real.cos_arccos hc1_ge hc1_le, h1sub1, hsqrt_br, abs_of_pos hbp]
      ring
    · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hbp) hb
      simp only [principalAngle, hb, ↓reduceIte, hbp]
      rw [Real.sin_arccos, Real.cos_arccos hc2_ge hc2_le, h1sub2, hsqrt_br, abs_of_neg hbn]
      ring

private lemma diracSol_eqOn_Icc {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    {lam x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : ∀ t ∈ Icc x₀ x₁,
      HasDerivAt u₁ ((lam - p t) * v₁ t - q t * u₁ t) t ∧
      HasDerivAt v₁ (-(lam + p t) * u₁ t + q t * v₁ t) t)
    (h2 : ∀ t ∈ Icc x₀ x₁,
      HasDerivAt u₂ ((lam - p t) * v₂ t - q t * u₂ t) t ∧
      HasDerivAt v₂ (-(lam + p t) * u₂ t + q t * v₂ t) t)
    (hu0 : u₁ x₀ = u₂ x₀) (hv0 : v₁ x₀ = v₂ x₀) :
    ∀ t ∈ Icc x₀ x₁, u₁ t = u₂ t ∧ v₁ t = v₂ t := by
  set f : ℝ → ℝ × ℝ := fun t ↦ (u₁ t - u₂ t, v₁ t - v₂ t)
  set f' : ℝ → ℝ × ℝ := fun t ↦
    ((lam - p t) * (v₁ t - v₂ t) - q t * (u₁ t - u₂ t),
     -(lam + p t) * (u₁ t - u₂ t) + q t * (v₁ t - v₂ t))
  have hf_cont : ContinuousOn f (Icc x₀ x₁) :=
    (ContinuousOn.sub (fun t ht ↦ (h1 t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (h2 t ht).1.continuousAt.continuousWithinAt)).prodMk
    (ContinuousOn.sub (fun t ht ↦ (h1 t ht).2.continuousAt.continuousWithinAt)
      (fun t ht ↦ (h2 t ht).2.continuousAt.continuousWithinAt))
  have hf_deriv : ∀ t ∈ Ico x₀ x₁, HasDerivWithinAt f (f' t) (Ici t) t := by
    intro t ht
    have ht' : t ∈ Icc x₀ x₁ := Ico_subset_Icc_self ht
    have hdu : HasDerivAt (fun s ↦ u₁ s - u₂ s) (f' t).1 t := by
      convert (h1 t ht').1.sub (h2 t ht').1 using 1; dsimp [f']; ring
    have hdv : HasDerivAt (fun s ↦ v₁ s - v₂ s) (f' t).2 t := by
      convert (h1 t ht').2.sub (h2 t ht').2 using 1; dsimp [f']; ring
    have hprod : HasDerivAt f (f' t) t := hdu.prodMk hdv
    exact hprod.hasDerivWithinAt
  have hf0 : f x₀ = 0 := Prod.ext (sub_eq_zero.mpr hu0) (sub_eq_zero.mpr hv0)
  have hM_cont : Continuous (fun t ↦ 2 * |lam| + 2 * |p t| + 2 * |q t|) :=
    (continuous_const.add (hp.abs.const_mul 2)).add (hq.abs.const_mul 2)
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hx) hM_cont.continuousOn
  set M := 2 * |lam| + 2 * |p t_max| + 2 * |q t_max|
  have hbound : ∀ t ∈ Ico x₀ x₁, ‖f' t‖ ≤ M * ‖f t‖ := by
    intro t ht
    have ht' : t ∈ Icc x₀ x₁ := Ico_subset_Icc_self ht
    have hy1 : |u₁ t - u₂ t| ≤ ‖f t‖ := Real.norm_eq_abs _ ▸ norm_fst_le (f t)
    have hy2 : |v₁ t - v₂ t| ≤ ‖f t‖ := Real.norm_eq_abs _ ▸ norm_snd_le (f t)
    have hMt : 2 * |lam| + 2 * |p t| + 2 * |q t| ≤ M := ht_max ht'
    simp only [Prod.norm_def, max_le_iff, f', Real.norm_eq_abs]
    constructor
    · calc |(lam - p t) * (v₁ t - v₂ t) - q t * (u₁ t - u₂ t)|
          ≤ |(lam - p t) * (v₁ t - v₂ t)| + |q t * (u₁ t - u₂ t)| := abs_sub _ _
        _ = |lam - p t| * |v₁ t - v₂ t| + |q t| * |u₁ t - u₂ t| := by rw [abs_mul, abs_mul]
        _ ≤ (|lam| + |p t|) * ‖f t‖ + |q t| * ‖f t‖ := by gcongr; exact abs_sub _ _
        _ ≤ (2 * |lam| + 2 * |p t| + 2 * |q t|) * ‖f t‖ := by
          nlinarith [norm_nonneg (f t), abs_nonneg lam, abs_nonneg (p t), abs_nonneg (q t)]
        _ ≤ M * ‖f t‖ := by gcongr
    · calc |-(lam + p t) * (u₁ t - u₂ t) + q t * (v₁ t - v₂ t)|
          ≤ |-(lam + p t) * (u₁ t - u₂ t)| + |q t * (v₁ t - v₂ t)| := abs_add_le _ _
        _ = |lam + p t| * |u₁ t - u₂ t| + |q t| * |v₁ t - v₂ t| := by
          rw [abs_mul, abs_neg, abs_mul]
        _ ≤ (|lam| + |p t|) * ‖f t‖ + |q t| * ‖f t‖ := by gcongr; exact abs_add_le _ _
        _ ≤ (2 * |lam| + 2 * |p t| + 2 * |q t|) * ‖f t‖ := by
          nlinarith [norm_nonneg (f t), abs_nonneg lam, abs_nonneg (p t), abs_nonneg (q t)]
        _ ≤ M * ‖f t‖ := by gcongr
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf_cont hf_deriv hf0 hbound
  intro t ht
  have hft := Prod.mk.inj (hzero t ht)
  exact ⟨sub_eq_zero.mp hft.1, sub_eq_zero.mp hft.2⟩

/-! ### Round Parameters from Proposition 3.3 -/

private def InjOnRange (lam_seq : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i j, i < n → j < n → lam_seq i = lam_seq j → i = j

private noncomputable def otherFreqs (lam_seq : ℕ → ℝ) (n i : ℕ) : Finset ℝ := by
  classical
  exact ((Finset.range n).erase i).image lam_seq

private lemma not_mem_otherFreqs {lam_seq : ℕ → ℝ} {n i : ℕ}
    (hi : i < n) (hinj : InjOnRange lam_seq n) :
    lam_seq i ∉ otherFreqs lam_seq n i := by
  classical
  intro hmem
  dsimp [otherFreqs] at hmem
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨j, hj, hlam⟩
  rw [Finset.mem_erase, Finset.mem_range] at hj
  exact hj.1 (hinj j i hj.2 hi hlam)

private noncomputable def blkKC (lam_seq : ℕ → ℝ) (n i : ℕ) : ℝ × ℝ := by
  classical
  exact if h : i < n ∧ InjOnRange lam_seq n then
    let ex := proposition_3_3 (lam_seq i) (otherFreqs lam_seq n i) (not_mem_otherFreqs h.1 h.2)
    (ex.choose, ex.choose_spec.choose)
  else (1, 1)

private noncomputable def blkK (lam_seq : ℕ → ℝ) (n i : ℕ) : ℝ := (blkKC lam_seq n i).1
private noncomputable def blkC (lam_seq : ℕ → ℝ) (n i : ℕ) : ℝ := (blkKC lam_seq n i).2

private lemma blkKC_pos (lam_seq : ℕ → ℝ) (n i : ℕ) :
    0 < blkK lam_seq n i ∧ 0 < blkC lam_seq n i := by
  classical
  dsimp [blkK, blkC, blkKC]
  split_ifs with h
  · set ex := proposition_3_3 (lam_seq i) (otherFreqs lam_seq n i) (not_mem_otherFreqs h.1 h.2)
    exact ⟨ex.choose_spec.choose_spec.1, ex.choose_spec.choose_spec.2.1⟩
  · exact ⟨zero_lt_one, zero_lt_one⟩

private lemma blkKC_spec {lam_seq : ℕ → ℝ} {n i : ℕ}
    (hi : i < n) (hinj : InjOnRange lam_seq n) :
    0 < blkK lam_seq n i ∧ 0 < blkC lam_seq n i ∧
    ∀ φ₀ ∈ Ico 0 Real.pi, ∀ b x₀ x₁ : ℝ, b < x₀ → x₀ < x₁ → blkK lam_seq n i < x₀ - b →
      ∃ V_tilde φ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) V_tilde ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
        tsupport V_tilde ⊆ Ioo x₀ x₁ ∧
        (∀ x ∈ Icc x₀ x₁, |V_tilde x| ≤ blkC lam_seq n i / (x - b)) ∧
        (∀ x : ℝ, b < x → |V_tilde x| ≤ blkC lam_seq n i / (x - b)) ∧
        let p : ℝ → ℝ := fun x ↦ V_tilde x * Real.sin (φ x)
        let q : ℝ → ℝ := fun x ↦ V_tilde x * Real.cos (φ x)
        (∀ u v : ℝ → ℝ,
          (∀ x ∈ Icc x₀ x₁,
            HasDerivAt u ((lam_seq i - p x) * v x - q x * u x) x ∧
            HasDerivAt v (-(lam_seq i + p x) * u x + q x * v x) x) →
          (u x₀ * Real.sin φ₀ - v x₀ * Real.cos φ₀ = 0) →
          Real.sqrt (u x₁ ^ 2 + v x₁ ^ 2) ≤
            blkC lam_seq n i * ((x₁ - b) / (x₀ - b)) ^ (-100 : ℝ) *
              Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2) ∧
          ∀ x ∈ Ioo x₀ x₁,
            Real.sqrt (u x ^ 2 + v x ^ 2) ≤ 2 * Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2)) ∧
        (∀ lam_j ∈ otherFreqs lam_seq n i, ∀ u_j v_j : ℝ → ℝ,
          (∀ x ∈ Icc x₀ x₁,
            HasDerivAt u_j ((lam_j - p x) * v_j x - q x * u_j x) x ∧
            HasDerivAt v_j (-(lam_j + p x) * u_j x + q x * v_j x) x) →
          ∀ x ∈ Ioc x₀ x₁,
            Real.sqrt (u_j x ^ 2 + v_j x ^ 2) ≤ 2 * Real.sqrt (u_j x₀ ^ 2 + v_j x₀ ^ 2)) := by
  classical
  dsimp [blkK, blkC, blkKC]
  split_ifs with h
  · exact (proposition_3_3 (lam_seq i) (otherFreqs lam_seq n i)
      (not_mem_otherFreqs h.1 h.2)).choose_spec.choose_spec
  · exact False.elim (h ⟨hi, hinj⟩)

private noncomputable def KRound (lam_seq : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, blkK lam_seq n i) + 1
private noncomputable def CRound (lam_seq : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, blkC lam_seq n i) + 1
private noncomputable def MRound (lam_seq : ℕ → ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * CRound lam_seq n + 2
private noncomputable def WRound (lam_seq : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * (n : ℝ) * MRound lam_seq n * KRound lam_seq n + 1
private noncomputable def BRound (lam_seq : ℕ → ℝ) (n : ℕ) : ℝ :=
  6 * (n : ℝ) * CRound lam_seq n * MRound lam_seq n

private lemma round_pos (lam_seq : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ KRound lam_seq n ∧ 1 ≤ CRound lam_seq n ∧
    4 ≤ MRound lam_seq n ∧ 1 < WRound lam_seq n ∧ 0 < BRound lam_seq n := by
  have hsumK : 0 ≤ ∑ i ∈ Finset.range n, blkK lam_seq n i :=
    Finset.sum_nonneg fun i _ ↦ (blkKC_pos lam_seq n i).1.le
  have hsumC : 0 ≤ ∑ i ∈ Finset.range n, blkC lam_seq n i :=
    Finset.sum_nonneg fun i _ ↦ (blkKC_pos lam_seq n i).2.le
  have hK : 1 ≤ KRound lam_seq n := by dsimp [KRound]; linarith
  have hC : 1 ≤ CRound lam_seq n := by dsimp [CRound]; linarith
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hM : 4 ≤ MRound lam_seq n := by dsimp [MRound]; nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hW_pos : 0 < 2 * (n : ℝ) * MRound lam_seq n * KRound lam_seq n := by positivity
  have hW : 1 < WRound lam_seq n := by dsimp [WRound]; linarith
  have hB : 0 < BRound lam_seq n := by dsimp [BRound]; positivity
  exact ⟨hK, hC, hM, hW, hB⟩

private lemma blkK_lt_KRound {lam_seq : ℕ → ℝ} {n i : ℕ} (hi : i < n) :
    blkK lam_seq n i < KRound lam_seq n := by
  have hle : blkK lam_seq n i ≤ ∑ j ∈ Finset.range n, blkK lam_seq n j :=
    Finset.single_le_sum (fun j _ ↦ (blkKC_pos lam_seq n j).1.le) (Finset.mem_range.mpr hi)
  dsimp [KRound]; linarith

private lemma blkC_lt_CRound {lam_seq : ℕ → ℝ} {n i : ℕ} (hi : i < n) :
    blkC lam_seq n i < CRound lam_seq n := by
  have hle : blkC lam_seq n i ≤ ∑ j ∈ Finset.range n, blkC lam_seq n j :=
    Finset.single_le_sum (fun j _ ↦ (blkKC_pos lam_seq n j).2.le) (Finset.mem_range.mpr hi)
  dsimp [CRound]; linarith

/-! ### Round-Based Block Partition Grid -/

private def blockStart (N_seq : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => blockStart N_seq r + N_seq r

private lemma blockStart_strictMono {N_seq : ℕ → ℕ} (hN : ∀ r, 1 ≤ N_seq r) :
    StrictMono (blockStart N_seq) := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  have hr := hN r
  dsimp [blockStart]; omega

private def blockPair (N_seq : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := blockPair N_seq k
    if p.2 + 1 < N_seq p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

private lemma blockPair_spec {N_seq : ℕ → ℕ} (hN : ∀ r, 1 ≤ N_seq r) (k : ℕ) :
    (blockPair N_seq k).2 < N_seq (blockPair N_seq k).1 ∧
    k = blockStart N_seq (blockPair N_seq k).1 + (blockPair N_seq k).2 := by
  induction k with
  | zero => exact ⟨hN 0, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hj, hk⟩
    dsimp [blockPair]
    split_ifs with hlt
    · exact ⟨hlt, by dsimp; omega⟩
    · have hjeq : (blockPair N_seq k).2 + 1 = N_seq (blockPair N_seq k).1 := by omega
      refine ⟨hN _, ?_⟩
      dsimp [blockStart]; omega

private lemma blockPair_add {N_seq : ℕ → ℕ} (hN : ∀ r, 1 ≤ N_seq r) {r j : ℕ}
    (hj : j < N_seq r) : blockPair N_seq (blockStart N_seq r + j) = (r, j) := by
  rcases hpair : blockPair N_seq (blockStart N_seq r + j) with ⟨r', j'⟩
  obtain ⟨hj', heq⟩ := blockPair_spec hN (blockStart N_seq r + j)
  rw [hpair] at hj' heq
  dsimp only at hj' heq
  have hmono := blockStart_strictMono hN
  have hlt1 : ¬ r' < r := fun hlt ↦ by
    have hs := hmono.monotone hlt; dsimp [blockStart] at hs; omega
  have hlt2 : ¬ r < r' := fun hlt ↦ by
    have hs := hmono.monotone hlt; dsimp [blockStart] at hs; omega
  have hr_eq : r' = r := by omega
  subst hr_eq
  have hj_eq : j' = j := by omega
  subst hj_eq
  rfl

private noncomputable def ySeq (y₀ : ℝ) (r : ℕ) : ℝ := (3 / 2 : ℝ) ^ r * y₀

private lemma ySeq_succ (y₀ : ℝ) (r : ℕ) :
    ySeq y₀ (r + 1) = (3 / 2 : ℝ) * ySeq y₀ r := by
  dsimp [ySeq]; rw [pow_succ']; ring

private lemma ySeq_pos {y₀ : ℝ} (hy₀ : 0 < y₀) (r : ℕ) : 0 < ySeq y₀ r := by
  dsimp [ySeq]; positivity

private lemma ySeq_strictMono {y₀ : ℝ} (hy₀ : 0 < y₀) : StrictMono (ySeq y₀) := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  rw [ySeq_succ]; linarith [ySeq_pos hy₀ r]

private lemma ySeq_tendsto_atTop {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Tendsto (ySeq y₀) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hy₀

private noncomputable def xSeq (N_seq : ℕ → ℕ) (y₀ : ℝ) (k : ℕ) : ℝ :=
  let p := blockPair N_seq k
  ySeq y₀ p.1 + (p.2 : ℝ) * (ySeq y₀ p.1 / (2 * (N_seq p.1 : ℝ)))

private lemma xSeq_blockStart {N_seq : ℕ → ℕ} (hN : ∀ r, 1 ≤ N_seq r) (y₀ : ℝ) (r : ℕ) :
    xSeq N_seq y₀ (blockStart N_seq r) = ySeq y₀ r := by
  have hpair : blockPair N_seq (blockStart N_seq r) = (r, 0) := by
    simpa using blockPair_add hN (hN r)
  simp [xSeq, hpair]

private lemma xSeq_succ_sub {N_seq : ℕ → ℕ} (hN : ∀ r, 1 ≤ N_seq r) (y₀ : ℝ) (k : ℕ) :
    xSeq N_seq y₀ (k + 1) - xSeq N_seq y₀ k =
      ySeq y₀ (blockPair N_seq k).1 / (2 * (N_seq (blockPair N_seq k).1 : ℝ)) := by
  obtain ⟨hj, _⟩ := blockPair_spec hN k
  have hn_pos : (0 : ℝ) < (N_seq (blockPair N_seq k).1 : ℝ) := by
    exact_mod_cast hN (blockPair N_seq k).1
  have hstep : blockPair N_seq (k + 1) =
      if (blockPair N_seq k).2 + 1 < N_seq (blockPair N_seq k).1 then
        ((blockPair N_seq k).1, (blockPair N_seq k).2 + 1)
      else ((blockPair N_seq k).1 + 1, 0) := rfl
  dsimp only [xSeq]
  rw [hstep]
  split_ifs with hlt
  · push_cast; ring
  · have hjeq : ((blockPair N_seq k).2 : ℝ) + 1 = (N_seq (blockPair N_seq k).1 : ℝ) := by
      exact_mod_cast show (blockPair N_seq k).2 + 1 = N_seq (blockPair N_seq k).1 by omega
    have hj_sub : ((blockPair N_seq k).2 : ℝ) = (N_seq (blockPair N_seq k).1 : ℝ) - 1 := by
      linarith
    rw [hj_sub, ySeq_succ]; field_simp [hn_pos.ne']; ring

private lemma xSeq_strictMono {N_seq : ℕ → ℕ} (hN : ∀ r, 1 ≤ N_seq r)
    {y₀ : ℝ} (hy₀ : 0 < y₀) : StrictMono (xSeq N_seq y₀) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [← sub_pos, xSeq_succ_sub hN y₀ k]
  have hy := ySeq_pos hy₀ (blockPair N_seq k).1
  have hn : (0 : ℝ) < (N_seq (blockPair N_seq k).1 : ℝ) := by exact_mod_cast hN _
  positivity

private lemma xSeq_mem_round {N_seq : ℕ → ℕ} (hN : ∀ r, 1 ≤ N_seq r)
    {y₀ : ℝ} (hy₀ : 0 < y₀) (k : ℕ) :
    ySeq y₀ (blockPair N_seq k).1 ≤ xSeq N_seq y₀ k ∧
    xSeq N_seq y₀ (k + 1) ≤ ySeq y₀ ((blockPair N_seq k).1 + 1) := by
  have hspec := blockPair_spec hN k
  have hmono := (xSeq_strictMono hN hy₀).monotone
  have hstart : blockStart N_seq (blockPair N_seq k).1 ≤ k := by omega
  have hend : k + 1 ≤ blockStart N_seq ((blockPair N_seq k).1 + 1) := by
    dsimp [blockStart]; omega
  refine ⟨?_, ?_⟩
  · simpa [xSeq_blockStart hN y₀ _] using hmono hstart
  · simpa [xSeq_blockStart hN y₀ _] using hmono hend

private lemma xSeq_tendsto_atTop {N_seq : ℕ → ℕ} (hN : ∀ r, 1 ≤ N_seq r)
    {y₀ : ℝ} (hy₀ : 0 < y₀) : Tendsto (xSeq N_seq y₀) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨r, hr⟩ := (tendsto_atTop_atTop.mp (ySeq_tendsto_atTop hy₀)) B
  refine ⟨blockStart N_seq r, fun k hk ↦ ?_⟩
  calc B ≤ ySeq y₀ r := hr r le_rfl
    _ = xSeq N_seq y₀ (blockStart N_seq r) := (xSeq_blockStart hN y₀ r).symm
    _ ≤ xSeq N_seq y₀ k := (xSeq_strictMono hN hy₀).monotone hk

private lemma mem_Icc_step_of_mem_Icc {f : ℕ → ℝ} :
    ∀ m : ℕ, ∀ x ∈ Icc (f 0) (f (m + 1)), ∃ j < m + 1, x ∈ Icc (f j) (f (j + 1)) := by
  intro m
  induction m with
  | zero => intro x hx; exact ⟨0, Nat.zero_lt_succ 0, hx⟩
  | succ m ih =>
    intro x hx
    by_cases hxle : x ≤ f (m + 1)
    · obtain ⟨j, hj, hxj⟩ := ih x ⟨hx.1, hxle⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
    · push Not at hxle
      exact ⟨m + 1, Nat.lt_succ_self _, ⟨hxle.le, hx.2⟩⟩

/-! ### Recursive Smooth Block Construction and Gluing -/

private def BlkGood (lam_seq θ_seq : ℕ → ℝ) (N_seq : ℕ → ℕ) (y₀ : ℝ)
    (f : ℕ → (ℝ → ℝ) × (ℝ → ℝ)) (k : ℕ) : Prop :=
  let r := (blockPair N_seq k).1
  let j := (blockPair N_seq k).2
  let x₀ := xSeq N_seq y₀ k
  let x₁ := xSeq N_seq y₀ (k + 1)
  let b := x₀ - (x₁ - x₀) / MRound lam_seq (N_seq r)
  let P_prev : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.range k, (f m).1 x * Real.sin ((f m).2 x)
  let Q_prev : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.range k, (f m).1 x * Real.cos ((f m).2 x)
  let V_tilde := (f k).1
  let φ := (f k).2
  let p_k : ℝ → ℝ := fun x ↦ V_tilde x * Real.sin (φ x)
  let q_k : ℝ → ℝ := fun x ↦ V_tilde x * Real.cos (φ x)
  ContDiff ℝ (⊤ : ℕ∞) V_tilde ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
  tsupport V_tilde ⊆ Ioo x₀ x₁ ∧
  (∀ x : ℝ, b < x → |V_tilde x| ≤ blkC lam_seq (N_seq r) j / (x - b)) ∧
  ∀ u_k v_k : ℝ → ℝ,
    IsClassicalDiracSol P_prev Q_prev (lam_seq j) u_k v_k →
    u_k 0 = Real.cos (θ_seq j) → v_k 0 = Real.sin (θ_seq j) →
    let φ₀ := principalAngle (u_k x₀) (v_k x₀)
    (∀ u v : ℝ → ℝ,
      (∀ x ∈ Icc x₀ x₁,
        HasDerivAt u ((lam_seq j - p_k x) * v x - q_k x * u x) x ∧
        HasDerivAt v (-(lam_seq j + p_k x) * u x + q_k x * v x) x) →
      (u x₀ * Real.sin φ₀ - v x₀ * Real.cos φ₀ = 0) →
      Real.sqrt (u x₁ ^ 2 + v x₁ ^ 2) ≤
        blkC lam_seq (N_seq r) j * ((x₁ - b) / (x₀ - b)) ^ (-100 : ℝ) *
          Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2) ∧
      ∀ x ∈ Ioo x₀ x₁,
        Real.sqrt (u x ^ 2 + v x ^ 2) ≤ 2 * Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2)) ∧
    (∀ lam_m ∈ otherFreqs lam_seq (N_seq r) j, ∀ u_m v_m : ℝ → ℝ,
      (∀ x ∈ Icc x₀ x₁,
        HasDerivAt u_m ((lam_m - p_k x) * v_m x - q_k x * u_m x) x ∧
        HasDerivAt v_m (-(lam_m + p_k x) * u_m x + q_k x * v_m x) x) →
      ∀ x ∈ Ioc x₀ x₁,
        Real.sqrt (u_m x ^ 2 + v_m x ^ 2) ≤ 2 * Real.sqrt (u_m x₀ ^ 2 + v_m x₀ ^ 2))

private lemma blkGood_congr {lam_seq θ_seq : ℕ → ℝ} {N_seq : ℕ → ℕ} {y₀ : ℝ}
    {f g : ℕ → (ℝ → ℝ) × (ℝ → ℝ)} {k : ℕ} (hfg : ∀ m ≤ k, f m = g m) :
    BlkGood lam_seq θ_seq N_seq y₀ f k ↔ BlkGood lam_seq θ_seq N_seq y₀ g k := by
  have hP : (fun x ↦ ∑ m ∈ Finset.range k, (f m).1 x * Real.sin ((f m).2 x)) =
      (fun x ↦ ∑ m ∈ Finset.range k, (g m).1 x * Real.sin ((g m).2 x)) := by
    ext x; exact Finset.sum_congr rfl fun m hm ↦ by rw [hfg m (Finset.mem_range.mp hm).le]
  have hQ : (fun x ↦ ∑ m ∈ Finset.range k, (f m).1 x * Real.cos ((f m).2 x)) =
      (fun x ↦ ∑ m ∈ Finset.range k, (g m).1 x * Real.cos ((g m).2 x)) := by
    ext x; exact Finset.sum_congr rfl fun m hm ↦ by rw [hfg m (Finset.mem_range.mp hm).le]
  have hk : f k = g k := hfg k le_rfl
  dsimp [BlkGood]; rw [hP, hQ, hk]

private noncomputable def buildBlkStep (lam_seq θ_seq : ℕ → ℝ) (N_seq : ℕ → ℕ)
    (hN_pos : ∀ r, 1 ≤ N_seq r) (hlam : ∀ r, InjOnRange lam_seq (N_seq r))
    {y₀ : ℝ} (hy₀_ge : 1 ≤ y₀) (hW : ∀ r, WRound lam_seq (N_seq r) < ySeq y₀ r)
    (k : ℕ) (f : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hf : ∀ i < k, BlkGood lam_seq θ_seq N_seq y₀ f i) :
    { pair : (ℝ → ℝ) × (ℝ → ℝ) //
      BlkGood lam_seq θ_seq N_seq y₀ (fun m ↦ if m = k then pair else f m) k } := by
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le zero_lt_one hy₀_ge
  let r := (blockPair N_seq k).1
  let j := (blockPair N_seq k).2
  have hj : j < N_seq r := (blockPair_spec hN_pos k).1
  let x₀ := xSeq N_seq y₀ k
  let x₁ := xSeq N_seq y₀ (k + 1)
  let Δ := (x₁ - x₀) / MRound lam_seq (N_seq r)
  let b := x₀ - Δ
  let P_k : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.range k, (f m).1 x * Real.sin ((f m).2 x)
  let Q_k : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.range k, (f m).1 x * Real.cos ((f m).2 x)
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) P_k := ContDiff.sum fun m hm ↦
    (hf m (Finset.mem_range.mp hm)).1.mul
      (Real.contDiff_sin.comp (hf m (Finset.mem_range.mp hm)).2.1)
  have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) Q_k := ContDiff.sum fun m hm ↦
    (hf m (Finset.mem_range.mp hm)).1.mul
      (Real.contDiff_cos.comp (hf m (Finset.mem_range.mp hm)).2.1)
  have hex_uv := existsUnique_classicalDiracSol hP_cd.continuous hQ_cd.continuous
    (lam_seq j) (Real.cos (θ_seq j)) (Real.sin (θ_seq j))
  let u₀ := hex_uv.choose.1
  let v₀ := hex_uv.choose.2
  have huv₀_spec := hex_uv.choose_spec.1
  let φ₀ := principalAngle (u₀ x₀) (v₀ x₀)
  have hφ₀_mem : φ₀ ∈ Ico 0 Real.pi := principalAngle_mem_Ico _ _
  have hround := round_pos lam_seq (hN_pos r)
  have hM_pos : 0 < MRound lam_seq (N_seq r) := by linarith [hround.2.2.1]
  have hn_pos : (0 : ℝ) < (N_seq r : ℝ) := by exact_mod_cast hN_pos r
  have hΔ_eq : Δ = ySeq y₀ r / (2 * (N_seq r : ℝ) * MRound lam_seq (N_seq r)) := by
    dsimp [Δ, x₀, x₁]; rw [xSeq_succ_sub hN_pos y₀ k]; ring
  have hK_lt_Δ : blkK lam_seq (N_seq r) j < Δ := by
    have hWr : 2 * (N_seq r : ℝ) * MRound lam_seq (N_seq r) * KRound lam_seq (N_seq r) <
        ySeq y₀ r := by have hlt := hW r; dsimp [WRound] at hlt; linarith
    have hKR_lt : KRound lam_seq (N_seq r) < Δ := by
      rw [hΔ_eq, lt_div_iff₀ (by positivity)]; linarith
    exact (blkK_lt_KRound hj).trans hKR_lt
  have hK_pos : 0 < blkK lam_seq (N_seq r) j := (blkKC_pos lam_seq (N_seq r) j).1
  have hbx₀ : b < x₀ := by dsimp [b]; linarith
  have hx₀₁ : x₀ < x₁ := xSeq_strictMono hN_pos hy₀_pos (Nat.lt_succ_self k)
  have hKx₀b : blkK lam_seq (N_seq r) j < x₀ - b := by
    have hsub : x₀ - b = Δ := by dsimp [b]; ring
    rwa [hsub]
  have hex_blk := (blkKC_spec hj (hlam r)).2.2 φ₀ hφ₀_mem b x₀ x₁ hbx₀ hx₀₁ hKx₀b
  let V_tilde := hex_blk.choose
  let φ := hex_blk.choose_spec.choose
  have hblk_spec := hex_blk.choose_spec.choose_spec
  let f' : ℕ → (ℝ → ℝ) × (ℝ → ℝ) := fun m ↦ if m = k then (V_tilde, φ) else f m
  refine ⟨(V_tilde, φ), ?_⟩
  have hcongr_k : ∀ m ∈ Finset.range k, f' m = f m := fun m hm ↦ by
    simp [f', (Finset.mem_range.mp hm).ne]
  have hPk_eq : (fun x ↦ ∑ m ∈ Finset.range k, (f' m).1 x * Real.sin ((f' m).2 x)) = P_k := by
    ext x; exact Finset.sum_congr rfl fun m hm ↦ by rw [hcongr_k m hm]
  have hQk_eq : (fun x ↦ ∑ m ∈ Finset.range k, (f' m).1 x * Real.cos ((f' m).2 x)) = Q_k := by
    ext x; exact Finset.sum_congr rfl fun m hm ↦ by rw [hcongr_k m hm]
  have hfk1 : (f' k).1 = V_tilde := by simp [f']
  have hfk2 : (f' k).2 = φ := by simp [f']
  dsimp only [BlkGood]
  rw [hPk_eq, hQk_eq, hfk1, hfk2]
  refine ⟨hblk_spec.1, hblk_spec.2.1, hblk_spec.2.2.1, hblk_spec.2.2.2.2.1, ?_⟩
  intro u_k v_k hsol_k hu_k0 hv_k0
  have hx₀_nonneg : 0 ≤ x₀ :=
    (ySeq_pos hy₀_pos r).le.trans (xSeq_mem_round hN_pos hy₀_pos k).1
  have heq_x₀ := diracSol_eqOn_Icc hP_cd.continuous hQ_cd.continuous hx₀_nonneg
    (fun t ht ↦ ⟨hsol_k.hasDerivAt_fst ht.1, hsol_k.hasDerivAt_snd ht.1⟩)
    (fun t _ ↦ huv₀_spec.2.2 t)
    (hu_k0.trans huv₀_spec.1.symm) (hv_k0.trans huv₀_spec.2.1.symm) x₀ ⟨hx₀_nonneg, le_rfl⟩
  have hφ_eq : principalAngle (u_k x₀) (v_k x₀) = φ₀ := by
    change principalAngle (u_k x₀) (v_k x₀) = principalAngle (u₀ x₀) (v₀ x₀)
    rw [heq_x₀.1, heq_x₀.2]
  rw [hφ_eq]
  exact hblk_spec.2.2.2.2.2

private noncomputable def buildBlkPrefix (lam_seq θ_seq : ℕ → ℝ) (N_seq : ℕ → ℕ)
    (hN_pos : ∀ r, 1 ≤ N_seq r) (hlam : ∀ r, InjOnRange lam_seq (N_seq r))
    {y₀ : ℝ} (hy₀_ge : 1 ≤ y₀) (hW : ∀ r, WRound lam_seq (N_seq r) < ySeq y₀ r) :
    ∀ k : ℕ, { f : ℕ → (ℝ → ℝ) × (ℝ → ℝ) // ∀ i < k, BlkGood lam_seq θ_seq N_seq y₀ f i } :=
  Nat.rec
    ⟨fun _ ↦ (0, 0), fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    fun k prev ↦
      let step := buildBlkStep lam_seq θ_seq N_seq hN_pos hlam hy₀_ge hW k prev.1 prev.2
      ⟨fun m ↦ if m = k then step.1 else prev.1 m, fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · have hcongr : ∀ m ≤ i,
              (fun m ↦ if m = k then step.1 else prev.1 m) m = prev.1 m := fun m hm ↦ by
            dsimp
            split_ifs with hmk
            · omega
            · rfl
          exact (blkGood_congr hcongr).mpr (prev.2 i hik)
        · exact step.2⟩

private lemma buildBlkPrefix_agree (lam_seq θ_seq : ℕ → ℝ) (N_seq : ℕ → ℕ)
    (hN_pos : ∀ r, 1 ≤ N_seq r) (hlam : ∀ r, InjOnRange lam_seq (N_seq r))
    {y₀ : ℝ} (hy₀_ge : 1 ≤ y₀) (hW : ∀ r, WRound lam_seq (N_seq r) < ySeq y₀ r)
    {k m : ℕ} (hkm : k < m) :
    (buildBlkPrefix lam_seq θ_seq N_seq hN_pos hlam hy₀_ge hW m).1 k =
      (buildBlkPrefix lam_seq θ_seq N_seq hN_pos hlam hy₀_ge hW (k + 1)).1 k := by
  induction m with
  | zero => exact absurd hkm (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hkm' | rfl
    · change (if k = m then _ else
          (buildBlkPrefix lam_seq θ_seq N_seq hN_pos hlam hy₀_ge hW m).1 k) = _
      simp only [hkm'.ne, ↓reduceIte]
      exact ih hkm'
    · rfl

private lemma round_step_induction {R : ℕ → ℝ} {i n : ℕ} (hn : 1 ≤ n) (hi : i < n)
    (hstep : ∀ j < n, R (j + 1) ≤ 2 * R j)
    (hdec : R (i + 1) ≤ ((2 : ℝ) ^ n)⁻¹ * R i) :
    (∀ m ≤ n, R m ≤ (2 : ℝ) ^ m * R 0) ∧ R n ≤ (1 / 2 : ℝ) * R 0 := by
  have h2m : ∀ m ≤ n, R m ≤ (2 : ℝ) ^ m * R 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < n := by omega
      calc R (m + 1) ≤ 2 * R m := hstep m hm_lt
        _ ≤ 2 * ((2 : ℝ) ^ m * R 0) := by gcongr; exact ih (Nat.le_of_lt hm_lt)
        _ = (2 : ℝ) ^ (m + 1) * R 0 := by rw [pow_succ']; ring
  have hsharp : ∀ m ≤ n,
      R m ≤ (if i < m then ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (m - 1) else (2 : ℝ) ^ m) * R 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < n := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      by_cases him : i < m
      · have his : i < m + 1 := Nat.lt_succ_of_lt him
        simp only [him, ↓reduceIte] at hih
        simp only [his, ↓reduceIte]
        have hm_pos : 1 ≤ m := by omega
        calc R (m + 1) ≤ 2 * R m := hstep m hm_lt
          _ ≤ 2 * (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (m - 1) * R 0) := by gcongr
          _ = ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ ((m + 1) - 1) * R 0 := by
            have heq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
            rw [Nat.add_sub_cancel]; nth_rw 2 [heq]; rw [pow_succ']; ring
      · by_cases heq : i = m
        · subst heq
          have his : i < i + 1 := Nat.lt_succ_self i
          simp only [lt_irrefl i, ↓reduceIte] at hih
          simp only [his, ↓reduceIte, Nat.add_sub_cancel]
          calc R (i + 1) ≤ ((2 : ℝ) ^ n)⁻¹ * R i := hdec
            _ ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ i * R 0) := by gcongr
            _ = ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ i * R 0 := by ring
        · have his : ¬ i < m + 1 := by omega
          simp only [him, ↓reduceIte] at hih
          simp only [his, ↓reduceIte]
          calc R (m + 1) ≤ 2 * R m := hstep m hm_lt
            _ ≤ 2 * ((2 : ℝ) ^ m * R 0) := by gcongr
            _ = (2 : ℝ) ^ (m + 1) * R 0 := by rw [pow_succ']; ring
  refine ⟨h2m, ?_⟩
  have hn_sharp := hsharp n le_rfl
  simp only [hi, ↓reduceIte] at hn_sharp
  have hratio : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) := by
    have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    nth_rw 1 [heq]; rw [pow_succ']
    have h2n1 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [h2n1]
  rwa [hratio] at hn_sharp

private lemma piecewiseDiracConstruct (lam_seq θ_seq : ℕ → ℝ) (N_seq : ℕ → ℕ)
    (hN_pos : ∀ r, 1 ≤ N_seq r) (hN_mono : Monotone N_seq)
    (hlam : ∀ r, InjOnRange lam_seq (N_seq r))
    {y₀ : ℝ} (hy₀_ge : 1 ≤ y₀) (hW : ∀ r, WRound lam_seq (N_seq r) < ySeq y₀ r) :
    ∃ p q : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) p ∧ ContDiff ℝ (⊤ : ℕ∞) q ∧
      (∀ x ≤ y₀, p x = 0 ∧ q x = 0) ∧
      (∀ r : ℕ, ∀ x ∈ Icc (ySeq y₀ r) (ySeq y₀ (r + 1)),
        potRadius p q x ≤ BRound lam_seq (N_seq r) / (1 + x)) ∧
      (∀ i r₀ : ℕ, i < N_seq r₀ →
        ∃ u v : ℝ → ℝ,
          IsClassicalDiracSol p q (lam_seq i) u v ∧
          u 0 = Real.cos (θ_seq i) ∧ v 0 = Real.sin (θ_seq i) ∧
          ∀ r ≥ r₀,
            let R : ℝ → ℝ := fun x ↦ Real.sqrt (u x ^ 2 + v x ^ 2)
            R (ySeq y₀ (r + 1)) ≤ (1 / 2 : ℝ) * R (ySeq y₀ r) ∧
            ∀ x ∈ Icc (ySeq y₀ r) (ySeq y₀ (r + 1)),
              R x ≤ (2 : ℝ) ^ (N_seq r) * R (ySeq y₀ r)) := by
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le zero_lt_one hy₀_ge
  let seq : ℕ → (ℝ → ℝ) × (ℝ → ℝ) := fun k ↦
    (buildBlkPrefix lam_seq θ_seq N_seq hN_pos hlam hy₀_ge hW (k + 1)).1 k
  have hseq_good : ∀ k, BlkGood lam_seq θ_seq N_seq y₀ seq k := by
    intro k
    have hg := (buildBlkPrefix lam_seq θ_seq N_seq hN_pos hlam hy₀_ge hW (k + 1)).2
      k (Nat.lt_succ_self k)
    have hcongr : ∀ m ≤ k,
        (buildBlkPrefix lam_seq θ_seq N_seq hN_pos hlam hy₀_ge hW (k + 1)).1 m = seq m := by
      intro m hm
      rcases lt_or_eq_of_le hm with hm' | rfl
      · exact buildBlkPrefix_agree lam_seq θ_seq N_seq hN_pos hlam hy₀_ge hW
          (Nat.lt_succ_of_lt hm')
      · rfl
    exact (blkGood_congr hcongr).mp hg
  let p_blk : ℕ → ℝ → ℝ := fun k x ↦ (seq k).1 x * Real.sin ((seq k).2 x)
  let q_blk : ℕ → ℝ → ℝ := fun k x ↦ (seq k).1 x * Real.cos ((seq k).2 x)
  let p : ℝ → ℝ := fun x ↦ ∑' k, p_blk k x
  let q : ℝ → ℝ := fun x ↦ ∑' k, q_blk k x
  have hblk_zero : ∀ k x, x ∉ Ioo (xSeq N_seq y₀ k) (xSeq N_seq y₀ (k + 1)) →
      p_blk k x = 0 ∧ q_blk k x = 0 := by
    intro k x hx
    have hV0 : (seq k).1 x = 0 := by
      by_contra hne
      exact hx ((hseq_good k).2.2.1 (subset_closure (Function.mem_support.mpr hne)))
    simp [p_blk, q_blk, hV0]
  have hpq_le : ∀ m x, x ≤ xSeq N_seq y₀ m →
      p x = ∑ k ∈ Finset.range m, p_blk k x ∧ q x = ∑ k ∈ Finset.range m, q_blk k x := by
    intro m x hx
    have hmono := (xSeq_strictMono hN_pos hy₀_pos).monotone
    have hzero : ∀ k ∉ Finset.range m, p_blk k x = 0 ∧ q_blk k x = 0 := fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      exact hblk_zero k x fun hxIoo ↦ by linarith [hxIoo.1, hmono hk]
    exact ⟨tsum_eq_sum fun k hk ↦ (hzero k hk).1, tsum_eq_sum fun k hk ↦ (hzero k hk).2⟩
  have hpq_Icc : ∀ k x, x ∈ Icc (xSeq N_seq y₀ k) (xSeq N_seq y₀ (k + 1)) →
      p x = p_blk k x ∧ q x = q_blk k x := by
    intro k x hx
    have hmono := (xSeq_strictMono hN_pos hy₀_pos).monotone
    have hzero : ∀ m ≠ k, p_blk m x = 0 ∧ q_blk m x = 0 := fun m hne ↦
      hblk_zero m x fun hxIoo ↦ by
        rcases lt_or_gt_of_ne hne with hmk | hkm
        · linarith [hx.1, hxIoo.2, hmono hmk]
        · linarith [hx.2, hxIoo.1, hmono hkm]
    exact ⟨tsum_eq_single k fun m hm ↦ (hzero m hm).1,
      tsum_eq_single k fun m hm ↦ (hzero m hm).2⟩
  have hP_cd : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ k ∈ Finset.range m, p_blk k x) :=
    fun m ↦ ContDiff.sum fun k _ ↦ (hseq_good k).1.mul (Real.contDiff_sin.comp (hseq_good k).2.1)
  have hQ_cd : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ k ∈ Finset.range m, q_blk k x) :=
    fun m ↦ ContDiff.sum fun k _ ↦ (hseq_good k).1.mul (Real.contDiff_cos.comp (hseq_good k).2.1)
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) p := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (xSeq_tendsto_atTop hN_pos hy₀_pos)) (x + 1)
    have hxm : x < xSeq N_seq y₀ m := by linarith [hm m le_rfl]
    have hev : p =ᶠ[𝓝 x] (fun t ↦ ∑ k ∈ Finset.range m, p_blk k t) := by
      filter_upwards [Iio_mem_nhds hxm] with t ht
      exact (hpq_le m t ht.le).1
    exact (hP_cd m).contDiffAt.congr_of_eventuallyEq hev
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (xSeq_tendsto_atTop hN_pos hy₀_pos)) (x + 1)
    have hxm : x < xSeq N_seq y₀ m := by linarith [hm m le_rfl]
    have hev : q =ᶠ[𝓝 x] (fun t ↦ ∑ k ∈ Finset.range m, q_blk k t) := by
      filter_upwards [Iio_mem_nhds hxm] with t ht
      exact (hpq_le m t ht.le).2
    exact (hQ_cd m).contDiffAt.congr_of_eventuallyEq hev
  refine ⟨p, q, hp_cd, hq_cd, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x ≤ xSeq N_seq y₀ 0 := by
      have h0 : xSeq N_seq y₀ 0 = y₀ := by
        simpa [blockStart, ySeq] using xSeq_blockStart hN_pos y₀ 0
      linarith
    simpa using hpq_le 0 x hx0
  · intro r x hx
    have hx_grid : x ∈ Icc (xSeq N_seq y₀ (blockStart N_seq r + 0))
        (xSeq N_seq y₀ (blockStart N_seq r + ((N_seq r - 1) + 1))) := by
      have hn1 : N_seq r - 1 + 1 = N_seq r := Nat.sub_add_cancel (hN_pos r)
      rw [Nat.add_zero, hn1, xSeq_blockStart hN_pos y₀ r]
      change x ∈ Icc (ySeq y₀ r) (xSeq N_seq y₀ (blockStart N_seq (r + 1)))
      rwa [xSeq_blockStart hN_pos y₀ (r + 1)]
    obtain ⟨j, hj_lt, hxj⟩ := mem_Icc_step_of_mem_Icc
      (f := fun j ↦ xSeq N_seq y₀ (blockStart N_seq r + j)) (N_seq r - 1) x hx_grid
    have hNr : 1 ≤ N_seq r := hN_pos r
    have hj : j < N_seq r := by omega
    set k := blockStart N_seq r + j
    have hpair : blockPair N_seq k = (r, j) := blockPair_add hN_pos hj
    obtain ⟨hpx, hqx⟩ := hpq_Icc k x hxj
    have hpot : potRadius p q x = |(seq k).1 x| := by
      rw [potRadius_def, hpx, hqx]; exact potRadius_polar (seq k).1 (seq k).2 x
    rw [hpot]
    set x₀ := xSeq N_seq y₀ k
    set x₁ := xSeq N_seq y₀ (k + 1)
    set Δ := (x₁ - x₀) / MRound lam_seq (N_seq r)
    set b := x₀ - Δ
    have hround := round_pos lam_seq (hN_pos r)
    have hM_pos : 0 < MRound lam_seq (N_seq r) := by linarith [hround.2.2.1]
    have hCR_nn : 0 ≤ CRound lam_seq (N_seq r) := by linarith [hround.2.1]
    have hn_pos : (0 : ℝ) < (N_seq r : ℝ) := by exact_mod_cast hN_pos r
    have hyr_pos : 0 < ySeq y₀ r := ySeq_pos hy₀_pos r
    have hΔ_eq : Δ = ySeq y₀ r / (2 * (N_seq r : ℝ) * MRound lam_seq (N_seq r)) := by
      dsimp [Δ, x₀, x₁]; rw [xSeq_succ_sub hN_pos y₀ k, hpair]; ring
    have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
    have hbx : b < x := by
      have hbx₀ : b < x₀ := by dsimp [b]; linarith
      exact hbx₀.trans_le hxj.1
    have hV_bd : |(seq k).1 x| ≤ blkC lam_seq (N_seq r) j / (x - b) := by
      have h := (hseq_good k).2.2.2.1 x; rw [hpair] at h; exact h hbx
    have hΔ_le_xb : Δ ≤ x - b := by
      have : x₀ - b = Δ := by dsimp [b]; ring
      linarith [hxj.1]
    have hC_le : blkC lam_seq (N_seq r) j ≤ CRound lam_seq (N_seq r) := (blkC_lt_CRound hj).le
    have hx_le_3y : 1 + x ≤ 3 * ySeq y₀ r := by
      have h1y : 1 ≤ ySeq y₀ r := by
        calc (1 : ℝ) ≤ y₀ := hy₀_ge
          _ = ySeq y₀ 0 := by simp [ySeq]
          _ ≤ ySeq y₀ r := (ySeq_strictMono hy₀_pos).monotone (Nat.zero_le r)
      have hx_up : x ≤ (3 / 2 : ℝ) * ySeq y₀ r := by
        calc x ≤ ySeq y₀ (r + 1) := hx.2
          _ = (3 / 2 : ℝ) * ySeq y₀ r := ySeq_succ y₀ r
      linarith
    have h3y : 1 / ySeq y₀ r ≤ 3 / (1 + x) := by
      rw [div_le_div_iff₀ hyr_pos (by linarith [hx.1, hyr_pos])]
      linarith
    calc |(seq k).1 x| ≤ blkC lam_seq (N_seq r) j / (x - b) := hV_bd
      _ ≤ CRound lam_seq (N_seq r) / Δ := by gcongr
      _ = CRound lam_seq (N_seq r) * (2 * (N_seq r : ℝ) * MRound lam_seq (N_seq r)) /
            ySeq y₀ r := by rw [hΔ_eq]; field_simp [hyr_pos.ne']
      _ = (2 * (N_seq r : ℝ) * CRound lam_seq (N_seq r) * MRound lam_seq (N_seq r)) *
            (1 / ySeq y₀ r) := by ring
      _ ≤ (2 * (N_seq r : ℝ) * CRound lam_seq (N_seq r) * MRound lam_seq (N_seq r)) *
            (3 / (1 + x)) := mul_le_mul_of_nonneg_left h3y (by positivity)
      _ = BRound lam_seq (N_seq r) / (1 + x) := by dsimp [BRound]; ring
  · intro i r₀ hi_r₀
    have hex := existsUnique_classicalDiracSol hp_cd.continuous hq_cd.continuous
      (lam_seq i) (Real.cos (θ_seq i)) (Real.sin (θ_seq i))
    obtain ⟨⟨u, v⟩, ⟨hu0, hv0, hsol_all⟩, _⟩ := hex
    dsimp only at hu0 hv0 hsol_all
    have hsol_cl : IsClassicalDiracSol p q (lam_seq i) u v :=
      (isClassicalDiracSol_iff _ _ _ _ _).mpr fun x _ ↦ hsol_all x
    refine ⟨u, v, hsol_cl, hu0, hv0, fun r hr ↦ ?_⟩
    set R : ℝ → ℝ := fun x ↦ Real.sqrt (u x ^ 2 + v x ^ 2)
    have hi_n : i < N_seq r := lt_of_lt_of_le hi_r₀ (hN_mono hr)
    have hblk_step : ∀ j < N_seq r,
        (∀ x ∈ Icc (xSeq N_seq y₀ (blockStart N_seq r + j))
            (xSeq N_seq y₀ (blockStart N_seq r + j + 1)),
          R x ≤ 2 * R (xSeq N_seq y₀ (blockStart N_seq r + j))) ∧
        (j = i → R (xSeq N_seq y₀ (blockStart N_seq r + j + 1)) ≤
          ((2 : ℝ) ^ (N_seq r))⁻¹ * R (xSeq N_seq y₀ (blockStart N_seq r + j))) := by
      intro j hj
      set k := blockStart N_seq r + j
      have hpair : blockPair N_seq k = (r, j) := blockPair_add hN_pos hj
      set x₀ := xSeq N_seq y₀ k
      set x₁ := xSeq N_seq y₀ (k + 1)
      have hsol_blk : ∀ x ∈ Icc x₀ x₁,
          HasDerivAt u ((lam_seq i - p_blk k x) * v x - q_blk k x * u x) x ∧
          HasDerivAt v (-(lam_seq i + p_blk k x) * u x + q_blk k x * v x) x := fun x hx ↦ by
        obtain ⟨hpx, hqx⟩ := hpq_Icc k x hx
        have hd := hsol_all x; rwa [hpx, hqx] at hd
      have hgood := hseq_good k
      dsimp [BlkGood] at hgood
      rw [hpair] at hgood
      rcases hgood with ⟨_, _, _, _, hgood_uv⟩
      have hP_prev_cd := hP_cd k
      have hQ_prev_cd := hQ_cd k
      have hx₀_nn : 0 ≤ x₀ := by
        have hmem := (xSeq_mem_round hN_pos hy₀_pos k).1
        rw [hpair] at hmem
        exact (ySeq_pos hy₀_pos r).le.trans hmem
      have hex_prev := existsUnique_classicalDiracSol hP_prev_cd.continuous hQ_prev_cd.continuous
        (lam_seq j) (Real.cos (θ_seq j)) (Real.sin (θ_seq j))
      obtain ⟨⟨u_k, v_k⟩, ⟨hu_k0, hv_k0, hsol_k_all⟩, _⟩ := hex_prev
      dsimp only at hu_k0 hv_k0 hsol_k_all
      have hsol_k_cl : IsClassicalDiracSol
          (fun x ↦ ∑ m ∈ Finset.range k, p_blk m x)
          (fun x ↦ ∑ m ∈ Finset.range k, q_blk m x) (lam_seq j) u_k v_k :=
        (isClassicalDiracSol_iff _ _ _ _ _).mpr fun x _ ↦ hsol_k_all x
      have hprev_uv := hgood_uv u_k v_k hsol_k_cl hu_k0 hv_k0
      by_cases hji : j = i
      · subst hji
        have hsol_prev : ∀ x ∈ Icc 0 x₀,
            HasDerivAt u ((lam_seq j - ∑ m ∈ Finset.range k, p_blk m x) * v x -
              (∑ m ∈ Finset.range k, q_blk m x) * u x) x ∧
            HasDerivAt v (-(lam_seq j + ∑ m ∈ Finset.range k, p_blk m x) * u x +
              (∑ m ∈ Finset.range k, q_blk m x) * v x) x := fun x hx ↦ by
          obtain ⟨hpx, hqx⟩ := hpq_le k x hx.2
          have hd := hsol_all x; rwa [hpx, hqx] at hd
        have heq_x₀ := diracSol_eqOn_Icc hP_prev_cd.continuous hQ_prev_cd.continuous hx₀_nn
          hsol_prev (fun t _ ↦ hsol_k_all t)
          (hu0.trans hu_k0.symm) (hv0.trans hv_k0.symm) x₀ ⟨hx₀_nn, le_rfl⟩
        have hbc_x₀ : u x₀ * Real.sin (principalAngle (u_k x₀) (v_k x₀)) -
            v x₀ * Real.cos (principalAngle (u_k x₀) (v_k x₀)) = 0 := by
          rw [← heq_x₀.1, ← heq_x₀.2]; exact principalAngle_bc (u x₀) (v x₀)
        obtain ⟨hdec, hint⟩ := hprev_uv.1 u v hsol_blk hbc_x₀
        set b := x₀ - (x₁ - x₀) / MRound lam_seq (N_seq r)
        have hM4 : 4 ≤ MRound lam_seq (N_seq r) := (round_pos lam_seq (hN_pos r)).2.2.1
        have hx₀₁ : x₀ < x₁ := xSeq_strictMono hN_pos hy₀_pos (Nat.lt_succ_self k)
        have hratio : (x₁ - b) / (x₀ - b) = 1 + MRound lam_seq (N_seq r) := by
          dsimp [b]
          have hM_ne : MRound lam_seq (N_seq r) ≠ 0 := by linarith
          have hsub_ne : x₁ - x₀ ≠ 0 := (sub_pos.mpr hx₀₁).ne'
          field_simp [hM_ne, hsub_ne]; ring
        have hinv_le : (1 + MRound lam_seq (N_seq r)) ^ (-100 : ℝ) ≤
            (1 + MRound lam_seq (N_seq r))⁻¹ := by
          have hrpow : (1 + MRound lam_seq (N_seq r)) ^ (-100 : ℝ) ≤
              (1 + MRound lam_seq (N_seq r)) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          rwa [Real.rpow_neg_one] at hrpow
        have hC_pos : 0 < blkC lam_seq (N_seq r) j := (blkKC_pos lam_seq (N_seq r) j).2
        have hCM_lt : (2 : ℝ) ^ (N_seq r) * blkC lam_seq (N_seq r) j <
            1 + MRound lam_seq (N_seq r) := by
          have hC_lt : blkC lam_seq (N_seq r) j < CRound lam_seq (N_seq r) := blkC_lt_CRound hj
          have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (N_seq r) := by positivity
          dsimp [MRound]; nlinarith
        have hfac_le : blkC lam_seq (N_seq r) j * ((x₁ - b) / (x₀ - b)) ^ (-100 : ℝ) ≤
            ((2 : ℝ) ^ (N_seq r))⁻¹ := by
          calc blkC lam_seq (N_seq r) j * ((x₁ - b) / (x₀ - b)) ^ (-100 : ℝ)
              ≤ blkC lam_seq (N_seq r) j * (1 + MRound lam_seq (N_seq r))⁻¹ := by
                rw [hratio]; gcongr
            _ ≤ ((2 : ℝ) ^ (N_seq r))⁻¹ := by
                rw [mul_inv_le_iff₀ (by linarith), inv_mul_eq_div, le_div_iff₀ (by positivity)]
                linarith
        have hRx₁ : R x₁ ≤ ((2 : ℝ) ^ (N_seq r))⁻¹ * R x₀ := by
          dsimp [R]
          calc Real.sqrt (u x₁ ^ 2 + v x₁ ^ 2)
              ≤ blkC lam_seq (N_seq r) j * ((x₁ - b) / (x₀ - b)) ^ (-100 : ℝ) *
                  Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2) := hdec
            _ ≤ ((2 : ℝ) ^ (N_seq r))⁻¹ * Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2) := by gcongr
        refine ⟨fun x hx ↦ ?_, fun _ ↦ hRx₁⟩
        rcases eq_or_lt_of_le hx.1 with rfl | hlt1
        · dsimp [R]; linarith [Real.sqrt_nonneg (u x₀ ^ 2 + v x₀ ^ 2)]
        · rcases eq_or_lt_of_le hx.2 with rfl | hlt2
          · have hinv1 : ((2 : ℝ) ^ (N_seq r))⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
            calc R x₁ ≤ ((2 : ℝ) ^ (N_seq r))⁻¹ * R x₀ := hRx₁
              _ ≤ 1 * R x₀ := by gcongr
              _ ≤ 2 * R x₀ := by linarith [Real.sqrt_nonneg (u x₀ ^ 2 + v x₀ ^ 2)]
          · exact hint x ⟨hlt1, hlt2⟩
      · have hmem_other : lam_seq i ∈ otherFreqs lam_seq (N_seq r) j := by
          classical
          dsimp [otherFreqs]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr
            ⟨Ne.symm hji, Finset.mem_range.mpr hi_n⟩, rfl⟩
        have hIoc := hprev_uv.2 (lam_seq i) hmem_other u v hsol_blk
        refine ⟨fun x hx ↦ ?_, fun hbad ↦ absurd hbad hji⟩
        rcases eq_or_lt_of_le hx.1 with rfl | hlt1
        · dsimp [R]; linarith [Real.sqrt_nonneg (u x₀ ^ 2 + v x₀ ^ 2)]
        · exact hIoc x ⟨hlt1, hx.2⟩
    let R_loc : ℕ → ℝ := fun m ↦ R (xSeq N_seq y₀ (blockStart N_seq r + m))
    have hR_ind := round_step_induction (R := R_loc) (hN_pos r) hi_n
      (fun j hj ↦ (hblk_step j hj).1 _ ⟨(xSeq_strictMono hN_pos hy₀_pos).monotone (Nat.le_succ _),
        le_rfl⟩)
      ((hblk_step i hi_n).2 rfl)
    refine ⟨?_, ?_⟩
    · have hstart : xSeq N_seq y₀ (blockStart N_seq r) = ySeq y₀ r := xSeq_blockStart hN_pos y₀ r
      have hend : xSeq N_seq y₀ (blockStart N_seq r + N_seq r) = ySeq y₀ (r + 1) := by
        change xSeq N_seq y₀ (blockStart N_seq (r + 1)) = ySeq y₀ (r + 1)
        exact xSeq_blockStart hN_pos y₀ (r + 1)
      simpa [R_loc, hstart, hend] using hR_ind.2
    · intro x hx
      have hx_grid : x ∈ Icc (xSeq N_seq y₀ (blockStart N_seq r + 0))
          (xSeq N_seq y₀ (blockStart N_seq r + ((N_seq r - 1) + 1))) := by
        have hn1 : N_seq r - 1 + 1 = N_seq r := Nat.sub_add_cancel (hN_pos r)
        rw [Nat.add_zero, hn1, xSeq_blockStart hN_pos y₀ r]
        change x ∈ Icc (ySeq y₀ r) (xSeq N_seq y₀ (blockStart N_seq (r + 1)))
        rwa [xSeq_blockStart hN_pos y₀ (r + 1)]
      obtain ⟨j, hj_lt, hxj⟩ := mem_Icc_step_of_mem_Icc
        (f := fun j ↦ xSeq N_seq y₀ (blockStart N_seq r + j)) (N_seq r - 1) x hx_grid
      have hNr : 1 ≤ N_seq r := hN_pos r
      have hj : j < N_seq r := by omega
      have hRx_step : R x ≤ 2 * R_loc j := (hblk_step j hj).1 x hxj
      have hRj : R_loc j ≤ (2 : ℝ) ^ j * R (ySeq y₀ r) := by
        simpa [R_loc, xSeq_blockStart hN_pos y₀ r] using hR_ind.1 j hj.le
      calc R x ≤ 2 * R_loc j := hRx_step
        _ ≤ 2 * ((2 : ℝ) ^ j * R (ySeq y₀ r)) := by gcongr
        _ = (2 : ℝ) ^ (j + 1) * R (ySeq y₀ r) := by rw [pow_succ']; ring
        _ ≤ (2 : ℝ) ^ (N_seq r) * R (ySeq y₀ r) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (Real.sqrt_nonneg _)

/-! ### Shared $L^2(0, \infty)$ and Eigenvalue Extraction Helpers -/

private lemma memLp_of_round_decay {u v : ℝ → ℝ} {N_seq : ℕ → ℕ} {y₀ : ℝ}
    (hy₀ : 0 < y₀) (hu_cont : Continuous u) (hv_cont : Continuous v) (r₀ : ℕ)
    (hdec : ∀ r ≥ r₀,
      Real.sqrt (u (ySeq y₀ (r + 1)) ^ 2 + v (ySeq y₀ (r + 1)) ^ 2) ≤
        (1 / 2 : ℝ) * Real.sqrt (u (ySeq y₀ r) ^ 2 + v (ySeq y₀ r) ^ 2))
    (hgrow : ∀ r ≥ r₀, ∀ x ∈ Icc (ySeq y₀ r) (ySeq y₀ (r + 1)),
      Real.sqrt (u x ^ 2 + v x ^ 2) ≤
        (2 : ℝ) ^ (N_seq r) * Real.sqrt (u (ySeq y₀ r) ^ 2 + v (ySeq y₀ r) ^ 2))
    {C_geom q_geom : ℝ} (hq0 : 0 ≤ q_geom) (hq1 : q_geom < 1)
    (hgeom : ∀ d : ℕ, (4 : ℝ) ^ (N_seq (r₀ + d)) * (3 / 8 : ℝ) ^ d ≤ C_geom * q_geom ^ d) :
    MemLp u 2 (volume.restrict (Ioi 0)) ∧ MemLp v 2 (volume.restrict (Ioi 0)) := by
  let R : ℝ → ℝ := fun x ↦ Real.sqrt (u x ^ 2 + v x ^ 2)
  let R2 : ℝ → ℝ := fun x ↦ R x ^ 2
  have hR_cont : Continuous R := ((hu_cont.pow 2).add (hv_cont.pow 2)).sqrt
  have hR2_cont : Continuous R2 := hR_cont.pow 2
  have hR_decay_pow : ∀ d : ℕ, R (ySeq y₀ (r₀ + d)) ≤ (1 / 2 : ℝ) ^ d * R (ySeq y₀ r₀) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := hdec (r₀ + d) (Nat.le_add_right r₀ d)
      rw [← Nat.add_assoc]
      calc R (ySeq y₀ (r₀ + d + 1)) ≤ (1 / 2 : ℝ) * R (ySeq y₀ (r₀ + d)) := hstep
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d * R (ySeq y₀ r₀)) := by gcongr
        _ = (1 / 2 : ℝ) ^ (d + 1) * R (ySeq y₀ r₀) := by rw [pow_succ']; ring
  let s : ℕ → Set ℝ := fun d ↦ Ioc (ySeq y₀ (r₀ + d)) (ySeq y₀ (r₀ + d + 1))
  have hint_sd : ∀ d : ℕ, IntegrableOn R2 (s d) volume :=
    fun d ↦ (hR2_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hC_geom_nn : 0 ≤ C_geom := by
    have h0 := hgeom 0
    simp only [add_zero, pow_zero, mul_one] at h0
    exact (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (N_seq r₀)).trans h0
  let C_total : ℝ := (R (ySeq y₀ r₀) ^ 2 * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ r₀ * y₀)) * C_geom
  have hbd_int : ∀ d : ℕ, ∫ x in s d, ‖R2 x‖ ≤ C_total * q_geom ^ d := by
    intro d
    have hy_le : ySeq y₀ (r₀ + d) ≤ ySeq y₀ (r₀ + d + 1) :=
      (ySeq_strictMono hy₀).monotone (Nat.le_succ _)
    have hlen : volume.real (s d) = ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ r₀ * y₀) * (3 / 2 : ℝ) ^ d := by
      dsimp [s]
      rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hy_le)]
      rw [ySeq_succ]; dsimp [ySeq]; rw [pow_add]; ring
    have hs_fin : volume (s d) < ⊤ := by
      dsimp [s]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hbound_x : ∀ x ∈ s d,
        ‖‖R2 x‖‖ ≤ ((4 : ℝ) ^ (N_seq (r₀ + d)) * (1 / 4 : ℝ) ^ d * R (ySeq y₀ r₀) ^ 2) := by
      intro x hx
      have hRx : R x ≤ (2 : ℝ) ^ (N_seq (r₀ + d)) * R (ySeq y₀ (r₀ + d)) :=
        hgrow (r₀ + d) (Nat.le_add_right r₀ d) x (Ioc_subset_Icc_self hx)
      have hR_pow : R x ≤ (2 : ℝ) ^ (N_seq (r₀ + d)) * ((1 / 2 : ℝ) ^ d * R (ySeq y₀ r₀)) :=
        hRx.trans (mul_le_mul_of_nonneg_left (hR_decay_pow d) (by positivity))
      have hR2_le : R2 x ≤ (4 : ℝ) ^ (N_seq (r₀ + d)) * (1 / 4 : ℝ) ^ d * R (ySeq y₀ r₀) ^ 2 := by
        dsimp [R2]
        have h4 : ((2 : ℝ) ^ (N_seq (r₀ + d))) ^ 2 = (4 : ℝ) ^ (N_seq (r₀ + d)) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h14 : ((1 / 2 : ℝ) ^ d) ^ 2 = (1 / 4 : ℝ) ^ d := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc R x ^ 2 ≤ ((2 : ℝ) ^ (N_seq (r₀ + d)) * ((1 / 2 : ℝ) ^ d * R (ySeq y₀ r₀))) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_pow 2
          _ = ((2 : ℝ) ^ (N_seq (r₀ + d))) ^ 2 * ((1 / 2 : ℝ) ^ d) ^ 2 * R (ySeq y₀ r₀) ^ 2 := by
              ring
          _ = (4 : ℝ) ^ (N_seq (r₀ + d)) * (1 / 4 : ℝ) ^ d * R (ySeq y₀ r₀) ^ 2 := by
              rw [h4, h14]
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      exact hR2_le
    have hnorm_le := norm_setIntegral_le_of_norm_le_const hs_fin hbound_x
    have hint_nn : 0 ≤ ∫ x in s d, ‖R2 x‖ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hint_nn, hlen] at hnorm_le
    have hpow : (1 / 4 : ℝ) ^ d * (3 / 2 : ℝ) ^ d = (3 / 8 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    calc ∫ x in s d, ‖R2 x‖
        ≤ ((4 : ℝ) ^ (N_seq (r₀ + d)) * (1 / 4 : ℝ) ^ d * R (ySeq y₀ r₀) ^ 2) *
            (((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ r₀ * y₀) * (3 / 2 : ℝ) ^ d) := hnorm_le
      _ = (R (ySeq y₀ r₀) ^ 2 * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ r₀ * y₀)) *
            ((4 : ℝ) ^ (N_seq (r₀ + d)) * (3 / 8 : ℝ) ^ d) := by
          linear_combination (R (ySeq y₀ r₀) ^ 2 * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ r₀ * y₀) *
            (4 : ℝ) ^ (N_seq (r₀ + d))) * hpow
      _ ≤ (R (ySeq y₀ r₀) ^ 2 * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ r₀ * y₀)) *
            (C_geom * q_geom ^ d) := mul_le_mul_of_nonneg_left (hgeom d) (by positivity)
      _ = C_total * q_geom ^ d := by dsimp [C_total]; ring
  have hsum_int : Summable fun d : ℕ ↦ ∫ x in s d, ‖R2 x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbd_int
      ((summable_geometric_of_lt_one hq0 hq1).mul_left C_total)
  have hint_union : IntegrableOn R2 (⋃ d : ℕ, s d) volume :=
    integrableOn_iUnion_of_summable_integral_norm hint_sd hsum_int
  have hint_init : IntegrableOn R2 (Ioc 0 (ySeq y₀ r₀)) volume :=
    (hR2_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hIoi_sub : Ioi (0 : ℝ) ⊆ Ioc 0 (ySeq y₀ r₀) ∪ ⋃ d : ℕ, s d := by
    intro x hx
    by_cases hxle : x ≤ ySeq y₀ r₀
    · exact Or.inl ⟨hx, hxle⟩
    · push Not at hxle
      have hex_n : ∃ n : ℕ, x ≤ ySeq y₀ (r₀ + n) := by
        obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (ySeq_tendsto_atTop hy₀)) x
        exact ⟨N, hN (r₀ + N) (Nat.le_add_left N r₀)⟩
      classical
      let m := Nat.find hex_n
      have hm_le : x ≤ ySeq y₀ (r₀ + m) := Nat.find_spec hex_n
      have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, add_zero] at hm_le; linarith
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      have hd_lt : ySeq y₀ (r₀ + d) < x := by
        by_contra hle; push Not at hle; have := Nat.find_min' hex_n hle; omega
      refine Or.inr (mem_iUnion.mpr ⟨d, hd_lt, ?_⟩)
      rwa [hd, Nat.succ_eq_add_one, ← Nat.add_assoc] at hm_le
  have hint_R2 : IntegrableOn R2 (Ioi 0) volume :=
    (hint_init.union hint_union).mono_set hIoi_sub
  have hmem_R : MemLp R 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq hR_cont.aestronglyMeasurable).mpr hint_R2
  refine ⟨hmem_R.of_le hu_cont.aestronglyMeasurable ?_,
    hmem_R.of_le hv_cont.aestronglyMeasurable ?_⟩
  · refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (v x)])
  · refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (u x)])

private lemma memLp_of_potRadius_rpow {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    {C a : ℝ} (ha : 2 * a < -1) (hbd : ∀ x ≥ 0, potRadius p q x ≤ C * (x + 1) ^ a) :
    MemLp p 2 (volume.restrict (Ioi 0)) ∧ MemLp q 2 (volume.restrict (Ioi 0)) := by
  have hint_base : IntegrableOn (fun x : ℝ ↦ C ^ 2 * (x + 1) ^ (2 * a)) (Ioi 0) volume :=
    (integrableOn_add_rpow_Ioi_of_lt ha (by norm_num)).const_mul (C ^ 2)
  have hsq_bd : ∀ x > 0, p x ^ 2 ≤ C ^ 2 * (x + 1) ^ (2 * a) ∧
      q x ^ 2 ≤ C ^ 2 * (x + 1) ^ (2 * a) := by
    intro x hx
    have hpos : 0 < x + 1 := by linarith
    have hpow : (C * (x + 1) ^ a) ^ 2 = C ^ 2 * (x + 1) ^ (2 * a) := by
      rw [mul_pow, ← Real.rpow_natCast ((x + 1) ^ a) 2, ← Real.rpow_mul hpos.le]
      push_cast; rw [mul_comm a 2]
    have hpot_sq : potRadius p q x ^ 2 ≤ C ^ 2 * (x + 1) ^ (2 * a) := by
      rw [← hpow]; exact pow_le_pow_left₀ (potRadius_nonneg p q x) (hbd x hx.le) 2
    have hsum_sq : p x ^ 2 + q x ^ 2 = potRadius p q x ^ 2 := by
      rw [potRadius_def, Real.sq_sqrt (by positivity)]
    exact ⟨by linarith [sq_nonneg (q x)], by linarith [sq_nonneg (p x)]⟩
  have hp_sq : IntegrableOn (fun x ↦ p x ^ 2) (Ioi 0) volume :=
    hint_base.mono' (hp.pow 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hsq_bd x hx).1))
  have hq_sq : IntegrableOn (fun x ↦ q x ^ 2) (Ioi 0) volume :=
    hint_base.mono' (hq.pow 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hsq_bd x hx).2))
  exact ⟨(memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mpr hp_sq,
    (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mpr hq_sq⟩

private lemma exists_round_Icc {y₀ : ℝ} (hy₀ : 0 < y₀) {x : ℝ} (hx : y₀ ≤ x) :
    ∃ r : ℕ, x ∈ Icc (ySeq y₀ r) (ySeq y₀ (r + 1)) := by
  have hex : ∃ n : ℕ, x ≤ ySeq y₀ n := by
    obtain ⟨n, hn⟩ := (tendsto_atTop_atTop.mp (ySeq_tendsto_atTop hy₀)) x
    exact ⟨n, hn n le_rfl⟩
  classical
  let m := Nat.find hex
  have hm_le : x ≤ ySeq y₀ m := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hx_eq : x = y₀ := by
      have hy : ySeq y₀ 0 = y₀ := by simp [ySeq]
      linarith [hm0 ▸ hm_le]
    rw [hx_eq]
    refine ⟨0, ?_, ?_⟩
    · simp [ySeq]
    · have h01 : ySeq y₀ 0 ≤ ySeq y₀ 1 := (ySeq_strictMono hy₀).monotone (Nat.zero_le 1)
      simpa [ySeq] using h01
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hr_lt : ySeq y₀ r < x := by
      by_contra hle; push Not at hle; have := Nat.find_min' hex hle; omega
    exact ⟨r, hr_lt.le, by rwa [← Nat.succ_eq_add_one, ← hr]⟩

private lemma eigWitness_of_round_sol {p q : ℝ → ℝ} (hp_cd : ContDiff ℝ (⊤ : ℕ∞) p)
    (hq_cd : ContDiff ℝ (⊤ : ℕ∞) q) {N_seq : ℕ → ℕ} {y₀ : ℝ} (hy₀_pos : 0 < y₀)
    {lam_j θ_j : ℝ} (hθ_lt : θ_j < Real.pi) (r₀ : ℕ) {u_j v_j : ℝ → ℝ}
    (hsol_cl : IsClassicalDiracSol p q lam_j u_j v_j)
    (hu0 : u_j 0 = Real.cos θ_j) (hv0 : v_j 0 = Real.sin θ_j)
    (hdec : ∀ r ≥ r₀,
      let R : ℝ → ℝ := fun x ↦ Real.sqrt (u_j x ^ 2 + v_j x ^ 2)
      R (ySeq y₀ (r + 1)) ≤ (1 / 2 : ℝ) * R (ySeq y₀ r) ∧
      ∀ x ∈ Icc (ySeq y₀ r) (ySeq y₀ (r + 1)), R x ≤ (2 : ℝ) ^ (N_seq r) * R (ySeq y₀ r))
    {C_geom q_geom : ℝ} (hq0 : 0 ≤ q_geom) (hq1 : q_geom < 1)
    (hgeom : ∀ d : ℕ, (4 : ℝ) ^ (N_seq (r₀ + d)) * (3 / 8 : ℝ) ^ d ≤ C_geom * q_geom ^ d) :
    IsClassicalDiracSol p q lam_j u_j v_j ∧
    IsDiracSol p q lam_j u_j v_j ∧
    SatisfiesDiracBC θ_j u_j v_j ∧
    (u_j 0 ≠ 0 ∨ v_j 0 ≠ 0) ∧
    (0 < θ_j → v_j 0 ≠ 0 ∧ u_j 0 / v_j 0 = Real.cot θ_j) ∧
    MemLp u_j 2 (volume.restrict (Ioi 0)) ∧
    MemLp v_j 2 (volume.restrict (Ioi 0)) ∧
    IsDiracEigenvalue p q θ_j lam_j := by
  have hsol_int : IsDiracSol p q lam_j u_j v_j :=
    hsol_cl.isDiracSol hp_cd.continuous.continuousOn hq_cd.continuous.continuousOn
  have hbc : SatisfiesDiracBC θ_j u_j v_j := by rw [satisfiesDiracBC_iff, hu0, hv0]; ring
  have hne : u_j 0 ≠ 0 ∨ v_j 0 ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hsq : u_j 0 ^ 2 + v_j 0 ^ 2 = 1 := by rw [hu0, hv0, Real.cos_sq_add_sin_sq]
    rw [hboth.1, hboth.2] at hsq; norm_num at hsq
  have hcot : 0 < θ_j → v_j 0 ≠ 0 ∧ u_j 0 / v_j 0 = Real.cot θ_j :=
    fun hpos ↦ satisfiesDiracBC_div_eq_cot hpos hθ_lt hbc hne
  obtain ⟨⟨u_g, v_g⟩, ⟨hu_g0, hv_g0, hsol_g⟩, _⟩ :=
    existsUnique_classicalDiracSol hp_cd.continuous hq_cd.continuous lam_j
      (Real.cos θ_j) (Real.sin θ_j)
  dsimp only at hu_g0 hv_g0 hsol_g
  have heq_all : ∀ x ≥ 0, u_j x = u_g x ∧ v_j x = v_g x := fun x hx ↦
    diracSol_eqOn_Icc hp_cd.continuous hq_cd.continuous hx
      (fun t ht ↦ ⟨hsol_cl.hasDerivAt_fst ht.1, hsol_cl.hasDerivAt_snd ht.1⟩)
      (fun t _ ↦ hsol_g t) (hu0.trans hu_g0.symm) (hv0.trans hv_g0.symm) x ⟨hx, le_rfl⟩
  have hmem_g := memLp_of_round_decay hy₀_pos
    (continuous_iff_continuousAt.mpr fun x ↦ (hsol_g x).1.continuousAt)
    (continuous_iff_continuousAt.mpr fun x ↦ (hsol_g x).2.continuousAt) r₀
    (fun r hr ↦ by
      have hy1 := (ySeq_pos hy₀_pos r).le
      have hy2 := (ySeq_pos hy₀_pos (r + 1)).le
      rw [← (heq_all _ hy1).1, ← (heq_all _ hy1).2, ← (heq_all _ hy2).1, ← (heq_all _ hy2).2]
      exact (hdec r hr).1)
    (fun r hr x hx ↦ by
      have hy1 := (ySeq_pos hy₀_pos r).le
      rw [← (heq_all _ hy1).1, ← (heq_all _ hy1).2,
        ← (heq_all _ (hy1.trans hx.1)).1, ← (heq_all _ (hy1.trans hx.1)).2]
      exact (hdec r hr).2 x hx)
    hq0 hq1 hgeom
  have hu_mem : MemLp u_j 2 (volume.restrict (Ioi 0)) :=
    hmem_g.1.ae_eq ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦
      (heq_all x hx.le).1.symm))
  have hv_mem : MemLp v_j 2 (volume.restrict (Ioi 0)) :=
    hmem_g.2.ae_eq ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦
      (heq_all x hx.le).2.symm))
  exact ⟨hsol_cl, hsol_int, hbc, hne, hcot, hu_mem, hv_mem,
    IsDiracEigenvalue.of_init_ne hsol_int hbc hne hu_mem hv_mem⟩

/-! ### Main Theorems 1.3 and 1.4 -/

/-- **Theorem 1.3 (`\label{3}`)**: Given any finite set of distinct real eigenvalues
$\{\lambda_j\}_{j=1}^N$, there exists a constant $C > 0$ depending only on $\{\lambda_j\}$ such
that for any choice of boundary angles $\{\theta_j\}_{j=1}^N \subset [0, \pi)$, there exist
smooth potentials $p, q \in C^\infty(\mathbb{R}) \cap L^2(0, \infty)$ satisfying
$\sqrt{p(x)^2 + q(x)^2} \le C / (1 + x)$ for all $x \ge 0$, for which each $\lambda_j$ is an
eigenvalue of $L_{p,q}$ under the boundary condition $\theta_j$. -/
theorem theorem_1_3 (N : ℕ) (lam : Fin N → ℝ) (hlam : Function.Injective lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (θ : Fin N → ℝ), (∀ j, θ j ∈ Ico 0 Real.pi) →
        ∃ p q : ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) p ∧
          ContDiff ℝ (⊤ : ℕ∞) q ∧
          MemLp p 2 (volume.restrict (Ioi 0)) ∧
          MemLp q 2 (volume.restrict (Ioi 0)) ∧
          (∀ x ≥ 0, potRadius p q x ≤ C / (1 + x)) ∧
          ∃ u v : Fin N → ℝ → ℝ, ∀ j : Fin N,
            IsClassicalDiracSol p q (lam j) (u j) (v j) ∧
            IsDiracSol p q (lam j) (u j) (v j) ∧
            SatisfiesDiracBC (θ j) (u j) (v j) ∧
            (u j 0 ≠ 0 ∨ v j 0 ≠ 0) ∧
            (0 < θ j → v j 0 ≠ 0 ∧ u j 0 / v j 0 = Real.cot (θ j)) ∧
            MemLp (u j) 2 (volume.restrict (Ioi 0)) ∧
            MemLp (v j) 2 (volume.restrict (Ioi 0)) ∧
            IsDiracEigenvalue p q (θ j) (lam j) := by
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨1, zero_lt_one, fun θ hθ ↦ ⟨0, 0, contDiff_const, contDiff_const,
      MemLp.zero, MemLp.zero, fun x hx ↦ ?_, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun j ↦ j.elim0⟩⟩
    rw [potRadius_zero_zero]; positivity
  · have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN0
    let lam_seq : ℕ → ℝ := fun i ↦ if h : i < N then lam ⟨i, h⟩ else 0
    have hlam_inj : ∀ r : ℕ, InjOnRange lam_seq N := fun _ i j hi hj heq ↦ by
      dsimp [lam_seq] at heq; simp only [hi, hj, ↓reduceDIte] at heq
      exact congrArg Fin.val (hlam heq)
    have hround := round_pos lam_seq hN_pos
    refine ⟨BRound lam_seq N, hround.2.2.2.2, fun θ hθ ↦ ?_⟩
    let θ_seq : ℕ → ℝ := fun i ↦ if h : i < N then θ ⟨i, h⟩ else 0
    let N_seq : ℕ → ℕ := fun _ ↦ N
    let y₀ : ℝ := WRound lam_seq N + 1
    have hy₀_ge : 1 ≤ y₀ := by dsimp [y₀]; linarith [hround.2.2.2.1]
    have hy₀_pos : 0 < y₀ := lt_of_lt_of_le zero_lt_one hy₀_ge
    have hW : ∀ r, WRound lam_seq (N_seq r) < ySeq y₀ r := fun r ↦ by
      have h1_pow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have hy_ge : y₀ ≤ ySeq y₀ r := by dsimp [ySeq]; nlinarith
      dsimp [N_seq, y₀] at *; linarith
    obtain ⟨p, q, hp_cd, hq_cd, hpq_init, hpq_bd, hsol_fam⟩ :=
      piecewiseDiracConstruct lam_seq θ_seq N_seq (fun _ ↦ hN_pos) monotone_const hlam_inj
        hy₀_ge hW
    have hpot_bd : ∀ x ≥ 0, potRadius p q x ≤ BRound lam_seq N / (1 + x) := fun x hx ↦ by
      by_cases hxy : x ≤ y₀
      · obtain ⟨hpx, hqx⟩ := hpq_init x hxy
        rw [potRadius_def, hpx, hqx]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.sqrt_zero]
        exact div_nonneg hround.2.2.2.2.le (by linarith)
      · push Not at hxy
        obtain ⟨r, hr⟩ := exists_round_Icc hy₀_pos hxy.le
        exact hpq_bd r x hr
    have hpot_rpow : ∀ x ≥ 0, potRadius p q x ≤ BRound lam_seq N * (x + 1) ^ (-1 : ℝ) :=
      fun x hx ↦ by rw [Real.rpow_neg_one, ← div_eq_mul_inv, add_comm x 1]; exact hpot_bd x hx
    obtain ⟨hp_mem, hq_mem⟩ :=
      memLp_of_potRadius_rpow hp_cd.continuous hq_cd.continuous (by norm_num) hpot_rpow
    have hfam : ∀ j : Fin N, ∃ uv : (ℝ → ℝ) × (ℝ → ℝ),
        IsClassicalDiracSol p q (lam j) uv.1 uv.2 ∧ IsDiracSol p q (lam j) uv.1 uv.2 ∧
        SatisfiesDiracBC (θ j) uv.1 uv.2 ∧ (uv.1 0 ≠ 0 ∨ uv.2 0 ≠ 0) ∧
        (0 < θ j → uv.2 0 ≠ 0 ∧ uv.1 0 / uv.2 0 = Real.cot (θ j)) ∧
        MemLp uv.1 2 (volume.restrict (Ioi 0)) ∧ MemLp uv.2 2 (volume.restrict (Ioi 0)) ∧
        IsDiracEigenvalue p q (θ j) (lam j) := by
      intro j
      obtain ⟨u_j, v_j, hsol_cl, hu0, hv0, hdec⟩ := hsol_fam j.1 0 j.isLt
      rw [show lam_seq j.1 = lam j by simp [lam_seq, j.isLt]] at hsol_cl
      rw [show θ_seq j.1 = θ j by simp [θ_seq, j.isLt]] at hu0 hv0
      exact ⟨(u_j, v_j), eigWitness_of_round_sol hp_cd hq_cd hy₀_pos (hθ j).2 0 hsol_cl hu0 hv0
        hdec (C_geom := (4 : ℝ) ^ N) (q_geom := 3 / 8) (by norm_num) (by norm_num)
        (fun d ↦ by dsimp [N_seq]; exact le_rfl)⟩
    choose uv huv using hfam
    exact ⟨p, q, hp_cd, hq_cd, hp_mem, hq_mem, hpot_bd,
      fun j ↦ (uv j).1, fun j ↦ (uv j).2, huv⟩

private noncomputable def adaptiveNSeq (lam : ℕ → ℝ) (h : ℝ → ℝ) (y₀ : ℝ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => by
    classical
    let n := adaptiveNSeq lam h y₀ r
    exact if
        WRound lam (n + 1) < (3 / 2 : ℝ) ^ (r + 1) * y₀ ∧
        (∀ x ≥ (3 / 2 : ℝ) ^ (r + 1) * y₀, BRound lam (n + 1) ≤ h x) ∧
        (4 : ℝ) ^ (n + 1) ≤ 4 * (5 / 4 : ℝ) ^ (r + 1) ∧
        (BRound lam (n + 1)) ^ 4 ≤ (3 / 2 : ℝ) ^ (r + 1) * y₀
      then n + 1 else n

private lemma adaptiveNSeq_inv (lam : ℕ → ℝ) (h : ℝ → ℝ) {y₀ : ℝ}
    (h1 : 1 ≤ y₀) (hW0 : WRound lam 1 < y₀) (hh0 : ∀ x ≥ y₀, BRound lam 1 ≤ h x)
    (hB0 : (BRound lam 1) ^ 4 ≤ y₀) :
    (∀ r, 1 ≤ adaptiveNSeq lam h y₀ r) ∧
    Monotone (adaptiveNSeq lam h y₀) ∧
    ∀ r, WRound lam (adaptiveNSeq lam h y₀ r) < ySeq y₀ r ∧
      (∀ x ≥ ySeq y₀ r, BRound lam (adaptiveNSeq lam h y₀ r) ≤ h x) ∧
      (4 : ℝ) ^ (adaptiveNSeq lam h y₀ r) ≤ 4 * (5 / 4 : ℝ) ^ r ∧
      (BRound lam (adaptiveNSeq lam h y₀ r)) ^ 4 ≤ ySeq y₀ r := by
  have hpos : ∀ r, 1 ≤ adaptiveNSeq lam h y₀ r := fun r ↦ by
    induction r with
    | zero => simp [adaptiveNSeq]
    | succ r ih => dsimp [adaptiveNSeq]; split_ifs <;> omega
  have hmono : Monotone (adaptiveNSeq lam h y₀) := monotone_nat_of_le_succ fun r ↦ by
    dsimp [adaptiveNSeq]; split_ifs <;> omega
  have hinv : ∀ r, WRound lam (adaptiveNSeq lam h y₀ r) < ySeq y₀ r ∧
      (∀ x ≥ ySeq y₀ r, BRound lam (adaptiveNSeq lam h y₀ r) ≤ h x) ∧
      (4 : ℝ) ^ (adaptiveNSeq lam h y₀ r) ≤ 4 * (5 / 4 : ℝ) ^ r ∧
      (BRound lam (adaptiveNSeq lam h y₀ r)) ^ 4 ≤ ySeq y₀ r := fun r ↦ by
    induction r with
    | zero =>
      dsimp [adaptiveNSeq, ySeq]
      refine ⟨by simpa using hW0, fun x hx ↦ hh0 x (by simpa using hx), by norm_num,
        by simpa using hB0⟩
    | succ r ih =>
      classical
      dsimp [adaptiveNSeq]
      split_ifs with hcond
      · exact ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩
      · have hy_mono : ySeq y₀ r ≤ ySeq y₀ (r + 1) := by
          rw [ySeq_succ]; linarith [ySeq_pos (by linarith : 0 < y₀) r]
        refine ⟨ih.1.trans_le hy_mono, fun x hx ↦ ih.2.1 x (hy_mono.trans hx), ?_,
          ih.2.2.2.trans hy_mono⟩
        have h54 : (5 / 4 : ℝ) ^ r ≤ (5 / 4 : ℝ) ^ (r + 1) := by
          rw [pow_succ']
          have hpow : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ r := by positivity
          linarith
        linarith [ih.2.2.1]
  exact ⟨hpos, hmono, hinv⟩

private lemma adaptiveNSeq_tendsto (lam : ℕ → ℝ) {h : ℝ → ℝ}
    (hh_lim : Tendsto h atTop atTop) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Tendsto (adaptiveNSeq lam h y₀) atTop atTop := by
  have hreach : ∀ m : ℕ, ∃ r, m ≤ adaptiveNSeq lam h y₀ r := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      rcases ih with ⟨r₀, hr₀⟩
      by_cases hm1 : m + 1 ≤ adaptiveNSeq lam h y₀ r₀
      · exact ⟨r₀, hm1⟩
      · by_contra hno
        push Not at hno
        have hconst : ∀ r ≥ r₀, adaptiveNSeq lam h y₀ r = m := fun r hr ↦ by
          have hm_le : m ≤ adaptiveNSeq lam h y₀ r := by
            refine hr₀.trans ?_
            clear hno hr₀ hm1
            induction hr with
            | refl => exact le_rfl
            | step hle ih_r => refine ih_r.trans ?_; dsimp [adaptiveNSeq]; split_ifs <;> omega
          have hm_lt : adaptiveNSeq lam h y₀ r < m + 1 := hno r
          omega
        obtain ⟨X_h, hX_h⟩ := Filter.mem_atTop_sets.mp
          (hh_lim (Ici_mem_atTop (BRound lam (m + 1))))
        have hy_tend : Tendsto (fun r : ℕ ↦ (3 / 2 : ℝ) ^ (r + 1) * y₀) atTop atTop :=
          (ySeq_tendsto_atTop hy₀).comp (tendsto_add_atTop_nat 1)
        have h54_tend : Tendsto (fun r : ℕ ↦ 4 * (5 / 4 : ℝ) ^ (r + 1)) atTop atTop :=
          ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop
            (by norm_num : (0 : ℝ) < 4)).comp (tendsto_add_atTop_nat 1)
        have ev1 : ∀ᶠ r in atTop, WRound lam (m + 1) < (3 / 2 : ℝ) ^ (r + 1) * y₀ :=
          ((tendsto_atTop.mp hy_tend) (WRound lam (m + 1) + 1)).mono fun _ hr ↦ by linarith
        have ev2 : ∀ᶠ r in atTop, X_h ≤ (3 / 2 : ℝ) ^ (r + 1) * y₀ :=
          (tendsto_atTop.mp hy_tend) X_h
        have ev3 : ∀ᶠ r in atTop, (4 : ℝ) ^ (m + 1) ≤ 4 * (5 / 4 : ℝ) ^ (r + 1) :=
          (tendsto_atTop.mp h54_tend) ((4 : ℝ) ^ (m + 1))
        have ev4 : ∀ᶠ r in atTop, (BRound lam (m + 1)) ^ 4 ≤ (3 / 2 : ℝ) ^ (r + 1) * y₀ :=
          (tendsto_atTop.mp hy_tend) ((BRound lam (m + 1)) ^ 4)
        obtain ⟨r, hr_ge, hr1, hr2, hr3, hr4⟩ :=
          ((eventually_ge_atTop r₀).and (ev1.and (ev2.and (ev3.and ev4)))).exists
        have hstep_r : adaptiveNSeq lam h y₀ (r + 1) = m + 1 := by
          classical
          dsimp [adaptiveNSeq]
          rw [hconst r hr_ge]
          split_ifs with hcond
          · rfl
          · exact absurd ⟨hr1, fun x hx ↦ hX_h x (hr2.trans hx), hr3, hr4⟩ hcond
        have hbad := hconst (r + 1) (Nat.le_succ_of_le hr_ge)
        omega
  exact tendsto_atTop_atTop.mpr fun m ↦
    let ⟨r₀, hr₀⟩ := hreach m
    ⟨r₀, fun r hr ↦ hr₀.trans (by
      induction hr with
      | refl => exact le_rfl
      | step hle ih_r => refine ih_r.trans ?_; dsimp [adaptiveNSeq]; split_ifs <;> omega)⟩

/-- **Theorem 1.4 (`\label{4}`)**: Given any countable set of distinct real eigenvalues
$\{\lambda_j\}_{j=0}^\infty$, boundary angles $\{\theta_j\}_{j=0}^\infty \subset [0, \pi)$, and
any positive function $h : \mathbb{R} \to \mathbb{R}$ with $h(x) \to \infty$ as $x \to \infty$,
there exist smooth potentials $p, q \in C^\infty(\mathbb{R}) \cap L^2(0, \infty)$ satisfying
$\sqrt{p(x)^2 + q(x)^2} \le h(x) / (1 + x)$ for all $x \ge 0$, for which every $\lambda_j$ is
an eigenvalue of $L_{p,q}$ under the boundary condition $\theta_j$. -/
theorem theorem_1_4 (lam θ : ℕ → ℝ) (hlam : Function.Injective lam)
    (hθ : ∀ j, θ j ∈ Ico 0 Real.pi)
    {h : ℝ → ℝ} (hh_pos : ∀ x ≥ 0, 0 < h x) (hh_lim : Filter.Tendsto h atTop atTop) :
    ∃ p q : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) p ∧
      ContDiff ℝ (⊤ : ℕ∞) q ∧
      MemLp p 2 (volume.restrict (Ioi 0)) ∧
      MemLp q 2 (volume.restrict (Ioi 0)) ∧
      (∀ x ≥ 0, potRadius p q x ≤ h x / (1 + x)) ∧
      ∃ u v : ℕ → ℝ → ℝ, ∀ j : ℕ,
        IsClassicalDiracSol p q (lam j) (u j) (v j) ∧
        IsDiracSol p q (lam j) (u j) (v j) ∧
        SatisfiesDiracBC (θ j) (u j) (v j) ∧
        (u j 0 ≠ 0 ∨ v j 0 ≠ 0) ∧
        (0 < θ j → v j 0 ≠ 0 ∧ u j 0 / v j 0 = Real.cot (θ j)) ∧
        MemLp (u j) 2 (volume.restrict (Ioi 0)) ∧
        MemLp (v j) 2 (volume.restrict (Ioi 0)) ∧
        IsDiracEigenvalue p q (θ j) (lam j) := by
  obtain ⟨X₁, hX₁⟩ := Filter.mem_atTop_sets.mp (hh_lim (Ici_mem_atTop (BRound lam 1)))
  let y₀ : ℝ := max 1 (max (WRound lam 1 + 1) (max X₁ ((BRound lam 1) ^ 4)))
  have hy₀_ge : 1 ≤ y₀ := le_max_left _ _
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le zero_lt_one hy₀_ge
  have hW0 : WRound lam 1 < y₀ := by
    have h1 : WRound lam 1 + 1 ≤ y₀ := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hh0 : ∀ x ≥ y₀, BRound lam 1 ≤ h x := fun x hx ↦
    hX₁ x (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hx)
  have hB0 : (BRound lam 1) ^ 4 ≤ y₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let N_seq := adaptiveNSeq lam h y₀
  obtain ⟨hN_pos, hN_mono, hinv⟩ := adaptiveNSeq_inv lam h hy₀_ge hW0 hh0 hB0
  have hN_tend : Tendsto N_seq atTop atTop := adaptiveNSeq_tendsto lam hh_lim hy₀_pos
  have hlam_inj : ∀ r, InjOnRange lam (N_seq r) := fun _ _ _ _ _ heq ↦ hlam heq
  obtain ⟨p, q, hp_cd, hq_cd, hpq_init, hpq_bd, hsol_fam⟩ :=
    piecewiseDiracConstruct lam θ N_seq hN_pos hN_mono hlam_inj hy₀_ge (fun r ↦ (hinv r).1)
  have hpot_h : ∀ x ≥ 0, potRadius p q x ≤ h x / (1 + x) := fun x hx ↦ by
    by_cases hxy : x ≤ y₀
    · obtain ⟨hpx, hqx⟩ := hpq_init x hxy
      rw [potRadius_def, hpx, hqx]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_zero]
      exact div_nonneg (hh_pos x hx).le (by linarith)
    · push Not at hxy
      obtain ⟨r, hr⟩ := exists_round_Icc hy₀_pos hxy.le
      exact (hpq_bd r x hr).trans (div_le_div_of_nonneg_right ((hinv r).2.1 x hr.1) (by linarith))
  have hpot_rpow : ∀ x ≥ 0, potRadius p q x ≤ (1 : ℝ) * (x + 1) ^ (-3 / 4 : ℝ) := fun x hx ↦ by
    rw [one_mul]
    by_cases hxy : x ≤ y₀
    · obtain ⟨hpx, hqx⟩ := hpq_init x hxy
      rw [potRadius_def, hpx, hqx]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_zero]
      positivity
    · push Not at hxy
      obtain ⟨r, hr⟩ := exists_round_Icc hy₀_pos hxy.le
      have hB_pos : 0 < BRound lam (N_seq r) := (round_pos lam (hN_pos r)).2.2.2.2
      have hB4_le : (BRound lam (N_seq r)) ^ 4 ≤ x + 1 := by
        have h1 := (hinv r).2.2.2; linarith [hr.1]
      have hB_rpow : BRound lam (N_seq r) ≤ (x + 1) ^ (1 / 4 : ℝ) := by
        have hpow : BRound lam (N_seq r) =
            ((BRound lam (N_seq r)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (BRound lam (N_seq r)) 4, ← Real.rpow_mul hB_pos.le]; norm_num
        rw [hpow]
        exact Real.rpow_le_rpow (by positivity) hB4_le (by norm_num)
      calc potRadius p q x ≤ BRound lam (N_seq r) / (1 + x) := hpq_bd r x hr
        _ ≤ (x + 1) ^ (1 / 4 : ℝ) / (x + 1) := by rw [add_comm 1 x]; gcongr
        _ = (x + 1) ^ (1 / 4 : ℝ) * (x + 1) ^ (-1 : ℝ) := by
            rw [div_eq_mul_inv, Real.rpow_neg_one]
        _ = (x + 1) ^ (-3 / 4 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
  obtain ⟨hp_mem, hq_mem⟩ :=
    memLp_of_potRadius_rpow hp_cd.continuous hq_cd.continuous (by norm_num) hpot_rpow
  have hfam : ∀ j : ℕ, ∃ uv : (ℝ → ℝ) × (ℝ → ℝ),
      IsClassicalDiracSol p q (lam j) uv.1 uv.2 ∧ IsDiracSol p q (lam j) uv.1 uv.2 ∧
      SatisfiesDiracBC (θ j) uv.1 uv.2 ∧ (uv.1 0 ≠ 0 ∨ uv.2 0 ≠ 0) ∧
      (0 < θ j → uv.2 0 ≠ 0 ∧ uv.1 0 / uv.2 0 = Real.cot (θ j)) ∧
      MemLp uv.1 2 (volume.restrict (Ioi 0)) ∧ MemLp uv.2 2 (volume.restrict (Ioi 0)) ∧
      IsDiracEigenvalue p q (θ j) (lam j) := by
    intro j
    obtain ⟨r₀, hr₀⟩ := (tendsto_atTop_atTop.mp hN_tend) (j + 1)
    obtain ⟨u_j, v_j, hsol_cl, hu0, hv0, hdec⟩ := hsol_fam j r₀ (hr₀ r₀ le_rfl)
    have hgeom : ∀ d : ℕ, (4 : ℝ) ^ (N_seq (r₀ + d)) * (3 / 8 : ℝ) ^ d ≤
        (4 * (5 / 4 : ℝ) ^ r₀) * (15 / 32 : ℝ) ^ d := fun d ↦ by
      have h4N := (hinv (r₀ + d)).2.2.1
      calc (4 : ℝ) ^ (N_seq (r₀ + d)) * (3 / 8 : ℝ) ^ d
          ≤ (4 * (5 / 4 : ℝ) ^ (r₀ + d)) * (3 / 8 : ℝ) ^ d := by gcongr
        _ = (4 * (5 / 4 : ℝ) ^ r₀) * ((5 / 4 : ℝ) ^ d * (3 / 8 : ℝ) ^ d) := by
            rw [pow_add]; ring
        _ = (4 * (5 / 4 : ℝ) ^ r₀) * (15 / 32 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    exact ⟨(u_j, v_j), eigWitness_of_round_sol hp_cd hq_cd hy₀_pos (hθ j).2 r₀ hsol_cl hu0 hv0
      hdec (by norm_num) (by norm_num) hgeom⟩
  choose uv huv using hfam
  exact ⟨p, q, hp_cd, hq_cd, hp_mem, hq_mem, hpot_h,
    fun j ↦ (uv j).1, fun j ↦ (uv j).2, huv⟩

end Papers.arxiv_2312_15866
