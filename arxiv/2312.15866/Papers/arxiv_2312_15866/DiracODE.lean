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

public import «Papers».arxiv_2312_15866.Defs
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Existence and Uniqueness for Canonical Dirac ODEs

Establishes global existence and uniqueness of classical solutions to the linear first-order
canonical Dirac eigenvalue system
$$L_{p,q} \begin{pmatrix} u \\ v \end{pmatrix} = \lambda \begin{pmatrix} u \\ v \end{pmatrix}$$
on $\mathbb{R}$ for continuous real potentials $p, q : \mathbb{R} \to \mathbb{R}$.

## Main declarations

- `Papers.«arxiv-2312.15866».existsUnique_classicalDiracSol`: Global existence and uniqueness of
  classical solutions on $\mathbb{R}$ with prescribed initial data $(u(0), v(0)) = (u_0, v_0)$.
- `Papers.«arxiv-2312.15866».existsUnique_classicalDiracSol_at`: Global existence and uniqueness
  on $\mathbb{R}$ with prescribed initial data $(u(x_0), v(x_0)) = (u_0, v_0)$ at any $x_0$.

## Source correspondence

- Standard linear ODE existence/uniqueness invoked in Sections 2 and 3 of `arXiv:2312.15866`
  (cf. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 2.2).
-/

public section

namespace Papers.arxiv_2312_15866

open Set Filter
open scoped Topology

private noncomputable def diracVecField (p q : ℝ → ℝ) (lam t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  ((lam - p t) * y.2 - q t * y.1, -(lam + p t) * y.1 + q t * y.2)

private lemma norm_diracVecField_le (p q : ℝ → ℝ) (lam t : ℝ) (y : ℝ × ℝ) :
    ‖diracVecField p q lam t y‖ ≤ (2 * |lam| + 2 * |p t| + 2 * |q t|) * ‖y‖ := by
  have hy1 : |y.1| ≤ ‖y‖ := Real.norm_eq_abs y.1 ▸ norm_fst_le y
  have hy2 : |y.2| ≤ ‖y‖ := Real.norm_eq_abs y.2 ▸ norm_snd_le y
  simp only [Prod.norm_def, max_le_iff, diracVecField, Real.norm_eq_abs]
  constructor
  · calc
      |(lam - p t) * y.2 - q t * y.1|
          ≤ |(lam - p t) * y.2| + |q t * y.1| := abs_sub _ _
      _ = |lam - p t| * |y.2| + |q t| * |y.1| := by rw [abs_mul, abs_mul]
      _ ≤ (|lam| + |p t|) * ‖y‖ + |q t| * ‖y‖ := by
        gcongr
        exact abs_sub _ _
      _ ≤ (2 * |lam| + 2 * |p t| + 2 * |q t|) * ‖y‖ := by
        nlinarith [norm_nonneg y, abs_nonneg lam, abs_nonneg (p t), abs_nonneg (q t)]
  · calc
      |-(lam + p t) * y.1 + q t * y.2|
          ≤ |-(lam + p t) * y.1| + |q t * y.2| := abs_add_le _ _
      _ = |lam + p t| * |y.1| + |q t| * |y.2| := by rw [abs_mul, abs_neg, abs_mul]
      _ ≤ (|lam| + |p t|) * ‖y‖ + |q t| * ‖y‖ := by
        gcongr
        exact abs_add_le _ _
      _ ≤ (2 * |lam| + 2 * |p t| + 2 * |q t|) * ‖y‖ := by
        nlinarith [norm_nonneg y, abs_nonneg lam, abs_nonneg (p t), abs_nonneg (q t)]

private lemma diracVecField_sub (p q : ℝ → ℝ) (lam t : ℝ) (y₁ y₂ : ℝ × ℝ) :
    diracVecField p q lam t y₁ - diracVecField p q lam t y₂ =
      diracVecField p q lam t (y₁ - y₂) := by
  ext <;> dsimp [diracVecField] <;> ring

private def boxClamp (R : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (max (-R) (min R y.1), max (-R) (min R y.2))

private lemma norm_boxClamp_le {R : ℝ} (hR : 0 ≤ R) (y : ℝ × ℝ) :
    ‖boxClamp R y‖ ≤ R := by
  have h1 : |max (-R) (min R y.1)| ≤ R := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have h2 : |max (-R) (min R y.2)| ≤ R := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  simp only [Prod.norm_def, max_le_iff, boxClamp, Real.norm_eq_abs]
  exact ⟨h1, h2⟩

private lemma boxClamp_eq_self {R : ℝ} {y : ℝ × ℝ} (hy : ‖y‖ ≤ R) :
    boxClamp R y = y := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at hy
  ext <;> dsimp [boxClamp]
  · rw [min_eq_right hy.1.2, max_eq_right hy.1.1]
  · rw [min_eq_right hy.2.2, max_eq_right hy.2.1]

private lemma lipschitzWith_boxClamp (R : ℝ) : LipschitzWith 1 (boxClamp R) := by
  have h1d : ∀ a b : ℝ, |max (-R) (min R a) - max (-R) (min R b)| ≤ |a - b| := by
    intro a b
    have hmin : |min R a - min R b| ≤ |a - b| := by
      simp only [min_def]
      split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    simp only [max_def]
    split_ifs at hmin ⊢ <;> rw [abs_le] at hmin ⊢ <;> constructor <;> linarith
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Prod.norm_def, max_le_iff, boxClamp,
    Real.norm_eq_abs]
  exact ⟨(h1d y.1 z.1).trans (le_max_left _ _), (h1d y.2 z.2).trans (le_max_right _ _)⟩

private lemma exists_classicalDiracSol_Icc {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (lam u₀ v₀ T : ℝ) (hT : 0 < T) :
    ∃ Y : ℝ → ℝ × ℝ,
      Y 0 = (u₀, v₀) ∧
      ∀ t ∈ Icc (-T) T,
        HasDerivWithinAt Y (diracVecField p q lam t (Y t)) (Icc (-T) T) t := by
  have hM_cont : Continuous (fun t ↦ 2 * |lam| + 2 * |p t| + 2 * |q t|) :=
    ((continuous_const.add (hp.abs.const_mul 2)).add (hq.abs.const_mul 2))
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -T ≤ T)) hM_cont.continuousOn
  set M₀ := 2 * |lam| + 2 * |p t_max| + 2 * |q t_max|
  set M := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ t ∈ Icc (-T) T, 2 * |lam| + 2 * |p t| + 2 * |q t| ≤ M :=
    fun t ht ↦ (ht_max ht).trans (le_max_left _ _)
  set y₀ : ℝ × ℝ := (u₀, v₀)
  set R_max := (‖y₀‖ + 1) * Real.exp (M * (2 * T))
  have hR_pos : 0 < R_max := by positivity
  set F : ℝ → ℝ × ℝ → ℝ × ℝ := fun t y ↦ diracVecField p q lam t (boxClamp R_max y)
  set L := M * R_max
  have hL_nonneg : 0 ≤ L := by positivity
  have hF_lip : ∀ t ∈ Icc (-T) T, LipschitzWith (Real.toNNReal M) (F t) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.coe_toNNReal _ (le_of_lt hM_pos), dist_eq_norm, dist_eq_norm]
    dsimp [F]
    rw [diracVecField_sub]
    calc
      ‖diracVecField p q lam t (boxClamp R_max y₁ - boxClamp R_max y₂)‖
          ≤ (2 * |lam| + 2 * |p t| + 2 * |q t|) * ‖boxClamp R_max y₁ - boxClamp R_max y₂‖ :=
            norm_diracVecField_le p q lam t _
      _ ≤ M * ‖y₁ - y₂‖ := by
            have hlip := (lipschitzWith_boxClamp R_max).dist_le_mul y₁ y₂
            rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
            gcongr
            exact hM_bound t ht
  have hF_bound : ∀ t ∈ Icc (-T) T, ∀ y : ℝ × ℝ, ‖F t y‖ ≤ L := by
    intro t ht y
    dsimp [F, L]
    calc
      ‖diracVecField p q lam t (boxClamp R_max y)‖
          ≤ (2 * |lam| + 2 * |p t| + 2 * |q t|) * ‖boxClamp R_max y‖ :=
            norm_diracVecField_le p q lam t _
      _ ≤ M * R_max := by
            gcongr
            · exact hM_bound t ht
            · exact norm_boxClamp_le (le_of_lt hR_pos) y
  have hF_cont : ∀ y : ℝ × ℝ, ContinuousOn (F · y) (Icc (-T) T) := by
    intro y
    have h1 : Continuous fun t : ℝ ↦
        (lam - p t) * (boxClamp R_max y).2 - q t * (boxClamp R_max y).1 :=
      ((continuous_const.sub hp).mul continuous_const).sub (hq.mul continuous_const)
    have h2 : Continuous fun t : ℝ ↦
        -(lam + p t) * (boxClamp R_max y).1 + q t * (boxClamp R_max y).2 :=
      (((continuous_const.add hp).neg).mul continuous_const).add (hq.mul continuous_const)
    exact (h1.prodMk h2).continuousOn
  have ht₀ : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, le_of_lt hT⟩
  have hPL : IsPicardLindelof F ⟨0, ht₀⟩ y₀ (Real.toNNReal (L * (2 * T))) 0
      (Real.toNNReal L) (Real.toNNReal M) :=
    { lipschitzOnWith := fun t ht ↦ (hF_lip t ht).lipschitzOnWith
      continuousOn := fun y _ ↦ hF_cont y
      norm_le := fun t ht y _ ↦ by
        rw [Real.coe_toNNReal _ hL_nonneg]
        exact hF_bound t ht y
      mul_max_le := by
        rw [Real.coe_toNNReal _ hL_nonneg, Real.coe_toNNReal _ (by positivity)]
        simp only [tsub_zero, NNReal.coe_zero]
        have hmax : max T (0 - -T) ≤ 2 * T := max_le (by linarith) (by linarith)
        nlinarith }
  obtain ⟨Y, hY0, hY_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change Y 0 = y₀ at hY0
  have hY_cont : ContinuousOn Y (Icc (-T) T) := fun s hs ↦ (hY_deriv s hs).continuousWithinAt
  have hY_norm : ∀ t ∈ Icc (-T) T, ‖Y t‖ ≤ R_max := by
    intro t ht
    have hgron_bound : ∀ s ∈ Ico (0 : ℝ) T, ‖F s (Y s)‖ ≤ M * ‖Y s‖ + 0 := by
      intro s hs
      rw [add_zero]
      calc
        ‖F s (Y s)‖ ≤ M * ‖boxClamp R_max (Y s)‖ :=
          (norm_diracVecField_le p q lam s _).trans
            (mul_le_mul_of_nonneg_right (hM_bound s ⟨by linarith [hs.1], hs.2.le⟩) (norm_nonneg _))
        _ ≤ M * ‖Y s‖ := by
          have hlip := (lipschitzWith_boxClamp R_max).dist_le_mul (Y s) 0
          have h0 : boxClamp R_max 0 = 0 := by ext <;> simp [boxClamp, hR_pos.le]
          rw [h0, NNReal.coe_one, one_mul, dist_zero_right, dist_zero_right] at hlip
          exact mul_le_mul_of_nonneg_left hlip (le_of_lt hM_pos)
    have hgron_fwd : ∀ s ∈ Icc (0 : ℝ) T, ‖Y s‖ ≤ gronwallBound ‖y₀‖ M 0 (s - 0) := by
      refine norm_le_gronwallBound_of_norm_deriv_right_le
        (hY_cont.mono (Icc_subset_Icc_left (by linarith)))
        (fun s hs ↦ ?_) (by rw [hY0]) hgron_bound
      have hs_Ioo : s ∈ Ioo (-T) T := ⟨by linarith [hs.1], hs.2⟩
      exact ((hY_deriv s (Ioo_subset_Icc_self hs_Ioo)).hasDerivAt
        (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)).hasDerivWithinAt
    have hgron_left : ∀ s ∈ Icc (0 : ℝ) T, ‖Y (-s)‖ ≤ gronwallBound ‖y₀‖ M 0 (s - 0) := by
      refine norm_le_gronwallBound_of_norm_deriv_right_le
        (f' := fun s ↦ -F (-s) (Y (-s))) ?_ (fun s hs ↦ ?_)
        (by rw [neg_zero, hY0]) (fun s hs ↦ ?_)
      · exact hY_cont.comp continuous_neg.continuousOn
          (fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      · have hs_Ioo : -s ∈ Ioo (-T) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hd0 : HasDerivAt Y (F (-s) (Y (-s))) (-s) :=
          (hY_deriv (-s) (Ioo_subset_Icc_self hs_Ioo)).hasDerivAt
            (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
        have hcomp : HasDerivAt (fun r ↦ Y (-r)) (-F (-s) (Y (-s))) s := by
          convert hd0.scomp s (hasDerivAt_neg s) using 1
          · rfl
          · simp
        exact hcomp.hasDerivWithinAt
      · rw [add_zero]
        calc
          ‖-F (-s) (Y (-s))‖ = ‖F (-s) (Y (-s))‖ := norm_neg _
          _ ≤ M * ‖boxClamp R_max (Y (-s))‖ :=
            (norm_diracVecField_le p q lam (-s) _).trans
              (mul_le_mul_of_nonneg_right
                (hM_bound (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) (norm_nonneg _))
          _ ≤ M * ‖Y (-s)‖ := by
            have hlip := (lipschitzWith_boxClamp R_max).dist_le_mul (Y (-s)) 0
            have h0 : boxClamp R_max 0 = 0 := by ext <;> simp [boxClamp, hR_pos.le]
            rw [h0, NNReal.coe_one, one_mul, dist_zero_right, dist_zero_right] at hlip
            exact mul_le_mul_of_nonneg_left hlip (le_of_lt hM_pos)
    by_cases hts : 0 ≤ t
    · calc
        ‖Y t‖ ≤ gronwallBound ‖y₀‖ M 0 (t - 0) := hgron_fwd t ⟨hts, ht.2⟩
        _ = ‖y₀‖ * Real.exp (M * t) := by rw [gronwallBound_ε0, sub_zero]
        _ ≤ R_max := by
          dsimp [R_max]
          have hexp : Real.exp (M * t) ≤ Real.exp (M * (2 * T)) :=
            Real.exp_le_exp.mpr (by nlinarith [ht.2])
          nlinarith [norm_nonneg y₀, Real.exp_pos (M * (2 * T))]
    · push Not at hts
      have hnt : -t ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith [ht.1]⟩
      calc
        ‖Y t‖ = ‖Y (-(-t))‖ := by ring_nf
        _ ≤ gronwallBound ‖y₀‖ M 0 (-t - 0) := hgron_left (-t) hnt
        _ = ‖y₀‖ * Real.exp (M * (-t)) := by rw [gronwallBound_ε0, sub_zero]
        _ ≤ R_max := by
          dsimp [R_max]
          have hexp : Real.exp (M * (-t)) ≤ Real.exp (M * (2 * T)) :=
            Real.exp_le_exp.mpr (by nlinarith [ht.1])
          nlinarith [norm_nonneg y₀, Real.exp_pos (M * (2 * T))]
  refine ⟨Y, hY0, fun t ht ↦ ?_⟩
  have hd := hY_deriv t ht
  dsimp [F] at hd
  rw [boxClamp_eq_self (hY_norm t ht)] at hd
  exact hd

/-- Global existence and uniqueness of classical solutions to $L_{p,q}(u, v)^T = \lambda (u, v)^T$
on $\mathbb{R}$ for continuous potentials $p, q : \mathbb{R} \to \mathbb{R}$ and any initial
data $(u(0), v(0)) = (u_0, v_0)$. -/
theorem existsUnique_classicalDiracSol {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (lam u₀ v₀ : ℝ) :
    ∃! uv : (ℝ → ℝ) × (ℝ → ℝ),
      uv.1 0 = u₀ ∧ uv.2 0 = v₀ ∧
      ∀ x : ℝ,
        HasDerivAt uv.1 ((lam - p x) * uv.2 x - q x * uv.1 x) x ∧
        HasDerivAt uv.2 (-(lam + p x) * uv.1 x + q x * uv.2 x) x := by
  have hex_n : ∀ n : ℕ, ∃ Y : ℝ → ℝ × ℝ,
      Y 0 = (u₀, v₀) ∧
      ∀ t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ),
        HasDerivWithinAt Y (diracVecField p q lam t (Y t))
          (Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) t :=
    fun n ↦ exists_classicalDiracSol_Icc hp hq lam u₀ v₀ (n + 1 : ℝ) (by positivity)
  choose Yn hYn0 hYn_deriv using hex_n
  have hcompat : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (-(m + 1 : ℝ)) (m + 1 : ℝ), Yn m t = Yn n t := by
    intro m n hmn t ht
    have hmn' : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
    have hsub : Icc (-(m + 1 : ℝ)) (m + 1 : ℝ) ⊆ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) :=
      Icc_subset_Icc (by linarith) hmn'
    have hM_cont : Continuous (fun s ↦ 2 * |lam| + 2 * |p s| + 2 * |q s|) :=
      ((continuous_const.add (hp.abs.const_mul 2)).add (hq.abs.const_mul 2))
    obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : -(m + 1 : ℝ) ≤ m + 1)) hM_cont.continuousOn
    set K := Real.toNNReal (max (2 * |lam| + 2 * |p s_max| + 2 * |q s_max|) 0)
    have hlip : ∀ s ∈ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ),
        LipschitzOnWith K (diracVecField p q lam s) univ := by
      intro s hs
      refine LipschitzOnWith.of_dist_le_mul fun y₁ _ y₂ _ ↦ ?_
      rw [Real.coe_toNNReal _ (le_max_right _ _), dist_eq_norm, dist_eq_norm, diracVecField_sub]
      exact (norm_diracVecField_le p q lam s _).trans
        (mul_le_mul_of_nonneg_right ((hs_max (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))
          (norm_nonneg _))
    have heqOn := ODE_solution_unique_of_mem_Icc hlip
      (⟨by linarith, by positivity⟩ : (0 : ℝ) ∈ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ))
      (fun s hs ↦ (hYn_deriv m s hs).continuousWithinAt)
      (fun s hs ↦ (hYn_deriv m s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2))
      (fun _ _ ↦ trivial)
      (ContinuousOn.mono (fun s hs ↦ (hYn_deriv n s hs).continuousWithinAt) hsub)
      (fun s hs ↦ (hYn_deriv n s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds (by linarith [hs.1, hmn']) (lt_of_lt_of_le hs.2 hmn')))
      (fun _ _ ↦ trivial)
      (by rw [hYn0 m, hYn0 n])
    exact heqOn ht
  let idx : ℝ → ℕ := fun x ↦ Nat.ceil |x|
  have hmem_idx : ∀ x : ℝ, x ∈ Icc (-(idx x + 1 : ℝ)) (idx x + 1 : ℝ) := by
    intro x
    have hle : |x| ≤ (idx x : ℝ) := Nat.le_ceil |x|
    rw [abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  let u : ℝ → ℝ := fun x ↦ (Yn (idx x) x).1
  let v : ℝ → ℝ := fun x ↦ (Yn (idx x) x).2
  have hu0 : u 0 = u₀ := by
    have h0 : idx 0 = 0 := by simp [idx]
    simp [u, h0, hYn0 0]
  have hv0 : v 0 = v₀ := by
    have h0 : idx 0 = 0 := by simp [idx]
    simp [v, h0, hYn0 0]
  have hderiv_all : ∀ x : ℝ,
      HasDerivAt u ((lam - p x) * v x - q x * u x) x ∧
      HasDerivAt v (-(lam + p x) * u x + q x * v x) x := by
    intro x
    set n := idx x + 1
    have hx_Ioo : x ∈ Ioo (-(n : ℝ)) (n : ℝ) := by
      have hle : |x| ≤ (idx x : ℝ) := Nat.le_ceil |x|
      rw [abs_le] at hle
      dsimp [n]; push_cast; constructor <;> linarith
    have hx_Icc : x ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) :=
      ⟨by linarith [hx_Ioo.1], by linarith [hx_Ioo.2]⟩
    have hdY : HasDerivAt (Yn n) (diracVecField p q lam x (Yn n x)) x :=
      (hYn_deriv n x hx_Icc).hasDerivAt (Icc_mem_nhds (by linarith [hx_Ioo.1])
        (by linarith [hx_Ioo.2]))
    have hev : (fun t ↦ Yn n t) =ᶠ[𝓝 x] (fun t ↦ (u t, v t)) := by
      have hnhds : Ioo (-(n : ℝ)) (n : ℝ) ∈ 𝓝 x := Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2
      filter_upwards [hnhds] with t ht
      have ht_le : |t| ≤ (n : ℝ) := by
        rw [abs_le]
        exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hidx_le : idx t ≤ n := Nat.ceil_le.mpr ht_le
      have hmem_t : t ∈ Icc (-(idx t + 1 : ℝ)) (idx t + 1 : ℝ) := hmem_idx t
      ext
      · exact (hcompat (idx t) n hidx_le t hmem_t).symm ▸ rfl
      · exact (hcompat (idx t) n hidx_le t hmem_t).symm ▸ rfl
    have hdUV := hdY.congr_of_eventuallyEq hev.symm
    have hxn : Yn n x = (u x, v x) := hev.self_of_nhds
    rw [hxn] at hdUV
    exact ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hdUV),
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hdUV)⟩
  refine ⟨(u, v), ⟨hu0, hv0, hderiv_all⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu'0, hv'0, hderiv'⟩
  have huniq_step : ∀ x : ℝ, u' x = u x ∧ v' x = v x := by
    intro x
    set n := idx x + 1
    have hx_Icc : x ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
      have hle : |x| ≤ (idx x : ℝ) := Nat.le_ceil |x|
      rw [abs_le] at hle
      dsimp [n]; push_cast; constructor <;> linarith
    have hM_cont : Continuous (fun s ↦ 2 * |lam| + 2 * |p s| + 2 * |q s|) :=
      ((continuous_const.add (hp.abs.const_mul 2)).add (hq.abs.const_mul 2))
    obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : -(n + 1 : ℝ) ≤ n + 1)) hM_cont.continuousOn
    set K := Real.toNNReal (max (2 * |lam| + 2 * |p s_max| + 2 * |q s_max|) 0)
    have hlip : ∀ s ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ),
        LipschitzOnWith K (diracVecField p q lam s) univ := by
      intro s hs
      refine LipschitzOnWith.of_dist_le_mul fun y₁ _ y₂ _ ↦ ?_
      rw [Real.coe_toNNReal _ (le_max_right _ _), dist_eq_norm, dist_eq_norm, diracVecField_sub]
      exact (norm_diracVecField_le p q lam s _).trans
        (mul_le_mul_of_nonneg_right ((hs_max (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))
          (norm_nonneg _))
    have hd1 : ∀ s : ℝ, HasDerivAt (fun t ↦ (u' t, v' t))
        (diracVecField p q lam s (u' s, v' s)) s :=
      fun s ↦ (hderiv' s).1.prodMk (hderiv' s).2
    have hd2 : ∀ s : ℝ, HasDerivAt (fun t ↦ (u t, v t))
        (diracVecField p q lam s (u s, v s)) s :=
      fun s ↦ (hderiv_all s).1.prodMk (hderiv_all s).2
    have heqOn := ODE_solution_unique_of_mem_Icc hlip
      (⟨by linarith, by positivity⟩ : (0 : ℝ) ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))
      (fun s _ ↦ (hd1 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hd1 s)
      (fun _ _ ↦ trivial)
      (fun s _ ↦ (hd2 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hd2 s)
      (fun _ _ ↦ trivial)
      (Prod.ext (hu'0.trans hu0.symm) (hv'0.trans hv0.symm))
    exact Prod.mk.inj (heqOn hx_Icc)
  ext x
  · exact (huniq_step x).1
  · exact (huniq_step x).2

/-- Global existence and uniqueness of classical solutions to $L_{p,q}(u, v)^T = \lambda (u, v)^T$
on $\mathbb{R}$ with initial data $(u(x_0), v(x_0)) = (u_0, v_0)$ at an arbitrary point $x_0$. -/
theorem existsUnique_classicalDiracSol_at {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (lam x₀ u₀ v₀ : ℝ) :
    ∃! uv : (ℝ → ℝ) × (ℝ → ℝ),
      uv.1 x₀ = u₀ ∧ uv.2 x₀ = v₀ ∧
      ∀ x : ℝ,
        HasDerivAt uv.1 ((lam - p x) * uv.2 x - q x * uv.1 x) x ∧
        HasDerivAt uv.2 (-(lam + p x) * uv.1 x + q x * uv.2 x) x := by
  obtain ⟨⟨u_s, v_s⟩, ⟨hu0, hv0, hderiv_s⟩, huniq_s⟩ :=
    existsUnique_classicalDiracSol (hp.comp (continuous_add_const x₀))
      (hq.comp (continuous_add_const x₀)) lam u₀ v₀
  refine ⟨(fun x ↦ u_s (x - x₀), fun x ↦ v_s (x - x₀)),
    ⟨by simpa using hu0, by simpa using hv0, fun x ↦ ?_⟩, ?_⟩
  · have hd1 := ((hderiv_s (x - x₀)).1.comp x ((hasDerivAt_id x).sub_const x₀))
    have hd2 := ((hderiv_s (x - x₀)).2.comp x ((hasDerivAt_id x).sub_const x₀))
    simp only [Function.comp_def, id_eq, sub_add_cancel, mul_one] at hd1 hd2
    exact ⟨hd1, hd2⟩
  · rintro ⟨u', v'⟩ ⟨hu'0, hv'0, hderiv'⟩
    have hshift : (fun t ↦ u' (t + x₀), fun t ↦ v' (t + x₀)) = (u_s, v_s) := by
      refine huniq_s (fun t ↦ u' (t + x₀), fun t ↦ v' (t + x₀))
        ⟨by simpa using hu'0, by simpa using hv'0, fun t ↦ ?_⟩
      have hd1 := ((hderiv' (t + x₀)).1.comp t ((hasDerivAt_id t).add_const x₀))
      have hd2 := ((hderiv' (t + x₀)).2.comp t ((hasDerivAt_id t).add_const x₀))
      simp only [Function.comp_def, id_eq, mul_one] at hd1 hd2
      exact ⟨hd1, hd2⟩
    rcases Prod.mk.inj hshift with ⟨hu_eq, hv_eq⟩
    ext x
    · have h := congrFun hu_eq (x - x₀)
      simpa [sub_add_cancel] using h
    · have h := congrFun hv_eq (x - x₀)
      simpa [sub_add_cancel] using h

end Papers.arxiv_2312_15866
