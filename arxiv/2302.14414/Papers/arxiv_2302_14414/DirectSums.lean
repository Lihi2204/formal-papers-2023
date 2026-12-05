module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "On the transfinite
   symmetric strong diameter two property", arXiv:2302.14414, https://arxiv.org/abs/2302.14414v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14414.Defs
public import PaperLib.Analysis.C0DirectSum.Defs
public import PaperLib.Analysis.LocallyConvex.Reflexive
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.SetTheory.Cardinal.Cofinality.Basic

import PaperLib.Analysis.C0DirectSum.Theory
import PaperLib.Analysis.NormedSpace.LpDirectSum.UniformConvex
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Stability of the Transfinite $\mathrm{SSD2P}$ Under Direct Sums

This module formalizes Section 2.1 of Stefano Ciaci,
*On the transfinite symmetric strong diameter two property* (`arXiv:2302.14414`), characterizing
when countable $c_0$-direct sums and arbitrary $\ell_\infty$-direct sums enjoy
$\mathrm{SSD2P}_\kappa$ for $\kappa > \aleph_0$, deriving the binary $\ell_\infty$-sum
corollary, and proving that $c_0(\mathbb{N}, \ell_{n+2}(\alpha))$ and
$\ell_\infty(\mathbb{N}, \ell_{n+2}(\alpha))$ (each factor $\ell_{n+2}(\alpha)$ being reflexive
and uniformly convex for every $n \in \mathbb{N}$) enjoy $\mathrm{SSD2P}_\kappa$.

## Main declarations

- `Papers.arxiv_2302_14414.c0_sum_hasTransfiniteSSD2P`,
  `Papers.arxiv_2302_14414.c0_sum_hasTransfiniteSSD2P_iff`: characterization of
  $\mathrm{SSD2P}_\kappa$ for $c_0(\mathbb{N}, X_n)$.
- `Papers.arxiv_2302_14414.lp_infty_sum_hasTransfiniteSSD2P`,
  `Papers.arxiv_2302_14414.lp_infty_sum_hasTransfiniteSSD2P_iff`: characterization of
  $\mathrm{SSD2P}_\kappa$ for $\ell_\infty(\mathscr{A}, X_\alpha)$.
- `Papers.arxiv_2302_14414.prod_hasTransfiniteSSD2P_iff`: binary $\ell_\infty$-sum corollary
  `\label{corollary: direct sum}`.
- `Papers.arxiv_2302_14414.example_lp_uniformConvex_and_reflexive`,
  `Papers.arxiv_2302_14414.example_c0_sum_lp_hasTransfiniteSSD2P`,
  `Papers.arxiv_2302_14414.example_lp_infty_sum_lp_hasTransfiniteSSD2P`:
  `\label{example: c_0(ell_n) SSD2P}`.

## Source correspondence

- `main.tex`, `\label{subsection: direct sums}` (lines 156–236).

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped Cardinal ENNReal Topology

namespace Papers.arxiv_2302_14414

universe u v

/-! ### Dual coordinates and partial sums on countable `C0DirectSum` -/

section CountableC0Sum

variable {X : ℕ → Type u} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]

private noncomputable def c0DualCoord (xStar : StrongDual ℝ (C0DirectSum ℝ X)) (n : ℕ) :
    StrongDual ℝ (X n) :=
  xStar.comp (C0DirectSum.single (𝕜 := ℝ) n)

private lemma c0DualCoord_apply (xStar : StrongDual ℝ (C0DirectSum ℝ X)) (n : ℕ) (v : X n) :
    c0DualCoord xStar n v = xStar (C0DirectSum.single (𝕜 := ℝ) n v) :=
  rfl

private lemma norm_sum_c0Single_le {s : Finset ℕ} {v : ∀ n, X n}
    (hv : ∀ n ∈ s, ‖v n‖ ≤ 1) :
    ‖∑ n ∈ s, C0DirectSum.single (𝕜 := ℝ) n (v n)‖ ≤ 1 := by
  refine (C0DirectSum.norm_le_iff zero_le_one).2 fun k ↦ ?_
  rw [C0DirectSum.sum_apply]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single k]
    · simpa using hv k hk
    · intro n _ hnk; exact C0DirectSum.single_eq_of_ne (Ne.symm hnk) (v n)
    · intro habs; exact absurd hk habs
  · rw [Finset.sum_eq_zero fun n hn ↦ C0DirectSum.single_eq_of_ne
        (fun h : k = n ↦ hk (h ▸ hn)) (v n), norm_zero]
    exact zero_le_one

private lemma exists_sphere_eval_gt_of_lt_opNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : StrongDual ℝ E) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ‖f‖) :
    ∃ v ∈ Metric.sphere (0 : E) 1, r < f v := by
  obtain ⟨w, hw⟩ := f.exists_mul_lt_of_lt_opNorm hr0 hr
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle
    have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w)
    rw [hw0, norm_eq_zero.mp hw0, map_zero, norm_zero, mul_zero] at hw
    exact lt_irrefl 0 hw
  let sgn : ℝ := if 0 ≤ f w then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let v : E := (sgn * ‖w‖⁻¹) • w
  refine ⟨v, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, Real.norm_eq_abs, hsgn_abs, one_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · have hmul : sgn * f w = |f w| := by
      dsimp [sgn]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hfv : f v = |f w| * ‖w‖⁻¹ := by
      dsimp [v]; rw [map_smul, smul_eq_mul, mul_comm sgn ‖w‖⁻¹, mul_assoc, hmul, mul_comm]
    have hlt : r < |f w| * ‖w‖⁻¹ := by
      rw [← Real.norm_eq_abs]; exact (lt_mul_inv_iff₀ hw_pos).mpr hw
    exact hfv ▸ hlt

private lemma memℓp_one_c0DualCoord (xStar : StrongDual ℝ (C0DirectSum ℝ X)) :
    Memℓp (c0DualCoord xStar) 1 := by
  have heq : c0DualCoord xStar = ⇑((C0DirectSum.dualEquiv ℝ X).symm xStar) := by
    ext n v
    exact (C0DirectSum.dualEquiv_symm_apply xStar n).symm ▸ rfl
  rw [heq]
  exact ((C0DirectSum.dualEquiv ℝ X).symm xStar).2

private lemma norm_eq_tsum_c0DualCoord (xStar : StrongDual ℝ (C0DirectSum ℝ X)) :
    ‖xStar‖ = ∑' n : ℕ, ‖c0DualCoord xStar n‖ := by
  have hnorm : ‖(C0DirectSum.dualEquiv ℝ X).symm xStar‖ = ‖xStar‖ :=
    (C0DirectSum.dualEquiv ℝ X).symm.norm_map xStar
  rw [← hnorm, lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < ENNReal.toReal 1)]
  simp only [ENNReal.toReal_one, div_self one_ne_zero, Real.rpow_one]
  refine tsum_congr fun n ↦ ?_
  rw [C0DirectSum.dualEquiv_symm_apply xStar n]
  rfl

private noncomputable def c0SingleDual (n : ℕ) (f : StrongDual ℝ (X n)) :
    StrongDual ℝ (C0DirectSum ℝ X) :=
  f.comp (C0DirectSum.proj ℝ X n)

private lemma c0SingleDual_apply (n : ℕ) (f : StrongDual ℝ (X n)) (x : C0DirectSum ℝ X) :
    c0SingleDual n f x = f (x n) :=
  rfl

private lemma norm_c0SingleDual (n : ℕ) (f : StrongDual ℝ (X n)) :
    ‖c0SingleDual n f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact (f.opNorm_comp_le (C0DirectSum.proj ℝ X n)).trans
      (mul_le_of_le_one_right (norm_nonneg f) (C0DirectSum.norm_proj_le n))
  · refine f.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    have h := (c0SingleDual n f).le_opNorm (C0DirectSum.single (𝕜 := ℝ) n v)
    simpa [c0SingleDual_apply] using h

end CountableC0Sum

/-! ### Theorem 2.1 -/

section TheoremC0Sums

variable {X : ℕ → Type u} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]

private lemma exists_ball_eval_ge_sqrt_mul_norm {n : ℕ} (f : StrongDual ℝ (X n)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ v ∈ Metric.closedBall (0 : X n) 1, r * ‖f‖ ≤ f v := by
  by_cases hf0 : f = 0
  · refine ⟨0, by simp, ?_⟩; simp [hf0]
  · obtain ⟨v, hv_sph, hfv⟩ :=
      exists_sphere_eval_gt_of_lt_opNorm f (mul_nonneg hr0 (norm_nonneg f))
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr hf0) hr1)
    exact ⟨v, Metric.sphere_subset_closedBall hv_sph, hfv.le⟩

/-- Forward direction of Theorem 2.1: if for every `r ∈ [0, 1)`
some component `X n` satisfies the `r`-approximate $\mathrm{SSD2P}_\kappa$ condition, then
`C0DirectSum ℝ X` enjoys $\mathrm{SSD2P}_\kappa$. -/
theorem c0_sum_hasTransfiniteSSD2P {κ : Cardinal.{u}}
    (happrox : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∃ n : ℕ,
      ∀ (A : Set (StrongDual ℝ (X n))), A ⊆ Metric.sphere 0 1 → #A < κ →
        ∃ (B : Set (X n)) (y : X n),
          B ⊆ Metric.closedBall 0 1 ∧
          RNorms B A r ∧
          y ∈ Metric.closedBall 0 1 ∧
          (∀ x ∈ B, x + y ∈ Metric.closedBall 0 1 ∧ x - y ∈ Metric.closedBall 0 1) ∧
          r ≤ ‖y‖) :
    HasTransfiniteSSD2P (C0DirectSum ℝ X) κ := by
  classical
  intro A hA hAcard ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨{0}, 0, by simp, fun f _ ↦ ⟨0, mem_singleton 0, by simp; linarith⟩,
      by simp, fun x hx ↦ by simp [mem_singleton_iff.mp hx], by simp; linarith⟩
  push Not at hε1
  let r0 : ℝ := Real.sqrt (1 - ε)
  have hr0_nonneg : 0 ≤ r0 := Real.sqrt_nonneg _
  have hr0_lt : r0 < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  obtain ⟨m, hm⟩ := happrox r0 ⟨hr0_nonneg, hr0_lt⟩
  let normCoord (f : StrongDual ℝ (C0DirectSum ℝ X)) : StrongDual ℝ (X m) :=
    ‖c0DualCoord f m‖⁻¹ • c0DualCoord f m
  let Am : Set (StrongDual ℝ (X m)) := normCoord '' {f ∈ A | c0DualCoord f m ≠ 0}
  have hAm_sph : Am ⊆ Metric.sphere 0 1 := by
    rintro _ ⟨f, ⟨_, hf0⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf0)]
  have hAm_card : #Am < κ :=
    (Cardinal.mk_image_le).trans_lt
      ((Cardinal.mk_subtype_mono (p := fun f ↦ f ∈ A ∧ c0DualCoord f m ≠ 0)
        (q := fun f ↦ f ∈ A) fun _ h ↦ h.1).trans_lt hAcard)
  obtain ⟨Bm, ym, hBm_ball, hBm_norms, hym_ball, hBm_ym, hym_norm⟩ := hm Am hAm_sph hAm_card
  have hx_m_choice : ∀ f : A, ∃ xm ∈ Metric.closedBall (0 : X m) 1,
      xm + ym ∈ Metric.closedBall (0 : X m) 1 ∧
      xm - ym ∈ Metric.closedBall (0 : X m) 1 ∧
      r0 * ‖c0DualCoord f.1 m‖ ≤ c0DualCoord f.1 m xm := by
    intro f
    by_cases hfm : c0DualCoord f.1 m = 0
    · refine ⟨0, by simp, ?_, ?_, by simp [hfm]⟩
      · simpa using hym_ball
      · simpa using hym_ball
    · obtain ⟨xm, hxm_B, hxm_eval⟩ := hBm_norms (normCoord f.1) ⟨f.1, ⟨f.2, hfm⟩, rfl⟩
      refine ⟨xm, hBm_ball hxm_B, (hBm_ym xm hxm_B).1, (hBm_ym xm hxm_B).2, ?_⟩
      dsimp [normCoord] at hxm_eval
      rw [smul_apply, smul_eq_mul, inv_mul_eq_div,
        le_div_iff₀ (norm_pos_iff.mpr hfm)] at hxm_eval
      exact hxm_eval
  choose xm hxm_ball hxm_add hxm_sub hxm_eval using hx_m_choice
  choose xn hxn_ball hxn_eval using fun (p : ℕ × A) ↦
    exists_ball_eval_ge_sqrt_mul_norm (c0DualCoord p.2.1 p.1) hr0_nonneg hr0_lt
  have htail_choice : ∀ f : A, ∃ Nf : ℕ, m ≤ Nf ∧
      r0 ≤ ∑ n ∈ Finset.range (Nf + 1), ‖c0DualCoord f.1 n‖ := by
    intro f
    have hsumm : Summable fun n : ℕ ↦ ‖c0DualCoord f.1 n‖ := by
      simpa using (memℓp_one_c0DualCoord f.1).summable (by norm_num)
    have htsum : ∑' n : ℕ, ‖c0DualCoord f.1 n‖ = 1 := by
      rw [← norm_eq_tsum_c0DualCoord]; simpa using hA f.2
    have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), ‖c0DualCoord f.1 n‖)
        atTop (𝓝 1) := by
      rw [← htsum]
      exact (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hev := (tendsto_order.mp hlim).1 r0 hr0_lt
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N0, hN0⟩ := hev
    refine ⟨max m N0, le_max_left m N0, (hN0 (max m N0) (le_max_right m N0)).le⟩
  choose Nf hNf_ge hNf_sum using htail_choice
  let xVec (f : A) : C0DirectSum ℝ X :=
    ∑ n ∈ Finset.range (Nf f + 1),
      C0DirectSum.single (𝕜 := ℝ) n (if h : n = m then h ▸ xm f else xn (n, f))
  let yVec : C0DirectSum ℝ X := C0DirectSum.single (𝕜 := ℝ) m ym
  refine ⟨Set.range xVec, yVec, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine norm_sum_c0Single_le fun n _ ↦ ?_
    split_ifs with hnm
    · subst hnm; simpa using hxm_ball f
    · simpa using hxn_ball (n, f)
  · intro f hf
    refine ⟨xVec ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, ?_⟩
    have heval : f (xVec ⟨f, hf⟩) =
        ∑ n ∈ Finset.range (Nf ⟨f, hf⟩ + 1),
          c0DualCoord f n (if h : n = m then h ▸ xm ⟨f, hf⟩ else xn (n, ⟨f, hf⟩)) := by
      simp [xVec, map_sum, c0DualCoord_apply]
    rw [heval]
    calc 1 - ε = r0 * r0 := (Real.mul_self_sqrt (by linarith)).symm
      _ ≤ r0 * ∑ n ∈ Finset.range (Nf ⟨f, hf⟩ + 1), ‖c0DualCoord f n‖ :=
          mul_le_mul_of_nonneg_left (hNf_sum ⟨f, hf⟩) hr0_nonneg
      _ = ∑ n ∈ Finset.range (Nf ⟨f, hf⟩ + 1), r0 * ‖c0DualCoord f n‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ Finset.range (Nf ⟨f, hf⟩ + 1),
            c0DualCoord f n (if h : n = m then h ▸ xm ⟨f, hf⟩ else xn (n, ⟨f, hf⟩)) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          split_ifs with hnm
          · subst hnm; exact hxm_eval ⟨f, hf⟩
          · exact hxn_eval (n, ⟨f, hf⟩)
  · rw [mem_closedBall_zero_iff]; simpa [yVec] using hym_ball
  · rintro _ ⟨f, rfl⟩
    have hm_mem : m ∈ Finset.range (Nf f + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hNf_ge f))
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hadd : xVec f + yVec =
          ∑ n ∈ Finset.range (Nf f + 1),
            C0DirectSum.single (𝕜 := ℝ) n (if h : n = m then h ▸ (xm f + ym) else xn (n, f)) := by
        dsimp [xVec, yVec]
        rw [← Finset.sum_erase_add _ _ hm_mem, ← Finset.sum_erase_add _ _ hm_mem]
        simp only [↓reduceDIte, add_assoc]
        congr 1
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnm : n ≠ m := Finset.ne_of_mem_erase hn
          simp [hnm]
        · exact (map_add (C0DirectSum.single (𝕜 := ℝ) m) (xm f) ym).symm
      rw [hadd]
      refine norm_sum_c0Single_le fun n _ ↦ ?_
      split_ifs with hnm
      · subst hnm; simpa using hxm_add f
      · simpa using hxn_ball (n, f)
    · rw [mem_closedBall_zero_iff]
      have hsub : xVec f - yVec =
          ∑ n ∈ Finset.range (Nf f + 1),
            C0DirectSum.single (𝕜 := ℝ) n (if h : n = m then h ▸ (xm f - ym) else xn (n, f)) := by
        dsimp [xVec, yVec]
        rw [← Finset.sum_erase_add _ _ hm_mem, ← Finset.sum_erase_add _ _ hm_mem]
        simp only [↓reduceDIte, add_sub_assoc]
        congr 1
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnm : n ≠ m := Finset.ne_of_mem_erase hn
          simp [hnm]
        · exact (map_sub (C0DirectSum.single (𝕜 := ℝ) m) (xm f) ym).symm
      rw [hsub]
      refine norm_sum_c0Single_le fun n _ ↦ ?_
      split_ifs with hnm
      · subst hnm; simpa using hxm_sub f
      · simpa using hxn_ball (n, f)
  · dsimp [yVec]; rw [C0DirectSum.norm_single]
    exact (le_of_lt (by
      have hsq : r0 ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
      nlinarith [norm_nonneg r0] : 1 - ε < r0)).trans hym_norm

/-- Full characterization of $\mathrm{SSD2P}_\kappa$ for $c_0(\mathbb{N}, X_n)$ when
$\mathrm{cf}(\kappa) > \aleph_0$. -/
theorem c0_sum_hasTransfiniteSSD2P_iff {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hcof : ℵ₀ < κ.ord.cof) :
    HasTransfiniteSSD2P (C0DirectSum ℝ X) κ ↔
      ∀ r ∈ Set.Ico (0 : ℝ) 1, ∃ n : ℕ,
        ∀ (A : Set (StrongDual ℝ (X n))), A ⊆ Metric.sphere 0 1 → #A < κ →
          ∃ (B : Set (X n)) (y : X n),
            B ⊆ Metric.closedBall 0 1 ∧
            RNorms B A r ∧
            y ∈ Metric.closedBall 0 1 ∧
            (∀ x ∈ B, x + y ∈ Metric.closedBall 0 1 ∧ x - y ∈ Metric.closedBall 0 1) ∧
            r ≤ ‖y‖ := by
  classical
  refine ⟨fun h r hr ↦ ?_, c0_sum_hasTransfiniteSSD2P⟩
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨0, fun A _ _ ↦ ⟨{0}, 0, by simp, fun f _ ↦ ⟨0, mem_singleton 0, by simp⟩,
      by simp, fun x hx ↦ by simp [mem_singleton_iff.mp hx], by simp⟩⟩
  let ε : ℝ := 1 - r
  have hε : 0 < ε := by dsimp [ε]; linarith [hr.2]
  by_contra hall
  push Not at hall
  choose A hA hAcard hnot using hall
  let A_big : Set (StrongDual ℝ (C0DirectSum ℝ X)) :=
    ⋃ n : ℕ, (fun f : StrongDual ℝ (X n) ↦ c0SingleDual (X := X) n f) '' A n
  have hA_big_sph : A_big ⊆ Metric.sphere 0 1 := by
    rintro _ ⟨_, ⟨n, rfl⟩, f, hf, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_c0SingleDual]
    simpa using hA n hf
  have hA_big_card : #A_big < κ := by
    let img (n : ULift.{u} ℕ) : Set (StrongDual ℝ (C0DirectSum ℝ X)) :=
      (fun f : StrongDual ℝ (X n.down) ↦ c0SingleDual (X := X) n.down f) '' A n.down
    have heq : A_big = ⋃ n : ULift.{u} ℕ, img n := by
      ext f
      simp [A_big, img]
    rw [heq]
    refine (Cardinal.mk_iUnion_le img).trans_lt ?_
    have hsup : ⨆ n : ULift.{u} ℕ, #(img n) < κ :=
      Cardinal.iSup_lt_of_lt_cof_ord (by simpa using hcof) fun n ↦
        (Cardinal.mk_image_le).trans_lt (hAcard n.down)
    have hcard_ulift : #(ULift.{u} ℕ) = ℵ₀ := by simp
    rw [hcard_ulift]
    exact Cardinal.mul_lt_of_lt hκ.le hκ hsup
  obtain ⟨B, y, hBball, hBnorms, hyBall, hByBall, hyNorm⟩ := h A_big hA_big_sph hA_big_card ε hε
  obtain ⟨n, hn⟩ := C0DirectSum.exists_norm_apply_eq_norm y
  have hyn_ge : r ≤ ‖y n‖ := by
    rw [hn]
    have : 1 - (1 - r) ≤ ‖y‖ := hyNorm
    linarith
  let Bn : Set (X n) := (fun x : C0DirectSum ℝ X ↦ x n) '' B
  refine absurd hyn_ge (not_le.mpr (hnot n Bn (y n) ?_ ?_ ?_ ?_))
  · rintro _ ⟨x, hxB, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (C0DirectSum.norm_apply_le_norm x n).trans (by simpa using hBball hxB)
  · intro f hf
    obtain ⟨x, hxB, hfx⟩ := hBnorms (c0SingleDual n f)
      (mem_iUnion.mpr ⟨n, f, hf, rfl⟩)
    refine ⟨x n, ⟨x, hxB, rfl⟩, ?_⟩
    dsimp [ε] at hfx; rw [c0SingleDual_apply] at hfx; linarith
  · rw [mem_closedBall_zero_iff]
    exact (C0DirectSum.norm_apply_le_norm y n).trans (by simpa using hyBall)
  · rintro _ ⟨x, hxB, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact (C0DirectSum.norm_apply_le_norm (x + y) n).trans
        (by simpa using (hByBall x hxB).1)
    · rw [mem_closedBall_zero_iff]
      exact (C0DirectSum.norm_apply_le_norm (x - y) n).trans
        (by simpa using (hByBall x hxB).2)

end TheoremC0Sums

/-! ### Theorem 2.2 and Corollary 2.3 -/

section TheoremLpInftySums

variable {ι : Type v} {X : ι → Type u} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]

private noncomputable def lpInftySingleCLM [DecidableEq ι] (i : ι) : X i →L[ℝ] lp X ∞ where
  toFun v := lp.single ∞ i v
  map_add' v₁ v₂ := lp.single_add ∞ i v₁ v₂
  map_smul' c v := lp.single_smul ∞ i c v
  cont := (Isometry.of_dist_eq fun v₁ v₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← lp.single_sub ∞ i v₁ v₂,
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < ∞)]).continuous

private noncomputable def lpInftyEraseCoord [DecidableEq ι] (i : ι) (z : lp X ∞) : lp X ∞ :=
  z - lp.single ∞ i (z i)

omit [∀ i, NormedSpace ℝ (X i)] in
private lemma lpInftyEraseCoord_apply_self [DecidableEq ι] (i : ι) (z : lp X ∞) :
    lpInftyEraseCoord i z i = 0 := by
  simp [lpInftyEraseCoord]

omit [∀ i, NormedSpace ℝ (X i)] in
private lemma lpInftyEraseCoord_apply_ne [DecidableEq ι] {i j : ι} (hij : j ≠ i) (z : lp X ∞) :
    lpInftyEraseCoord i z j = z j := by
  simp [lpInftyEraseCoord, hij]

omit [∀ i, NormedSpace ℝ (X i)] in
private lemma norm_lpInftyEraseCoord_le [DecidableEq ι] (i : ι) (z : lp X ∞) :
    ‖lpInftyEraseCoord i z‖ ≤ ‖z‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg z) fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp [lpInftyEraseCoord_apply_self]
  · rw [lpInftyEraseCoord_apply_ne hji]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z j

omit [∀ i, NormedSpace ℝ (X i)] in
private lemma norm_eraseCoord_add_single_le [DecidableEq ι] (i : ι) (z : lp X ∞) (v : X i)
    (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖lpInftyEraseCoord i z + lp.single ∞ i v‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
  rw [lp.coeFn_add, Pi.add_apply]
  by_cases hji : j = i
  · subst hji
    rw [lpInftyEraseCoord_apply_self, zero_add, lp.single_apply_self]
    exact hv
  · rw [lpInftyEraseCoord_apply_ne hji, lp.single_apply_ne (E := X) ∞ i v hji, add_zero]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero z j).trans hz

private noncomputable def lpInftySingleDual (i : ι) (f : StrongDual ℝ (X i)) :
    StrongDual ℝ (lp X ∞) :=
  f.comp (lp.evalCLM ℝ X ∞ i)

private lemma norm_lpInftySingleDual (i : ι) (f : StrongDual ℝ (X i)) :
    ‖lpInftySingleDual i f‖ = ‖f‖ := by
  classical
  refine le_antisymm ?_ ?_
  · refine (lpInftySingleDual i f).opNorm_le_bound (norm_nonneg f) fun x ↦ ?_
    exact (f.le_opNorm (x i)).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x i) (norm_nonneg f))
  · refine f.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    have h := (lpInftySingleDual i f).le_opNorm (lp.single ∞ i v)
    simpa [lpInftySingleDual, lp.single_apply_self,
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < ∞)] using h

private lemma exists_ball_eval_ge_sqrt_mul_norm_general {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : StrongDual ℝ E) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ v ∈ Metric.closedBall (0 : E) 1, r * ‖f‖ ≤ f v := by
  by_cases hf0 : f = 0
  · refine ⟨0, by simp, ?_⟩; simp [hf0]
  · obtain ⟨v, hv_sph, hfv⟩ :=
      exists_sphere_eval_gt_of_lt_opNorm f (mul_nonneg hr0 (norm_nonneg f))
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr hf0) hr1)
    exact ⟨v, Metric.sphere_subset_closedBall hv_sph, hfv.le⟩

/-- Forward direction of Theorem 2.2: if for every
`r ∈ [0, 1)` some component `X α` satisfies the `r`-approximate $\mathrm{SSD2P}_\kappa$
condition, then `lp X ∞` enjoys $\mathrm{SSD2P}_\kappa$. -/
theorem lp_infty_sum_hasTransfiniteSSD2P {κ : Cardinal.{u}}
    (happrox : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∃ i : ι,
      ∀ (A : Set (StrongDual ℝ (X i))), A ⊆ Metric.sphere 0 1 → #A < κ →
        ∃ (B : Set (X i)) (y : X i),
          B ⊆ Metric.closedBall 0 1 ∧
          RNorms B A r ∧
          y ∈ Metric.closedBall 0 1 ∧
          (∀ x ∈ B, x + y ∈ Metric.closedBall 0 1 ∧ x - y ∈ Metric.closedBall 0 1) ∧
          r ≤ ‖y‖) :
    HasTransfiniteSSD2P (lp X ∞) (Cardinal.lift.{v} κ) := by
  classical
  intro A hA hAcard ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨{0}, 0, by simp, fun f _ ↦ ⟨0, mem_singleton 0, by simp; linarith⟩,
      by simp, fun x hx ↦ by simp [mem_singleton_iff.mp hx], by simp; linarith⟩
  push Not at hε1
  let r0 : ℝ := Real.sqrt (1 - ε)
  have hr0_nonneg : 0 ≤ r0 := Real.sqrt_nonneg _
  have hr0_lt : r0 < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  obtain ⟨m, hm⟩ := happrox r0 ⟨hr0_nonneg, hr0_lt⟩
  let coordFunc (f : StrongDual ℝ (lp X ∞)) : StrongDual ℝ (X m) :=
    f.comp (lpInftySingleCLM m)
  let remFunc (f : StrongDual ℝ (lp X ∞)) : StrongDual ℝ (lp X ∞) :=
    f - lpInftySingleDual m (coordFunc f)
  let normCoord (f : StrongDual ℝ (lp X ∞)) : StrongDual ℝ (X m) :=
    ‖coordFunc f‖⁻¹ • coordFunc f
  let Am : Set (StrongDual ℝ (X m)) := normCoord '' {f ∈ A | coordFunc f ≠ 0}
  have hAm_sph : Am ⊆ Metric.sphere 0 1 := by
    rintro _ ⟨f, ⟨_, hf0⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf0)]
  have hAm_card : #Am < κ := by
    have hsub : #{f | f ∈ A ∧ coordFunc f ≠ 0} < Cardinal.lift.{v} κ :=
      (Cardinal.mk_subtype_mono (p := fun f ↦ f ∈ A ∧ coordFunc f ≠ 0)
        (q := fun f ↦ f ∈ A) fun _ h ↦ h.1).trans_lt hAcard
    have hlift : Cardinal.lift.{max u v, u} #Am < Cardinal.lift.{max u v, u} κ := by
      calc Cardinal.lift.{max u v, u} #Am
          ≤ Cardinal.lift.{u, max u v} #{f | f ∈ A ∧ coordFunc f ≠ 0} :=
            Cardinal.mk_image_le_lift
        _ < Cardinal.lift.{u, max u v} (Cardinal.lift.{v, u} κ) :=
            Cardinal.lift_lt.mpr hsub
        _ = Cardinal.lift.{max u v, u} κ := Cardinal.lift_lift κ
    exact Cardinal.lift_lt.mp hlift
  obtain ⟨Bm, ym, hBm_ball, hBm_norms, hym_ball, hBm_ym, hym_norm⟩ := hm Am hAm_sph hAm_card
  have hx_m_choice : ∀ f : A, ∃ xm : X m,
      xm ∈ Metric.closedBall (0 : X m) 1 ∧
      xm + ym ∈ Metric.closedBall (0 : X m) 1 ∧
      xm - ym ∈ Metric.closedBall (0 : X m) 1 ∧
      r0 * ‖coordFunc f.1‖ ≤ coordFunc f.1 xm := by
    intro f
    by_cases hfm : coordFunc f.1 = 0
    · refine ⟨0, by simp, ?_, ?_, by simp [hfm]⟩
      · simpa using hym_ball
      · simpa using hym_ball
    · obtain ⟨xm, hxm_B, hxm_eval⟩ := hBm_norms (normCoord f.1) ⟨f.1, ⟨f.2, hfm⟩, rfl⟩
      refine ⟨xm, hBm_ball hxm_B, (hBm_ym xm hxm_B).1, (hBm_ym xm hxm_B).2, ?_⟩
      dsimp [normCoord] at hxm_eval
      rw [smul_apply, smul_eq_mul, inv_mul_eq_div,
        le_div_iff₀ (norm_pos_iff.mpr hfm)] at hxm_eval
      exact hxm_eval
  choose xm hxm_prop using hx_m_choice
  choose wf hwf_ball hwf_eval using fun f : A ↦
    exists_ball_eval_ge_sqrt_mul_norm_general (remFunc f.1) hr0_nonneg hr0_lt
  let xVec (f : A) : lp X ∞ := lpInftyEraseCoord m (wf f) + lp.single ∞ m (xm f)
  let yVec : lp X ∞ := lp.single ∞ m ym
  refine ⟨Set.range xVec, yVec, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact norm_eraseCoord_add_single_le m (wf f) (xm f)
      (by simpa using hwf_ball f) (by simpa using (hxm_prop f).1)
  · intro f hf
    refine ⟨xVec ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, ?_⟩
    have hrem_single : ∀ v : X m, remFunc f (lp.single ∞ m v) = 0 := fun v ↦ by
      have hc : coordFunc f v = f (lp.single ∞ m v) := by
        simp [coordFunc, lpInftySingleCLM]
      have hd : lpInftySingleDual m (coordFunc f) (lp.single ∞ m v) = coordFunc f v := by
        simp [lpInftySingleDual]
      dsimp [remFunc]
      rw [sub_apply, hd, hc, sub_self]
    have hrem_erase : remFunc f (lpInftyEraseCoord m (wf ⟨f, hf⟩)) = remFunc f (wf ⟨f, hf⟩) := by
      change remFunc f (wf ⟨f, hf⟩ - lp.single ∞ m ((wf ⟨f, hf⟩) m)) = remFunc f (wf ⟨f, hf⟩)
      rw [map_sub, hrem_single, sub_zero]
    have hrem_eq_f : f (lpInftyEraseCoord m (wf ⟨f, hf⟩)) = remFunc f (wf ⟨f, hf⟩) := by
      have h0 : lpInftySingleDual m (coordFunc f) (lpInftyEraseCoord m (wf ⟨f, hf⟩)) = 0 := by
        simp [lpInftySingleDual, lpInftyEraseCoord_apply_self]
      have h1 : remFunc f (lpInftyEraseCoord m (wf ⟨f, hf⟩)) =
          f (lpInftyEraseCoord m (wf ⟨f, hf⟩)) := by
        dsimp [remFunc]; rw [sub_apply, h0, sub_zero]
      rw [← h1, hrem_erase]
    have heval : f (xVec ⟨f, hf⟩) =
        remFunc f (wf ⟨f, hf⟩) + coordFunc f (xm ⟨f, hf⟩) := by
      dsimp [xVec]
      rw [map_add, hrem_eq_f]
      rfl
    have hnorm_sum : (1 : ℝ) ≤ ‖remFunc f‖ + ‖coordFunc f‖ := by
      have h1 : ‖f‖ = 1 := by simpa using hA hf
      calc (1 : ℝ) = ‖f‖ := h1.symm
        _ = ‖remFunc f + lpInftySingleDual m (coordFunc f)‖ := by
            congr 1; dsimp [remFunc]; abel
        _ ≤ ‖remFunc f‖ + ‖lpInftySingleDual m (coordFunc f)‖ := norm_add_le _ _
        _ = ‖remFunc f‖ + ‖coordFunc f‖ := by rw [norm_lpInftySingleDual]
    rw [heval]
    calc 1 - ε = r0 * r0 := (Real.mul_self_sqrt (by linarith)).symm
      _ = r0 * (r0 * 1) := by ring
      _ ≤ r0 * (r0 * (‖remFunc f‖ + ‖coordFunc f‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm_sum hr0_nonneg) hr0_nonneg
      _ = r0 * (r0 * ‖remFunc f‖ + r0 * ‖coordFunc f‖) := by ring
      _ ≤ 1 * (remFunc f (wf ⟨f, hf⟩) + coordFunc f (xm ⟨f, hf⟩)) :=
          mul_le_mul hr0_lt.le
            (add_le_add (hwf_eval ⟨f, hf⟩) (hxm_prop ⟨f, hf⟩).2.2.2)
            (by positivity) zero_le_one
      _ = remFunc f (wf ⟨f, hf⟩) + coordFunc f (xm ⟨f, hf⟩) := one_mul _
  · rw [mem_closedBall_zero_iff, lp.norm_single (by norm_num)]
    simpa using hym_ball
  · rintro _ ⟨f, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hadd : xVec f + yVec = lpInftyEraseCoord m (wf f) + lp.single ∞ m (xm f + ym) := by
        dsimp [xVec, yVec]
        rw [lp.single_add, add_assoc]
      rw [hadd]
      exact norm_eraseCoord_add_single_le m (wf f) (xm f + ym)
        (by simpa using hwf_ball f) (by simpa using (hxm_prop f).2.1)
    · rw [mem_closedBall_zero_iff]
      have hsub : xVec f - yVec = lpInftyEraseCoord m (wf f) + lp.single ∞ m (xm f - ym) := by
        dsimp [xVec, yVec]
        rw [lp.single_sub, add_sub_assoc]
      rw [hsub]
      exact norm_eraseCoord_add_single_le m (wf f) (xm f - ym)
        (by simpa using hwf_ball f) (by simpa using (hxm_prop f).2.2.1)
  · dsimp [yVec]; rw [lp.norm_single (by norm_num)]
    exact (le_of_lt (by
      have hsq : r0 ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
      nlinarith [norm_nonneg r0] : 1 - ε < r0)).trans hym_norm

/-- Full characterization of $\mathrm{SSD2P}_\kappa$ for $\ell_\infty(\mathscr{A}, X_\alpha)$
when $\mathrm{cf}(\kappa) > |\mathscr{A}|$. -/
theorem lp_infty_sum_hasTransfiniteSSD2P_iff {ι : Type u} {X : ι → Type u}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    {κ : Cardinal.{u}} (hcof : #ι < κ.ord.cof) :
    HasTransfiniteSSD2P (lp X ∞) κ ↔
      ∀ r ∈ Set.Ico (0 : ℝ) 1, ∃ i : ι,
        ∀ (A : Set (StrongDual ℝ (X i))), A ⊆ Metric.sphere 0 1 → #A < κ →
          ∃ (B : Set (X i)) (y : X i),
            B ⊆ Metric.closedBall 0 1 ∧
            RNorms B A r ∧
            y ∈ Metric.closedBall 0 1 ∧
            (∀ x ∈ B, x + y ∈ Metric.closedBall 0 1 ∧ x - y ∈ Metric.closedBall 0 1) ∧
            r ≤ ‖y‖ := by
  classical
  refine ⟨fun h r hr ↦ ?_, fun happrox ↦ ?_⟩
  swap
  · simpa only [Cardinal.lift_id] using lp_infty_sum_hasTransfiniteSSD2P happrox
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      exact ⟨i₀, fun A _ _ ↦ ⟨{0}, 0, by simp, fun f _ ↦ ⟨0, mem_singleton 0, by simp⟩,
        by simp, fun x hx ↦ by simp [mem_singleton_iff.mp hx], by simp⟩⟩
    · have hι_empty : IsEmpty ι := not_nonempty_iff.mp hι
      have hsub : Subsingleton (lp X ∞) := ⟨fun a b ↦ by ext i; exact hι_empty.elim i⟩
      obtain ⟨_, y', -, -, -, -, hy'Norm⟩ :=
        h ∅ (empty_subset _) (by simpa using (pos_of_gt hcof)) (1 / 2) (by norm_num)
      rw [Subsingleton.elim y' 0, norm_zero] at hy'Norm
      linarith
  have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  let ε' : ℝ := (1 - r) / 2
  have hε' : 0 < ε' := by dsimp [ε']; linarith [hr.2]
  by_contra hall
  push Not at hall
  choose A hA hAcard hnot using hall
  let A_big : Set (StrongDual ℝ (lp X ∞)) :=
    ⋃ i : ι, (fun f : StrongDual ℝ (X i) ↦ lpInftySingleDual i f) '' A i
  have hA_big_sph : A_big ⊆ Metric.sphere 0 1 := by
    rintro _ ⟨_, ⟨i, rfl⟩, f, hf, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_lpInftySingleDual]
    simpa using hA i hf
  have hA_big_card : #A_big < κ := by
    refine (Cardinal.mk_iUnion_le
      (fun i : ι ↦ (fun f : StrongDual ℝ (X i) ↦ lpInftySingleDual i f) '' A i)).trans_lt ?_
    have hκ_inf : ℵ₀ ≤ κ :=
      le_of_not_gt fun hlt ↦ by
        have hcof_lt : κ.ord.cof < ℵ₀ :=
          (Ordinal.cof_le_card κ.ord).trans_lt (by rwa [Cardinal.card_ord])
        have hcof1 : κ.ord.cof ≤ 1 := Ordinal.cof_lt_aleph0_iff.mp hcof_lt
        have hpos_cof : 0 < κ.ord.cof := pos_of_gt hcof
        have hcof_eq : κ.ord.cof = 1 :=
          le_antisymm hcof1 (Cardinal.one_le_iff_pos.mpr hpos_cof)
        have hι_lt1 : #ι < 1 := hcof_eq ▸ hcof
        have hι_zero : #ι = 0 := Cardinal.lt_one_iff.mp hι_lt1
        have hι_empty : IsEmpty ι := Cardinal.mk_eq_zero_iff.mp hι_zero
        have hsub : Subsingleton (lp X ∞) := ⟨fun a b ↦ by ext i; exact hι_empty.elim i⟩
        obtain ⟨_, y', -, -, -, -, hy'Norm⟩ :=
          h ∅ (empty_subset _) (by simpa using (pos_of_gt hcof)) (1 / 2) (by norm_num)
        rw [Subsingleton.elim y' 0, norm_zero] at hy'Norm
        linarith
    let cFam : ι → Cardinal.{u} := fun i ↦ #((fun f ↦ lpInftySingleDual i f) '' A i)
    have hsup : ⨆ i : ι, cFam i < κ :=
      Cardinal.iSup_lt_of_lt_cof_ord hcof fun i ↦
        (Cardinal.mk_image_le).trans_lt (hAcard i)
    have hι_lt : #ι < κ :=
      hcof.trans_le ((Ordinal.cof_le_card κ.ord).trans_eq (Cardinal.card_ord κ))
    exact Cardinal.mul_lt_of_lt hκ_inf hι_lt hsup
  obtain ⟨B', y', hB'ball, hB'norms, hy'Ball, hB'y'Ball, hy'Norm⟩ :=
    h A_big hA_big_sph hA_big_card ε' hε'
  have hy'_gt : r < ⨆ i : ι, ‖y' i‖ := by
    rw [← lp.norm_eq_ciSup]; dsimp [ε'] at hy'Norm; linarith [hr.2]
  have : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : (⨆ i : ι, ‖y' i‖) = 0 := by simp
    linarith
  obtain ⟨i₀, hi₀⟩ := (lt_ciSup_iff (f := fun i : ι ↦ ‖y' i‖)
    ⟨‖y'‖, Set.forall_mem_range.mpr fun i ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero y' i⟩).mp
    hy'_gt
  let Bi₀ : Set (X i₀) := (fun x : lp X ∞ ↦ x i₀) '' B'
  have hlt_r := hnot i₀ Bi₀ (y' i₀)
    (by
      rintro _ ⟨x, hxB, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x i₀).trans (by simpa using hB'ball hxB))
    (by
      intro f hf
      obtain ⟨x, hxB, hfx⟩ := hB'norms (lpInftySingleDual i₀ f)
        (mem_iUnion.mpr ⟨i₀, f, hf, rfl⟩)
      refine ⟨x i₀, ⟨x, hxB, rfl⟩, ?_⟩
      dsimp [ε'] at hfx; rw [lpInftySingleDual] at hfx; simp at hfx; linarith [hr.2])
    (by
      rw [mem_closedBall_zero_iff]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero y' i₀).trans (by simpa using hy'Ball))
    (by
      rintro _ ⟨x, hxB, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff]
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (x + y') i₀).trans
          (by simpa using (hB'y'Ball x hxB).1)
      · rw [mem_closedBall_zero_iff]
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y') i₀).trans
          (by simpa using (hB'y'Ball x hxB).2))
  linarith

private def binaryFam (X Y : Type u) : ULift.{u} Bool → Type u
  | ⟨true⟩ => X
  | ⟨false⟩ => Y

private instance instNormedAddCommGroupBinaryFam (X Y : Type u) [NormedAddCommGroup X]
    [NormedAddCommGroup Y] : ∀ b : ULift.{u} Bool, NormedAddCommGroup (binaryFam X Y b)
  | ⟨true⟩ => ‹NormedAddCommGroup X›
  | ⟨false⟩ => ‹NormedAddCommGroup Y›

private instance instNormedSpaceBinaryFam (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ∀ b : ULift.{u} Bool, NormedSpace ℝ (binaryFam X Y b)
  | ⟨true⟩ => ‹NormedSpace ℝ X›
  | ⟨false⟩ => ‹NormedSpace ℝ Y›

/-- Binary $\ell_\infty$-sum corollary: for Banach spaces `X`
and `Y` and `κ > ℵ₀`, `X × Y` (with the $\ell_\infty$ norm) enjoys $\mathrm{SSD2P}_\kappa$ if
and only if `X` or `Y` enjoys $\mathrm{SSD2P}_\kappa$. -/
theorem prod_hasTransfiniteSSD2P_iff {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    HasTransfiniteSSD2P (X × Y) κ ↔ HasTransfiniteSSD2P X κ ∨ HasTransfiniteSSD2P Y κ := by
  let e : lp (binaryFam X Y) ∞ ≃ₗᵢ[ℝ] X × Y :=
    { toFun := fun z ↦ (z ⟨true⟩, z ⟨false⟩)
      invFun := fun p ↦ ⟨fun b ↦ match b with | ⟨true⟩ => p.1 | ⟨false⟩ => p.2,
        memℓp_infty (Set.Finite.bddAbove (Set.toFinite _))⟩
      left_inv := fun z ↦ by
        ext ⟨b⟩; cases b <;> rfl
      right_inv := fun p ↦ by ext <;> rfl
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl
      norm_map' := fun z ↦ by
        rw [lp.norm_eq_ciSup, Prod.norm_def, iSup_ulift]
        have hsup : (⨆ b : Bool, ‖z ⟨b⟩‖) = max ‖z ⟨false⟩‖ ‖z ⟨true⟩‖ :=
          le_antisymm
            (ciSup_le fun b ↦ by cases b <;> simp)
            (max_le
              (le_ciSup (f := fun b : Bool ↦ ‖z ⟨b⟩‖)
                (Set.Finite.bddAbove (Set.toFinite _)) false)
              (le_ciSup (f := fun b : Bool ↦ ‖z ⟨b⟩‖)
                (Set.Finite.bddAbove (Set.toFinite _)) true))
        rw [hsup, max_comm]
        rfl }
  have he_iff : HasTransfiniteSSD2P (lp (binaryFam X Y) ∞) κ ↔ HasTransfiniteSSD2P (X × Y) κ :=
    LinearIsometryEquiv.hasTransfiniteSSD2P_iff e κ
  rw [← he_iff]
  have hcof : #(ULift.{u} Bool) < κ.ord.cof := by
    have h1 : 1 < κ.ord.cof := Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hκ.le)
    exact (by simp : #(ULift.{u} Bool) < ℵ₀).trans_le (Ordinal.aleph0_le_cof_iff.mpr h1)
  rw [lp_infty_sum_hasTransfiniteSSD2P_iff hcof]
  refine ⟨fun h ↦ ?_, fun h r hr ↦ ?_⟩
  · by_cases hX : HasTransfiniteSSD2P X κ
    · exact Or.inl hX
    · refine Or.inr fun A hA hAcard ε hε ↦ ?_
      by_cases hε1 : 1 ≤ ε
      · refine ⟨{0}, 0, by simp, fun f _ ↦ ⟨0, mem_singleton 0, by simp; linarith⟩,
          by simp, fun x hx ↦ by simp [mem_singleton_iff.mp hx], by simp; linarith⟩
      push Not at hε1
      have hX_fail : ∃ r₁ ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ (Ax : Set (StrongDual ℝ X)),
          Ax ⊆ Metric.sphere 0 1 → #Ax < κ →
          ∃ (Bx : Set X) (yx : X),
            Bx ⊆ Metric.closedBall 0 1 ∧ RNorms Bx Ax r₁ ∧ yx ∈ Metric.closedBall 0 1 ∧
            (∀ x ∈ Bx, x + yx ∈ Metric.closedBall 0 1 ∧ x - yx ∈ Metric.closedBall 0 1) ∧
            r₁ ≤ ‖yx‖ := by
        by_contra hall
        push Not at hall
        exact hX fun Ax hAx hAxcard εx hεx ↦ by
          by_cases hεx1 : 1 ≤ εx
          · refine ⟨{0}, 0, by simp, fun f _ ↦ ⟨0, mem_singleton 0, by simp; linarith⟩,
              by simp, fun x hx ↦ by simp [mem_singleton_iff.mp hx], by simp; linarith⟩
          push Not at hεx1
          exact hall (1 - εx) ⟨by linarith, by linarith⟩ Ax hAx hAxcard
      obtain ⟨r₁, hr₁, hX_not⟩ := hX_fail
      let r : ℝ := max r₁ (1 - ε)
      obtain ⟨⟨b⟩, hb⟩ := h r ⟨le_max_of_le_left hr₁.1, max_lt hr₁.2 (by linarith)⟩
      cases b with
      | true =>
        exfalso
        apply hX_not
        intro Ax hAx hAxcard
        obtain ⟨Bx, yx, hBxB, hBxN, hyxB, hBxyx, hyxN⟩ := hb Ax hAx hAxcard
        exact ⟨Bx, yx, hBxB, hBxN.mono (le_max_left _ _), hyxB, hBxyx,
          (le_max_left _ _).trans hyxN⟩
      | false =>
        obtain ⟨By, yy, hByB, hByN, hyyB, hByyy, hyyN⟩ := hb A hA hAcard
        exact ⟨By, yy, hByB, hByN.mono (le_max_right _ _), hyyB, hByyy,
          (le_max_right _ _).trans hyyN⟩
  · rcases h with hX | hY
    · refine ⟨⟨true⟩, fun A hA hAcard ↦ ?_⟩
      obtain ⟨B, y, hBB, hBN, hyB, hByB, hyN⟩ :=
        hX A hA hAcard (1 - r) (sub_pos.mpr hr.2)
      rw [sub_sub_cancel] at hBN hyN
      exact ⟨B, y, hBB, hBN, hyB, hByB, hyN⟩
    · refine ⟨⟨false⟩, fun A hA hAcard ↦ ?_⟩
      obtain ⟨B, y, hBB, hBN, hyB, hByB, hyN⟩ :=
        hY A hA hAcard (1 - r) (sub_pos.mpr hr.2)
      rw [sub_sub_cancel] at hBN hyN
      exact ⟨B, y, hBB, hBN, hyB, hByB, hyN⟩

end TheoremLpInftySums

/-! ### Example 2.4 -/

section ExampleC0Lp

scoped instance instFactOneLeNatAddTwo (n : ℕ) : Fact (1 ≤ ((n + 2 : ℕ) : ℝ≥0∞)) :=
  ⟨by exact_mod_cast (by omega : 1 ≤ n + 2)⟩

private lemma exists_nat_two_rpow_inv_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ m : ℕ, (2 : ℝ) ^ ((m + 2 : ℝ)⁻¹) * r < 1 := by
  by_cases hr : r = 0
  · subst hr; exact ⟨0, by norm_num⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
  have hlim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ ((m + 2 : ℝ)⁻¹)) atTop (𝓝 ((2 : ℝ) ^ (0 : ℝ))) := by
    refine (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp ?_
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [Real.rpow_zero] at hlim
  have hev := (tendsto_order.mp hlim).2 (r⁻¹) ((one_lt_inv₀ hr_pos).mpr hr1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨m, hm⟩ := hev
  refine ⟨m, ?_⟩
  have h := hm m le_rfl
  rw [← one_div (r : ℝ)] at h
  exact (lt_div_iff₀ hr_pos).mp h

private lemma lp_norm_add_single_of_apply_eq_zero {α : Type u} [DecidableEq α]
    {m : ℕ} {x : lp (fun _ : α ↦ ℝ) ((m + 2 : ℕ) : ℝ≥0∞)}
    {μ : α} (hxμ : x μ = 0) (s : ℝ) (hs : |s| = 1) :
    ‖x + lp.single (E := fun _ : α ↦ ℝ) ((m + 2 : ℕ) : ℝ≥0∞) μ s‖ =
      (‖x‖ ^ (m + 2 : ℝ) + 1) ^ ((m + 2 : ℝ)⁻¹) := by
  have hp_eq : (((m + 2 : ℕ) : ℝ≥0∞)).toReal = (m + 2 : ℝ) := by
    rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_ofNat]
  have hp_pos : 0 < (((m + 2 : ℕ) : ℝ≥0∞)).toReal := by rw [hp_eq]; positivity
  rw [lp.norm_eq_tsum_rpow hp_pos, hp_eq, one_div]
  congr 1
  have hsumm_x : Summable fun i : α ↦ ‖x i‖ ^ (m + 2 : ℝ) := by
    have hs1 := x.2.summable hp_pos
    simpa only [hp_eq] using hs1
  have hsumm_s : Summable fun i : α ↦
      ‖(lp.single (E := fun _ : α ↦ ℝ) ((m + 2 : ℕ) : ℝ≥0∞) μ s) i‖ ^ (m + 2 : ℝ) := by
    have hs2 := (lp.single (E := fun _ : α ↦ ℝ) ((m + 2 : ℕ) : ℝ≥0∞) μ s).2.summable hp_pos
    simpa only [hp_eq] using hs2
  have hpoint : ∀ i : α,
      ‖(x + lp.single (E := fun _ : α ↦ ℝ) ((m + 2 : ℕ) : ℝ≥0∞) μ s) i‖ ^ (m + 2 : ℝ) =
        ‖x i‖ ^ (m + 2 : ℝ) +
          ‖(lp.single (E := fun _ : α ↦ ℝ) ((m + 2 : ℕ) : ℝ≥0∞) μ s) i‖ ^ (m + 2 : ℝ) := by
    intro i
    rw [lp.coeFn_add, Pi.add_apply]
    by_cases hi : i = μ
    · subst i
      rw [hxμ, zero_add, lp.single_apply_self (E := fun _ : α ↦ ℝ) _ μ s,
        Real.norm_eq_abs, hs, norm_zero, Real.zero_rpow (by positivity), zero_add]
    · rw [lp.single_apply_ne (E := fun _ : α ↦ ℝ) _ μ s hi, add_zero, norm_zero,
        Real.zero_rpow (by positivity), add_zero]
  simp_rw [hpoint]
  rw [hsumm_x.tsum_add hsumm_s]
  congr 1
  · have hrpow := lp.norm_rpow_eq_tsum hp_pos x
    simpa only [hp_eq] using hrpow.symm
  · rw [tsum_eq_single μ]
    · simp [Real.norm_eq_abs, hs]
    · intro i hi
      rw [lp.single_apply_ne (E := fun _ : α ↦ ℝ) _ μ s hi, norm_zero,
        Real.zero_rpow (by positivity)]

private lemma exists_sphere_eval_ge_lp {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xStar : StrongDual ℝ E} (hxStar : ‖xStar‖ = 1) {r : ℝ} (hr : r < 1) :
    ∃ x ∈ Metric.sphere (0 : E) 1, r ≤ xStar x := by
  obtain ⟨x, hx_sph, hfx⟩ :=
    exists_sphere_eval_gt_of_lt_opNorm xStar (le_max_right r 0)
      (by rw [hxStar]; exact max_lt hr zero_lt_one)
  exact ⟨x, hx_sph, (le_max_left r 0).trans hfx.le⟩

private lemma lp_component_approx_condition {α : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hα : #α = κ) :
    ∀ r ∈ Set.Ico (0 : ℝ) 1, ∃ m : ℕ,
      ∀ (A : Set (StrongDual ℝ (lp (fun _ : α ↦ ℝ) ((m + 2 : ℕ) : ℝ≥0∞)))),
        A ⊆ Metric.sphere 0 1 → #A < κ →
        ∃ (B : Set (lp (fun _ : α ↦ ℝ) ((m + 2 : ℕ) : ℝ≥0∞)))
          (y : lp (fun _ : α ↦ ℝ) ((m + 2 : ℕ) : ℝ≥0∞)),
          B ⊆ Metric.closedBall 0 1 ∧
          RNorms B A r ∧
          y ∈ Metric.closedBall 0 1 ∧
          (∀ x ∈ B, x + y ∈ Metric.closedBall 0 1 ∧ x - y ∈ Metric.closedBall 0 1) ∧
          r ≤ ‖y‖ := by
  classical
  intro r hr
  obtain ⟨m, hm⟩ := exists_nat_two_rpow_inv_le hr.1 hr.2
  let p : ℝ≥0∞ := ((m + 2 : ℕ) : ℝ≥0∞)
  have hp_pos : 0 < p := Nat.cast_pos.mpr (by omega)
  have hp_toReal_pos : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' (by simp [p])
  let c : ℝ := (2 : ℝ) ^ ((m + 2 : ℝ)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos zero_lt_two _
  have hc_ge : 1 ≤ c := Real.one_le_rpow one_le_two (by positivity)
  refine ⟨m, fun A hA hAcard ↦ ?_⟩
  choose z hz_sph hz_eval using fun f : A ↦
    exists_sphere_eval_ge_lp (by simpa using hA f.2) hm
  let suppUnion : Set α := ⋃ f : A, {i : α | z f i ≠ 0}
  have hsupp_card : #suppUnion < κ := by
    by_cases hA_empty : A = ∅
    · subst hA_empty; simp [suppUnion, pos_of_gt hκ]
    · have : Nonempty A := (Set.nonempty_iff_ne_empty.mpr hA_empty).to_subtype
      refine (Cardinal.mk_iUnion_le _).trans_lt ?_
      have hcount : ∀ f : A, #({i : α | z f i ≠ 0} : Set α) ≤ ℵ₀ := by
        intro f
        have hsub : ({i : α | z f i ≠ 0} : Set α) ⊆
            Function.support (fun i : α ↦ ‖z f i‖ ^ p.toReal) := by
          intro i hi
          simp only [Function.mem_support, ne_eq, Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _),
            norm_eq_zero, not_and]
          exact fun hzi _ ↦ absurd hzi hi
        have hf_count : ({i : α | z f i ≠ 0} : Set α).Countable :=
          ((z f).2.summable hp_toReal_pos).countable_support.mono hsub
        exact Cardinal.le_aleph0_iff_set_countable.mpr hf_count
      have hsup : (⨆ f : A, #({i : α | z f i ≠ 0} : Set α)) ≤ ℵ₀ :=
        ciSup_le hcount
      calc #A * (⨆ f : A, #({i : α | z f i ≠ 0} : Set α))
          ≤ #A * ℵ₀ := mul_le_mul_of_nonneg_left hsup zero_le
        _ < κ := Cardinal.mul_lt_of_lt hκ.le hAcard hκ
  have hnot_univ : suppUnion ≠ Set.univ := by
    intro huniv
    rw [huniv, Cardinal.mk_univ, hα] at hsupp_card
    exact lt_irrefl κ hsupp_card
  obtain ⟨μ, hμ⟩ := Set.nonempty_compl.mpr hnot_univ
  have hzμ : ∀ f : A, z f μ = 0 := fun f ↦ by
    by_contra hne
    exact hμ (mem_iUnion.mpr ⟨f, hne⟩)
  let y : lp (fun _ : α ↦ ℝ) p := c⁻¹ • lp.single (E := fun _ : α ↦ ℝ) p μ 1
  let xVec (f : A) : lp (fun _ : α ↦ ℝ) p := c⁻¹ • z f
  have hy_norm : ‖y‖ = c⁻¹ := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      lp.norm_single hp_pos, norm_one, mul_one]
  refine ⟨Set.range xVec, y, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    rw [mem_closedBall_zero_iff]
    dsimp [xVec]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      show ‖z f‖ = 1 by simpa using hz_sph f, mul_one]
    exact inv_le_one_of_one_le₀ hc_ge
  · intro f hf
    refine ⟨xVec ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, ?_⟩
    dsimp [xVec]
    rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
    exact hz_eval ⟨f, hf⟩
  · rw [mem_closedBall_zero_iff, hy_norm]
    exact inv_le_one_of_one_le₀ hc_ge
  · rintro _ ⟨f, rfl⟩
    have hznorm : ‖z f‖ = 1 := by simpa using hz_sph f
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hsum : xVec f + y = c⁻¹ • (z f + lp.single (E := fun _ : α ↦ ℝ) p μ 1) := by
        dsimp [xVec, y]; rw [smul_add]
      rw [hsum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
        lp_norm_add_single_of_apply_eq_zero (hzμ f) 1 (by norm_num),
        hznorm, Real.one_rpow, one_add_one_eq_two]
      change c⁻¹ * c ≤ 1
      rw [inv_mul_cancel₀ hc_pos.ne']
    · rw [mem_closedBall_zero_iff]
      have hsub : xVec f - y = c⁻¹ • (z f + lp.single (E := fun _ : α ↦ ℝ) p μ (-1)) := by
        dsimp [xVec, y]
        rw [sub_eq_add_neg, ← smul_neg, ← smul_add, ← lp.single_neg]
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
        lp_norm_add_single_of_apply_eq_zero (hzμ f) (-1) (by norm_num),
        hznorm, Real.one_rpow, one_add_one_eq_two]
      change c⁻¹ * c ≤ 1
      rw [inv_mul_cancel₀ hc_pos.ne']
  · rw [hy_norm, inv_eq_one_div, le_div_iff₀ hc_pos, mul_comm]
    exact hm.le

/-- Example 2.4, factor reflexivity: for every index
type `α` and `n : ℕ`, the factor $\ell_{n+2}(\alpha)$ is uniformly convex and hence
reflexive. -/
theorem example_lp_uniformConvex_and_reflexive {α : Type u} (n : ℕ) :
    UniformConvexSpace (lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞)) ∧
      ReflexiveSpace ℝ (lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞)) := by
  have hp1 : (1 : ℝ≥0∞) < ((n + 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 1 < n + 2)
  have hp_top : ((n + 2 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (n + 2)
  have : Fact (1 ≤ ((n + 2 : ℕ) : ℝ≥0∞)) := ⟨hp1.le⟩
  have huc : UniformConvexSpace (lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞)) :=
    lp.uniformConvexSpace_rclike hp1 hp_top
  have hrefl : ReflexiveSpace ℝ (lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞)) :=
    ReflexiveSpace.of_surjective_inclusionInDoubleDual
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ)
        (E := lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞)))
  exact ⟨huc, hrefl⟩

/-- Example 2.4, part 1: for `κ > ℵ₀` and `#α = κ`, the
$c_0$-direct sum $c_0(\mathbb{N}, \ell_{n+2}(\alpha))$ (where each factor $\ell_{n+2}(\alpha)$ is
reflexive and uniformly convex for every $n \in \mathbb{N}$) enjoys $\mathrm{SSD2P}_\kappa$. -/
theorem example_c0_sum_lp_hasTransfiniteSSD2P {α : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hα : #α = κ) :
    HasTransfiniteSSD2P
      (C0DirectSum ℝ (fun n : ℕ ↦ lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞))) κ :=
  c0_sum_hasTransfiniteSSD2P (@lp_component_approx_condition.{u} α κ hκ hα)

/-- Example 2.4, part 2: for `κ > ℵ₀` and `#α = κ`, the
$\ell_\infty$-direct sum $\ell_\infty(\mathbb{N}, \ell_{n+2}(\alpha))$ (where each factor
$\ell_{n+2}(\alpha)$ is reflexive and uniformly convex for every $n \in \mathbb{N}$) enjoys
$\mathrm{SSD2P}_\kappa$. -/
theorem example_lp_infty_sum_lp_hasTransfiniteSSD2P {α : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hα : #α = κ) :
    HasTransfiniteSSD2P
      (lp (fun n : ℕ ↦ lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞)) ∞) κ := by
  simpa only [Cardinal.lift_uzero] using
    @lp_infty_sum_hasTransfiniteSSD2P.{u, 0} _
      (fun n : ℕ ↦ lp (fun _ : α ↦ ℝ) ((n + 2 : ℕ) : ℝ≥0∞)) _ _ κ
      (@lp_component_approx_condition.{u} α κ hκ hα)

end ExampleC0Lp

end Papers.arxiv_2302_14414
