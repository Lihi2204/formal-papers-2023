module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On growth error bound
   conditions with an application to heavy ball method", arXiv:2310.03947,
   https://arxiv.org/abs/2310.03947. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03947.DefinableMonotonicity
public import Papers.arxiv_2310_03947.NonconvexKL

import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation

/-!
# Definable and Semialgebraic Growth Error Bounds (Theorem 3.5 & Corollary 3.6)

This module formalizes the main theorems of Section 3 (`main2024.tex:815-881`) of Qinian Jin,
*"On growth error bound conditions with an application to heavy ball method"*
(`arXiv:2310.03947v2`), deducing local growth error bounds for definable functions and local
Hölder growth error bounds for semialgebraic functions directly from Proposition 3.4
(`DefinableMonotonicity.lean`).

## Main declarations

* `Papers.arxiv_2310_03947.isDefinableFun_infDist_euclidean`: definability of the Euclidean
  distance function `x ↦ Metric.infDist (WithLp.toLp 2 x) S` for any nonempty definable set
  `S ⊆ EuclideanSpace ℝ (Fin n)` (`main2024.tex:687`).
* `Papers.arxiv_2310_03947.exists_definable_growthErrorBound`: **Theorem 3.5**
  (`\label{thm3}`, `main2024.tex:818-843`), establishing
  `Metric.infDist x (sublevelSetLe f (γ : EReal)) ≤ φ (max 0 ((f x).toReal - γ))` on
  `Metric.ball xBar r` for any proper, lower semicontinuous, definable function
  `f : EuclideanSpace ℝ (Fin n) → EReal`.
* `Papers.arxiv_2310_03947.exists_holder_growthErrorBound_of_semialgebraic`: **Corollary 3.6**
  (`\label{cor2}`, `main2024.tex:866-874`), establishing the local Hölder growth error bound
  `Metric.infDist x (sublevelSetLe f (γ : EReal)) ≤ C * (max 0 ((f x).toReal - γ)) ^ α` with
  `C > 0` and `α ∈ Set.Ioc (0 : ℝ) 1` for semialgebraic functions via Miller's power-law
  valuation theorem
  (`Real.OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded`).
* `Papers.arxiv_2310_03947.quarticQuadSemialgObj`,
  `Papers.arxiv_2310_03947.exists_holder_error_bound_quarticQuadSemialgObj`: non-degenerate
  semialgebraic witness `f(x₀, x₁) = x₀^4 + x₁^2` instantiating Corollary 3.6.

## Source correspondence

From `main2024.tex`, Section 3 (lines 815–881):

* Euclidean distance definability (`main2024.tex:687`): `isDefinableFun_infDist_euclidean`.
* Theorem 3.5 (`\label{thm3}`, `main2024.tex:818-843`):
  `exists_definable_growthErrorBound`.
* Corollary 3.6 (`\label{cor2}`, `main2024.tex:866-874`):
  `exists_holder_growthErrorBound_of_semialgebraic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology Real MvPolynomial
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_03947

/-! ### Definability of Euclidean distance to a definable subset (`main2024.tex:687`) -/

private lemma dist_toLp_sq_eq_sum {n : ℕ} (x y : Fin n → ℝ) :
    dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ^ 2 = ∑ i : Fin n, (x i - y i) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.dist_eq, sq_abs]

/-- For any nonempty definable subset `S ⊆ EuclideanSpace ℝ (Fin n)`, the Euclidean distance
function `x ↦ Metric.infDist (WithLp.toLp 2 x) S` is definable in `D` (`main2024.tex:687`). -/
theorem isDefinableFun_infDist_euclidean {D : Real.OMinimalStructure} {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S.Nonempty)
    (hS_def : D.IsDefinable {x : Fin n → ℝ | WithLp.toLp 2 x ∈ S}) :
    D.IsDefinableFun (Set.univ : Set (Fin n → ℝ))
      (fun x : Fin n → ℝ ↦ Metric.infDist (WithLp.toLp 2 x) S) := by
  let S_fin : Set (Fin n → ℝ) := {x : Fin n → ℝ | WithLp.toLp 2 x ∈ S}
  have hS_fin_ne : S_fin.Nonempty := by
    obtain ⟨y, hy⟩ := hS_ne
    exact ⟨y.ofLp, by simpa [S_fin] using hy⟩
  let xIdx : Fin n → Fin ((n + 1) + n) := fun i ↦ Fin.castAdd n i.castSucc
  let rIdx : Fin ((n + 1) + n) := Fin.castAdd n (Fin.last n)
  let yIdx : Fin n → Fin ((n + 1) + n) := fun i ↦ Fin.natAdd (n + 1) i
  let P_r2 : MvPolynomial (Fin ((n + 1) + n)) ℝ := (X rIdx) ^ 2
  let P_sum : MvPolynomial (Fin ((n + 1) + n)) ℝ :=
    ∑ i : Fin n, (X (xIdx i) - X (yIdx i)) ^ 2
  have hle_poly : D.IsDefinable {w : Fin ((n + 1) + n) → ℝ |
      (w rIdx) ^ 2 ≤ ∑ i : Fin n, (w (xIdx i) - w (yIdx i)) ^ 2} :=
    (Real.OMinimalStructure.IsDefinable.poly_le D P_r2 P_sum).of_eq (by
      ext w; simp [P_r2, P_sum])
  have hlt_poly : D.IsDefinable {w : Fin ((n + 1) + n) → ℝ |
      ∑ i : Fin n, (w (xIdx i) - w (yIdx i)) ^ 2 < (w rIdx) ^ 2} :=
    (Real.OMinimalStructure.IsDefinable.poly_le D P_r2 P_sum).compl.of_eq (by
      ext w; simp [P_r2, P_sum])
  have hlb : D.IsDefinable {u : Fin (n + 1) → ℝ |
      ∀ y : Fin n → ℝ, y ∈ S_fin →
        (u (Fin.last n)) ^ 2 ≤ ∑ i : Fin n, (Fin.init u i - y i) ^ 2} := by
    refine (((hS_def.preimage_splitRight).compl).union hle_poly).forall_append.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Real.OMinimalStructure.splitRight_append,
      or_iff_not_imp_left, not_not]
    refine forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
    have hr : Fin.append u y rIdx = u (Fin.last n) := Fin.append_left u y (Fin.last n)
    have hx : ∀ i : Fin n, Fin.append u y (xIdx i) = Fin.init u i := fun i ↦
      Fin.append_left u y i.castSucc
    have hy : ∀ i : Fin n, Fin.append u y (yIdx i) = y i := fun i ↦ Fin.append_right u y i
    simp [hr, hx, hy]
  let xIdx2 : Fin n → Fin (((n + 1) + 1) + n) := fun i ↦ Fin.castAdd n i.castSucc.castSucc
  let sIdx2 : Fin (((n + 1) + 1) + n) := Fin.castAdd n (Fin.last (n + 1))
  let yIdx2 : Fin n → Fin (((n + 1) + 1) + n) := fun i ↦ Fin.natAdd ((n + 1) + 1) i
  let Q_s2 : MvPolynomial (Fin (((n + 1) + 1) + n)) ℝ := (X sIdx2) ^ 2
  let Q_sum : MvPolynomial (Fin (((n + 1) + 1) + n)) ℝ :=
    ∑ i : Fin n, (X (xIdx2 i) - X (yIdx2 i)) ^ 2
  have hlt_poly2 : D.IsDefinable {w : Fin (((n + 1) + 1) + n) → ℝ |
      ∑ i : Fin n, (w (xIdx2 i) - w (yIdx2 i)) ^ 2 < (w sIdx2) ^ 2} :=
    (Real.OMinimalStructure.IsDefinable.poly_le D Q_s2 Q_sum).compl.of_eq (by
      ext w; simp [Q_s2, Q_sum])
  have hub_body : D.IsDefinable {v : Fin ((n + 1) + 1) → ℝ |
      ∃ y : Fin n → ℝ, y ∈ S_fin ∧
        ∑ i : Fin n, (Fin.init (Fin.init v) i - y i) ^ 2 < (v (Fin.last (n + 1))) ^ 2} := by
    refine ((hS_def.preimage_splitRight).inter hlt_poly2).exists_append.of_eq (Set.ext fun v ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, Real.OMinimalStructure.splitRight_append]
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    have hs : Fin.append v y sIdx2 = v (Fin.last (n + 1)) := Fin.append_left v y (Fin.last (n + 1))
    have hx : ∀ i : Fin n, Fin.append v y (xIdx2 i) = Fin.init (Fin.init v) i := fun i ↦
      Fin.append_left v y i.castSucc.castSucc
    have hy : ∀ i : Fin n, Fin.append v y (yIdx2 i) = y i := fun i ↦ Fin.append_right v y i
    simp [hs, hx, hy]
  have hub : D.IsDefinable {u : Fin (n + 1) → ℝ |
      ∀ s : ℝ, u (Fin.last n) < s →
        ∃ y : Fin n → ℝ, y ∈ S_fin ∧
          ∑ i : Fin n, (Fin.init u i - y i) ^ 2 < s ^ 2} := by
    refine (((Real.OMinimalStructure.IsDefinable.lt_coord D (Fin.last n).castSucc
        (Fin.last (n + 1))).compl).union hub_body).forall_snoc.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.init_snoc, or_iff_not_imp_left, not_not]
  rw [Real.OMinimalStructure.isDefinableFun_iff]
  refine (((Real.OMinimalStructure.IsDefinable.const_le_coord D 0 (Fin.last n)).inter
    (hlb.inter hub))).of_eq (Set.ext fun u ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, true_and]
  set x : Fin n → ℝ := Fin.init u
  set r : ℝ := u (Fin.last n)
  refine ⟨fun ⟨hr_nn, hle, hlt⟩ ↦ le_antisymm ?_ ?_,
    fun hr ↦ hr ▸ ⟨Metric.infDist_nonneg, fun y hy ↦ ?_, fun s hs ↦ ?_⟩⟩
  · rw [Metric.le_infDist hS_ne]
    intro y hy
    have hsq : r ^ 2 ≤ dist (WithLp.toLp 2 x) y ^ 2 := by
      have hy_eq : WithLp.toLp 2 y.ofLp = y := rfl
      rw [← hy_eq, dist_toLp_sq_eq_sum]
      exact hle y.ofLp (by simpa [S_fin] using hy)
    have habs : |r| ≤ |dist (WithLp.toLp 2 x) y| := sq_le_sq.1 hsq
    rwa [abs_of_nonneg hr_nn, abs_of_nonneg dist_nonneg] at habs
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy, hsq_lt⟩ := hlt (r + ε) (by linarith)
    rw [← dist_toLp_sq_eq_sum] at hsq_lt
    have habs : |dist (WithLp.toLp 2 x) (WithLp.toLp 2 y)| < |r + ε| := sq_lt_sq.1 hsq_lt
    rw [abs_of_nonneg dist_nonneg, abs_of_pos (by linarith)] at habs
    exact (Metric.infDist_le_dist_of_mem (s := S) (x := WithLp.toLp 2 x) hy).trans habs.le
  · rw [← dist_toLp_sq_eq_sum]
    exact pow_le_pow_left₀ Metric.infDist_nonneg
      (Metric.infDist_le_dist_of_mem (s := S) (x := WithLp.toLp 2 x) hy) 2
  · obtain ⟨y, hyS, hyd⟩ := (Metric.infDist_lt_iff hS_ne).1 hs
    refine ⟨y.ofLp, by simpa [S_fin] using hyS, ?_⟩
    have hy_eq : WithLp.toLp 2 y.ofLp = y := rfl
    rw [← dist_toLp_sq_eq_sum, hy_eq]
    exact pow_lt_pow_left₀ hyd dist_nonneg two_ne_zero

/-! ### Theorem 3.5 (`\label{thm3}` / `\label{GEB2}`): Growth error bound for definable functions -/

/-- **Theorem 3.5 (`\label{thm3}`, `main2024.tex:818-843`).** Let
`f : EuclideanSpace ℝ (Fin n) → EReal` be a proper, lower semicontinuous, definable function in an
o-minimal structure `D`, and let `γ : ℝ` be such that `S := sublevelSetLe f (γ : EReal)` is
nonempty. Then for any `xBar : EuclideanSpace ℝ (Fin n)` and `r > 0`, there exists `φ : ℝ → ℝ`
that is continuous on `[0, ∞)`, `C^1` on `(0, ∞)`, strictly increasing on `[0, ∞)`, concave on
`[0, ∞)`, definable in `D` on `[0, ∞)`, and satisfies `φ 0 = 0` and
`Metric.infDist x (sublevelSetLe f (γ : EReal)) ≤ φ (max 0 ((f x).toReal - γ))`
for all `x ∈ Metric.ball xBar r` with `f x ≠ ⊤`. -/
theorem exists_definable_growthErrorBound {D : Real.OMinimalStructure} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_def : IsDefinableERealFun D f)
    {γ : ℝ} (hS_ne : (sublevelSetLe f (γ : EReal)).Nonempty)
    (xBar : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ φ : ℝ → ℝ,
      ContinuousOn φ (Set.Ici 0) ∧
      ContDiffOn ℝ 1 φ (Set.Ioi 0) ∧
      φ 0 = 0 ∧
      StrictMonoOn φ (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ici 0) φ ∧
      D.IsDefinableFun {t : Fin 1 → ℝ | 0 ≤ t 0} (fun t ↦ φ (t 0)) ∧
      ∀ x ∈ Metric.ball xBar r, f x ≠ ⊤ →
        Metric.infDist x (sublevelSetLe f (γ : EReal)) ≤ φ (max 0 ((f x).toReal - γ)) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall xBar r
  have hK_comp : IsCompact K := isCompact_closedBall xBar r
  have hK_def : D.IsDefinable {x : Fin n → ℝ | WithLp.toLp 2 x ∈ K} := by
    let P : MvPolynomial (Fin n) ℝ :=
      ∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (xBar.ofLp i)) ^ 2
    refine (Real.OMinimalStructure.IsDefinable.poly_le D P (MvPolynomial.C (r ^ 2))).of_eq
      (Set.ext fun x ↦ ?_)
    simp only [K, Metric.mem_closedBall, dist_eq_norm, mem_ofPred_eq, map_sum, map_pow, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, P]
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    simp only [Real.norm_eq_abs, sq_abs, hr.le, true_and]
    rfl
  let S : Set (EuclideanSpace ℝ (Fin n)) := sublevelSetLe f (γ : EReal)
  have hS_def : D.IsDefinable {x : Fin n → ℝ | WithLp.toLp 2 x ∈ S} := by
    have hle_fun := Real.OMinimalStructure.IsDefinable.le_fun hf_def.2
      (Real.OMinimalStructure.IsDefinableFun.const hf_def.2.definable_domain γ)
    refine hle_fun.of_eq (Set.ext fun x ↦ ?_)
    simp only [S, mem_sublevelSetLe_iff, mem_ofPred_eq]
    have hnb := hf_prop.ne_bot (WithLp.toLp 2 x)
    generalize f (WithLp.toLp 2 x) = v at hnb ⊢
    induction v with
    | bot => exact False.elim (hnb rfl)
    | top => simp
    | coe s => simp [EReal.coe_le_coe_iff]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Metric.infDist x S
  have hg_cont : ContinuousOn g K := (Metric.continuous_infDist_pt S).continuousOn
  have hg_nn : ∀ x ∈ K, 0 ≤ g x := fun _ _ ↦ Metric.infDist_nonneg
  have hg_def : D.IsDefinableFun {x : Fin n → ℝ | WithLp.toLp 2 x ∈ K}
      (fun x : Fin n → ℝ ↦ g (WithLp.toLp 2 x)) :=
    (isDefinableFun_infDist_euclidean hS_ne hS_def).mono hK_def (fun _ _ ↦ mem_univ _)
  let h : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ max (f x - (γ : EReal)) 0
  have hh_lsc : LowerSemicontinuousOn h K := by
    refine LowerSemicontinuous.lowerSemicontinuousOn ?_ K
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    by_cases ha : (0 : EReal) ≤ a
    · rcases eq_or_ne a ⊤ with rfl | ha_top
      · convert isClosed_univ using 1; ext x; simp
      · have ha_bot : a ≠ ⊥ := fun hbot ↦ by
          rw [hbot] at ha; exact not_le_of_gt (EReal.bot_lt_coe 0) ha
        have heq : h ⁻¹' Set.Iic a = f ⁻¹' Set.Iic ((a.toReal + γ : ℝ) : EReal) := by
          ext x
          simp only [h, mem_preimage, mem_Iic, max_le_iff, ha, and_true]
          have hnb := hf_prop.ne_bot x
          have ha_coe : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal ha_top ha_bot
          conv_lhs => rw [← ha_coe]
          generalize f x = v at hnb ⊢
          induction v with
          | bot => exact False.elim (hnb rfl)
          | top => simp
          | coe s =>
            rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
            constructor <;> intro hle <;> linarith
        rw [heq]
        exact hf_lsc.isClosed_preimage _
    · have hemp : h ⁻¹' Set.Iic a = ∅ := by
        ext x
        simp only [h, mem_preimage, mem_Iic, max_le_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun _ hle ↦ ha hle
      rw [hemp]
      exact isClosed_empty
  have hh_nn : ∀ x ∈ K, 0 ≤ h x := fun _ _ ↦ le_max_right _ _
  have hh_def : IsDefinableERealFun D h := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · intro hbot
      have h0_le : (0 : EReal) ≤ ⊥ := hbot ▸ le_max_right _ _
      exact not_le_of_gt (EReal.bot_lt_coe 0) h0_le
    · have hdom_eq : {x : Fin n → ℝ | h (WithLp.toLp 2 x) ≠ ⊤} =
          {x : Fin n → ℝ | f (WithLp.toLp 2 x) ≠ ⊤} := by
        ext x
        simp only [h, mem_ofPred_eq, ne_eq, max_eq_top, EReal.zero_ne_top, or_false]
        have hnb := hf_prop.ne_bot (WithLp.toLp 2 x)
        generalize f (WithLp.toLp 2 x) = v at hnb ⊢
        induction v with
        | bot => exact False.elim (hnb rfl)
        | top => simp
        | coe s =>
          rw [← EReal.coe_sub]
          exact ⟨fun _ ↦ EReal.coe_ne_top _, fun _ ↦ EReal.coe_ne_top _⟩
      rw [hdom_eq]
      let U_dom := {x : Fin n → ℝ | f (WithLp.toLp 2 x) ≠ ⊤}
      have hsub_def := hf_def.2.sub (Real.OMinimalStructure.IsDefinableFun.const
        hf_def.2.definable_domain γ)
      have hmax_def := hsub_def.sup (Real.OMinimalStructure.IsDefinableFun.const
        hf_def.2.definable_domain 0)
      refine hmax_def.congr fun x hx ↦ ?_
      dsimp only [h]
      have hnb := hf_prop.ne_bot (WithLp.toLp 2 x)
      conv_rhs => rw [← EReal.coe_toReal hx hnb, ← EReal.coe_sub]
      by_cases hle : (f (WithLp.toLp 2 x)).toReal - γ ≤ 0
      · have hle_e : (((f (WithLp.toLp 2 x)).toReal - γ : ℝ) : EReal) ≤ 0 :=
          EReal.coe_le_coe_iff.2 hle
        rw [max_eq_right hle_e, max_eq_right hle, EReal.toReal_zero]
      · push Not at hle
        have hle_e : (0 : EReal) ≤ (((f (WithLp.toLp 2 x)).toReal - γ : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 hle.le
        rw [max_eq_left hle_e, max_eq_left hle.le, EReal.toReal_coe]
  have hzero : ∀ x ∈ K, h x = 0 → g x = 0 := by
    intro x _ hx0
    have hle_γ : f x ≤ (γ : EReal) := by
      have hsub_le : f x - (γ : EReal) ≤ 0 := hx0 ▸ le_max_left _ _
      have hnb := hf_prop.ne_bot x
      generalize f x = v at hnb hsub_le ⊢
      induction v with
      | bot => exact False.elim (hnb rfl)
      | top => simp at hsub_le
      | coe s =>
        rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsub_le
        rw [EReal.coe_le_coe_iff]
        linarith
    exact Metric.infDist_zero_of_mem hle_γ
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, hbound⟩ :=
    exists_desingularizing_le_of_compact_definable hK_comp hK_def hg_cont hg_nn hg_def
      hh_lsc hh_nn hh_def hzero
  refine ⟨φ, h1, h2, h3, h4, h5, h6, fun x hx htop ↦ ?_⟩
  have hxK : x ∈ K := Metric.ball_subset_closedBall hx
  have hnb := hf_prop.ne_bot x
  have hheq : h x = ((max 0 ((f x).toReal - γ) : ℝ) : EReal) := by
    dsimp only [h]
    conv_lhs => rw [← EReal.coe_toReal htop hnb, ← EReal.coe_sub]
    by_cases hle : (f x).toReal - γ ≤ 0
    · have hle_e : (((f x).toReal - γ : ℝ) : EReal) ≤ 0 := EReal.coe_le_coe_iff.2 hle
      rw [max_eq_right hle_e, max_eq_left hle, EReal.coe_zero]
    · push Not at hle
      have hle_e : (0 : EReal) ≤ (((f x).toReal - γ : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hle.le
      rw [max_eq_left hle_e, max_eq_right hle.le]
  have hhtop : h x ≠ ⊤ := by rw [hheq]; exact EReal.coe_ne_top _
  have htoReal : (h x).toReal = max 0 ((f x).toReal - γ) := by rw [hheq, EReal.toReal_coe]
  have hgx := hbound x hxK hhtop
  rwa [htoReal] at hgx

/-! ### Corollary 3.6: Hölder growth error bound for semialgebraic functions -/

/-- **Corollary 3.6 (`\label{cor2}`, `main2024.tex:866-874`).** Let
`f : EuclideanSpace ℝ (Fin n) → EReal` be a proper, lower semicontinuous, semialgebraic function
(`IsSemialgebraicERealFun f`), and let `γ : ℝ` be such that `S := sublevelSetLe f (γ : EReal)` is
nonempty. Then for any `xBar : EuclideanSpace ℝ (Fin n)` and `r > 0`, there exist constants
`C > 0` and `α ∈ Set.Ioc (0 : ℝ) 1` such that
`Metric.infDist x (sublevelSetLe f (γ : EReal)) ≤ C * (max 0 ((f x).toReal - γ)) ^ α`
for all `x ∈ Metric.ball xBar r` with `f x ≠ ⊤`. -/
theorem exists_holder_growthErrorBound_of_semialgebraic {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_sa : IsSemialgebraicERealFun f)
    {γ : ℝ} (hS_ne : (sublevelSetLe f (γ : EReal)).Nonempty)
    (xBar : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ (C α : ℝ), 0 < C ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ x ∈ Metric.ball xBar r, f x ≠ ⊤ →
        Metric.infDist x (sublevelSetLe f (γ : EReal)) ≤
          C * (max 0 ((f x).toReal - γ)) ^ α := by
  let D := Real.semialgebraicOMinimalStructure
  obtain ⟨φ, hφ_cont, _, hφ0, hφ_smono, hφ_conc, hφ_def, hgeb⟩ :=
    exists_definable_growthErrorBound (D := D) hf_prop hf_lsc hf_sa hS_ne xBar hr
  have hφ_pos : ∀ t > (0 : ℝ), 0 < φ t := fun t ht ↦ by
    rw [← hφ0]
    exact hφ_smono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht.le ht
  -- Apply Miller's Power-Law Valuation Theorem to `ψ(u) := (φ(u⁻¹))⁻¹` as `u → +∞`
  let ψ : ℝ → ℝ := fun u ↦ (φ u⁻¹)⁻¹
  have hψ_edef : D.IsEventuallyDefinableFun ψ := by
    refine ⟨0, ?_⟩
    let U_pos : Set (Fin 1 → ℝ) := {u : Fin 1 → ℝ | 0 < u 0}
    have hU_pos : D.IsDefinable U_pos := Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 0
    have hinv : D.IsDefinableFun U_pos (fun u : Fin 1 → ℝ ↦ (u 0)⁻¹) :=
      (Real.OMinimalStructure.IsDefinableFun.proj hU_pos 0).inv (fun _ hu ↦ ne_of_gt hu)
    have hmap : D.IsDefinableMap U_pos (fun u : Fin 1 → ℝ ↦ ![(u 0)⁻¹]) :=
      ⟨hU_pos, fun i ↦ by fin_cases i; exact hinv⟩
    have hcomp := hφ_def.comp_map hmap fun u (hu : 0 < u 0) ↦ by
      simp only [mem_ofPred_eq, Matrix.cons_val_zero]
      exact inv_nonneg.2 hu.le
    exact hcomp.inv fun u (hu : 0 < u 0) ↦ (hφ_pos _ (inv_pos.2 hu)).ne'
  have hψ_ne0 : ∀ᶠ u in atTop, ψ u ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ inv_ne_zero (hφ_pos _ (inv_pos.2 hu)).ne'
  obtain ⟨_, _, _, _, _, e, ⟨c, ⟨_, hc_ne0, hc_lim, _, _⟩, _⟩, _⟩ :=
    Real.OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded
      Real.isPolynomiallyBounded_semialgebraicOMinimalStructure hψ_edef hψ_ne0
  have hc_pos : 0 < c := by
    have hnn : 0 ≤ c := le_of_tendsto_of_tendsto tendsto_const_nhds hc_lim
      ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦
        mul_nonneg (inv_nonneg.2 (hφ_pos _ (inv_pos.2 hu)).le) (Real.rpow_nonneg hu.le _))
    exact lt_of_le_of_ne hnn (Ne.symm hc_ne0)
  have hlim_zero : Tendsto (fun t : ℝ ↦ φ t * t ^ (-e)) (𝓝[>] 0) (𝓝 c⁻¹) := by
    have hinv_tendsto : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hcomp := (hc_lim.inv₀ hc_pos.ne').comp hinv_tendsto
    refine hcomp.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    dsimp only [Function.comp_apply, ψ]
    rw [inv_inv, mul_inv, inv_inv, Real.inv_rpow ht.le, inv_inv]
  have he_pos : 0 < e := by
    by_contra! he_le0
    have hφ_lim0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousWithinAt φ (Set.Ici 0) 0 := hφ_cont 0 (by simp)
      rw [ContinuousWithinAt, hφ0] at hc0
      exact hc0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have h0_lim : Tendsto (fun t : ℝ ↦ φ t * t ^ (-e)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        mul_nonneg (hφ_pos t ht).le (Real.rpow_nonneg (le_of_lt ht) _)) ?_ hφ_lim0
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with t (ht : 0 < t) ht1
      have hpow_le1 : t ^ (-e) ≤ 1 :=
        Real.rpow_le_one ht.le ht1.2.le (neg_nonneg.2 he_le0)
      nlinarith [hφ_pos t ht]
    have heq := tendsto_nhds_unique hlim_zero h0_lim
    exact (inv_pos.2 hc_pos).ne' heq
  have he_le1 : e ≤ 1 := by
    by_contra! he_gt1
    have hφ1_pos : 0 < φ 1 := hφ_pos 1 zero_lt_one
    have hconc_lower : ∀ t ∈ Set.Ioc (0 : ℝ) 1, φ 1 * t ≤ φ t := by
      intro t ht
      have hconv := hφ_conc.2 (by simp : (0 : ℝ) ∈ Set.Ici 0) (by simp : (1 : ℝ) ∈ Set.Ici 0)
        (sub_nonneg.2 ht.2) ht.1.le (by ring)
      have hlin : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
      rw [hlin, hφ0] at hconv
      simp only [smul_eq_mul, mul_zero, zero_add] at hconv
      linarith [show t * φ 1 = φ 1 * t by ring]
    have hlim_prod : Tendsto (fun t : ℝ ↦ (φ t * t ^ (-e)) * t ^ (e - 1)) (𝓝[>] 0) (𝓝 (c⁻¹ * 0)) :=
      hlim_zero.mul ((continuous_id.rpow_const (fun _ ↦ Or.inr (sub_pos.2 he_gt1).le)).tendsto' 0 0
        (Real.zero_rpow (sub_pos.2 he_gt1).ne') |>.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at hlim_prod
    have hge_φ1 : ∀ᶠ t in 𝓝[>] 0, φ 1 ≤ (φ t * t ^ (-e)) * t ^ (e - 1) := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with t (ht : 0 < t) ht1
      have hpow_eq : t ^ (-e) * t ^ (e - 1) = t⁻¹ := by
        rw [← Real.rpow_add ht, show -e + (e - 1) = -1 by ring, Real.rpow_neg_one]
      calc φ 1 = (φ 1 * t) * t⁻¹ := by field_simp [ht.ne']
        _ ≤ φ t * t⁻¹ :=
          mul_le_mul_of_nonneg_right (hconc_lower t ⟨ht, ht1.2.le⟩) (inv_nonneg.2 ht.le)
        _ = (φ t * t ^ (-e)) * t ^ (e - 1) := by rw [← hpow_eq]; ring
    have hφ1_le0 : φ 1 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_prod hge_φ1
    linarith
  -- Bound `φ t ≤ C₁ * t ^ e` on `[0, 1]`
  have hev_nhds := Metric.tendsto_nhds.1 hlim_zero 1 zero_lt_one
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.1 hev_nhds
  let δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : ∀ t ∈ Set.Ioc (0 : ℝ) δ, φ t ≤ (c⁻¹ + 1) * t ^ e := by
    intro t ht
    have ht_le : t ≤ δ := ht.2
    have hdist : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀_pos))
    have h1 := hδ₀_ball ⟨Metric.mem_ball.2 hdist, ht.1⟩
    rw [Real.dist_eq, abs_lt] at h1
    have hle_c1 : φ t * t ^ (-e) ≤ c⁻¹ + 1 := by linarith [h1.2]
    have hpow_pos : 0 < t ^ e := Real.rpow_pos_of_pos ht.1 e
    calc φ t = (φ t * t ^ (-e)) * t ^ e := by
          rw [mul_assoc, ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ (c⁻¹ + 1) * t ^ e := mul_le_mul_of_nonneg_right hle_c1 hpow_pos.le
  have hcomp_ratio : ContinuousOn (fun t : ℝ ↦ φ t / t ^ e) (Set.Icc δ 1) := by
    refine (hφ_cont.mono (Icc_subset_Ici_iff hδ_lt1.le |>.2 hδ_pos.le)).div ?_
      (fun t ht ↦ (Real.rpow_pos_of_pos (hδ_pos.trans_le ht.1) e).ne')
    exact (continuous_id.rpow_const (fun _ ↦ Or.inr he_pos.le)).continuousOn
  have hbdd_ratio : BddAbove ((fun t : ℝ ↦ φ t / t ^ e) '' Set.Icc δ 1) :=
    (isCompact_Icc.image_of_continuousOn hcomp_ratio).bddAbove
  let C₂ : ℝ := max 1 (sSup ((fun t : ℝ ↦ φ t / t ^ e) '' Set.Icc δ 1))
  let C₁ : ℝ := max (c⁻¹ + 1) C₂
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hφ_Icc01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ C₁ * t ^ e := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hφ0, Real.zero_rpow he_pos.ne', mul_zero]
    · by_cases ht_le_δ : t ≤ δ
      · exact (hsmall t ⟨ht_pos, ht_le_δ⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le e))
      · push Not at ht_le_δ
        have ht_icc : t ∈ Set.Icc δ 1 := ⟨ht_le_δ.le, ht.2⟩
        have hratio : φ t / t ^ e ≤ C₂ :=
          (le_csSup hbdd_ratio ⟨t, ht_icc, rfl⟩).trans (le_max_right _ _)
        have hpow_pos : 0 < t ^ e := Real.rpow_pos_of_pos ht_pos e
        calc φ t = (φ t / t ^ e) * t ^ e := (div_mul_cancel₀ _ hpow_pos.ne').symm
          _ ≤ C₂ * t ^ e := mul_le_mul_of_nonneg_right hratio hpow_pos.le
          _ ≤ C₁ * t ^ e := mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_pos.le
  let S_set := sublevelSetLe f (γ : EReal)
  let C : ℝ := max C₁ (r + Metric.infDist xBar S_set)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C, e, hC_pos, ⟨he_pos, he_le1⟩, fun x hx htop ↦ ?_⟩
  let t : ℝ := max 0 ((f x).toReal - γ)
  have ht_nn : 0 ≤ t := le_max_left _ _
  by_cases ht_le1 : t ≤ 1
  · exact (hgeb x hx htop).trans ((hφ_Icc01 t ⟨ht_nn, ht_le1⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_nn e)))
  · push Not at ht_le1
    have hpow_ge1 : (1 : ℝ) ≤ t ^ e := Real.one_le_rpow ht_le1.le he_pos.le
    have hdist_le : Metric.infDist x S_set ≤ r + Metric.infDist xBar S_set := by
      have htri := Metric.infDist_le_infDist_add_dist (s := S_set) (x := x) (y := xBar)
      have hx_dist : dist x xBar ≤ r := (Metric.mem_ball.1 hx).le
      linarith
    have hbound_r : r + Metric.infDist xBar S_set ≤ C * t ^ e := by
      calc r + Metric.infDist xBar S_set ≤ C * 1 := by
            rw [mul_one]; exact le_max_right _ _
        _ ≤ C * t ^ e := mul_le_mul_of_nonneg_left hpow_ge1 hC_pos.le
    exact hdist_le.trans hbound_r

/-! ### Non-degenerate semialgebraic witness (`f(x₀, x₁) = x₀^4 + x₁^2` on `ℝ²`) -/

/-- Concrete semialgebraic objective `f(x₀, x₁) = (x₀^4 + x₁^2 : EReal)` on `ℝ²`, exhibiting a
non-quadratic Hölder growth exponent (`α = 1 / 4` along the `x₀`-axis, `α = 1 / 2` along `x₁`). -/
@[expose] def quarticQuadSemialgObj (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (((x.ofLp 0) ^ 4 + (x.ofLp 1) ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `quarticQuadSemialgObj`. -/
theorem quarticQuadSemialgObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    quarticQuadSemialgObj x = (((x.ofLp 0) ^ 4 + (x.ofLp 1) ^ 2 : ℝ) : EReal) := rfl

/-- `quarticQuadSemialgObj` is proper (`TauCeti.IsProper`). -/
theorem isProper_quarticQuadSemialgObj : TauCeti.IsProper quarticQuadSemialgObj := by
  rw [TauCeti.isProper_def]
  exact ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

/-- `quarticQuadSemialgObj` is lower semicontinuous. -/
theorem lowerSemicontinuous_quarticQuadSemialgObj :
    LowerSemicontinuous quarticQuadSemialgObj := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x.ofLp 0) ^ 4 + (x.ofLp 1) ^ 2) := by
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    fun_prop
  exact continuous_coe_real_ereal.comp hcont |>.lowerSemicontinuous

/-- `quarticQuadSemialgObj` is semialgebraic (`IsSemialgebraicERealFun`). -/
theorem isSemialgebraicERealFun_quarticQuadSemialgObj :
    IsSemialgebraicERealFun quarticQuadSemialgObj := by
  rw [isSemialgebraicERealFun_iff]
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  let P : MvPolynomial (Fin 3) ℝ := (X 0) ^ 4 + (X 1) ^ 2 - X 2
  convert TauCeti.isSemialgebraic_eval_eq_zero P using 1
  ext z
  simp only [quarticQuadSemialgObj_def, mem_ofPred_eq, P, map_sub, map_add, map_pow, eval_X,
    sub_eq_zero, Fin.init, Fin.castSucc_zero, Fin.castSucc_one,
    show (Fin.last 2 : Fin 3) = 2 from rfl]
  rw [EReal.coe_eq_coe_iff]

/-- Non-degenerate instantiation of Corollary 3.6 on `quarticQuadSemialgObj`:
around `0 ∈ ℝ²` with `γ = 0`, `sublevelSetLe quarticQuadSemialgObj 0 = {0}`, and there exist
`C > 0` and `α ∈ (0, 1]` such that `‖x‖ ≤ C * (x₀^4 + x₁^2)^α` on `Metric.ball 0 1`. -/
theorem exists_holder_error_bound_quarticQuadSemialgObj :
    sublevelSetLe quarticQuadSemialgObj 0 = {0} ∧
      ∃ (C α : ℝ), 0 < C ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖x‖ ≤ C * ((x.ofLp 0) ^ 4 + (x.ofLp 1) ^ 2) ^ α := by
  have hS_eq : sublevelSetLe quarticQuadSemialgObj 0 = {0} := by
    ext x
    simp only [mem_sublevelSetLe_iff, quarticQuadSemialgObj_def, ← EReal.coe_zero,
      EReal.coe_le_coe_iff, mem_singleton_iff]
    refine ⟨fun hle ↦ ?_, fun hx0 ↦ by simp [hx0]⟩
    have hpow4 : (x.ofLp 0) ^ 4 = ((x.ofLp 0) ^ 2) ^ 2 := by ring
    have h0sq : (x.ofLp 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((x.ofLp 0) ^ 2), sq_nonneg (x.ofLp 1)]
    have h0 : x.ofLp 0 = 0 := sq_eq_zero_iff.1 h0sq
    have h1 : x.ofLp 1 = 0 := by
      nlinarith [sq_nonneg ((x.ofLp 0) ^ 2), sq_nonneg (x.ofLp 1)]
    ext i; fin_cases i <;> simp [h0, h1]
  have hS_ne : (sublevelSetLe quarticQuadSemialgObj 0).Nonempty := ⟨0, by simp [hS_eq]⟩
  obtain ⟨C, α, hC, hα, hgeb⟩ := exists_holder_growthErrorBound_of_semialgebraic
    isProper_quarticQuadSemialgObj lowerSemicontinuous_quarticQuadSemialgObj
    isSemialgebraicERealFun_quarticQuadSemialgObj hS_ne 0 zero_lt_one
  refine ⟨hS_eq, C, α, hC, hα, fun x hx ↦ ?_⟩
  have hgx := hgeb x hx (EReal.coe_ne_top _)
  simp only [EReal.coe_zero] at hgx
  rw [hS_eq, Metric.infDist_singleton, dist_zero_right] at hgx
  have hnn : 0 ≤ (x.ofLp 0) ^ 4 + (x.ofLp 1) ^ 2 := by positivity
  have hmax : max 0 ((quarticQuadSemialgObj x).toReal - 0) =
      (x.ofLp 0) ^ 4 + (x.ofLp 1) ^ 2 := by
    simp only [quarticQuadSemialgObj_def, EReal.toReal_coe, sub_zero, max_eq_right hnn]
  rwa [hmax] at hgx

end Papers.arxiv_2310_03947

end
