module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Güven Aksoy, Daniel Akech Thiong,
   "Equality in Degrees of Compactness: Schauder's Theorem and s-numbers", arXiv:2306.03629,
   https://arxiv.org/abs/2306.03629. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03629.Defs
public import Papers.arxiv_2306_03629.RademacherScheme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Source Discrepancies and Refutations for arXiv:2306.03629

Formal counterexamples and refutations under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for compiled claims in Aksoy and Thiong (`arXiv:2306.03629`) whose literal
statements fail under all standing hypotheses.

## Main declarations

* `Papers.arxiv_2306_03629.HasLiteralSAddTypo`,
  `Papers.arxiv_2306_03629.sFunction_add_typo_refuted`: refutation of the literal subadditivity
  typo $s_{m+n-1}(S+T) \le s_m(T) + s_n(T)$ at `main.tex:122`.
* `Papers.arxiv_2306_03629.kuratowskiMeasureOp_id_lp_one_ne_kolmogorov`: the diameter-based
  measure $\gamma(I_{\ell_1}) \ge 2$ differs from $\lim_n \delta_n(I_{\ell_1}) = 1$ (`main.tex:190`,
  `main.tex:296`).
* `Papers.arxiv_2306_03629.rademacher_lpInfty_norm_sum`,
  `Papers.arxiv_2306_03629.rademacher_lpInfty_not_l2`: at $p = \infty$ (`main.tex:389`), finite
  Rademacher sums in $L_\infty[0, 1]$ carry the $\ell_1$ norm $\sum_k |c_k|$, refuting both
  Khintchine's upper inequality and any isomorphism $\ell_2 \simeq_L R_\infty$.
* `Papers.arxiv_2306_03629.all_banach_have_elrp_refuted`: counterexample on $c_0(\mathbb{N})$
  with the zero scheme refuting the claim (`main.tex:687`) that every Banach space satisfies ELRP.
* `Papers.arxiv_2306_03629.elrp_scheme_nonvacuous`,
  `Papers.arxiv_2306_03629.approxNumberScheme_adjoint_eq_refuted`: non-vacuity witness on
  $\ell_2^2$ for `(GeneralizedApproximationScheme, HasELRP, SeparableRange)` and disproof of the
  adjoint equality $a_n(T, Q) = a_n(T^*, Q^*)$ (`main.tex:689-714`) for every dual scheme $Q^*$.
* `Papers.arxiv_2306_03629.schauder_qCompact_refuted`,
  `Papers.arxiv_2306_03629.schauder_qCompact_symm_refuted`: refutations of
  $\tau_n(T^*, Q^*) = \tau_n(T, Q)$ (`main.tex:645-665`) under the generalized Kolmogorov,
  symmetzed $\ell_\infty(B_{X^*})$ embedding, and $\ell_1(B_X)$ surjection formulations.

## Source correspondence

From `main.tex` (`arXiv:2306.03629`):
* `main.tex:122`: `HasLiteralSAddTypo`, `sFunction_add_typo_refuted`.
* `main.tex:190,296`: `kuratowskiMeasureOp_id_lp_one_ne_kolmogorov`.
* `main.tex:389`: `rademacher_lpInfty_norm_sum`, `rademacher_lpInfty_not_l2`.
* `main.tex:687`: `all_banach_have_elrp_refuted`.
* `main.tex:689-714`: `elrp_scheme_nonvacuous`, `approxNumberScheme_adjoint_eq_refuted`.
* `main.tex:630,645-665`: `schauder_qCompact_refuted`, `schauder_qCompact_symm_refuted`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open PaperLib
open scoped NNReal Pointwise ZeroAtInfty

namespace Papers.arxiv_2306_03629

universe u

/-! ### 1. Subadditivity Typo in Definition 1.1 (`main.tex:122`) -/

/-- The literal condition from `main.tex:122`: `s_{m+n-1}(S + T) ≤ s_m(T) + s_n(T)` alongside
`s₁(T) = ‖T‖₊`. -/
def HasLiteralSAddTypo (𝕜 : Type u) [RCLike 𝕜] (s : TauCeti.SNumbers.SNumberFamily 𝕜) : Prop :=
  (∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y), s T 1 = ‖T‖₊) ∧
  (∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (S T : X →L[𝕜] Y) {m n : ℕ},
    1 ≤ m → 1 ≤ n → s (S + T) (m + n - 1) ≤ s T m + s T n)

/-- Definitional characterization of `HasLiteralSAddTypo`. -/
theorem hasLiteralSAddTypo_iff (𝕜 : Type u) [RCLike 𝕜]
    (s : TauCeti.SNumbers.SNumberFamily 𝕜) :
    HasLiteralSAddTypo 𝕜 s ↔
      (∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y), s T 1 = ‖T‖₊) ∧
      (∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (S T : X →L[𝕜] Y) {m n : ℕ},
        1 ≤ m → 1 ≤ n → s (S + T) (m + n - 1) ≤ s T m + s T n) :=
  Iff.rfl

/-- Refutation of the literal subadditivity typo `s_{m+n-1}(S + T) ≤ s_m(T) + s_n(T)` on the
canonical `1`-indexed approximation numbers `T ↦ (n ↦ T.singularValue (n - 1))`. -/
theorem sFunction_add_typo_refuted :
    ¬ HasLiteralSAddTypo ℝ (fun T n ↦ T.singularValue (n - 1)) := by
  rintro ⟨_, hadd⟩
  let I : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have h := hadd ((2 : ℝ) • I) I (m := 1) (n := 1) le_rfl le_rfl
  simp only [Nat.reduceAdd, Nat.sub_self, ContinuousLinearMap.singularValue_zero] at h
  have h3 : (‖(2 : ℝ) • I + I‖₊ : ℝ) ≤ (‖I‖₊ : ℝ) + (‖I‖₊ : ℝ) := by exact_mod_cast h
  have hsum : (2 : ℝ) • I + I = (3 : ℝ) • I := by
    ext
    simp
    ring
  rw [hsum] at h3
  have hI : ‖I‖ = 1 := by simp [I]
  have hnorm : ‖(3 : ℝ) • I‖ = 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hI, mul_one]
  change ‖(3 : ℝ) • I‖ ≤ ‖I‖ + ‖I‖ at h3
  linarith

/-! ### 2. Diameter vs. Ball Measure of Non-Compactness (`main.tex:190, 296`) -/

/-- On `X = ℓ₁(ℕ, ℝ)`, `‖eᵢ - eⱼ‖ = 2` for `i ≠ j`, so any finite bounded cover of `B_X` has some
piece of diameter at least `2`. Consequently `kuratowskiMeasureOp (id ℝ X) ≥ 2` while every
Kolmogorov number `δₙ(id ℝ X)` equals `1`. -/
theorem kuratowskiMeasureOp_id_lp_one_ne_kolmogorov :
    let X := lp (fun _ : ℕ ↦ ℝ) 1
    let T : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
    (∀ n : ℕ, (T.kolmogorovNumber n : ℝ) = 1) ∧ 2 ≤ kuratowskiMeasureOp T := by
  intro X T
  constructor
  · intro n
    change (ContinuousLinearMap.kolmogorovNumber (ContinuousLinearMap.id ℝ X) n : ℝ) = 1
    rw [ContinuousLinearMap.kolmogorovNumber_id]
    have hrank : (n : Cardinal) < Module.rank ℝ X := by
      have hli : LinearIndependent ℝ
          (fun i : Fin (n + 1) ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.1 1) :=
        (lp.linearIndependent_single_one (𝕜 := ℝ) (ι := ℕ) (p := 1)).comp
          Fin.val Fin.val_injective
      have hle : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ X := by
        simpa [Cardinal.mk_fin] using hli.cardinal_le_rank
      exact (Nat.cast_lt.mpr (Nat.lt_succ_self n)).trans_le hle
    simp [hrank]
  · rw [kuratowskiMeasureOp_def, kuratowskiMeasureSet_def]
    refine le_csInf ?_ ?_
    · refine ⟨3, by norm_num, 1, fun _ ↦ Metric.closedBall (0 : X) 1, ?_, fun _ ↦ ?_⟩
      · intro x hx
        rcases hx with ⟨y, hy, rfl⟩
        exact Set.mem_iUnion.mpr ⟨0, hy⟩
      · refine ⟨Metric.isBounded_closedBall, ?_⟩
        exact (Metric.diam_closedBall (zero_le_one : (0 : ℝ) ≤ 1)).trans_lt (by norm_num)
    · rintro r ⟨_, m, A, hcov, hdiam⟩
      have hle : (2 : ℝ) ≤ r := by
        by_contra! hr2
        have hmem : ∀ i : Fin (m + 1), ∃ k : Fin m,
            lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.1 1 ∈ A k := by
          intro i
          have hi : lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.1 1 ∈ T '' Metric.closedBall (0 : X) 1 := by
            refine ⟨lp.single 1 i.1 1, ?_, rfl⟩
            rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single zero_lt_one]
            norm_num
          exact Set.mem_iUnion.mp (hcov hi)
        choose f hf using hmem
        obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
          (by simp : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)))
        have hdist : dist (lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.1 1)
            (lp.single (E := fun _ : ℕ ↦ ℝ) 1 j.1 1) = 2 := by
          rw [dist_eq_norm]
          have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
          have hp1 : (0 : ℝ) < ENNReal.toReal 1 := by norm_num
          have hsum : (∑' t : ℕ, ‖(lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.1 1 -
              lp.single (E := fun _ : ℕ ↦ ℝ) 1 j.1 1) t‖) = 2 := by
            have hsupp : ∀ t : ℕ, t ∉ ({i.1, j.1} : Finset ℕ) →
                ‖(lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.1 1 -
                  lp.single (E := fun _ : ℕ ↦ ℝ) 1 j.1 1) t‖ = 0 := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
              simp [lp.single_apply, ht.1, ht.2]
            rw [tsum_eq_sum hsupp, Finset.sum_pair hij']
            simp [lp.single_apply, hij', Ne.symm hij']
            norm_num
          have hnorm := lp.norm_eq_tsum_rpow hp1
            (lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.1 1 - lp.single (E := fun _ : ℕ ↦ ℝ) 1 j.1 1)
          simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at hnorm
          rw [hnorm, hsum]
        have hdiam_le : dist (lp.single (E := fun _ : ℕ ↦ ℝ) 1 i.1 1)
            (lp.single (E := fun _ : ℕ ↦ ℝ) 1 j.1 1) ≤ Metric.diam (A (f i)) :=
          Metric.dist_le_diam_of_mem (hdiam (f i)).1 (hf i) (hfeq ▸ hf j)
        linarith [(hdiam (f i)).2]
      exact hle

/-! ### 3. Refutation of Universal ELRP on `c₀(ℕ)` (`main.tex:687`) -/

private noncomputable def c0SignedSum (s : Finset ℕ) (σ : ℕ → ℝ) : C₀(ℕ, ℝ) where
  toFun n := if n ∈ s then σ n else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop, Metric.tendsto_atTop]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · intro ε hε
      exact ⟨0, fun n _ ↦ by simpa using hε⟩
    · intro ε hε
      refine ⟨s.max' hs + 1, fun n hn ↦ ?_⟩
      have hnot : n ∉ s := fun hmem ↦
        Nat.lt_irrefl n (Nat.lt_of_le_of_lt (Finset.le_max' s n hmem)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn))
      simpa [hnot] using hε

private lemma c0SignedSum_eq_sum (s : Finset ℕ) (σ : ℕ → ℝ) :
    c0SignedSum s σ = ∑ k ∈ s, σ k • ZeroAtInftyContinuousMap.single k (1 : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext n
    simp [c0SignedSum]
  | insert a s ha ih =>
    ext n
    rw [Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul,
      ZeroAtInftyContinuousMap.single_apply, ← ih]
    change (if n ∈ insert a s then σ n else 0) =
      σ a * (if n = a then 1 else 0) + (if n ∈ s then σ n else 0)
    by_cases hna : n = a
    · subst hna
      simp [ha]
    · simp [hna]

private lemma norm_c0SignedSum_le (s : Finset ℕ) {σ : ℕ → ℝ} (hσ : ∀ n, |σ n| ≤ 1) :
    ‖c0SignedSum s σ‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le zero_le_one]
  intro n
  change ‖if n ∈ s then σ n else 0‖ ≤ 1
  by_cases hn : n ∈ s
  · simpa [hn, Real.norm_eq_abs] using hσ n
  · simp [hn]

private lemma summable_strongDual_c0Single (f : StrongDual ℝ C₀(ℕ, ℝ)) :
    Summable fun n : ℕ ↦ f (ZeroAtInftyContinuousMap.single n (1 : ℝ)) := by
  refine Summable.of_abs ?_
  refine summable_of_sum_le (c := ‖f‖) (fun _ ↦ abs_nonneg _) fun s ↦ ?_
  let σ : ℕ → ℝ := fun n ↦
    if 0 ≤ f (ZeroAtInftyContinuousMap.single n (1 : ℝ)) then 1 else -1
  have hσ : ∀ n, |σ n| ≤ 1 := fun n ↦ by dsimp [σ]; split_ifs <;> norm_num
  have hsum_eq : ∑ n ∈ s, |f (ZeroAtInftyContinuousMap.single n (1 : ℝ))| =
      f (c0SignedSum s σ) := by
    rw [c0SignedSum_eq_sum s σ, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    dsimp [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  rw [hsum_eq]
  calc f (c0SignedSum s σ) ≤ |f (c0SignedSum s σ)| := le_abs_self _
    _ = ‖f (c0SignedSum s σ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖c0SignedSum s σ‖ := f.le_opNorm _
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left (norm_c0SignedSum_le s hσ) (norm_nonneg f)
    _ = ‖f‖ := mul_one _

private noncomputable def c0BidualSum : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' n : ℕ, f (ZeroAtInftyContinuousMap.single n (1 : ℝ))
      map_add' := fun f g ↦ by
        have hf := summable_strongDual_c0Single f
        have hg := summable_strongDual_c0Single g
        simpa [add_apply] using hf.tsum_add hg
      map_smul' := fun c f ↦ by
        have hf := summable_strongDual_c0Single f
        simpa [smul_apply, smul_eq_mul] using hf.tsum_mul_left c }
    1 fun f ↦ by
      rw [one_mul]
      have hf := summable_strongDual_c0Single f
      refine le_of_tendsto' hf.hasSum.norm fun s ↦ ?_
      have heq : ∑ n ∈ s, f (ZeroAtInftyContinuousMap.single n (1 : ℝ)) =
          f (c0SignedSum s fun _ ↦ 1) := by
        rw [c0SignedSum_eq_sum, map_sum]
        simp
      rw [heq]
      exact (f.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg f)
        (norm_c0SignedSum_le s fun _ ↦ by norm_num)))

private lemma norm_c0BidualSum_sub_two_single_le (N : ℕ) :
    ‖c0BidualSum - (2 : ℝ) • NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ)
      (ZeroAtInftyContinuousMap.single N (1 : ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  have hf := summable_strongDual_c0Single f
  let g : ℕ → ℝ := fun n ↦
    (if n = N then -1 else 1) * f (ZeroAtInftyContinuousMap.single n (1 : ℝ))
  have hg : HasSum g ((c0BidualSum -
      (2 : ℝ) • NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ)
        (ZeroAtInftyContinuousMap.single N (1 : ℝ))) f) := by
    have hsplit : g =
        fun n ↦ f (ZeroAtInftyContinuousMap.single n (1 : ℝ)) +
          (if n = N then (-2 : ℝ) * f (ZeroAtInftyContinuousMap.single N (1 : ℝ)) else 0) := by
      ext n
      by_cases hn : n = N
      · simp [g, hn]
        ring
      · simp [g, hn]
    rw [hsplit]
    have hfin :
        HasSum (fun n : ℕ ↦ if n = N then
            (-2 : ℝ) * f (ZeroAtInftyContinuousMap.single N (1 : ℝ)) else 0)
          ((-2 : ℝ) * f (ZeroAtInftyContinuousMap.single N (1 : ℝ))) :=
      hasSum_ite_eq N _
    convert hf.hasSum.add hfin using 1
    simp only [sub_apply, smul_apply, smul_eq_mul, NormedSpace.dual_def]
    change ∑' n : ℕ, f (ZeroAtInftyContinuousMap.single n (1 : ℝ)) -
        2 * f (ZeroAtInftyContinuousMap.single N (1 : ℝ)) =
      ∑' n : ℕ, f (ZeroAtInftyContinuousMap.single n (1 : ℝ)) +
        -2 * f (ZeroAtInftyContinuousMap.single N (1 : ℝ))
    ring
  refine le_of_tendsto' hg.norm fun s ↦ ?_
  let σ : ℕ → ℝ := fun n ↦ if n = N then -1 else 1
  have heq : ∑ n ∈ s, g n = f (c0SignedSum s σ) := by
    rw [c0SignedSum_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [heq]
  exact (f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg f)
    (norm_c0SignedSum_le s fun n ↦ by dsimp [σ]; split_ifs <;> norm_num))

/-- Counterexample refuting the prose claim (`main.tex:687`) that every Banach space satisfies
the Extended Local Reflexivity Property (`HasELRP`). Specifically, `c₀(ℕ)` with the trivial
zero approximation scheme fails `HasELRP`. -/
theorem all_banach_have_elrp_refuted :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (Q : GeneralizedApproximationScheme ℝ X), HasELRP ℝ X Q := by
  intro hall
  let X := C₀(ℕ, ℝ)
  let Q : GeneralizedApproximationScheme ℝ X :=
    GeneralizedApproximationScheme.ofSubmoduleSeq (fun _ ↦ ⊥) rfl (fun _ _ _ ↦ le_rfl)
  let J := NormedSpace.inclusionInDoubleDual ℝ X
  let C : Set (StrongDual ℝ (StrongDual ℝ X)) :=
    insert c0BidualSum (Set.range fun n : ℕ ↦ J (ZeroAtInftyContinuousMap.single n (1 : ℝ)))
  have hC : C.Countable := (Set.countable_range _).insert c0BidualSum
  have hF : (0 : Set (StrongDual ℝ (StrongDual ℝ X))) ∈ (doubleDualScheme Q).families 0 :=
    (doubleDualScheme Q).zero_set_mem 0
  let K : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := Submodule.span ℝ (0 ∪ C)
  obtain ⟨P, hPnorm, hPid⟩ :=
    (hasELRP_iff ℝ X Q).mp (hall X Q) C hC 0 0 hF (ε := 1 / 4) (by norm_num)
  have hsumK : c0BidualSum ∈ K := Submodule.subset_span (Or.inr (Set.mem_insert _ _))
  let y : X := P ⟨c0BidualSum, hsumK⟩
  have hy0 : Filter.Tendsto y Filter.atTop (nhds 0) := by
    simpa [cocompact_eq_atTop] using y.zero_at_infty'
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy0 (1 / 4) (by norm_num)
  have hyN : |y N| < 1 / 4 := by
    simpa [Real.dist_eq, sub_zero] using hN N le_rfl
  have hJN_C : J (ZeroAtInftyContinuousMap.single N (1 : ℝ)) ∈ C := Or.inr ⟨N, rfl⟩
  have hJN_K : J (ZeroAtInftyContinuousMap.single N (1 : ℝ)) ∈ K :=
    Submodule.subset_span (Or.inr hJN_C)
  let v : StrongDual ℝ (StrongDual ℝ X) :=
    c0BidualSum - (2 : ℝ) • J (ZeroAtInftyContinuousMap.single N (1 : ℝ))
  have hvK : v ∈ K := K.sub_mem hsumK (K.smul_mem 2 hJN_K)
  have hPv : P ⟨v, hvK⟩ = y - (2 : ℝ) • ZeroAtInftyContinuousMap.single N (1 : ℝ) := by
    have heq : (⟨v, hvK⟩ : K) =
        ⟨c0BidualSum, hsumK⟩ - (2 : ℝ) • ⟨J (ZeroAtInftyContinuousMap.single N (1 : ℝ)), hJN_K⟩ :=
      rfl
    rw [heq, map_sub, map_smul, hPid (ZeroAtInftyContinuousMap.single N (1 : ℝ)) hJN_C hJN_K]
  have hlow : (7 : ℝ) / 4 < ‖P ⟨v, hvK⟩‖ := by
    have heval : |P ⟨v, hvK⟩ N| ≤ ‖P ⟨v, hvK⟩‖ := by
      rw [← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (P ⟨v, hvK⟩).toBCF.norm_coe_le_norm N
    have hN1 : (ZeroAtInftyContinuousMap.single N (1 : ℝ) : C₀(ℕ, ℝ)) N = 1 :=
      ZeroAtInftyContinuousMap.single_eq_same N 1
    have hval : P ⟨v, hvK⟩ N = y N - 2 := by
      rw [hPv, sub_apply, smul_apply, smul_eq_mul, hN1, mul_one]
    rw [hval] at heval
    have h2 : 2 - |y N| ≤ |y N - 2| := by
      have := abs_sub_abs_le_abs_sub (2 : ℝ) (y N)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm] at this
      exact this
    linarith
  have hup : ‖P ⟨v, hvK⟩‖ ≤ 5 / 4 := by
    calc ‖P ⟨v, hvK⟩‖ ≤ ‖P‖ * ‖(⟨v, hvK⟩ : K)‖ := P.le_opNorm _
      _ ≤ (1 + 1 / 4) * 1 := mul_le_mul hPnorm (norm_c0BidualSum_sub_two_single_le N)
          (norm_nonneg (⟨v, hvK⟩ : K)) (by norm_num)
      _ = 5 / 4 := by norm_num
  linarith

/-! ### 4. Joint Non-Vacuity and Refutations of Section 3 Dual Equalities -/

private noncomputable def spanE0Seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => ⊥
  | _ + 1 => Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}

private lemma spanE0Seq_mono : Monotone spanE0Seq := by
  intro m n hmn
  rcases m with _ | m
  · exact bot_le
  · rcases n with _ | n
    · omega
    · exact le_rfl

/-- Concrete generalized approximation scheme on `EuclideanSpace ℝ (Fin 2)` whose positive-index
subspaces equal `span {e₀}`. -/
noncomputable def spanE0Scheme : GeneralizedApproximationScheme ℝ (EuclideanSpace ℝ (Fin 2)) :=
  GeneralizedApproximationScheme.ofSubmoduleSeq spanE0Seq rfl spanE0Seq_mono

private lemma mem_spanE0Scheme_iff (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    A ∈ spanE0Scheme.families n ↔
      ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), V ≤ spanE0Seq n ∧ A = (V : Set _) := by
  rw [spanE0Scheme]
  exact GeneralizedApproximationScheme.mem_ofSubmoduleSeq_iff spanE0Seq _ spanE0Seq_mono n A

private noncomputable def bidualToEuclidean2 :
    StrongDual ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ WithLp.toLp 2 (fun i ↦ φ (EuclideanSpace.proj i))
      map_add' := fun φ ψ ↦ by ext i; rfl
      map_smul' := fun c φ ↦ by ext i; rfl }
    2 fun φ ↦ by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ φ (EuclideanSpace.proj i))‖ ^ 2 ≤
          (2 * ‖φ‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hcoord : ∀ i : Fin 2, (φ (EuclideanSpace.proj i)) ^ 2 ≤ ‖φ‖ ^ 2 := fun i ↦ by
          have hproj : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
            rw [one_mul]
            exact PiLp.norm_apply_le x i
          have h1 : |φ (EuclideanSpace.proj i)| ≤ ‖φ‖ := by
            calc |φ (EuclideanSpace.proj i)| = ‖φ (EuclideanSpace.proj i)‖ :=
                  (Real.norm_eq_abs _).symm
              _ ≤ ‖φ‖ * ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ := φ.le_opNorm _
              _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hproj (norm_nonneg φ)
              _ = ‖φ‖ := mul_one _
          nlinarith [abs_nonneg (φ (EuclideanSpace.proj i)), sq_abs (φ (EuclideanSpace.proj i))]
        calc ∑ i : Fin 2, (φ (EuclideanSpace.proj i)) ^ 2
            ≤ ∑ _i : Fin 2, ‖φ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
          _ = 2 * ‖φ‖ ^ 2 := by norm_num
          _ ≤ (2 * ‖φ‖) ^ 2 := by nlinarith [sq_nonneg ‖φ‖]
      have hnonneg : 0 ≤ 2 * ‖φ‖ := mul_nonneg (by norm_num) (norm_nonneg φ)
      exact le_of_sq_le_sq hsq hnonneg

private lemma bidualToEuclidean2_inclusion (x : EuclideanSpace ℝ (Fin 2)) :
    bidualToEuclidean2 (NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 2)) x) = x := by
  ext i
  rfl

private lemma inclusion_bidualToEuclidean2
    (φ : StrongDual ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) :
    NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 2)) (bidualToEuclidean2 φ) = φ := by
  ext f
  have hf : f = ∑ i : Fin 2, f (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.proj i := by
    ext v
    have hv : v = ∑ i : Fin 2, v i • EuclideanSpace.single i (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
    conv_lhs => rw [hv]
    simp [smul_eq_mul, mul_comm]
  rw [NormedSpace.dual_def]
  conv_rhs => rw [hf]
  simp only [smul_eq_mul, map_sum, map_smul]
  have hfx : f (bidualToEuclidean2 φ) =
      ∑ i : Fin 2, (bidualToEuclidean2 φ) i * f (EuclideanSpace.single i (1 : ℝ)) := by
    conv_lhs => rw [hf]
    simp [smul_eq_mul, mul_comm]
  rw [hfx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change φ (EuclideanSpace.proj i) * f (EuclideanSpace.single i (1 : ℝ)) =
    f (EuclideanSpace.single i (1 : ℝ)) * φ (EuclideanSpace.proj i)
  ring

/-- Joint non-vacuity witness for the hypotheses of the final theorem (`main.tex:689-691`):
`EuclideanSpace ℝ (Fin 2)` with `spanE0Scheme` is a Hilbert space satisfying `HasELRP`, and every
operator on it has separable range. -/
theorem elrp_scheme_nonvacuous :
    HasELRP ℝ (EuclideanSpace ℝ (Fin 2)) spanE0Scheme ∧
      ∀ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        TopologicalSpace.SeparableSpace (Set.range T) := by
  constructor
  · rw [hasELRP_iff]
    intro C _ n F _ ε hε
    let K := Submodule.span ℝ (F ∪ C)
    let P : K →L[ℝ] EuclideanSpace ℝ (Fin 2) := bidualToEuclidean2.comp K.subtypeL
    refine ⟨P, ?_, fun x _ hxK ↦ ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
      have hJ : ‖NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 2)) (P v)‖ = ‖P v‖ :=
        (NormedSpace.inclusionInDoubleDualLi ℝ (E := EuclideanSpace ℝ (Fin 2))).norm_map (P v)
      have hv : NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 2)) (P v) = v.1 :=
        inclusion_bidualToEuclidean2 v.1
      rw [← hJ, hv]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    · exact bidualToEuclidean2_inclusion x
  · intro _
    exact inferInstance

private noncomputable def coordProj0 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2))
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private noncomputable def coordShift01 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2))
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private noncomputable def coordSwap :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

private lemma coordSwap_comp_coordProj0 :
    coordSwap.toLinearIsometry.toContinuousLinearMap ∘L coordProj0 = coordShift01 := by
  ext1 x
  change coordSwap (x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
    x 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  rw [map_smul]
  dsimp [coordSwap]
  rw [EuclideanSpace.piLpCongrLeft_single]
  simp

private lemma approxNumberScheme_spanE0_coordProj0 :
    approxNumberScheme spanE0Scheme 1 coordProj0 = 0 := by
  refine le_antisymm ?_ (approxNumberScheme_nonneg _ _ _)
  have hsub : Set.range coordProj0 ⊆ (spanE0Seq 1 : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ ⟨x, rfl⟩
    change (x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  refine (approxNumberScheme_le spanE0Scheme
    ((mem_spanE0Scheme_iff 1 _).mpr ⟨spanE0Seq 1, le_rfl, rfl⟩) hsub).trans_eq (by simp)

private lemma approxNumberScheme_spanE0_coordShift01 :
    approxNumberScheme spanE0Scheme 1 coordShift01 = 1 := by
  refine le_antisymm ?_ ?_
  · have h1 : ‖coordShift01‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      have hx : ‖coordShift01 x‖ = |x 0| := by
        change ‖x 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = |x 0|
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
      rw [hx]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have h0 : Set.range (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ⊆
        (0 : Set (EuclideanSpace ℝ (Fin 2))) := by
      rintro _ ⟨_, rfl⟩
      exact rfl
    have hle := approxNumberScheme_le spanE0Scheme (T := coordShift01)
      (spanE0Scheme.zero_set_mem 1) h0
    rw [sub_zero] at hle
    exact hle.trans h1
  · refine (le_approxNumberScheme_iff spanE0Scheme 1 coordShift01).mpr fun B hB ↦ ?_
    rcases hB with ⟨A, hA, hrange⟩
    rw [mem_spanE0Scheme_iff] at hA
    rcases hA with ⟨V, hV, rfl⟩
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have hBe0 : B e0 ∈ spanE0Seq 1 := hV (hrange ⟨e0, rfl⟩)
    rcases Submodule.mem_span_singleton.mp hBe0 with ⟨c, hc⟩
    have hcoord1 : ((coordShift01 - B) e0) 1 = 1 := by
      have hB1 : (B e0) 1 = 0 := by
        rw [← hc]
        change (c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0
        simp
      have hT1 : (coordShift01 e0) 1 = 1 := by
        change (e0 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1
        simp [e0]
      simp [hT1, hB1]
    have h1 : (1 : ℝ) ≤ ‖(coordShift01 - B) e0‖ := by
      calc (1 : ℝ) = |((coordShift01 - B) e0) 1| := by rw [hcoord1]; norm_num
        _ = ‖((coordShift01 - B) e0) 1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(coordShift01 - B) e0‖ := PiLp.norm_apply_le _ 1
    calc (1 : ℝ) ≤ ‖(coordShift01 - B) e0‖ := h1
      _ ≤ ‖coordShift01 - B‖ * ‖e0‖ := (coordShift01 - B).le_opNorm e0
      _ = ‖coordShift01 - B‖ := by rw [he0_norm, mul_one]

private lemma precomp_isometry_right_invariant_approx {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (U : X ≃ₗᵢ[𝕜] X) (T : X →L[𝕜] X)
    (QStar : GeneralizedApproximationScheme 𝕜 (StrongDual 𝕜 X)) (n : ℕ) :
    approxNumberScheme QStar n (ContinuousLinearMap.precomp 𝕜
        (U.toLinearIsometry.toContinuousLinearMap ∘L T)) =
      approxNumberScheme QStar n (ContinuousLinearMap.precomp 𝕜 T) := by
  let Ustar : StrongDual 𝕜 X ≃ₗᵢ[𝕜] StrongDual 𝕜 X :=
    { toLinearEquiv :=
        { toFun := ContinuousLinearMap.precomp 𝕜 U.toLinearIsometry.toContinuousLinearMap
          invFun := ContinuousLinearMap.precomp 𝕜 U.symm.toLinearIsometry.toContinuousLinearMap
          map_add' := fun f g ↦ by ext x; simp
          map_smul' := fun c f ↦ by ext x; simp
          left_inv := fun f ↦ by ext x; simp
          right_inv := fun f ↦ by ext x; simp }
      norm_map' := fun f ↦ by
        change ‖ContinuousLinearMap.precomp 𝕜 U.toLinearIsometry.toContinuousLinearMap f‖ = ‖f‖
        refine le_antisymm ?_ ?_
        · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ by
            simpa [U.norm_map] using f.le_opNorm (U x)
        · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
            have hx := (ContinuousLinearMap.precomp 𝕜
              U.toLinearIsometry.toContinuousLinearMap f).le_opNorm (U.symm x)
            simpa [U.symm.norm_map] using hx }
  let UstarCLM : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
    Ustar.toLinearIsometry.toContinuousLinearMap
  let UstarInvCLM : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
    Ustar.symm.toLinearIsometry.toContinuousLinearMap
  let Tstar : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
    ContinuousLinearMap.precomp 𝕜 T
  let TUstar : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
    ContinuousLinearMap.precomp 𝕜 (U.toLinearIsometry.toContinuousLinearMap ∘L T)
  have hfac : TUstar = Tstar.comp UstarCLM := by
    ext f x; rfl
  change approxNumberScheme QStar n TUstar = approxNumberScheme QStar n Tstar
  rw [hfac, approxNumberScheme_def, approxNumberScheme_def]
  congr 1
  ext r
  constructor
  · rintro ⟨B, ⟨A, hA, hrange⟩, rfl⟩
    refine ⟨B.comp UstarInvCLM, ⟨A, hA, ?_⟩, ?_⟩
    · rintro _ ⟨f, rfl⟩
      exact hrange ⟨Ustar.symm f, rfl⟩
    · refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
        have h1 : (Tstar - B.comp UstarInvCLM) (Ustar f) = (Tstar.comp UstarCLM - B) f := by
          ext x
          change (Ustar f) (T x) - B (Ustar.symm (Ustar f)) x =
            (Ustar f) (T x) - B f x
          rw [Ustar.symm_apply_apply]
        have h2 := (Tstar - B.comp UstarInvCLM).le_opNorm (Ustar f)
        rw [h1, Ustar.norm_map] at h2
        exact h2
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
        have h1 : (Tstar.comp UstarCLM - B) (Ustar.symm f) = (Tstar - B.comp UstarInvCLM) f := by
          ext x
          change (Ustar (Ustar.symm f)) (T x) - B (Ustar.symm f) x =
            f (T x) - B (Ustar.symm f) x
          rw [Ustar.apply_symm_apply]
        have h2 := (Tstar.comp UstarCLM - B).le_opNorm (Ustar.symm f)
        rw [h1, Ustar.symm.norm_map] at h2
        exact h2
  · rintro ⟨C, ⟨A, hA, hrange⟩, rfl⟩
    refine ⟨C.comp UstarCLM, ⟨A, hA, ?_⟩, ?_⟩
    · rintro _ ⟨f, rfl⟩
      exact hrange ⟨Ustar f, rfl⟩
    · refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
        have h1 : (Tstar.comp UstarCLM - C.comp UstarCLM) (Ustar.symm f) = (Tstar - C) f := by
          ext x
          change (Ustar (Ustar.symm f)) (T x) - C (Ustar (Ustar.symm f)) x = f (T x) - C f x
          rw [Ustar.apply_symm_apply]
        have h2 := (Tstar.comp UstarCLM - C.comp UstarCLM).le_opNorm (Ustar.symm f)
        rw [h1, Ustar.symm.norm_map] at h2
        exact h2
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
        have h1 : (Tstar - C) (Ustar f) = (Tstar.comp UstarCLM - C.comp UstarCLM) f := rfl
        have h2 := (Tstar - C).le_opNorm (Ustar f)
        rw [h1, Ustar.norm_map] at h2
        exact h2

/-- Disproof of Theorem (`main.tex:689-714`) under all standing hypotheses: on
`EuclideanSpace ℝ (Fin 2)` with `spanE0Scheme` (which satisfies `HasELRP` and separable range),
no generalized approximation scheme `QStar` on `(EuclideanSpace ℝ (Fin 2))*` can satisfy
`aₙ(T, Q) = aₙ(T*, Q*)` for all `T` and `n`. -/
theorem approxNumberScheme_adjoint_eq_refuted :
    ¬ ∃ (QStar : GeneralizedApproximationScheme ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))),
      ∀ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (n : ℕ),
        approxNumberScheme spanE0Scheme n T =
          approxNumberScheme QStar n (ContinuousLinearMap.precomp ℝ T) := by
  rintro ⟨QStar, hQStar⟩
  have h1 := hQStar coordProj0 1
  have h3 := hQStar coordShift01 1
  have heq : approxNumberScheme QStar 1 (ContinuousLinearMap.precomp ℝ coordShift01) =
      approxNumberScheme QStar 1 (ContinuousLinearMap.precomp ℝ coordProj0) := by
    rw [← coordSwap_comp_coordProj0]
    exact precomp_isometry_right_invariant_approx coordSwap coordProj0 QStar 1
  rw [approxNumberScheme_spanE0_coordProj0] at h1
  rw [approxNumberScheme_spanE0_coordShift01] at h3
  linarith

private lemma genKolmogorovOp_spanE0_coordProj0 :
    genKolmogorovOp spanE0Scheme 1 coordProj0 = 0 := by
  refine le_antisymm ?_ (genKolmogorovOp_nonneg _ _ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add, genKolmogorovOp_def]
  refine genKolmogorovSet_le spanE0Scheme hε
    ((mem_spanE0Scheme_iff 1 _).mpr ⟨spanE0Seq 1, le_rfl, rfl⟩) ?_
  rintro _ ⟨x, _, rfl⟩
  refine ⟨0, Metric.mem_closedBall_self hε.le, coordProj0 x, ?_, zero_add (coordProj0 x)⟩
  change (x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈
    Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma genKolmogorovOp_spanE0_coordShift01 :
    genKolmogorovOp spanE0Scheme 1 coordShift01 = 1 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [genKolmogorovOp_def]
    refine genKolmogorovSet_le spanE0Scheme (by linarith) (spanE0Scheme.zero_set_mem 1) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨coordShift01 x, ?_, 0, rfl, add_zero _⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxn : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx0 : ‖coordShift01 x‖ = |x 0| := by
      change ‖x 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = |x 0|
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    have hx0_le : |x 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hxn
    linarith
  · have hbdd : Bornology.IsBounded
        (coordShift01 '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨‖coordShift01‖, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      exact (coordShift01.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
    rw [genKolmogorovOp_def]
    refine (le_genKolmogorovSet_iff spanE0Scheme 1 hbdd).mpr fun r _ A hA hsub ↦ ?_
    rw [mem_spanE0Scheme_iff] at hA
    rcases hA with ⟨V, hV, rfl⟩
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he0 : e0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp [e0]
    have hmem := hsub ⟨e0, he0, rfl⟩
    rcases hmem with ⟨u, hu, a, ha, heq⟩
    have ha' : a ∈ spanE0Seq 1 := hV ha
    rcases Submodule.mem_span_singleton.mp ha' with ⟨c, hc⟩
    have ha1 : a 1 = 0 := by
      rw [← hc]
      change (c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0
      simp
    have hu1 : u 1 = 1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      have ht1 : (coordShift01 e0) 1 = 1 := by
        change (e0 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1
        simp [e0]
      change u 1 + a 1 = (coordShift01 e0) 1 at h
      rw [ha1, ht1, add_zero] at h
      exact h
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have h1 : (1 : ℝ) ≤ ‖u‖ := by
      calc (1 : ℝ) = |u 1| := by rw [hu1]; norm_num
        _ = ‖u 1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖u‖ := PiLp.norm_apply_le u 1
    exact h1.trans hu

private lemma precomp_coordShift01_image_closedBall :
    (ContinuousLinearMap.precomp ℝ coordShift01 :
        StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ]
          StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ''
        Metric.closedBall 0 1 =
      (ContinuousLinearMap.precomp ℝ coordProj0 :
        StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ]
          StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ''
        Metric.closedBall 0 1 := by
  let Ustar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ContinuousLinearMap.precomp ℝ coordSwap.toLinearIsometry.toContinuousLinearMap
  let UstarInv : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ContinuousLinearMap.precomp ℝ coordSwap.symm.toLinearIsometry.toContinuousLinearMap
  have hfac : (ContinuousLinearMap.precomp ℝ coordShift01 :
      StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) =
      (ContinuousLinearMap.precomp ℝ coordProj0).comp Ustar := by
    rw [← coordSwap_comp_coordProj0]
    ext f x
    rfl
  ext g
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨Ustar f, ?_, ?_⟩
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simpa [Ustar, coordSwap.norm_map] using (f.le_opNorm (coordSwap x)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hf)
    · rw [hfac]; rfl
  · rintro ⟨f, hf, rfl⟩
    refine ⟨UstarInv f, ?_, ?_⟩
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simpa [UstarInv, coordSwap.symm.norm_map] using (f.le_opNorm (coordSwap.symm x)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hf)
    · rw [hfac]
      ext x
      simp [Ustar, UstarInv]

/-- Refutation of Theorem (`main.tex:645-665`, "Schauder's theorem for `Q`-compact operators"):
under the generalized Kolmogorov formulation (`δₙ(T, Q)` on `EuclideanSpace ℝ (Fin 2)`), no dual
generalized approximation scheme `QStar` on `X*` can satisfy `δₙ(T*, Q*) = δₙ(T, Q)` because
`T₁` and `T₃ = U ∘ T₁` have identical dual unit-ball images while
`δ₁(T₁, Q) = 0 ≠ 1 = δ₁(T₃, Q)`. -/
theorem schauder_qCompact_refuted :
    ¬ ∃ (QStar : GeneralizedApproximationScheme ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))),
      ∀ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (n : ℕ),
        genKolmogorovOp QStar n (ContinuousLinearMap.precomp ℝ T) =
          genKolmogorovOp spanE0Scheme n T := by
  rintro ⟨QStar, hQStar⟩
  have h1 := hQStar coordProj0 1
  have h3 := hQStar coordShift01 1
  have heq : genKolmogorovOp QStar 1 (ContinuousLinearMap.precomp ℝ coordShift01) =
      genKolmogorovOp QStar 1 (ContinuousLinearMap.precomp ℝ coordProj0) := by
    rw [genKolmogorovOp_def, genKolmogorovOp_def, precomp_coordShift01_image_closedBall]
  rw [genKolmogorovOp_spanE0_coordProj0] at h1
  rw [genKolmogorovOp_spanE0_coordShift01] at h3
  linarith

/-- Pushforward of a generalized approximation scheme `Q` along a continuous linear map `L`. -/
noncomputable def GeneralizedApproximationScheme.map {𝕜 X Z : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (L : X →L[𝕜] Z) (Q : GeneralizedApproximationScheme 𝕜 X) :
    GeneralizedApproximationScheme 𝕜 Z where
  families n := (fun A : Set X ↦ L '' A) '' Q.families n
  zero_eq := by
    rw [Q.zero_eq, Set.image_singleton]
    congr 1
    ext z
    simp
  mono {m n} hmn := Set.image_mono (Q.mono hmn)
  smul_mem n c := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨c • A, Q.smul_mem n c hA, ?_⟩
    ext z
    simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨L a, ⟨a, ha, rfl⟩, (map_smul L c a).symm⟩
    · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨c • a, ⟨a, ha, rfl⟩, map_smul L c a⟩
  add_mem m n := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    refine ⟨A + B, Q.add_mem m n hA hB, ?_⟩
    ext z
    simp only [Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨x, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨L a, ⟨a, ha, rfl⟩, L b, ⟨b, hb, rfl⟩, (map_add L a b).symm⟩
    · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add L a b⟩

/-- Membership characterization for `GeneralizedApproximationScheme.map`. -/
@[simp]
theorem GeneralizedApproximationScheme.mem_map_iff {𝕜 X Z : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (L : X →L[𝕜] Z) (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (B : Set Z) :
    B ∈ (Q.map L).families n ↔ ∃ A ∈ Q.families n, L '' A = B := by
  rw [GeneralizedApproximationScheme.map]
  rfl

private lemma genKolmogorovOp_comp_fromLpOneUnitBall {𝕜 Y X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (T : Y →L[𝕜] X) :
    genKolmogorovOp Q n (T ∘L NormedSpace.fromLpOneUnitBall 𝕜 Y) = genKolmogorovOp Q n T := by
  have himg : (T ∘L NormedSpace.fromLpOneUnitBall 𝕜 Y) '' Metric.closedBall 0 1 =
      T '' Metric.closedBall 0 1 := by
    rw [ContinuousLinearMap.coe_comp, Set.image_comp]
    congr 1
    refine Set.Subset.antisymm ?_ (NormedSpace.closedBall_subset_image_fromLpOneUnitBall 𝕜 Y)
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hξ ⊢
    exact ((NormedSpace.fromLpOneUnitBall 𝕜 Y).le_opNorm ξ).trans
      ((mul_le_of_le_one_left (norm_nonneg ξ) (NormedSpace.norm_fromLpOneUnitBall_le 𝕜 Y)).trans
        hξ)
  rw [genKolmogorovOp_def, genKolmogorovOp_def, himg]

private lemma genKolmogorovOp_comp_eq_of_image_eq {𝕜 Y₁ Y₂ X Z : Type*}
    [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
    [SeminormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (Q : GeneralizedApproximationScheme 𝕜 Z) (n : ℕ) (L : X →L[𝕜] Z)
    (T₁ : Y₁ →L[𝕜] X) (T₂ : Y₂ →L[𝕜] X)
    (h : T₁ '' Metric.closedBall 0 1 = T₂ '' Metric.closedBall 0 1) :
    genKolmogorovOp Q n (L ∘L T₁) = genKolmogorovOp Q n (L ∘L T₂) := by
  rw [genKolmogorovOp_def, genKolmogorovOp_def]
  congr 1
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp, Set.image_comp,
    Set.image_comp, h]

/-- Simultaneous refutation of Theorem (`main.tex:645-665`) under both symmetrized
formulations: (1) replacing `δₙ(T, Q)` by `δₙ(J_X T, J_X(Q))` into `ℓ_∞(B_{X*})`, and
(2) replacing `T` by `T ∘ Q_X` where `Q_X : ℓ₁(B_X) → X` is the canonical metric surjection
(`main.tex:630`). Neither interpretation admits any dual scheme `Q*` satisfying equality. -/
theorem schauder_qCompact_symm_refuted :
    let X := EuclideanSpace ℝ (Fin 2)
    let J := NormedSpace.toLpInftyUnitBall ℝ X
    let JStar := NormedSpace.toLpInftyUnitBall ℝ (StrongDual ℝ X)
    (¬ ∃ QStar : GeneralizedApproximationScheme ℝ
        (lp (fun _ : Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1 ↦ ℝ) ⊤),
      ∀ (T : X →L[ℝ] X) (n : ℕ),
        genKolmogorovOp QStar n (JStar.toContinuousLinearMap ∘L ContinuousLinearMap.precomp ℝ T) =
          genKolmogorovOp (spanE0Scheme.map J.toContinuousLinearMap) n
            (J.toContinuousLinearMap ∘L T)) ∧
    (¬ ∃ QStar : GeneralizedApproximationScheme ℝ (StrongDual ℝ X),
      ∀ (T : X →L[ℝ] X) (n : ℕ),
        genKolmogorovOp QStar n
            (ContinuousLinearMap.precomp ℝ T ∘L
              NormedSpace.fromLpOneUnitBall ℝ (StrongDual ℝ X)) =
          genKolmogorovOp spanE0Scheme n (T ∘L NormedSpace.fromLpOneUnitBall ℝ X)) := by
  intro X J JStar
  constructor
  · rintro ⟨QStar, hQStar⟩
    have h1 := hQStar coordProj0 1
    have h3 := hQStar coordShift01 1
    have hzero : genKolmogorovOp (spanE0Scheme.map J.toContinuousLinearMap) 1
        (J.toContinuousLinearMap ∘L coordProj0) = 0 := by
      refine le_antisymm ?_ (genKolmogorovOp_nonneg _ _ _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add, genKolmogorovOp_def]
      refine genKolmogorovSet_le _ hε
        ((GeneralizedApproximationScheme.mem_map_iff _ _ _ _).mpr
          ⟨(spanE0Seq 1 : Set X), (mem_spanE0Scheme_iff 1 _).mpr ⟨spanE0Seq 1, le_rfl, rfl⟩,
            rfl⟩) ?_
      rintro _ ⟨x, _, rfl⟩
      refine ⟨0, Metric.mem_closedBall_self hε.le, J (coordProj0 x), ?_, ?_⟩
      · refine ⟨coordProj0 x, ?_, rfl⟩
        change (x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈
          Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · exact zero_add _
    have hone_le : (1 : ℝ) ≤ genKolmogorovOp (spanE0Scheme.map J.toContinuousLinearMap) 1
        (J.toContinuousLinearMap ∘L coordShift01) := by
      have hbdd : Bornology.IsBounded
          ((J.toContinuousLinearMap ∘L coordShift01) '' Metric.closedBall (0 : X) 1) := by
        refine (Metric.isBounded_iff_subset_closedBall 0).mpr
          ⟨‖J.toContinuousLinearMap ∘L coordShift01‖, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
        exact ((J.toContinuousLinearMap ∘L coordShift01).le_opNorm x).trans
          (mul_le_of_le_one_right (norm_nonneg _) hx)
      rw [genKolmogorovOp_def]
      refine (le_genKolmogorovSet_iff _ 1 hbdd).mpr fun r _ B hB hsub ↦ ?_
      rw [GeneralizedApproximationScheme.mem_map_iff] at hB
      rcases hB with ⟨A, hA, rfl⟩
      rw [mem_spanE0Scheme_iff] at hA
      rcases hA with ⟨V, hV, rfl⟩
      let e0 : X := EuclideanSpace.single 0 (1 : ℝ)
      have he0 : e0 ∈ Metric.closedBall (0 : X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single, norm_one]
      have hmem := hsub ⟨e0, he0, rfl⟩
      rcases hmem with ⟨u, hu, b, ⟨a, ha, rfl⟩, heq⟩
      have ha' : a ∈ spanE0Seq 1 := hV ha
      rcases Submodule.mem_span_singleton.mp ha' with ⟨c, hc⟩
      have ha1 : a 1 = 0 := by
        rw [← hc]
        change (c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0
        simp
      have hu_eq : J (coordShift01 e0 - a) = u := by
        have hlin : J (coordShift01 e0 - a) = J (coordShift01 e0) - J a := map_sub J _ _
        rw [hlin]
        have heq' : u + J a = J (coordShift01 e0) := heq
        exact (eq_sub_of_add_eq heq').symm
      have hnorm_u : ‖u‖ = ‖coordShift01 e0 - a‖ := by
        rw [← hu_eq, J.norm_map]
      have hdiff1 : (coordShift01 e0 - a) 1 = 1 := by
        have ht1 : (coordShift01 e0) 1 = 1 := by
          change (e0 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1
          simp [e0]
        change (coordShift01 e0) 1 - a 1 = 1
        rw [ht1, ha1, sub_zero]
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      have h1_le : (1 : ℝ) ≤ ‖u‖ := by
        rw [hnorm_u]
        calc (1 : ℝ) = |(coordShift01 e0 - a) 1| := by rw [hdiff1]; norm_num
          _ = ‖(coordShift01 e0 - a) 1‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖coordShift01 e0 - a‖ := PiLp.norm_apply_le _ 1
      exact h1_le.trans hu
    have heq := genKolmogorovOp_comp_eq_of_image_eq QStar 1 JStar.toContinuousLinearMap
      (ContinuousLinearMap.precomp ℝ coordShift01 :
        StrongDual ℝ X →L[ℝ] StrongDual ℝ X)
      (ContinuousLinearMap.precomp ℝ coordProj0 :
        StrongDual ℝ X →L[ℝ] StrongDual ℝ X)
      precomp_coordShift01_image_closedBall
    rw [hzero] at h1
    linarith
  · rintro ⟨QStar, hQStar⟩
    refine schauder_qCompact_refuted ⟨QStar, fun T n ↦ ?_⟩
    have h := hQStar T n
    rwa [genKolmogorovOp_comp_fromLpOneUnitBall,
      genKolmogorovOp_comp_fromLpOneUnitBall] at h

/-! ### 5. Rademacher `p = ∞` Endpoint Discrepancy (`main.tex:389`) -/

/-- In `L_∞[0, 1]`, any finite linear combination of Rademacher functions has norm equal to the
`ℓ₁` norm of its coefficients: `‖∑ k, c k • r_k‖_∞ = ∑ k, |c k|`. -/
theorem rademacher_lpInfty_norm_sum (N : ℕ) (c : Fin N → ℝ) :
    ‖∑ k : Fin N, c k • rademacherLp ⊤ k‖ = ∑ k : Fin N, |c k| := by
  classical
  refine le_antisymm ?_ ?_
  · calc ‖∑ k : Fin N, c k • rademacherLp ⊤ k‖
        ≤ ∑ k : Fin N, ‖c k • rademacherLp ⊤ k‖ := norm_sum_le _ _
      _ = ∑ k : Fin N, |c k| := Finset.sum_congr rfl fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, norm_rademacherLp, mul_one]
  · let ε : Fin N → Bool := fun k ↦ decide (0 ≤ c k)
    let s : Fin N → ℝ := fun k ↦ if ε k then 1 else -1
    let S : Set ℝ := {t : ℝ | ∀ k : Fin N, rademacherReal k t = s k}
    let g : (Fin N → ℝ) → ℝ := fun v ↦ if ∀ k : Fin N, v k = s k then 1 else 0
    have hint : ∫ t, g (fun k ↦ rademacherReal k t) ∂unitIntervalVol = (2 : ℝ)⁻¹ ^ N := by
      rw [integral_rademacherReal_comp N g]
      have hsum : ∑ δ : Fin N → Bool, g (fun k ↦ if δ k then 1 else -1) = 1 := by
        rw [Finset.sum_eq_single ε]
        · have heq : ∀ k : Fin N, (if ε k then (1 : ℝ) else -1) = s k := fun _ ↦ rfl
          simp [g, heq]
        · intro δ _ hδε
          have hne : ¬ ∀ k : Fin N, (if δ k then (1 : ℝ) else -1) = s k := by
            intro h
            apply hδε
            ext k
            have hk := h k
            dsimp [s] at hk
            cases hdk : δ k <;> cases hek : ε k <;> simp [hdk, hek] at hk ⊢ <;> norm_num at hk
          simp [g, hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum, mul_one]
    have hS_ne_zero : unitIntervalVol S ≠ 0 := by
      intro hS0
      have hae0 : (fun t ↦ g (fun k ↦ rademacherReal k t)) =ᵐ[unitIntervalVol] fun _ ↦ 0 := by
        have hnot : ∀ᵐ t ∂unitIntervalVol, t ∉ S := by
          rw [MeasureTheory.ae_iff]
          simpa only [Classical.not_not, Set.ofPred_mem_eq] using hS0
        filter_upwards [hnot] with t ht
        change (if ∀ k : Fin N, rademacherReal k t = s k then (1 : ℝ) else 0) = 0
        simp [S] at ht
        simp [ht]
      rw [MeasureTheory.integral_congr_ae hae0, MeasureTheory.integral_zero] at hint
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
      linarith
    let f : MeasureTheory.Lp ℝ ⊤ unitIntervalVol := ∑ k : Fin N, c k • rademacherLp ⊤ k
    have hcoe_k : ∀ k : Fin N,
        (⇑(c k • rademacherLp ⊤ k)) =ᵐ[unitIntervalVol]
          fun t ↦ c k * rademacherReal k t := fun k ↦
      (MeasureTheory.Lp.coeFn_smul (c k) (rademacherLp ⊤ k)).trans
        ((rademacherLp_coeFn_ae ⊤ k).mono fun t ht ↦ by simp [ht])
    have hae_sum :
        (⇑f) =ᵐ[unitIntervalVol] fun t ↦ ∑ k : Fin N, c k * rademacherReal k t := by
      filter_upwards [MeasureTheory.Lp.coeFn_fun_finsetSum Finset.univ
        (fun k : Fin N ↦ c k • rademacherLp ⊤ k),
        MeasureTheory.ae_all_iff.mpr hcoe_k] with t ht1 ht2
      rw [ht1]
      exact Finset.sum_congr rfl fun k _ ↦ ht2 k
    have hae_bound : ∀ᵐ t ∂unitIntervalVol, ‖(f : ℝ → ℝ) t‖ ≤ ‖f‖ := by
      filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := (f : ℝ → ℝ))
        (μ := unitIntervalVol)] with t ht
      have hle := ht.trans MeasureTheory.eLpNormEssSup_le_eLpNorm_top
      have htop : MeasureTheory.eLpNorm f ⊤ unitIntervalVol ≠ ⊤ := MeasureTheory.Lp.eLpNorm_ne_top f
      have hnorm : ‖f‖ = (MeasureTheory.eLpNorm f ⊤ unitIntervalVol).toReal :=
        MeasureTheory.Lp.norm_def f
      rw [← ofReal_norm] at hle
      have h1 := ENNReal.toReal_mono htop hle
      rwa [ENNReal.toReal_ofReal (norm_nonneg _), ← hnorm] at h1
    have hex : ∃ t ∈ S,
        (f : ℝ → ℝ) t = ∑ k : Fin N, c k * rademacherReal k t ∧ ‖(f : ℝ → ℝ) t‖ ≤ ‖f‖ := by
      by_contra hnone
      have hsub : S ⊆ {t : ℝ | ¬ ((f : ℝ → ℝ) t = ∑ k : Fin N, c k * rademacherReal k t ∧
          ‖(f : ℝ → ℝ) t‖ ≤ ‖f‖)} := fun t ht hboth ↦ hnone ⟨t, ht, hboth⟩
      have hnull : unitIntervalVol {t : ℝ | ¬ ((f : ℝ → ℝ) t =
          ∑ k : Fin N, c k * rademacherReal k t ∧ ‖(f : ℝ → ℝ) t‖ ≤ ‖f‖)} = 0 :=
        MeasureTheory.ae_iff.mp (hae_sum.and hae_bound)
      exact hS_ne_zero (MeasureTheory.measure_mono_null hsub hnull)
    rcases hex with ⟨t, htS, hft_eq, hft_le⟩
    calc ∑ k : Fin N, |c k|
        = ∑ k : Fin N, c k * s k := Finset.sum_congr rfl fun k _ ↦ by
            dsimp [s, ε]
            by_cases hk : 0 ≤ c k
            · simp [hk, abs_of_nonneg hk]
            · have hk' := lt_of_not_ge hk
              simp [hk, abs_of_neg hk']
      _ = ∑ k : Fin N, c k * rademacherReal k t := Finset.sum_congr rfl fun k _ ↦ by
            rw [htS k]
      _ = (f : ℝ → ℝ) t := hft_eq.symm
      _ ≤ ‖(f : ℝ → ℝ) t‖ := le_abs_self _
      _ ≤ ‖f‖ := hft_le

private lemma fin_sum_ite_mem {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (g : ℕ → M) :
    (∑ k : Fin (s.sup id + 1), if (k : ℕ) ∈ s then g k else 0) = ∑ k ∈ s, g k := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun (k : Fin (s.sup id + 1)) _ ↦ (k : ℕ))
    (fun _ hk ↦ (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun n hn ↦ ⟨⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩, by simp [hn], rfl⟩)
    fun _ _ ↦ rfl

/-- Refutation of the `p = ∞` endpoint in `main.tex:389` (`ℓ₂ ≈ {r_n(t)} ⊂ L_p[0, 1]` for all
`1 ≤ p ≤ ∞`): (1) Khintchine's upper inequality fails at `p = ∞`, and (2) `rademacherSubspace ⊤`
has non-separable strong dual and hence admits no continuous linear isomorphism with `ℓ₂`. -/
theorem rademacher_lpInfty_not_l2 :
    (¬ ∃ B : ℝ, ∀ (N : ℕ) (c : Fin N → ℝ),
      ‖∑ k : Fin N, c k • rademacherLp ⊤ k‖ ≤ B * Real.sqrt (∑ k : Fin N, c k ^ 2)) ∧
    ¬ Nonempty (lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] rademacherSubspace ⊤) := by
  classical
  constructor
  · rintro ⟨B, hB⟩
    let m : ℕ := ⌈max B 0⌉₊ + 1
    let N : ℕ := m * m
    have h := hB N (fun _ ↦ 1)
    rw [rademacher_lpInfty_norm_sum] at h
    have hsum1 : (∑ _k : Fin N, |(1 : ℝ)|) = (m : ℝ) * m := by
      simp [N]
    have hsqrt : Real.sqrt (∑ _k : Fin N, (1 : ℝ) ^ 2) = (m : ℝ) := by
      have hsq : (∑ _k : Fin N, (1 : ℝ) ^ 2) = (m : ℝ) * m := by simp [N]
      rw [hsq, Real.sqrt_mul_self (Nat.cast_nonneg m)]
    rw [hsum1, hsqrt] at h
    have hm_pos : (0 : ℝ) < m := by positivity
    have hBm : B < m := by
      have h1 : B ≤ max B 0 := le_max_left B 0
      have h2 : max B 0 ≤ (⌈max B 0⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈max B 0⌉₊ : ℝ) < m := by
        dsimp [m]
        push_cast
        linarith
      linarith
    nlinarith
  · rintro ⟨Φ⟩
    have : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
    have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
      lp.separableSpace (E := fun _ : ℕ ↦ ℝ) (p := 2) ENNReal.ofNat_ne_top
    let F : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (rademacherSubspace ⊤) := fun x ↦
      ((InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) x).comp
        Φ.symm.toContinuousLinearMap
    have hF_cont : Continuous F :=
      (ContinuousLinearMap.precomp ℝ Φ.symm.toContinuousLinearMap).continuous.comp
        (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).continuous
    have hF_surj : Function.Surjective F := fun g ↦ by
      let x := (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm
        (g.comp Φ.toContinuousLinearMap)
      refine ⟨x, ContinuousLinearMap.ext fun y ↦ ?_⟩
      change (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x) (Φ.symm y) = g y
      simp [x]
    have : TopologicalSpace.SeparableSpace (StrongDual ℝ (rademacherSubspace ⊤)) :=
      hF_surj.denseRange.separableSpace hF_cont
    obtain ⟨S, hS_count, hS_dense⟩ :=
      TopologicalSpace.exists_countable_dense (StrongDual ℝ (rademacherSubspace ⊤))
    have hli : LinearIndependent ℝ (rademacherLp ⊤) := by
      rw [linearIndependent_iff']
      intro s c hc k hk
      let N : ℕ := s.sup id + 1
      let c' : Fin N → ℝ := fun j ↦ if (j : ℕ) ∈ s then c j else 0
      have hsum_eq : ∑ j : Fin N, c' j • rademacherLp ⊤ j = ∑ j ∈ s, c j • rademacherLp ⊤ j := by
        simp_rw [c', ite_smul, zero_smul]
        exact fin_sum_ite_mem s (fun j ↦ c j • rademacherLp ⊤ j)
      have h0 : ∑ j : Fin N, |c' j| = 0 := by
        rw [← rademacher_lpInfty_norm_sum N c', hsum_eq, hc, norm_zero]
      have hk_lt : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      have hle : |c' (⟨k, hk_lt⟩ : Fin N)| ≤ ∑ j : Fin N, |c' j| :=
        Finset.single_le_sum (f := fun j : Fin N ↦ |c' j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨k, hk_lt⟩ : Fin N))
      have hk0 : c' ⟨k, hk_lt⟩ = 0 := abs_eq_zero.mp (le_antisymm (hle.trans_eq h0) (abs_nonneg _))
      simpa [c', hk] using hk0
    let V : Submodule ℝ (MeasureTheory.Lp ℝ ⊤ unitIntervalVol) :=
      Submodule.span ℝ (Set.range (rademacherLp ⊤))
    let b : Module.Basis ℕ ℝ V := Module.Basis.span hli
    have hdual : ∀ σ : ℕ → Bool, ∃ h : StrongDual ℝ (rademacherSubspace ⊤),
        ∀ n : ℕ, h ⟨rademacherLp ⊤ n, rademacherLp_mem_rademacherSubspace ⊤ n⟩ =
          if σ n then (1 : ℝ) else -1 := by
      intro σ
      let f0 : V →ₗ[ℝ] ℝ := b.constr ℝ fun n ↦ if σ n then (1 : ℝ) else -1
      have hf0_bd : ∀ v : V, ‖f0 v‖ ≤ 1 * ‖v‖ := fun v ↦ by
        rw [one_mul]
        let supp := (b.repr v).support
        let N : ℕ := supp.sup id + 1
        let c : Fin N → ℝ := fun k ↦ if (k : ℕ) ∈ supp then b.repr v k else 0
        have hv_self : v = ∑ k ∈ supp, b.repr v k • b k := by
          have hself := LinearMap.congr_fun (b.constr_self ℝ (LinearMap.id : V →ₗ[ℝ] V)) v
          rw [Module.Basis.constr_apply] at hself
          simpa [Finsupp.sum, supp] using hself.symm
        have hv_coe : (v : MeasureTheory.Lp ℝ ⊤ unitIntervalVol) =
            ∑ k : Fin N, c k • rademacherLp ⊤ k := by
          have hb_coe : ∀ k : ℕ, (b k : MeasureTheory.Lp ℝ ⊤ unitIntervalVol) =
              rademacherLp ⊤ k :=
            fun k ↦ congrArg Subtype.val (Module.Basis.span_apply hli k)
          have h1 := congrArg Subtype.val hv_self
          rw [Submodule.coe_sum] at h1
          simp only [SetLike.val_smul, hb_coe] at h1
          rw [h1, ← fin_sum_ite_mem supp (fun k ↦ b.repr v k • rademacherLp ⊤ k)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [c]
          split_ifs <;> simp
        have hf0_val : f0 v = ∑ k : Fin N, c k * (if σ k then (1 : ℝ) else -1) := by
          dsimp [f0]
          rw [Module.Basis.constr_apply, Finsupp.sum]
          change (∑ k ∈ supp, (b.repr v k) • (if σ k then (1 : ℝ) else -1)) =
            ∑ k : Fin N, c k * (if σ k then (1 : ℝ) else -1)
          rw [← fin_sum_ite_mem supp (fun k ↦ (b.repr v k) • (if σ k then (1 : ℝ) else -1))]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [c]
          split_ifs <;> simp
        rw [hf0_val]
        calc ‖∑ k : Fin N, c k * (if σ k then (1 : ℝ) else -1)‖
            ≤ ∑ k : Fin N, ‖c k * (if σ k then (1 : ℝ) else -1)‖ := norm_sum_le _ _
          _ = ∑ k : Fin N, |c k| := Finset.sum_congr rfl fun k _ ↦ by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              cases σ k <;> simp
          _ = ‖∑ k : Fin N, c k • rademacherLp ⊤ k‖ := (rademacher_lpInfty_norm_sum N c).symm
          _ = ‖v‖ := by rw [← hv_coe]; rfl
      let f : StrongDual ℝ V := f0.mkContinuous 1 hf0_bd
      obtain ⟨g, hg_ext, _⟩ := exists_extension_norm_eq V f
      refine ⟨g.comp (rademacherSubspace ⊤).subtypeL, fun n ↦ ?_⟩
      change g (rademacherLp ⊤ n) = _
      have hmem : rademacherLp ⊤ n ∈ V := Submodule.subset_span ⟨n, rfl⟩
      rw [show (rademacherLp ⊤ n : MeasureTheory.Lp ℝ ⊤ unitIntervalVol) =
        (⟨rademacherLp ⊤ n, hmem⟩ : V) from rfl, hg_ext ⟨rademacherLp ⊤ n, hmem⟩]
      change f0 ⟨rademacherLp ⊤ n, hmem⟩ = _
      rw [← Module.Basis.span_apply hli n]
      exact Module.Basis.constr_basis b ℝ _ n
    choose hσ hhσ using hdual
    have hs_ball : ∀ σ : ℕ → Bool, ∃ s : S, s.1 ∈ Metric.ball (hσ σ) 1 := fun σ ↦ by
      obtain ⟨s, hsball, hsS⟩ := Metric.dense_iff.mp hS_dense (hσ σ) 1 zero_lt_one
      exact ⟨⟨s, hsS⟩, hsball⟩
    choose sσ hsσ_mem using hs_ball
    have hsσ_inj : Function.Injective sσ := by
      intro σ τ hst
      by_contra hne
      have hex : ∃ n : ℕ, σ n ≠ τ n := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨n, hn⟩ := hex
      let rn : rademacherSubspace ⊤ := ⟨rademacherLp ⊤ n, rademacherLp_mem_rademacherSubspace ⊤ n⟩
      have hrn_norm : ‖rn‖ = 1 := by change ‖rademacherLp ⊤ n‖ = 1; exact norm_rademacherLp ⊤ n
      have hdiff : |(hσ σ - hσ τ) rn| = 2 := by
        rw [sub_apply, hhσ σ n, hhσ τ n]
        cases h1 : σ n <;> cases h2 : τ n <;> simp_all <;> norm_num
      have hdist2 : 2 ≤ dist (hσ σ) (hσ τ) := by
        rw [dist_eq_norm]
        calc (2 : ℝ) = |(hσ σ - hσ τ) rn| := hdiff.symm
          _ = ‖(hσ σ - hσ τ) rn‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖hσ σ - hσ τ‖ * ‖rn‖ := (hσ σ - hσ τ).le_opNorm rn
          _ = ‖hσ σ - hσ τ‖ := by rw [hrn_norm, mul_one]
      have hdist_lt : dist (hσ σ) (hσ τ) < 2 := by
        have h1 : dist (hσ σ) (sσ σ).1 < 1 := Metric.mem_ball'.mp (hsσ_mem σ)
        have h2 : dist (sσ τ).1 (hσ τ) < 1 := Metric.mem_ball.mp (hsσ_mem τ)
        rw [← hst] at h2
        exact (dist_triangle _ _ _).trans_lt (by linarith)
      linarith
    have : Countable S := hS_count.to_subtype
    obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat S
    let ι : (ℕ → Bool) → ℕ := e ∘ sσ
    have hι_inj : Function.Injective ι := he_inj.comp hsσ_inj
    let G : ℕ → (ℕ → Bool) := fun n ↦
      if h : ∃ σ : ℕ → Bool, ι σ = n then h.choose else fun _ ↦ false
    let diag : ℕ → Bool := fun n ↦ !(G n n)
    have hdiag : G (ι diag) = diag := by
      have hex : ∃ σ : ℕ → Bool, ι σ = ι diag := ⟨diag, rfl⟩
      dsimp [G]
      simp only [hex, ↓reduceDIte]
      exact hι_inj hex.choose_spec
    have hbad : diag (ι diag) = !(diag (ι diag)) := by
      calc diag (ι diag) = !(G (ι diag) (ι diag)) := rfl
        _ = !(diag (ι diag)) := by rw [hdiag]
    cases h : diag (ι diag) <;> simp [h] at hbad

end Papers.arxiv_2306_03629
