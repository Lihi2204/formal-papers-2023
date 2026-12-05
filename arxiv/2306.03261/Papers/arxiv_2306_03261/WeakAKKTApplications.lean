module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Tan, "On Lagrange multipliers of
   constrained optimization in Hilbert spaces", arXiv:2306.03261,
   https://arxiv.org/abs/2306.03261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_03261.AugmentedLagrangian
import «Papers».arxiv_2306_03261.ALMSubproblem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Applications of the Weak Asymptotic KKT System and Robinson Constraint Qualifications

Existence and uniqueness of essential Lagrange multipliers in continuously embedded Banach spaces
on `range S`, conic `limsup` reformulation of the weak form asymptotic KKT (W-AKKT) system,
existence of Banach-dual KKT multipliers under Robinson-cone and generalized Robinson conditions
via the uniform boundedness principle and weak-star compactness, existence of Hilbert-space proper
Lagrange multipliers under Robinson's constraint qualification, proper-multiplier criteria from
W-AKKT `limsup` bounds and weak accumulation points, and Fejér monotonicity and weak convergence
characterizations of classical augmented Lagrangian multipliers via proper Lagrange multipliers.

## Main declarations

- `Papers.«arxiv-2306.03261».existsUnique_banach_essential_multiplier_of_wakkt` and
  `existsUnique_banach_essential_multiplier`: unique Banach-dual essential Lagrange multiplier when
  a Banach space `E` embeds continuously onto `range S`.
- `Papers.«arxiv-2306.03261».isWeakAsymptoticKKT_iff_limsup_cone`: equivalence between W-AKKT and
  the combined conic `limsup` variational inequality over `robinsonCone S (S uStar) K`.
- `Papers.«arxiv-2306.03261».banach_robinsonCone_ineq_iff_kkt` and
  `exists_banach_robinsonCone_multiplier`: equivalence of conic inequality and KKT forms, and
  existence of a Banach-dual multiplier when `E` embeds continuously onto `robinsonCone`.
- `Papers.«arxiv-2306.03261».exists_banach_generalized_robinson_multiplier`: existence of a
  Banach-dual proper Lagrange multiplier under the generalized Robinson condition
  `Set.range ι = range S - conicHullAt K (S uStar)`.
- `Papers.«arxiv-2306.03261».exists_isProperLagrangeMultiplier_of_isRobinsonCondition` and
  `exists_isProperLagrangeMultiplier_of_isRobinsonCondition_of_contDiff`: existence of a classical
  proper Lagrange multiplier in `X` under Robinson's constraint qualification.
- `Papers.«arxiv-2306.03261».isProperLagrangeMultiplier_of_le_wakkt_limsup`,
  `isProperLagrangeMultiplier_of_subseq_weak_tendsto`, and
  `isProperLagrangeMultiplier_of_alm_weak_tendsto`: proper-multiplier criteria via W-AKKT `limsup`
  domination, weakly convergent subsequences, and weak convergence of ALM multipliers.
- `Papers.«arxiv-2306.03261».alm_proper_multiplier_fejer_step`,
  `alm_isBounded_of_isProperLagrangeMultiplier`,
  `alm_exists_weak_limit_of_isProperLagrangeMultiplier`,
  `alm_weak_tendsto_iff_exists_isProperLagrangeMultiplier`, and
  `alm_tendsto_iff_exists_isProperLagrangeMultiplier_of_finiteDimensional`: Fejér monotonicity,
  boundedness, and weak (or finite-dimensional norm) convergence equivalence of classical ALM
  multipliers in `X` with existence of a proper Lagrange multiplier.

## Source correspondence

- `KKT_Tan-arXiv.tex` (`arXiv:2306.03261`): `thm:Rcl`
  (`eq:eKKT_wB`), `thm:R_KKT_o` (`eq:GRCQ`, `eq:KKT_wB`), `lem:wakkt-eq` (`eq:LMweak_KKT`),
  `thm:R_KKT` (`eq:R_plm`, `eq:R_KKT`), Robinson condition remark (`eq:RCQ`), and weak
  accumulation point remark (lines 1047–1236).

## Formalization notes

See `README.md#formalization-notes`: in the weak accumulation point remark (lines 1232–1233,
citing `Exm:ALM`), existence of a proper Lagrange multiplier in fact implies Fejér monotonicity,
norm boundedness, and weak convergence of classical ALM multipliers in `X` to a proper Lagrange
multiplier (hence norm convergence when `X` is finite-dimensional), rather than failing to
guarantee multiplier convergence.
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set

public section

section ERealAndSequenceHelpers

private lemma exists_bound_of_tendsto_real {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    ∃ C : ℝ, ∀ k : ℕ, ‖a k‖ ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha 1 zero_lt_one
  refine ⟨(∑ j ∈ Finset.range N, ‖a j‖) + (|L| + 1), fun k ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖a j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  by_cases hk : k < N
  · have hsingle := Finset.single_le_sum (f := fun j ↦ ‖a j‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr hk)
    linarith [abs_nonneg L]
  · have hd := hN k (Nat.le_of_not_lt hk)
    rw [Real.dist_eq] at hd
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (a k) L]

private lemma eventually_lt_of_ereal_limsup_lt {b : ℕ → ℝ} {M : ℝ}
    (hlt : Filter.limsup (fun k ↦ ((b k : ℝ) : EReal)) atTop < (M : EReal)) :
    ∀ᶠ k in atTop, b k < M := by
  rw [Filter.limsup_eq] at hlt
  have hex : ∃ c ∈ {c : EReal | ∀ᶠ k in atTop, ((b k : ℝ) : EReal) ≤ c}, c < (M : EReal) := by
    by_contra! hge; exact absurd (le_sInf hge) (not_le_of_gt hlt)
  obtain ⟨c, hc_ev, hc_lt⟩ := hex
  exact hc_ev.mono fun k hk ↦ EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hk hc_lt)

private lemma ereal_limsup_lt_of_coe_add_le_zero {g₀ : ℝ} {L : EReal}
    (hle : (g₀ : EReal) + L ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    L < ((-g₀ + ε : ℝ) : EReal) := by
  induction L using EReal.rec with
  | bot => exact EReal.bot_lt_coe _
  | coe r =>
    rw [← EReal.coe_add] at hle
    exact EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp hle])
  | top =>
    rw [EReal.coe_add_top] at hle
    exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top 0)

private lemma ereal_coe_add_limsup_le_zero_of_eventually_le {g₀ : ℝ} {f : ℕ → ℝ}
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, f k ≤ -g₀ + ε) :
    (g₀ : EReal) + Filter.limsup (fun k ↦ ((f k : ℝ) : EReal)) atTop ≤ 0 := by
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      Filter.limsup (fun k ↦ ((f k : ℝ) : EReal)) atTop ≤ ((-g₀ + ε : ℝ) : EReal) := fun ε hε ↦ by
    rw [Filter.limsup_eq]
    exact sInf_le ((hev ε hε).mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk)
  generalize hL : Filter.limsup (fun k ↦ ((f k : ℝ) : EReal)) atTop = L at hle_eps
  induction L using EReal.rec with
  | bot => rw [EReal.add_bot]; exact bot_le
  | coe r =>
    rw [← EReal.coe_add]
    refine EReal.coe_le_coe_iff.mpr (by_contra fun hgt ↦ ?_)
    push Not at hgt
    linarith [EReal.coe_le_coe_iff.mp (hle_eps ((g₀ + r) / 2) (half_pos hgt))]
  | top => exact absurd (top_le_iff.mp (hle_eps 1 zero_lt_one)) (EReal.coe_ne_top (-g₀ + 1))

private lemma ereal_coe_le_limsup_of_tendsto_le {ℱ : Filter ℕ} [ℱ.NeBot]
    (hℱ : ℱ ≤ atTop) {f : ℕ → ℝ} {r : ℝ} (htend : Tendsto f ℱ (𝓝 r)) :
    (r : EReal) ≤ Filter.limsup (fun k ↦ ((f k : ℝ) : EReal)) atTop := by
  rw [Filter.limsup_eq]
  refine le_sInf fun c hc ↦ le_of_tendsto ?_ (hc.filter_mono hℱ)
  exact ((EReal.continuous_coe_iff.mpr continuous_id).tendsto r).comp htend

end ERealAndSequenceHelpers

section BanachEssentialAndConicWAKKT

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Existence and uniqueness of a Banach-dual essential Lagrange multiplier `lamStar` from any
weak form asymptotic KKT multiplier sequence `lam` when a Banach space `E` maps continuously and
linearly onto `S.range` (`Set.range ι = (S.range : Set X)`). -/
theorem existsUnique_banach_essential_multiplier_of_wakkt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lam : ℕ → X} {ι : E →L[ℝ] X}
    (hw : IsWeakAsymptoticKKT θ S K uStar lam) (hrange : Set.range ι = (S.range : Set X)) :
    ∃! lamStar : StrongDual ℝ E,
      (∀ (v : U) (e : E), ι e = S v → ⟪gradient θ uStar, v⟫_ℝ + lamStar e = 0) ∧
        (∀ eStar : E, ι eStar = S uStar →
          ∀ e ∈ closure (ι ⁻¹' K), 0 ≤ -lamStar (e - eStar)) := by
  obtain ⟨hw_stat, hw_dual⟩ := isWeakAsymptoticKKT_iff.mp hw
  let g : ℕ → StrongDual ℝ E := fun k ↦ (innerSL ℝ (lam k)).comp ι
  have hg_apply : ∀ (k : ℕ) (e : E), g k e = ⟪lam k, ι e⟫_ℝ := fun _ _ ↦ rfl
  have hex_lim : ∀ e : E, ∃ L : ℝ, Tendsto (fun k ↦ g k e) atTop (𝓝 L) := by
    intro e
    have hmem : ι e ∈ (S.range : Set X) := hrange ▸ ⟨e, rfl⟩
    obtain ⟨v, hv⟩ := hmem
    change S v = ι e at hv
    refine ⟨-⟪gradient θ uStar, v⟫_ℝ, ?_⟩
    simpa only [hg_apply, ← hv] using hw_stat v
  choose L_fun hL_tendsto using hex_lim
  have hpt_bdd : ∀ e : E, ∃ C : ℝ, ∀ k : ℕ, ‖g k e‖ ≤ C :=
    fun e ↦ exists_bound_of_tendsto_real (hL_tendsto e)
  obtain ⟨M, hM⟩ := banach_steinhaus (g := g) hpt_bdd
  have hadd : ∀ x y : E, L_fun (x + y) = L_fun x + L_fun y := by
    intro x y
    have hsum : Tendsto (fun k ↦ g k (x + y)) atTop (𝓝 (L_fun x + L_fun y)) := by
      simpa only [map_add] using (hL_tendsto x).add (hL_tendsto y)
    exact tendsto_nhds_unique (hL_tendsto (x + y)) hsum
  have hsmul : ∀ (c : ℝ) (x : E), L_fun (c • x) = c • L_fun x := by
    intro c x
    have hmul : Tendsto (fun k ↦ g k (c • x)) atTop (𝓝 (c • L_fun x)) := by
      simpa only [map_smul, smul_eq_mul] using (hL_tendsto x).const_mul c
    exact tendsto_nhds_unique (hL_tendsto (c • x)) hmul
  let L_lin : E →ₗ[ℝ] ℝ :=
    { toFun := L_fun
      map_add' := hadd
      map_smul' := hsmul }
  have hbound : ∀ e : E, ‖L_lin e‖ ≤ M * ‖e‖ := by
    intro e
    have hnorm_tend : Tendsto (fun k ↦ ‖g k e‖) atTop (𝓝 ‖L_lin e‖) :=
      (hL_tendsto e).norm
    exact le_of_tendsto' hnorm_tend fun k ↦
      ((g k).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg e))
  let lamStar : StrongDual ℝ E := L_lin.mkContinuous M hbound
  have hlamStar_tendsto : ∀ e : E, Tendsto (fun k ↦ g k e) atTop (𝓝 (lamStar e)) := hL_tendsto
  have hstat_lamStar : ∀ (v : U) (e : E), ι e = S v → ⟪gradient θ uStar, v⟫_ℝ + lamStar e = 0 := by
    intro v e hve
    have hgv : Tendsto (fun k ↦ g k e) atTop (𝓝 (-⟪gradient θ uStar, v⟫_ℝ)) := by
      simpa only [hg_apply, hve] using hw_stat v
    have heq := tendsto_nhds_unique (hlamStar_tendsto e) hgv
    linarith
  refine ⟨lamStar, ⟨hstat_lamStar, ?_⟩, ?_⟩
  · intro eStar heStar
    have hsub : ι ⁻¹' K ⊆ {e : E | 0 ≤ -lamStar (e - eStar)} := by
      intro e heK
      change 0 ≤ -lamStar (e - eStar)
      have hlim_real : Tendsto (fun k ↦ ⟪lam k, ι e - S uStar⟫_ℝ) atTop
          (𝓝 (lamStar (e - eStar))) := by
        have h := hlamStar_tendsto (e - eStar)
        simpa only [hg_apply, map_sub, heStar] using h
      have hcoe_cont : Continuous (fun r : ℝ ↦ (r : EReal)) :=
        EReal.continuous_coe_iff.mpr continuous_id
      have hls_eq : Filter.limsup (fun k ↦ ((⟪lam k, ι e - S uStar⟫_ℝ : ℝ) : EReal)) atTop =
          ((lamStar (e - eStar) : ℝ) : EReal) :=
        ((hcoe_cont.tendsto _).comp hlim_real).limsup_eq
      have hle_zero : ((lamStar (e - eStar) : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
        simpa [hls_eq] using hw_dual (ι e) heK
      linarith [EReal.coe_le_coe_iff.mp hle_zero]
    have hcl : IsClosed {e : E | 0 ≤ -lamStar (e - eStar)} :=
      isClosed_le continuous_const
        ((lamStar.continuous.comp (continuous_id.sub continuous_const)).neg)
    exact fun e he ↦ closure_minimal hsub hcl he
  · rintro lam' ⟨hstat', _⟩
    ext e
    have hmem : ι e ∈ (S.range : Set X) := hrange ▸ ⟨e, rfl⟩
    obtain ⟨v, hv⟩ := hmem
    linarith [hstat' v e hv.symm, hstat_lamStar v e hv.symm]

/-- Existence and uniqueness of the Banach-dual essential Lagrange multiplier at the global
minimizer `uStar` of the strongly convex model problem when a Banach space `E` maps continuously
and linearly onto `S.range` (`Set.range ι = (S.range : Set X)`), covering any Banach space
`(range S, ‖·‖_*)` continuously embedded into `X`. -/
theorem existsUnique_banach_essential_multiplier [CompleteSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {c₀ : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {ι : E →L[ℝ] X}
    (hc₀ : 0 < c₀) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (huStar : IsModelGlobalMinimizer θ S K uStar)
    (hrange : Set.range ι = (S.range : Set X)) :
    ∃! lamStar : StrongDual ℝ E,
      (∀ (v : U) (e : E), ι e = S v → ⟪gradient θ uStar, v⟫_ℝ + lamStar e = 0) ∧
        (∀ eStar : E, ι eStar = S uStar →
          ∀ e ∈ closure (ι ⁻¹' K), 0 ≤ -lamStar (e - eStar)) := by
  have hfeas : S uStar ∈ K := (isModelGlobalMinimizer_iff.mp huStar).1
  obtain ⟨lam, hw⟩ := (isModelGlobalMinimizer_iff_exists_isWeakAsymptoticKKT
    hc₀ hK_cl hK_conv hθ hgrad hsc hfeas).mp huStar
  exact existsUnique_banach_essential_multiplier_of_wakkt hw hrange

/-- Equivalence between the weak form asymptotic KKT system (`IsWeakAsymptoticKKT`) and the
combined conic `limsup` variational inequality
`⟪∇θ(uStar), v⟫ + limsup_{k → ∞} ⟪lam k, S v + t • (ζ - S uStar)⟫ ≤ 0`
for all `v : U`, `ζ ∈ K`, and `t ≥ 0` when `K` is nonempty. -/
theorem isWeakAsymptoticKKT_iff_limsup_cone {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X}
    {uStar : U} {lam : ℕ → X} (hK_ne : K.Nonempty) :
    IsWeakAsymptoticKKT θ S K uStar lam ↔
      ∀ (v : U), ∀ ζ ∈ K, ∀ t : ℝ, 0 ≤ t →
        ((⟪gradient θ uStar, v⟫_ℝ : ℝ) : EReal) +
          Filter.limsup (fun k ↦ ((⟪lam k, S v + t • (ζ - S uStar)⟫_ℝ : ℝ) : EReal)) atTop ≤ 0 := by
  rw [isWeakAsymptoticKKT_iff]
  constructor
  · rintro ⟨hstat, hdual⟩ v ζ hζ t ht
    apply ereal_coe_add_limsup_le_zero_of_eventually_le
    intro ε hε
    have ha : ∀ᶠ k in atTop, ⟪lam k, S v⟫_ℝ < -⟪gradient θ uStar, v⟫_ℝ + ε / 2 :=
      (tendsto_order.mp (hstat v)).2 _ (by linarith)
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · filter_upwards [ha] with k hk
      rw [zero_smul, add_zero]
      linarith
    · have hlt_div : Filter.limsup (fun k ↦ ((⟪lam k, ζ - S uStar⟫_ℝ : ℝ) : EReal)) atTop <
          ((ε / (2 * t) : ℝ) : EReal) :=
        lt_of_le_of_lt (hdual ζ hζ) (EReal.coe_lt_coe_iff.mpr (by positivity))
      have hb := eventually_lt_of_ereal_limsup_lt hlt_div
      filter_upwards [ha, hb] with k hka hkb
      have hmul : t * ⟪lam k, ζ - S uStar⟫_ℝ < ε / 2 := by
        have h1 := mul_lt_mul_of_pos_left hkb ht_pos
        have ht_ne : t ≠ 0 := ht_pos.ne'
        have heq : t * (ε / (2 * t)) = ε / 2 := by field_simp
        rwa [heq] at h1
      rw [inner_add_right, inner_smul_right]
      linarith
  · intro hcone
    obtain ⟨ζ₀, hζ₀⟩ := hK_ne
    refine ⟨?_, ?_⟩
    · intro v
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpos_v : ∀ᶠ k in atTop, ⟪lam k, S v⟫_ℝ < -⟪gradient θ uStar, v⟫_ℝ + ε := by
        have hc := hcone v ζ₀ hζ₀ 0 le_rfl
        simp only [zero_smul, add_zero] at hc
        exact eventually_lt_of_ereal_limsup_lt (ereal_limsup_lt_of_coe_add_le_zero hc hε)
      have hneg_v : ∀ᶠ k in atTop, -⟪lam k, S v⟫_ℝ < ⟪gradient θ uStar, v⟫_ℝ + ε := by
        have hc := hcone (-v) ζ₀ hζ₀ 0 le_rfl
        simp only [zero_smul, add_zero, map_neg, inner_neg_right] at hc
        have hlt := eventually_lt_of_ereal_limsup_lt (ereal_limsup_lt_of_coe_add_le_zero hc hε)
        simpa only [neg_neg] using hlt
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpos_v.and hneg_v)
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hN k hk
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · intro ζ hζ
      have hc := hcone 0 ζ hζ 1 zero_le_one
      simpa only [map_zero, inner_zero_right, zero_add, one_smul, EReal.coe_zero] using hc

/-- Equivalence between the conic variational inequality form and the split KKT system for a
functional `lamTilde : StrongDual ℝ E` when `S uStar ∈ K` and
`Set.range ι = robinsonCone S (S uStar) K`. -/
theorem banach_robinsonCone_ineq_iff_kkt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {ι : E →L[ℝ] X}
    (hfeas : S uStar ∈ K) (hrange : Set.range ι = robinsonCone S (S uStar) K)
    (lamTilde : StrongDual ℝ E) :
    (∀ (v : U), ∀ ζ ∈ K, ∀ t : ℝ, 0 ≤ t → ∀ e : E, ι e = S v + t • (ζ - S uStar) →
      ⟪gradient θ uStar, v⟫_ℝ + lamTilde e ≤ 0) ↔
      ((∀ (v : U) (e : E), ι e = S v → ⟪gradient θ uStar, v⟫_ℝ + lamTilde e = 0) ∧
        (∀ ζ ∈ K, ∀ d : E, ι d = ζ - S uStar → 0 ≤ -lamTilde d)) := by
  constructor
  · intro hineq
    refine ⟨?_, ?_⟩
    · intro v e he
      have h1 : ⟪gradient θ uStar, v⟫_ℝ + lamTilde e ≤ 0 := by
        refine hineq v (S uStar) hfeas 0 le_rfl e ?_
        simp [he]
      have h2 : ⟪gradient θ uStar, -v⟫_ℝ + lamTilde (-e) ≤ 0 := by
        refine hineq (-v) (S uStar) hfeas 0 le_rfl (-e) ?_
        simp [he]
      rw [inner_neg_right, map_neg] at h2
      linarith
    · intro ζ hζ d hd
      have h1 : ⟪gradient θ uStar, 0⟫_ℝ + lamTilde d ≤ 0 := by
        refine hineq 0 ζ hζ 1 zero_le_one d ?_
        simp [hd]
      rw [inner_zero_right, zero_add] at h1
      linarith
  · rintro ⟨hstat, hdual⟩ v ζ hζ t ht e he
    have hSv_mem : S v ∈ Set.range ι := by
      rw [hrange, mem_robinsonCone_iff]
      exact ⟨v, 0, S uStar, le_rfl, hfeas, by simp⟩
    have hd_mem : ζ - S uStar ∈ Set.range ι := by
      rw [hrange, mem_robinsonCone_iff]
      exact ⟨0, 1, ζ, zero_le_one, hζ, by simp⟩
    obtain ⟨ev, hev⟩ := hSv_mem
    obtain ⟨d, hd⟩ := hd_mem
    have hker : ι (e - (ev + t • d)) = S 0 := by
      rw [map_sub, map_add, map_smul, he, hev, hd, map_zero, sub_self]
    have hzero := hstat 0 (e - (ev + t • d)) hker
    rw [inner_zero_right, zero_add, map_sub, map_add, map_smul, smul_eq_mul] at hzero
    have hv_eq := hstat v ev hev
    have hd_le := hdual ζ hζ d hd
    have ht_mul : t * lamTilde d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (by linarith)
    linarith

/-- Existence of a Banach-dual multiplier `lamTilde : StrongDual ℝ E` from any W-AKKT sequence
`lam` when `S uStar ∈ K` and a Banach space `E` maps continuously and linearly onto
`robinsonCone S (S uStar) K`. -/
theorem exists_banach_robinsonCone_multiplier_of_wakkt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lam : ℕ → X} {ι : E →L[ℝ] X}
    (hfeas : S uStar ∈ K) (hw : IsWeakAsymptoticKKT θ S K uStar lam)
    (hrange : Set.range ι = robinsonCone S (S uStar) K) :
    ∃ lamTilde : StrongDual ℝ E,
      (∀ (v : U), ∀ ζ ∈ K, ∀ t : ℝ, 0 ≤ t → ∀ e : E, ι e = S v + t • (ζ - S uStar) →
        ⟪gradient θ uStar, v⟫_ℝ + lamTilde e ≤ 0) ∧
      (∀ (v : U) (e : E), ι e = S v → ⟪gradient θ uStar, v⟫_ℝ + lamTilde e = 0) ∧
      (∀ ζ ∈ K, ∀ d : E, ι d = ζ - S uStar → 0 ≤ -lamTilde d) := by
  have hcone := (isWeakAsymptoticKKT_iff_limsup_cone ⟨S uStar, hfeas⟩).mp hw
  let g : ℕ → StrongDual ℝ E := fun k ↦ (innerSL ℝ (lam k)).comp ι
  have hg_apply : ∀ (k : ℕ) (e : E), g k e = ⟪lam k, ι e⟫_ℝ := fun _ _ ↦ rfl
  have hev_upper : ∀ e : E, ∃ B : ℝ, ∀ᶠ k in atTop, g k e < B := by
    intro e
    have hmem : ι e ∈ robinsonCone S (S uStar) K := hrange ▸ ⟨e, rfl⟩
    obtain ⟨v, t, ζ, ht, hζ, heq⟩ := mem_robinsonCone_iff.mp hmem
    have hc := hcone v ζ hζ t ht
    have hlt := eventually_lt_of_ereal_limsup_lt (ereal_limsup_lt_of_coe_add_le_zero hc zero_lt_one)
    refine ⟨-⟪gradient θ uStar, v⟫_ℝ + 1, ?_⟩
    exact hlt.mono fun k hk ↦ by simpa only [hg_apply, heq] using hk
  have hpt_bdd : ∀ e : E, ∃ C : ℝ, ∀ k : ℕ, ‖g k e‖ ≤ C := by
    intro e
    obtain ⟨B₁, hB₁⟩ := hev_upper e
    obtain ⟨B₂, hB₂⟩ := hev_upper (-e)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hB₁.and hB₂)
    let B₀ : ℝ := max (|B₁|) (|B₂|)
    refine ⟨(∑ j ∈ Finset.range N, ‖g j e‖) + B₀, fun k ↦ ?_⟩
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖g j e‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hB₀_nn : 0 ≤ B₀ := le_trans (abs_nonneg B₁) (le_max_left _ _)
    by_cases hk : k < N
    · have hsingle : ‖g k e‖ ≤ ∑ j ∈ Finset.range N, ‖g j e‖ :=
        Finset.single_le_sum (f := fun j ↦ ‖g j e‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hk)
      linarith
    · obtain ⟨hk₁, hk₂⟩ := hN k (Nat.le_of_not_lt hk)
      rw [map_neg] at hk₂
      rw [Real.norm_eq_abs]
      have habs : |g k e| ≤ B₀ := by
        rw [abs_le]
        have hle₁ : B₁ ≤ B₀ := (le_abs_self B₁).trans (le_max_left _ _)
        have hle₂ : B₂ ≤ B₀ := (le_abs_self B₂).trans (le_max_right _ _)
        constructor <;> linarith
      linarith
  obtain ⟨M, hM⟩ := banach_steinhaus (g := g) hpt_bdd
  let w : ℕ → WeakDual ℝ E := fun k ↦ (g k).toWeakDual
  let B_weak : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) M
  have hcomp : IsCompact B_weak := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) M
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_le : (↑𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hw_mem : ∀ k : ℕ, w k ∈ B_weak := by
    intro k
    simp only [B_weak, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact hM k
  have hB_in_map : B_weak ∈ 𝒰.map w :=
    Filter.mem_map.mpr (Filter.univ_mem' hw_mem)
  obtain ⟨wLim, _, hw_nhds⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hcomp (𝒰.map w) hB_in_map
  let lamTilde : StrongDual ℝ E := WeakDual.toStrongDual wLim
  have hineq : ∀ (v : U), ∀ ζ ∈ K, ∀ t : ℝ, 0 ≤ t → ∀ e : E, ι e = S v + t • (ζ - S uStar) →
      ⟪gradient θ uStar, v⟫_ℝ + lamTilde e ≤ 0 := by
    intro v ζ hζ t ht e he
    have heval : Tendsto (fun k ↦ g k e) (↑𝒰) (𝓝 (lamTilde e)) := by
      have hcont := (WeakDual.eval_continuous (𝕜 := ℝ) (E := E) e).tendsto wLim
      have hcomp_tend : Tendsto (fun y : WeakDual ℝ E ↦ y e) (↑(𝒰.map w)) (𝓝 (wLim e)) :=
        hcont.mono_left hw_nhds
      exact Filter.tendsto_map'_iff.mp hcomp_tend
    have hle_ls : ((lamTilde e : ℝ) : EReal) ≤
        Filter.limsup (fun k ↦ ((⟪lam k, S v + t • (ζ - S uStar)⟫_ℝ : ℝ) : EReal)) atTop := by
      have hls := ereal_coe_le_limsup_of_tendsto_le h𝒰_le heval
      simpa only [hg_apply, he] using hls
    have hsum_le : ((⟪gradient θ uStar, v⟫_ℝ + lamTilde e : ℝ) : EReal) ≤ 0 := by
      rw [EReal.coe_add]
      exact (add_le_add_right hle_ls _).trans (hcone v ζ hζ t ht)
    exact EReal.coe_le_coe_iff.mp hsum_le
  have hkkt := (banach_robinsonCone_ineq_iff_kkt hfeas hrange lamTilde).mp hineq
  exact ⟨lamTilde, hineq, hkkt.1, hkkt.2⟩

/-- Existence of a Banach-dual KKT multiplier `lamTilde : StrongDual ℝ E` at the global minimizer
`uStar` of the strongly convex model problem when a Banach space `E` maps continuously and linearly
onto `robinsonCone S (S uStar) K`. -/
theorem exists_banach_robinsonCone_multiplier [CompleteSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {c₀ : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {ι : E →L[ℝ] X}
    (hc₀ : 0 < c₀) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (huStar : IsModelGlobalMinimizer θ S K uStar)
    (hrange : Set.range ι = robinsonCone S (S uStar) K) :
    ∃ lamTilde : StrongDual ℝ E,
      (∀ (v : U), ∀ ζ ∈ K, ∀ t : ℝ, 0 ≤ t → ∀ e : E, ι e = S v + t • (ζ - S uStar) →
        ⟪gradient θ uStar, v⟫_ℝ + lamTilde e ≤ 0) ∧
      (∀ (v : U) (e : E), ι e = S v → ⟪gradient θ uStar, v⟫_ℝ + lamTilde e = 0) ∧
      (∀ ζ ∈ K, ∀ d : E, ι d = ζ - S uStar → 0 ≤ -lamTilde d) := by
  have hfeas : S uStar ∈ K := (isModelGlobalMinimizer_iff.mp huStar).1
  obtain ⟨lam, hw⟩ := (isModelGlobalMinimizer_iff_exists_isWeakAsymptoticKKT
    hc₀ hK_cl hK_conv hθ hgrad hsc hfeas).mp huStar
  exact exists_banach_robinsonCone_multiplier_of_wakkt hfeas hw hrange

omit [CompleteSpace U] in
private lemma range_eq_robinsonCone_of_generalized_robinson
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : U →L[ℝ] X} {K : Set X} {ζStar : X} {ι : E →L[ℝ] X}
    (hrange : Set.range ι = {x : X | ∃ (v : U) (y : X), y ∈ conicHullAt K ζStar ∧ x = S v - y}) :
    Set.range ι = robinsonCone S ζStar K := by
  have hneg_mem : ∀ x : X, x ∈ Set.range ι ↔ -x ∈ Set.range ι := by
    intro x
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨-e, map_neg ι e⟩
    · rintro ⟨e, he⟩
      refine ⟨-e, ?_⟩
      rw [map_neg, he, neg_neg]
  ext x
  rw [hneg_mem, hrange, Set.mem_ofPred_eq, mem_robinsonCone_iff]
  constructor
  · rintro ⟨v, y, hy, hx⟩
    obtain ⟨t, ζ, ht, hζ, rfl⟩ := mem_conicHullAt_iff.mp hy
    refine ⟨-v, t, ζ, ht, hζ, ?_⟩
    have h1 : x = -S v + t • (ζ - ζStar) := by
      have hneg := congrArg Neg.neg hx
      rw [neg_neg, neg_sub] at hneg
      rw [hneg]
      abel
    rwa [map_neg]
  · rintro ⟨v, t, ζ, ht, hζ, rfl⟩
    refine ⟨-v, t • (ζ - ζStar), mem_conicHullAt_iff.mpr ⟨t, ζ, ht, hζ, rfl⟩, ?_⟩
    rw [map_neg]
    abel

/-- Existence of a Banach-dual proper Lagrange multiplier `lamTilde : StrongDual ℝ E` at the global
minimizer `uStar` under the generalized Robinson condition
`Set.range ι = {S v - y | v : U, y ∈ conicHullAt K (S uStar)}`. -/
theorem exists_banach_generalized_robinson_multiplier [CompleteSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {c₀ : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {ι : E →L[ℝ] X}
    (hc₀ : 0 < c₀) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (huStar : IsModelGlobalMinimizer θ S K uStar)
    (hrange : Set.range ι =
      {x : X | ∃ (v : U) (y : X), y ∈ conicHullAt K (S uStar) ∧ x = S v - y}) :
    ∃ lamTilde : StrongDual ℝ E,
      (∀ (v : U) (e : E), ι e = S v → ⟪gradient θ uStar, v⟫_ℝ + lamTilde e = 0) ∧
        (∀ ζ ∈ K, ∀ d : E, ι d = ζ - S uStar → 0 ≤ -lamTilde d) := by
  have hrob := range_eq_robinsonCone_of_generalized_robinson hrange
  obtain ⟨lamTilde, _, hstat, hdual⟩ :=
    exists_banach_robinsonCone_multiplier hc₀ hK_cl hK_conv hθ hgrad hsc huStar hrob
  exact ⟨lamTilde, hstat, hdual⟩

/-- Existence of a classical Hilbert-space proper Lagrange multiplier `lamBar : X` at the global
minimizer `uStar` of the strongly convex model problem under Robinson's constraint qualification
`IsRobinsonCondition S (S uStar) K`. -/
theorem exists_isProperLagrangeMultiplier_of_isRobinsonCondition [CompleteSpace X]
    {c₀ : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U}
    (hc₀ : 0 < c₀) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (huStar : IsModelGlobalMinimizer θ S K uStar)
    (hRCQ : IsRobinsonCondition S (S uStar) K) :
    ∃ lamBar : X, IsProperLagrangeMultiplier θ S K uStar lamBar := by
  have hrange : Set.range (ContinuousLinearMap.id ℝ X) =
      {x : X | ∃ (v : U) (y : X), y ∈ conicHullAt K (S uStar) ∧ x = S v - y} := by
    rw [isRobinsonCondition_def] at hRCQ
    rw [hRCQ]
    exact Set.range_id
  obtain ⟨lamTilde, hstat, hdual⟩ :=
    exists_banach_generalized_robinson_multiplier hc₀ hK_cl hK_conv hθ hgrad hsc huStar hrange
  let lamBar : X := (toDual ℝ X).symm lamTilde
  have hriesz : ∀ x : X, ⟪lamBar, x⟫_ℝ = lamTilde x := by
    intro x
    change (toDual ℝ X lamBar) x = lamTilde x
    simp [lamBar]
  refine ⟨lamBar, isProperLagrangeMultiplier_iff.mpr ⟨?_, ?_⟩⟩
  · intro v
    rw [hriesz (S v)]
    exact hstat v (S v) rfl
  · intro ζ hζ
    rw [hriesz (ζ - S uStar)]
    exact hdual ζ hζ (ζ - S uStar) rfl

/-- Continuous Fréchet differentiability (`ContDiff ℝ 1 θ`) version of proper Lagrange multiplier
existence under Robinson's constraint qualification. -/
theorem exists_isProperLagrangeMultiplier_of_isRobinsonCondition_of_contDiff [CompleteSpace X]
    {c₀ : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U}
    (hc₀ : 0 < c₀) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hθ : ContDiff ℝ 1 θ) (hsc : IsStronglyConvexGrad c₀ θ)
    (huStar : IsModelGlobalMinimizer θ S K uStar) (hRCQ : IsRobinsonCondition S (S uStar) K) :
    ∃ lamBar : X, IsProperLagrangeMultiplier θ S K uStar lamBar := by
  obtain ⟨hdiff, hgrad⟩ := differentiable_and_continuous_gradient_of_contDiff hθ
  exact exists_isProperLagrangeMultiplier_of_isRobinsonCondition hc₀ hK_cl hK_conv hdiff hgrad
    hsc huStar hRCQ

/-- Sufficient condition for a proper Lagrange multiplier: if `S uStar ∈ K`, `lam` satisfies the
W-AKKT system at `uStar`, and `⟪lam₀, S v + t • (ζ - S uStar)⟫` is bounded above by
`limsup_{k → ∞} ⟪lam k, S v + t • (ζ - S uStar)⟫` for all `v : U`, `ζ ∈ K`, and `t ≥ 0`, then
`lam₀` is a proper Lagrange multiplier at `uStar`. -/
theorem isProperLagrangeMultiplier_of_le_wakkt_limsup {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X}
    {uStar : U} {lam : ℕ → X} {lam₀ : X} (hfeas : S uStar ∈ K)
    (hw : IsWeakAsymptoticKKT θ S K uStar lam)
    (hle : ∀ (v : U), ∀ ζ ∈ K, ∀ t : ℝ, 0 ≤ t →
      ((⟪lam₀, S v + t • (ζ - S uStar)⟫_ℝ : ℝ) : EReal) ≤
        Filter.limsup (fun k ↦ ((⟪lam k, S v + t • (ζ - S uStar)⟫_ℝ : ℝ) : EReal)) atTop) :
    IsProperLagrangeMultiplier θ S K uStar lam₀ := by
  have hcone := (isWeakAsymptoticKKT_iff_limsup_cone ⟨S uStar, hfeas⟩).mp hw
  have hineq : ∀ (v : U), ∀ ζ ∈ K, ∀ t : ℝ, 0 ≤ t →
      ⟪gradient θ uStar, v⟫_ℝ + ⟪lam₀, S v + t • (ζ - S uStar)⟫_ℝ ≤ 0 := by
    intro v ζ hζ t ht
    have hsum : ((⟪gradient θ uStar, v⟫_ℝ +
        ⟪lam₀, S v + t • (ζ - S uStar)⟫_ℝ : ℝ) : EReal) ≤ 0 := by
      rw [EReal.coe_add]
      exact (add_le_add_right (hle v ζ hζ t ht) _).trans (hcone v ζ hζ t ht)
    exact EReal.coe_le_coe_iff.mp hsum
  rw [isProperLagrangeMultiplier_iff]
  refine ⟨?_, ?_⟩
  · intro v
    have h1 : ⟪gradient θ uStar, v⟫_ℝ + ⟪lam₀, S v⟫_ℝ ≤ 0 := by
      simpa using hineq v (S uStar) hfeas 0 le_rfl
    have h2 : ⟪gradient θ uStar, -v⟫_ℝ + ⟪lam₀, S (-v)⟫_ℝ ≤ 0 := by
      simpa using hineq (-v) (S uStar) hfeas 0 le_rfl
    rw [inner_neg_right, map_neg, inner_neg_right] at h2
    linarith
  · intro ζ hζ
    have h1 : ⟪gradient θ uStar, 0⟫_ℝ + ⟪lam₀, S 0 + (1 : ℝ) • (ζ - S uStar)⟫_ℝ ≤ 0 :=
      hineq 0 ζ hζ 1 zero_le_one
    rw [inner_zero_right, zero_add, map_zero, zero_add, one_smul] at h1
    linarith

/-- Every weak sequential accumulation point `lam₀` of a W-AKKT multiplier sequence `lam` at a
feasible point `uStar` (`S uStar ∈ K`) is a proper Lagrange multiplier at `uStar`. -/
theorem isProperLagrangeMultiplier_of_subseq_weak_tendsto {θ : U → ℝ} {S : U →L[ℝ] X}
    {K : Set X} {uStar : U} {lam : ℕ → X} {lam₀ : X} {φ : ℕ → ℕ} (hfeas : S uStar ∈ K)
    (hw : IsWeakAsymptoticKKT θ S K uStar lam) (hφ : StrictMono φ)
    (hweak : ∀ x : X, Tendsto (fun n ↦ ⟪lam (φ n), x⟫_ℝ) atTop (𝓝 ⟪lam₀, x⟫_ℝ)) :
    IsProperLagrangeMultiplier θ S K uStar lam₀ := by
  refine isProperLagrangeMultiplier_of_le_wakkt_limsup hfeas hw ?_
  intro v ζ _ t _
  let x : X := S v + t • (ζ - S uStar)
  rw [Filter.limsup_eq]
  refine le_sInf ?_
  intro c hc
  have hc_sub : ∀ᶠ n in atTop, ((⟪lam (φ n), x⟫_ℝ : ℝ) : EReal) ≤ c :=
    hφ.tendsto_atTop.eventually hc
  have hcoe_cont : Continuous (fun r : ℝ ↦ (r : EReal)) :=
    EReal.continuous_coe_iff.mpr continuous_id
  have htend : Tendsto (fun n ↦ ((⟪lam (φ n), x⟫_ℝ : ℝ) : EReal)) atTop
      (𝓝 ((⟪lam₀, x⟫_ℝ : ℝ) : EReal)) :=
    (hcoe_cont.tendsto _).comp (hweak x)
  exact le_of_tendsto htend hc_sub

/-- Weak convergence in `X` of the multipliers `lamSeq` generated by the classical augmented
Lagrangian method to `lam₀ : X` implies that `lam₀` is a proper Lagrange multiplier at `uStar`. -/
theorem isProperLagrangeMultiplier_of_alm_weak_tendsto {c₀ β : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X}
    {K : Set X} {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} {uStar : U} {lam₀ : X}
    (hc₀ : 0 < c₀) (hβ : 0 < β) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq)
    (huStar : IsModelGlobalMinimizer θ S K uStar)
    (hweak : ∀ x : X, Tendsto (fun k ↦ ⟪lamSeq k, x⟫_ℝ) atTop (𝓝 ⟪lam₀, x⟫_ℝ)) :
    IsProperLagrangeMultiplier θ S K uStar lam₀ := by
  have hfeas : S uStar ∈ K := (isModelGlobalMinimizer_iff.mp huStar).1
  have hw := isWeakAsymptoticKKT_of_isALMIterateSeq hc₀ hβ hK_cl hK_conv hθ hgrad hsc hALM huStar
  exact isProperLagrangeMultiplier_of_subseq_weak_tendsto hfeas hw strictMono_id hweak

/-- Quantitative Fejér monotonicity step for classical ALM multipliers with respect to any proper
Lagrange multiplier `lamBar` at a feasible point `uStar` (`S uStar ∈ K`). -/
theorem alm_proper_multiplier_fejer_step {c₀ β : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X}
    {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} {uStar : U} {lamBar : X} (hβ : 0 < β)
    (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ)
    (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq) (hfeas : S uStar ∈ K)
    (hPLM : IsProperLagrangeMultiplier θ S K uStar lamBar) (k : ℕ) :
    ‖lamSeq (k + 1) - lamBar‖ ^ 2 + β ^ 2 * ‖S (uSeq (k + 1)) - ζSeq (k + 1)‖ ^ 2 +
      2 * β * c₀ * ‖uSeq (k + 1) - uStar‖ ^ 2 ≤ ‖lamSeq k - lamBar‖ ^ 2 := by
  let r₁ : X := S (uSeq (k + 1)) - ζSeq (k + 1)
  obtain ⟨hPLM_stat, hPLM_dual⟩ := isProperLagrangeMultiplier_iff.mp hPLM
  have hstat_k := alm_stationary_inner hθ hALM k (uSeq (k + 1) - uStar)
  have hstat_star := hPLM_stat (uSeq (k + 1) - uStar)
  have hS_eq : ⟪lamSeq (k + 1) - lamBar, S (uSeq (k + 1) - uStar)⟫_ℝ =
      -⟪uSeq (k + 1) - uStar, gradient θ (uSeq (k + 1)) - gradient θ uStar⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, real_inner_comm _ (uSeq (k + 1) - uStar),
      real_inner_comm _ (uSeq (k + 1) - uStar)]
    linarith
  have hsc_step := (isStronglyConvexGrad_iff.mp hsc) (uSeq (k + 1)) uStar
  have hn_k := mem_normalConeAt_iff.mp (alm_normal_cone hK_conv hALM k) (S uStar) hfeas
  have hn_star := hPLM_dual (ζSeq (k + 1)) (alm_mem_K hALM k)
  have hflip : ⟪lamSeq (k + 1), S uStar - ζSeq (k + 1)⟫_ℝ =
      -⟪lamSeq (k + 1), ζSeq (k + 1) - S uStar⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  have hr_eq : r₁ = S (uSeq (k + 1) - uStar) - (ζSeq (k + 1) - S uStar) := by
    simp only [r₁, map_sub]; abel
  have hinner_le : ⟪lamSeq (k + 1) - lamBar, r₁⟫_ℝ ≤ -(c₀ * ‖uSeq (k + 1) - uStar‖ ^ 2) := by
    rw [hr_eq, inner_sub_right, hS_eq, inner_sub_left (lamSeq (k + 1)) lamBar]; linarith
  have hmul := mul_le_mul_of_nonneg_left hinner_le (show 0 ≤ 2 * β by positivity)
  have hupd : lamSeq k - lamBar = (lamSeq (k + 1) - lamBar) - β • r₁ := by
    rw [alm_residual_update hALM k]; abel
  have hnorm : ‖lamSeq k - lamBar‖ ^ 2 = ‖lamSeq (k + 1) - lamBar‖ ^ 2 -
      2 * β * ⟪lamSeq (k + 1) - lamBar, r₁⟫_ℝ + β ^ 2 * ‖r₁‖ ^ 2 := by
    rw [hupd, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hβ.le]; ring
  linarith

/-- Fejér antitonicity of `k ↦ ‖lamSeq k - lamBar‖²` and norm boundedness of `Set.range lamSeq`
along classical ALM iterates when a proper Lagrange multiplier `lamBar` exists at `uStar`. -/
theorem alm_isBounded_of_isProperLagrangeMultiplier {c₀ β : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X}
    {K : Set X} {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} {uStar : U} {lamBar : X}
    (hc₀ : 0 ≤ c₀) (hβ : 0 < β) (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ)
    (hsc : IsStronglyConvexGrad c₀ θ) (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq)
    (hfeas : S uStar ∈ K) (hPLM : IsProperLagrangeMultiplier θ S K uStar lamBar) :
    Antitone (fun k ↦ ‖lamSeq k - lamBar‖ ^ 2) ∧ Bornology.IsBounded (Set.range lamSeq) := by
  have hanti : Antitone (fun k ↦ ‖lamSeq k - lamBar‖ ^ 2) := antitone_nat_of_succ_le fun k ↦ by
    have hstep := alm_proper_multiplier_fejer_step hβ hK_conv hθ hsc hALM hfeas hPLM k
    have h1 : 0 ≤ β ^ 2 * ‖S (uSeq (k + 1)) - ζSeq (k + 1)‖ ^ 2 := by positivity
    have h2 : 0 ≤ 2 * β * c₀ * ‖uSeq (k + 1) - uStar‖ ^ 2 := by positivity
    linarith
  refine ⟨hanti, isBounded_iff_forall_norm_le.mpr ⟨‖lamSeq 0 - lamBar‖ + ‖lamBar‖, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  have hsq : ‖lamSeq k - lamBar‖ ^ 2 ≤ ‖lamSeq 0 - lamBar‖ ^ 2 := hanti (Nat.zero_le k)
  have hnorm : ‖lamSeq k - lamBar‖ ≤ ‖lamSeq 0 - lamBar‖ := by
    nlinarith [norm_nonneg (lamSeq k - lamBar), norm_nonneg (lamSeq 0 - lamBar)]
  have htri := norm_add_le (lamSeq k - lamBar) lamBar
  rw [sub_add_cancel] at htri
  linarith

/-- Existence of a proper Lagrange multiplier `lamBar` for the strongly convex model problem in
real Hilbert spaces implies weak convergence in `X` of the classical ALM multipliers `lamSeq` to a
proper Lagrange multiplier `lamLim`. -/
theorem alm_exists_weak_limit_of_isProperLagrangeMultiplier [CompleteSpace X] {c₀ β : ℝ}
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X}
    {uStar : U} {lamBar : X} (hc₀ : 0 < c₀) (hβ : 0 < β) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq)
    (huStar : IsModelGlobalMinimizer θ S K uStar)
    (hPLM : IsProperLagrangeMultiplier θ S K uStar lamBar) :
    ∃ lamLim : X, IsProperLagrangeMultiplier θ S K uStar lamLim ∧
      ∀ x : X, Tendsto (fun k ↦ ⟪lamSeq k, x⟫_ℝ) atTop (𝓝 ⟪lamLim, x⟫_ℝ) := by
  have hfeas : S uStar ∈ K := (isModelGlobalMinimizer_iff.mp huStar).1
  have hw := isWeakAsymptoticKKT_of_isALMIterateSeq hc₀ hβ hK_cl hK_conv hθ hgrad hsc hALM huStar
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (alm_isBounded_of_isProperLagrangeMultiplier hc₀.le hβ hK_conv hθ hsc hALM hfeas hPLM).2
  let g : ℕ → StrongDual ℝ X := fun k ↦ toDual ℝ X (lamSeq k)
  let w : ℕ → WeakDual ℝ X := fun k ↦ (g k).toWeakDual
  let B_weak : Set (WeakDual ℝ X) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) R
  have hcomp : IsCompact B_weak := WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) R
  have hw_mem : ∀ k : ℕ, w k ∈ B_weak := fun k ↦ by
    simp only [B_weak, w, g, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖toDual ℝ X (lamSeq k)‖ ≤ R
    exact ((toDual ℝ X).norm_map (lamSeq k)).le.trans (hR (lamSeq k) ⟨k, rfl⟩)
  have hcluster : ∀ 𝒰 : Ultrafilter ℕ, (↑𝒰 : Filter ℕ) ≤ atTop →
      ∃ lamU : X, IsProperLagrangeMultiplier θ S K uStar lamU ∧
        ∀ x : X, Tendsto (fun k ↦ ⟪lamSeq k, x⟫_ℝ) (↑𝒰) (𝓝 ⟪lamU, x⟫_ℝ) := fun 𝒰 h𝒰 ↦ by
    obtain ⟨wLim, _, hw_nhds⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hcomp (𝒰.map w)
      (Filter.mem_map.mpr (Filter.univ_mem' hw_mem))
    let lamTilde : StrongDual ℝ X := WeakDual.toStrongDual wLim
    let lamU : X := (toDual ℝ X).symm lamTilde
    have htend : ∀ x : X, Tendsto (fun k ↦ ⟪lamSeq k, x⟫_ℝ) (↑𝒰) (𝓝 ⟪lamU, x⟫_ℝ) := fun x ↦ by
      have hcont := ((WeakDual.eval_continuous (𝕜 := ℝ) (E := X) x).tendsto wLim).mono_left hw_nhds
      have heval : Tendsto (fun k ↦ g k x) (↑𝒰) (𝓝 (lamTilde x)) :=
        Filter.tendsto_map'_iff.mp hcont
      simpa only [g, lamU, InnerProductSpace.toDual_apply_apply,
        InnerProductSpace.toDual_symm_apply] using heval
    exact ⟨lamU, isProperLagrangeMultiplier_of_le_wakkt_limsup hfeas hw
      fun v ζ _ t _ ↦ ereal_coe_le_limsup_of_tendsto_le h𝒰 (htend _), htend⟩
  have hdist_lim : ∀ p : X, IsProperLagrangeMultiplier θ S K uStar p →
      ∃ d : ℝ, Tendsto (fun k ↦ ‖lamSeq k - p‖ ^ 2) atTop (𝓝 d) := fun p hp ↦
    ⟨_, tendsto_atTop_ciInf (alm_isBounded_of_isProperLagrangeMultiplier
      hc₀.le hβ hK_conv hθ hsc hALM hfeas hp).1 ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩⟩
  obtain ⟨lamLim, hPLM_lim, hw₀⟩ := hcluster (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)
  refine ⟨lamLim, hPLM_lim, fun x ↦ (Filter.tendsto_iff_ultrafilter _ _ _).mpr fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨lamU, hPLM_U, hwU⟩ := hcluster 𝒰 h𝒰
  obtain ⟨d₁, hd₁⟩ := hdist_lim lamLim hPLM_lim
  obtain ⟨d₂, hd₂⟩ := hdist_lim lamU hPLM_U
  have hpol_lim : Tendsto (fun k ↦ 2 * ⟪lamSeq k, lamU - lamLim⟫_ℝ) atTop
      (𝓝 (d₁ - d₂ - ‖lamLim‖ ^ 2 + ‖lamU‖ ^ 2)) :=
    (((hd₁.sub hd₂).sub tendsto_const_nhds).add tendsto_const_nhds).congr fun k ↦ by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]; ring
  have heq₁ := tendsto_nhds_unique ((hw₀ (lamU - lamLim)).const_mul 2)
    (hpol_lim.mono_left (Ultrafilter.of_le atTop))
  have heq₂ := tendsto_nhds_unique ((hwU (lamU - lamLim)).const_mul 2) (hpol_lim.mono_left h𝒰)
  have hself : ⟪lamU - lamLim, lamU - lamLim⟫_ℝ = 0 := by rw [inner_sub_left]; linarith
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hself)) ▸ hwU x

/-- For the strongly convex model problem in real Hilbert spaces, a proper Lagrange multiplier
exists at `uStar` iff the classical ALM multipliers `lamSeq` converge weakly in `X`. -/
theorem alm_weak_tendsto_iff_exists_isProperLagrangeMultiplier [CompleteSpace X] {c₀ β : ℝ}
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} {uStar : U}
    (hc₀ : 0 < c₀) (hβ : 0 < β) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq)
    (huStar : IsModelGlobalMinimizer θ S K uStar) :
    (∃ lamBar : X, IsProperLagrangeMultiplier θ S K uStar lamBar) ↔
      ∃ lamLim : X, ∀ x : X, Tendsto (fun k ↦ ⟪lamSeq k, x⟫_ℝ) atTop (𝓝 ⟪lamLim, x⟫_ℝ) := by
  refine ⟨fun ⟨_, hPLM⟩ ↦ ?_, fun ⟨lamLim, hw⟩ ↦ ⟨lamLim,
    isProperLagrangeMultiplier_of_alm_weak_tendsto hc₀ hβ hK_cl hK_conv hθ hgrad hsc hALM huStar
      hw⟩⟩
  obtain ⟨lamLim, _, hw⟩ := alm_exists_weak_limit_of_isProperLagrangeMultiplier
    hc₀ hβ hK_cl hK_conv hθ hgrad hsc hALM huStar hPLM
  exact ⟨lamLim, hw⟩

/-- When `X` is finite-dimensional, a proper Lagrange multiplier exists at `uStar` iff the
classical ALM multipliers `lamSeq` converge in norm to a proper Lagrange multiplier in `X`. -/
theorem alm_tendsto_iff_exists_isProperLagrangeMultiplier_of_finiteDimensional
    [FiniteDimensional ℝ X] {c₀ β : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X}
    {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} {uStar : U}
    (hc₀ : 0 < c₀) (hβ : 0 < β) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hgrad : Continuous (gradient θ))
    (hsc : IsStronglyConvexGrad c₀ θ) (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq)
    (huStar : IsModelGlobalMinimizer θ S K uStar) :
    (∃ lamBar : X, IsProperLagrangeMultiplier θ S K uStar lamBar) ↔
      ∃ lamLim : X,
        IsProperLagrangeMultiplier θ S K uStar lamLim ∧ Tendsto lamSeq atTop (𝓝 lamLim) := by
  refine ⟨?_, fun ⟨lamLim, hPLM_lim, _⟩ ↦ ⟨lamLim, hPLM_lim⟩⟩
  rintro ⟨lamBar, hPLM⟩
  obtain ⟨lamLim, hPLM_lim, hweak⟩ := alm_exists_weak_limit_of_isProperLagrangeMultiplier
    hc₀ hβ hK_cl hK_conv hθ hgrad hsc hALM huStar hPLM
  refine ⟨lamLim, hPLM_lim, ?_⟩
  let b := stdOrthonormalBasis ℝ X
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ X)),
      Tendsto (fun k ↦ ∑ i ∈ s, ⟪b i, lamSeq k⟫_ℝ • b i) atTop
        (𝓝 (∑ i ∈ s, ⟪b i, lamLim⟫_ℝ • b i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hc : Tendsto (fun k ↦ ⟪b i, lamSeq k⟫_ℝ) atTop (𝓝 ⟪b i, lamLim⟫_ℝ) := by
        simpa only [real_inner_comm] using hweak (b i)
      exact (hc.smul_const (b i)).add ih
  simpa only [b.sum_repr'] using hsum Finset.univ

end BanachEssentialAndConicWAKKT

end

end Papers.arxiv_2306_03261
