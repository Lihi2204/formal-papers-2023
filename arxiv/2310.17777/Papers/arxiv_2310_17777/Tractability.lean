module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onyekachi Emenike, Fred J. Hickernell,
   Peter Kritzer, "A unified treatment of tractability for approximation problems defined on
   Hilbert spaces", arXiv:2310.17777, https://arxiv.org/abs/2310.17777v1, DOI:
   https://doi.org/10.1016/j.jco.2024.101856. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17777.Defs

import Mathlib.Analysis.PSeries

/-!
# Singular-Value Summability Characterization of Generalized Tractability

This module formalizes the singular-value tail-summability characterization of generalized
`T`-tractability for linear approximation problems between Hilbert spaces, following Subsection
2.3 of Emenike, Hickernell, and Kritzer (*A Unified Treatment of Tractability for Approximation
Problems Defined on Hilbert Spaces*).

Given a sequence of compact linear solution operators `sol d : F d →L[𝕜] G d` with infinitely many
positive singular values and a generalized tractability function `T`, we define the
tail-summability condition `Papers.arxiv_2310_17777.TractSumCond` and its upper parameter
closure `Papers.arxiv_2310_17777.tractSumClosure`, prove sufficiency
(`Papers.arxiv_2310_17777.isTractable_of_tractSumCond`) under
`Papers.arxiv_2310_17777.IsBaseTractabilityFun`, prove necessity up to scaling `τ > 1`
(`Papers.arxiv_2310_17777.tractSumCond_smul_of_isTractable`) under
`Papers.arxiv_2310_17777.IsTractabilityFun`, and deduce the equivalence of tractability
existence, parameter closures, and optimal parameter sets
(`Papers.arxiv_2310_17777.exists_isTractable_iff`,
`Papers.arxiv_2310_17777.tractableClosure_eq`,
`Papers.arxiv_2310_17777.optTractableParams_eq`).

## Main declarations

* `Papers.arxiv_2310_17777.TractSumCond`, `Papers.arxiv_2310_17777.tractSumCond_def`: the
  `d`-dependent tail-summability condition `\eqref{eq:tractiff4}` and its definitional
  equivalence.
* `Papers.arxiv_2310_17777.tractSumClosure`, `Papers.arxiv_2310_17777.tractSumClosure_def`:
  the parameter closure of `TractSumCond` and its definitional characterization.
* `Papers.arxiv_2310_17777.isTractable_of_tractSumCond`: sufficiency of `TractSumCond` for
  `IsTractable`.
* `Papers.arxiv_2310_17777.tractSumCond_smul_of_isTractable`: necessity of `TractSumCond` at `τ
  • p` for every `τ > 1` from `IsTractable sol T p`.
* `Papers.arxiv_2310_17777.exists_isTractable_iff`: equivalence between `(∃ p, IsTractable sol T
  p)` and `(∃ p, TractSumCond sol T p)`.
* `Papers.arxiv_2310_17777.tractableClosure_eq`: equality `tractableClosure sol T =
  tractSumClosure sol T`.
* `Papers.arxiv_2310_17777.optTractableParams_eq`: equality of optimal parameter sets `optParams
  (tractableClosure sol T) = optParams (tractSumClosure sol T)`.

## Source correspondence

* `Submission_231023_arxiv.tex` (`arXiv:2310.17777v1`): Subsection
  2.3 (`sec:tractability`, `thm_main_tract2`, `eq:tractiff4`, lines 431–553).

## Formalization Notes

* As noted in `Defs`, `\eqref{eq:Tlim}` in the source paper assumes divergence
  `T(\varepsilon^{-1}, d, \vp) \to \infty` for all `\vp \ge 0` (conflicting with
  `\eqref{eq:ptauassume}` at `\vp = 0`), and the necessity proof in `sec:tractability` assumes the
  threshold index `i(\varepsilon, d, \vp)` takes every integer value `i \ge i(\infty, d, \vp)`.
  Using `Papers.arxiv_2310_17777.IsBaseTractabilityFun` /
  `Papers.arxiv_2310_17777.IsTractabilityFun` (which scope divergence to strictly positive
  parameters `\forall j, 0 < p j` and assume right-continuity in `x > 0`) together with
  `Papers.arxiv_2310_17777.nat_le_mul_apply_of_rightContinuous` yields the lower bound `(i : ℝ)
  \le C * T(\lambda_{i,d}^{-1}, d, \vp)` for every `i \ge 1` without invoking `\eqref{eq:Tlim}` or
  surjectivity of `i(\varepsilon, d, \vp)`.
* In `thm_main_tract2`, the definition of `\widetilde{\mathcal{P}}_{\mathrm{trct}}` omits the
  explicit nonnegativity condition `\vp^* \ge 0` and includes the preamble assuming
  `\eqref{eq:tractiff4}` holds for some `\vp`. `Papers.arxiv_2310_17777.tractSumClosure`
  unconditionally requires `paramNonneg pStar` to match
  `Papers.arxiv_2310_17777.tractableClosure`, making `tractableClosure_eq` and
  `optTractableParams_eq` hold unconditionally (both sets are empty when no parameter is
  tractable).
-/

public section

namespace Papers.arxiv_2310_17777

section TractabilityCharacterization

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

/-- The singular-value tail-summability condition characterizing `T`-tractability of `sol` at
parameter `p`: `p` is nonnegative, and there exists `L > 0` such that the tail sums
`∑_{i ≥ ⌈L * T(0, d, p)⌉} (T(λ_{i,d}⁻¹, d, p))⁻¹` converge for every `d : ℕ+` and are uniformly
bounded in `d`. -/
def TractSumCond (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (p : Fin s → ℝ) : Prop :=
  paramNonneg p ∧
    ∃ L > (0 : ℝ),
      (∀ d : ℕ+,
        TailSummable (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹) (Nat.ceil (L * TZero T d p))) ∧
      BddAbove (Set.range fun d : ℕ+ ↦
        tailSum (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹) (Nat.ceil (L * TZero T d p)))

/-- Definitional equivalence for `TractSumCond`. -/
theorem tractSumCond_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (p : Fin s → ℝ) :
    TractSumCond sol T p ↔
      paramNonneg p ∧
        ∃ L > (0 : ℝ),
          (∀ d : ℕ+,
            TailSummable (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹)
              (Nat.ceil (L * TZero T d p))) ∧
          BddAbove (Set.range fun d : ℕ+ ↦
            tailSum (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹) (Nat.ceil (L * TZero T d p))) := by
  rw [TractSumCond]

/-- Closure of the set of parameter vectors `pStar ≥ 0` such that every `p > pStar` satisfies
the singular-value tail-summability condition `TractSumCond sol T p`. -/
def tractSumClosure (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) : Set (Fin s → ℝ) :=
  {pStar | paramNonneg pStar ∧ ∀ p, paramLt pStar p → TractSumCond sol T p}

/-- Definitional characterization of membership in `tractSumClosure`. -/
theorem tractSumClosure_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (pStar : Fin s → ℝ) :
    pStar ∈ tractSumClosure sol T ↔
      paramNonneg pStar ∧ ∀ p, paramLt pStar p → TractSumCond sol T p := by
  rw [tractSumClosure, Set.mem_ofPred_eq]

/-- Sufficiency of the singular-value tail-summability condition: if `T` is a base tractability
function, each `sol d` is compact with infinitely many positive singular values, and
`TractSumCond sol T p` holds, then `sol` is `T`-tractable with parameter `p`. -/
theorem isTractable_of_tractSumCond {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsBaseTractabilityFun T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    {p : Fin s → ℝ} (htsc : TractSumCond sol T p) :
    IsTractable sol T p := by
  rw [tractSumCond_def] at htsc
  rcases htsc with ⟨hp, L, hL, hsum, S, hS⟩
  have hp' : ∀ j, 0 ≤ p j := (paramNonneg_def _).mp hp
  have hsing_pos : ∀ d i : ℕ+, 0 < singVal sol d i :=
    fun d i ↦ (singVal_pos_iff_infinite sol d).mpr (hpos d) i
  have hS_nonneg : 0 ≤ S := by
    have htail1_nonneg :
        0 ≤ tailSum (fun i ↦ (T (singVal sol 1 i)⁻¹ 1 p)⁻¹) (Nat.ceil (L * TZero T 1 p)) := by
      refine tailSum_nonneg fun i _ ↦ ?_
      exact (inv_pos.mpr (hT.pos (inv_pos.mpr (hsing_pos 1 i)) hp')).le
    exact htail1_nonneg.trans (hS ⟨1, rfl⟩)
  have hTZero1_pos : 0 < TZero T 1 p := hT.TZero_pos 1 hp'
  let C : ℝ := L + (TZero T 1 p)⁻¹ + S
  have hC : 0 < C := by
    have hinv_pos : 0 < (TZero T 1 p)⁻¹ := inv_pos.mpr hTZero1_pos
    linarith
  refine (isTractable_def _ _ _).mpr ⟨hp, C, hC, fun ε d hε ↦ ?_⟩
  have hTZerod_pos : 0 < TZero T d p := hT.TZero_pos d hp'
  have hLT_pos : 0 < L * TZero T d p := mul_pos hL hTZerod_pos
  let N : ℕ := Nat.ceil (L * TZero T d p)
  have hN : 1 ≤ N := Nat.ceil_pos.mpr hLT_pos
  have hinfo :
      ((sol d).infoComplexity ε : ℝ) ≤
        T ε⁻¹ d p * ((N : ℝ) / T ε⁻¹ d p +
          restSum (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹) N ⊤) :=
    infoComplexity_le_of_restSum_bound hT hp (hcomp d) hε hN le_top
      (fun i _ _ ↦ hsing_pos d i) ((restSummable_top _ _).mpr (hsum d))
  have hTε_pos : 0 < T ε⁻¹ d p := hT.pos (inv_pos.mpr hε) hp'
  have hTZero_le : TZero T d p ≤ T ε⁻¹ d p := hT.TZero_le_apply (inv_pos.mpr hε) d hp'
  have hTZero1_le : TZero T 1 p ≤ T ε⁻¹ d p :=
    (hT.TZero_mono d.pos hp' fun _ ↦ le_rfl).trans hTZero_le
  have hN_lt : (N : ℝ) < L * TZero T d p + 1 := Nat.ceil_lt_add_one hLT_pos.le
  have hdiv_le : (N : ℝ) / T ε⁻¹ d p ≤ L + (TZero T 1 p)⁻¹ := by
    have h1 : (N : ℝ) / T ε⁻¹ d p ≤ (L * TZero T d p + 1) / T ε⁻¹ d p :=
      div_le_div_of_nonneg_right hN_lt.le hTε_pos.le
    have h2 : L * TZero T d p / T ε⁻¹ d p ≤ L := by
      rw [div_le_iff₀ hTε_pos]
      exact mul_le_mul_of_nonneg_left hTZero_le hL.le
    have h3 : 1 / T ε⁻¹ d p ≤ (TZero T 1 p)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hTZero1_pos hTZero1_le
    calc
      (N : ℝ) / T ε⁻¹ d p ≤ (L * TZero T d p + 1) / T ε⁻¹ d p := h1
      _ = L * TZero T d p / T ε⁻¹ d p + 1 / T ε⁻¹ d p := add_div _ _ _
      _ ≤ L + (TZero T 1 p)⁻¹ := add_le_add h2 h3
  have hrest_le : restSum (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹) N ⊤ ≤ S := by
    rw [restSum_top]
    exact hS ⟨d, rfl⟩
  have hbracket :
      (N : ℝ) / T ε⁻¹ d p + restSum (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹) N ⊤ ≤ C := by
    dsimp [C]
    linarith
  calc
    ((sol d).infoComplexity ε : ℝ)
        ≤ T ε⁻¹ d p * ((N : ℝ) / T ε⁻¹ d p +
            restSum (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹) N ⊤) := hinfo
    _ ≤ T ε⁻¹ d p * C := mul_le_mul_of_nonneg_left hbracket hTε_pos.le
    _ = C * T ε⁻¹ d p := mul_comm _ _

/-- Necessity of the singular-value tail-summability condition up to arbitrary scaling `τ > 1`:
if `T` is a tractability function, each `sol d` is compact with infinitely many positive singular
values, and `sol` is `T`-tractable with parameter `p`, then `TractSumCond sol T (τ • p)` holds
for every `τ > 1`. -/
theorem tractSumCond_smul_of_isTractable {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsTractabilityFun T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    {p : Fin s → ℝ} {τ : ℝ} (hτ : 1 < τ) (htract : IsTractable sol T p) :
    TractSumCond sol T (τ • p) := by
  rw [isTractable_def] at htract
  rcases htract with ⟨hp, C, hC, hbound⟩
  have hp' : ∀ j, 0 ≤ p j := (paramNonneg_def _).mp hp
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hτp : paramNonneg (τ • p) := paramNonneg_smul hτ_pos.le hp
  have hτp' : ∀ j, 0 ≤ (τ • p) j := (paramNonneg_def _).mp hτp
  obtain ⟨K, hK, hpow⟩ := hT.pow_le p τ hp' hτ.le
  have hsing_pos : ∀ d i : ℕ+, 0 < singVal sol d i :=
    fun d i ↦ (singVal_pos_iff_infinite sol d).mpr (hpos d) i
  let g : ℕ+ → ℝ := fun i ↦ K * C ^ τ * ((i : ℝ) ^ τ)⁻¹
  have hg_sum : Summable g := by
    have hnat : Summable fun n : ℕ ↦ ((n : ℝ) ^ τ)⁻¹ := Real.summable_nat_rpow_inv.mpr hτ
    exact (hnat.comp_injective PNat.coe_injective).mul_left (K * C ^ τ)
  have hg_tail : TailSummable g 1 := (tailSummable_one g).mpr hg_sum
  have hterm_nonneg : ∀ d i : ℕ+, 0 ≤ (T (singVal sol d i)⁻¹ d (τ • p))⁻¹ := fun d i ↦
    (inv_pos.mpr (hT.pos (inv_pos.mpr (hsing_pos d i)) hτp')).le
  have hterm_le : ∀ d i : ℕ+, (T (singVal sol d i)⁻¹ d (τ • p))⁻¹ ≤ g i := by
    intro d i
    have hlam_pos : 0 < singVal sol d i := hsing_pos d i
    have hinv_pos : 0 < (singVal sol d i)⁻¹ := inv_pos.mpr hlam_pos
    have hrc : ContinuousWithinAt (fun t ↦ T t d p)
        (Set.Ici (singVal sol d i)⁻¹) (singVal sol d i)⁻¹ :=
      hT.rightContinuous d p (singVal sol d i)⁻¹ hp' hinv_pos
    have hi_mul : (i : ℝ) ≤ C * T (singVal sol d i)⁻¹ d p :=
      nat_le_mul_apply_of_rightContinuous (hcomp d) le_rfl hlam_pos hrc
        fun ε hε _ ↦ hbound ε d hε
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast i.pos
    have hdiv_pos : 0 < (i : ℝ) / C := div_pos hi_pos hC
    have hdiv_le : (i : ℝ) / C ≤ T (singVal sol d i)⁻¹ d p :=
      (div_le_iff₀ hC).mpr (hi_mul.trans_eq (mul_comm _ _))
    have hrpow_le : ((i : ℝ) / C) ^ τ ≤ T (singVal sol d i)⁻¹ d p ^ τ :=
      Real.rpow_le_rpow hdiv_pos.le hdiv_le hτ_pos.le
    have hpow_i : ((i : ℝ) / C) ^ τ ≤ K * T (singVal sol d i)⁻¹ d (τ • p) :=
      hrpow_le.trans (hpow (singVal sol d i)⁻¹ d hinv_pos)
    have hdiv_rpow : ((i : ℝ) / C) ^ τ = (i : ℝ) ^ τ / C ^ τ :=
      Real.div_rpow hi_pos.le hC.le τ
    have hdiv_rpow_pos : 0 < (i : ℝ) ^ τ / C ^ τ := by
      rw [← hdiv_rpow]
      exact Real.rpow_pos_of_pos hdiv_pos τ
    have hinv_le : (K * T (singVal sol d i)⁻¹ d (τ • p))⁻¹ ≤ ((i : ℝ) ^ τ / C ^ τ)⁻¹ :=
      inv_anti₀ hdiv_rpow_pos (hdiv_rpow ▸ hpow_i)
    have hmul_inv :
        K * (K * T (singVal sol d i)⁻¹ d (τ • p))⁻¹ ≤ K * ((i : ℝ) ^ τ / C ^ τ)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_le hK.le
    have hlhs : K * (K * T (singVal sol d i)⁻¹ d (τ • p))⁻¹ =
        (T (singVal sol d i)⁻¹ d (τ • p))⁻¹ := by
      rw [mul_inv, mul_inv_cancel_left₀ hK.ne']
    have hrhs : K * ((i : ℝ) ^ τ / C ^ τ)⁻¹ = g i := by
      dsimp [g]
      rw [inv_div, div_eq_mul_inv]
      ring
    exact hlhs ▸ hrhs ▸ hmul_inv
  have htail1 : ∀ d : ℕ+, TailSummable (fun i ↦ (T (singVal sol d i)⁻¹ d (τ • p))⁻¹) 1 :=
    fun d ↦ tailSummable_of_nonneg_of_le (fun i _ ↦ hterm_nonneg d i)
      (fun i _ ↦ hterm_le d i) hg_tail
  have hN : ∀ d : ℕ+, 1 ≤ Nat.ceil (1 * TZero T d (τ • p)) := fun d ↦
    Nat.ceil_pos.mpr (by simpa using hT.toIsBaseTractabilityFun.TZero_pos d hτp')
  rw [tractSumCond_def]
  refine ⟨hτp, 1, zero_lt_one, fun d ↦ ?_, ⟨tailSum g 1, ?_⟩⟩
  · exact tailSummable_of_le (hN d) (fun i _ ↦ hterm_nonneg d i) (htail1 d)
  · rintro _ ⟨d, rfl⟩
    calc
      tailSum (fun i ↦ (T (singVal sol d i)⁻¹ d (τ • p))⁻¹)
          (Nat.ceil (1 * TZero T d (τ • p)))
          ≤ tailSum (fun i ↦ (T (singVal sol d i)⁻¹ d (τ • p))⁻¹) 1 :=
        tailSum_le_tailSum_of_le (hN d) (fun i _ ↦ hterm_nonneg d i) (htail1 d)
      _ ≤ tailSum g 1 := tailSum_le_of_le (fun i _ ↦ hterm_le d i) (htail1 d) hg_tail

/-- Characterization of `T`-tractability: for a tractability function `T` and compact operators
`sol d` with infinitely many positive singular values, `sol` is `T`-tractable for some parameter
vector `p` if and only if `TractSumCond sol T p` holds for some parameter vector `p`. -/
theorem exists_isTractable_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsTractabilityFun T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsTractable sol T p) ↔ (∃ p, TractSumCond sol T p) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(2 : ℝ) • p, tractSumCond_smul_of_isTractable hT hcomp hpos (by norm_num) hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, isTractable_of_tractSumCond hT.toIsBaseTractabilityFun hcomp hpos hp⟩

/-- Equality of parameter closures: under a tractability function `T` and compact operators
`sol d` with infinitely many positive singular values, `tractableClosure sol T` equals
`tractSumClosure sol T`. -/
theorem tractableClosure_eq {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsTractabilityFun T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    tractableClosure sol T = tractSumClosure sol T := by
  ext pStar
  rw [tractableClosure_def, tractSumClosure_def]
  constructor
  · rintro ⟨hpStar, hmem⟩
    refine ⟨hpStar, fun p' hlt ↦ ?_⟩
    obtain ⟨p, τ, hτ, _, hpStar_p, _, rfl⟩ := exists_paramLt_smul_eq hpStar hlt
    exact tractSumCond_smul_of_isTractable hT hcomp hpos hτ (hmem p hpStar_p)
  · rintro ⟨hpStar, hmem⟩
    refine ⟨hpStar, fun p hlt ↦ ?_⟩
    exact isTractable_of_tractSumCond hT.toIsBaseTractabilityFun hcomp hpos (hmem p hlt)

/-- Equality of optimal parameter sets: under a tractability function `T` and compact operators
`sol d` with infinitely many positive singular values, `optParams (tractableClosure sol T)`
equals `optParams (tractSumClosure sol T)`. -/
theorem optTractableParams_eq {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsTractabilityFun T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    optParams (tractableClosure sol T) = optParams (tractSumClosure sol T) := by
  rw [tractableClosure_eq hT hcomp hpos]

end TractabilityCharacterization

end Papers.arxiv_2310_17777
