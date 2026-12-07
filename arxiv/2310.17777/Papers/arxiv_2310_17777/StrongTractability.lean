module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onyekachi Emenike, Fred J. Hickernell,
   Peter Kritzer, "A unified treatment of tractability for approximation problems defined on
   Hilbert spaces", arXiv:2310.17777, https://arxiv.org/abs/2310.17777v2, DOI:
   https://doi.org/10.1016/j.jco.2024.101856. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17777.Defs

import Mathlib.Analysis.PSeries

/-!
# Strong Tractability Characterization for Linear Approximation Problems

This module formalizes the singular-value summability characterization of strong generalized
tractability for linear approximation problems between Hilbert spaces, following Subsection 2.2 of
Emenike, Hickernell, and Kritzer (*A Unified Treatment of Tractability for Approximation Problems
Defined on Hilbert Spaces*).

For a sequence of compact linear solution operators `sol d : F d →L[𝕜] G d` with infinitely many
positive singular values and a tractability function `T`, strong `T`-tractability is characterized
via the uniform tail-sum condition `Papers.arxiv_2310_17777.StrongTractSumCond` on `(T (singVal
sol d i)⁻¹ 1 p)⁻¹`.

## Main declarations

* `Papers.arxiv_2310_17777.StrongTractSumCond`,
  `Papers.arxiv_2310_17777.strongTractSumCond_def`: singular-value tail summability condition
  for strong `T`-tractability and its definitional equivalence.
* `Papers.arxiv_2310_17777.stronglyTractSumClosure`,
  `Papers.arxiv_2310_17777.stronglyTractSumClosure_def`: closure of parameter vectors satisfying
  `Papers.arxiv_2310_17777.StrongTractSumCond` at all strictly larger vectors, and its
  definitional characterization.
* `Papers.arxiv_2310_17777.isStronglyTractable_of_strongTractSumCond`: sufficiency of
  `StrongTractSumCond` for `IsStronglyTractable` under `IsBaseTractabilityFun`.
* `Papers.arxiv_2310_17777.strongTractSumCond_smul_of_isStronglyTractable`: scaled necessity
  yielding `StrongTractSumCond sol T (τ • p)` for `1 < τ` from `IsStronglyTractable sol T p` under
  `IsTractabilityFun`.
* `Papers.arxiv_2310_17777.exists_isStronglyTractable_iff`,
  `Papers.arxiv_2310_17777.stronglyTractableClosure_eq`,
  `Papers.arxiv_2310_17777.optStronglyTractableParams_eq`: equivalence of strong
  `T`-tractability existence, closure sets, and optimal parameter sets.

## Source correspondence

* `Submission_231023_arxiv.tex` (`arXiv:2310.17777v2`): Subsection
  2.2 (lines 302–428):
  - Singular-value tail-sum condition `\eqref{eq:strong_tractiff3}` and closure
    `\widetilde{\cp}_{\textup{strct}}`: `Papers.arxiv_2310_17777.StrongTractSumCond`,
    `Papers.arxiv_2310_17777.strongTractSumCond_def`,
    `Papers.arxiv_2310_17777.stronglyTractSumClosure`,
    `Papers.arxiv_2310_17777.stronglyTractSumClosure_def`.
  - Sufficiency (lines 320–361) and scaled necessity (lines 366–413):
    `Papers.arxiv_2310_17777.isStronglyTractable_of_strongTractSumCond`,
    `Papers.arxiv_2310_17777.strongTractSumCond_smul_of_isStronglyTractable`.
  - Main strong tractability equivalence `\label{thm_main_strong_tract2}` (lines 306–316 and
    optimality lines 416–425): `Papers.arxiv_2310_17777.exists_isStronglyTractable_iff`,
    `Papers.arxiv_2310_17777.stronglyTractableClosure_eq`,
    `Papers.arxiv_2310_17777.optStronglyTractableParams_eq`.

## Formalization Notes

* In the necessity proof of `\label{thm_main_strong_tract2}`, the paper argues that
  `i(\varepsilon, \vp) = \lfloor C_{\vp} T(\varepsilon^{-1}, 1, \vp) \rfloor + 1` takes every
  integer value `\ge i(\infty, \vp)` as `\varepsilon` ranges over `(0, \infty)` using
  `\eqref{eq:Tlim}`; however, `T(\cdot, 1, \vp)` need not be continuous from the left and need not
  diverge at `\vp = 0`. Using right-continuity (`IsBaseTractabilityFun.rightContinuous`) via
  `Papers.arxiv_2310_17777.nat_le_mul_apply_of_rightContinuous` yields `i \le C
  T(\lambda_{i,d}^{-1}, 1, p)` for every `i \ge 1`, establishing `StrongTractSumCond` at `\tau
  \cdot p` directly with starting index `L = 1` instead of `L = i(\infty, p) + 1 \ge 2`.
* The source statement defines `\widetilde{\cp}_{\textup{strct}}` conditionally on the existence
  of a parameter satisfying `\eqref{eq:strong_tractiff3}`; defining `stronglyTractSumClosure`
  unconditionally gives `stronglyTractableClosure_eq` even when both closures are empty.
-/

public section

namespace Papers.arxiv_2310_17777

section StrongTractability

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

/-- Singular-value tail-sum condition for strong `T`-tractability at parameter `p`: `p ≥ 0` and
there exists a starting index `L : ℕ+` such that the tail series of `(T (singVal sol d i)⁻¹ 1 p)⁻¹`
from `L` converges for every `d` and is bounded uniformly in `d`. -/
def StrongTractSumCond (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (p : Fin s → ℝ) : Prop :=
  paramNonneg p ∧ ∃ L : ℕ+,
    (∀ d : ℕ+, TailSummable (fun i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹) L) ∧
    BddAbove (Set.range fun d : ℕ+ ↦ tailSum (fun i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹) L)

/-- Definitional equivalence for `StrongTractSumCond`. -/
theorem strongTractSumCond_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (p : Fin s → ℝ) :
    StrongTractSumCond sol T p ↔
      paramNonneg p ∧ ∃ L : ℕ+,
        (∀ d : ℕ+, TailSummable (fun i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹) L) ∧
        BddAbove (Set.range fun d : ℕ+ ↦ tailSum (fun i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹) L) := by
  rw [StrongTractSumCond]

/-- Closure of the parameter vectors `pStar ≥ 0` such that every componentwise strictly larger
parameter `p` satisfies `StrongTractSumCond sol T p`. -/
def stronglyTractSumClosure (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) : Set (Fin s → ℝ) :=
  {pStar | paramNonneg pStar ∧ ∀ p, paramLt pStar p → StrongTractSumCond sol T p}

/-- Definitional characterization of membership in `stronglyTractSumClosure`. -/
theorem stronglyTractSumClosure_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (pStar : Fin s → ℝ) :
    pStar ∈ stronglyTractSumClosure sol T ↔
      paramNonneg pStar ∧ ∀ p, paramLt pStar p → StrongTractSumCond sol T p := by
  rw [stronglyTractSumClosure, Set.mem_ofPred_eq]

/-- Sufficiency of the singular-value tail-sum condition: for compact solution operators with
infinitely many positive singular values and a base tractability function `T`,
`StrongTractSumCond sol T p` implies `IsStronglyTractable sol T p`. -/
theorem isStronglyTractable_of_strongTractSumCond
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsBaseTractabilityFun T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    {p : Fin s → ℝ} (hcond : StrongTractSumCond sol T p) :
    IsStronglyTractable sol T p := by
  rw [strongTractSumCond_def] at hcond
  rcases hcond with ⟨hp, L, hsummable, hbdd⟩
  have hp' : ∀ j, 0 ≤ p j := (paramNonneg_def _).mp hp
  let f : ℕ+ → ℕ+ → ℝ := fun d i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹
  have hterm_nonneg : ∀ (d i : ℕ+), 0 ≤ f d i := by
    intro d i
    have hlam : 0 < singVal sol d i := (singVal_pos_iff_infinite sol d).mpr (hpos d) i
    exact (inv_pos.mpr (hT.pos (inv_pos.mpr hlam) hp')).le
  let S : ℝ := sSup (Set.range fun d : ℕ+ ↦ tailSum (f d) L)
  have hS_nonneg : 0 ≤ S :=
    (tailSum_nonneg fun i _ ↦ hterm_nonneg 1 i).trans (le_csSup hbdd ⟨1, rfl⟩)
  have hTZero_pos : 0 < TZero T 1 p := hT.TZero_pos 1 hp'
  have hL_pos : (0 : ℝ) < ((L : ℕ) : ℝ) := by exact_mod_cast L.pos
  let C : ℝ := ((L : ℕ) : ℝ) / TZero T 1 p + S
  have hC_pos : 0 < C := add_pos_of_pos_of_nonneg (div_pos hL_pos hTZero_pos) hS_nonneg
  rw [isStronglyTractable_def]
  refine ⟨hp, C, hC_pos, fun ε d hε ↦ ?_⟩
  have hle_d := infoComplexity_le_of_restSum_bound hT hp (hcomp d) hε
    (d' := 1) (N := (L : ℕ)) L.pos (U := ⊤) le_top
    (fun i _ _ ↦ (singVal_pos_iff_infinite sol d).mpr (hpos d) i)
    ((restSummable_top (f d) L).mpr (hsummable d))
  rw [restSum_top] at hle_d
  have hTε_pos : 0 < T ε⁻¹ 1 p := hT.pos (inv_pos.mpr hε) hp'
  have hTZero_le : TZero T 1 p ≤ T ε⁻¹ 1 p := hT.TZero_le_apply (inv_pos.mpr hε) 1 hp'
  have hdiv_le : ((L : ℕ) : ℝ) / T ε⁻¹ 1 p ≤ ((L : ℕ) : ℝ) / TZero T 1 p :=
    div_le_div_of_nonneg_left hL_pos.le hTZero_pos hTZero_le
  have htail_le : tailSum (f d) L ≤ S := le_csSup hbdd ⟨d, rfl⟩
  calc ((sol d).infoComplexity ε : ℝ)
    _ ≤ T ε⁻¹ 1 p * (((L : ℕ) : ℝ) / T ε⁻¹ 1 p + tailSum (f d) L) := hle_d
    _ ≤ T ε⁻¹ 1 p * C := mul_le_mul_of_nonneg_left (add_le_add hdiv_le htail_le) hTε_pos.le
    _ = C * T ε⁻¹ 1 p := mul_comm _ _

/-- Scaled necessity for strong `T`-tractability: for compact solution operators with infinitely
many positive singular values and a tractability function `T`, `IsStronglyTractable sol T p` implies
`StrongTractSumCond sol T (τ • p)` for every `τ > 1` (with starting index `L = 1`). -/
theorem strongTractSumCond_smul_of_isStronglyTractable
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsTractabilityFun T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    {p : Fin s → ℝ} {τ : ℝ} (hτ : 1 < τ)
    (hstrong : IsStronglyTractable sol T p) :
    StrongTractSumCond sol T (τ • p) := by
  rw [isStronglyTractable_def] at hstrong
  rcases hstrong with ⟨hp, C, hC, hbound⟩
  have hp' : ∀ j, 0 ≤ p j := (paramNonneg_def _).mp hp
  have hτ_nonneg : 0 ≤ τ := zero_le_one.trans hτ.le
  have hτp : paramNonneg (τ • p) := paramNonneg_smul hτ_nonneg hp
  have hτp' : ∀ j, 0 ≤ (τ • p) j := (paramNonneg_def _).mp hτp
  obtain ⟨K, hK, hpow⟩ := hT.pow_le p τ hp' hτ.le
  have hdom : Summable fun i : ℕ+ ↦ (K * C ^ τ) * ((i : ℝ) ^ τ)⁻¹ :=
    ((Real.summable_nat_rpow_inv.mpr hτ).comp_injective PNat.coe_injective).mul_left (K * C ^ τ)
  have hterm_nonneg : ∀ (d i : ℕ+), 0 ≤ (T (singVal sol d i)⁻¹ 1 (τ • p))⁻¹ := by
    intro d i
    have hlam : 0 < singVal sol d i := (singVal_pos_iff_infinite sol d).mpr (hpos d) i
    exact (inv_pos.mpr (hT.pos (inv_pos.mpr hlam) hτp')).le
  have hterm_le : ∀ (d i : ℕ+),
      (T (singVal sol d i)⁻¹ 1 (τ • p))⁻¹ ≤ (K * C ^ τ) * ((i : ℝ) ^ τ)⁻¹ := by
    intro d i
    have hlam : 0 < singVal sol d i := (singVal_pos_iff_infinite sol d).mpr (hpos d) i
    have hinv_pos : 0 < (singVal sol d i)⁻¹ := inv_pos.mpr hlam
    have hrc : ContinuousWithinAt (fun t ↦ T t 1 p)
        (Set.Ici (singVal sol d i)⁻¹) (singVal sol d i)⁻¹ :=
      hT.toIsBaseTractabilityFun.rightContinuous 1 p (singVal sol d i)⁻¹ hp' hinv_pos
    have hi_le : (i : ℝ) ≤ C * T (singVal sol d i)⁻¹ 1 p :=
      nat_le_mul_apply_of_rightContinuous (hcomp d) le_rfl hlam hrc
        fun ε hε _ ↦ hbound ε d hε
    have hi_div : (i : ℝ) / C ≤ T (singVal sol d i)⁻¹ 1 p := (div_le_iff₀' hC).mpr hi_le
    have hi_pow : (i : ℝ) ^ τ / C ^ τ ≤ T (singVal sol d i)⁻¹ 1 p ^ τ := by
      rw [← Real.div_rpow (Nat.cast_nonneg _) hC.le τ]
      exact Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hC.le) hi_div hτ_nonneg
    have hpow_i : (i : ℝ) ^ τ / C ^ τ ≤ K * T (singVal sol d i)⁻¹ 1 (τ • p) :=
      hi_pow.trans (hpow (singVal sol d i)⁻¹ 1 hinv_pos)
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast i.pos
    have hCpow_pos : 0 < C ^ τ := Real.rpow_pos_of_pos hC τ
    have hdiv_pos : 0 < (i : ℝ) ^ τ / C ^ τ := div_pos (Real.rpow_pos_of_pos hi_pos τ) hCpow_pos
    have hinv_le : (K * T (singVal sol d i)⁻¹ 1 (τ • p))⁻¹ ≤ ((i : ℝ) ^ τ / C ^ τ)⁻¹ :=
      inv_anti₀ hdiv_pos hpow_i
    have hmul_le := mul_le_mul_of_nonneg_left hinv_le hK.le
    calc (T (singVal sol d i)⁻¹ 1 (τ • p))⁻¹
      _ = K * (K * T (singVal sol d i)⁻¹ 1 (τ • p))⁻¹ := by
            rw [mul_inv, mul_inv_cancel_left₀ hK.ne']
      _ ≤ K * ((i : ℝ) ^ τ / C ^ τ)⁻¹ := hmul_le
      _ = (K * C ^ τ) * ((i : ℝ) ^ τ)⁻¹ := by
            rw [inv_div, div_eq_mul_inv, mul_assoc]
  have hsum_d : ∀ d : ℕ+, Summable fun i : ℕ+ ↦ (T (singVal sol d i)⁻¹ 1 (τ • p))⁻¹ :=
    fun d ↦ Summable.of_nonneg_of_le (hterm_nonneg d) (hterm_le d) hdom
  rw [strongTractSumCond_def]
  refine ⟨hτp, 1, fun d ↦ ?_, ⟨∑' i : ℕ+, (K * C ^ τ) * ((i : ℝ) ^ τ)⁻¹, ?_⟩⟩
  · simp only [PNat.val_ofNat, tailSummable_one]
    exact hsum_d d
  · rintro _ ⟨d, rfl⟩
    simp only [PNat.val_ofNat, tailSum_one]
    exact (hsum_d d).tsum_le_tsum (hterm_le d) hdom

/-- For compact linear solution operators with infinitely many positive singular values and a
tractability function `T`, there exists a strongly `T`-tractable parameter vector if and only if
there exists a parameter vector satisfying `StrongTractSumCond`. -/
theorem exists_isStronglyTractable_iff
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsTractabilityFun T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsStronglyTractable sol T p) ↔ (∃ p, StrongTractSumCond sol T p) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(2 : ℝ) • p,
      strongTractSumCond_smul_of_isStronglyTractable hT hcomp hpos one_lt_two hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, isStronglyTractable_of_strongTractSumCond hT.toIsBaseTractabilityFun hcomp hpos hp⟩

/-- For compact linear solution operators with infinitely many positive singular values and a
tractability function `T`, the closure of strongly `T`-tractable parameters coincides with the
closure of parameters satisfying `StrongTractSumCond`. -/
theorem stronglyTractableClosure_eq
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsTractabilityFun T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    stronglyTractableClosure sol T = stronglyTractSumClosure sol T := by
  ext pStar
  rw [stronglyTractableClosure_def, stronglyTractSumClosure_def]
  constructor
  · rintro ⟨hpStar, hstrong⟩
    refine ⟨hpStar, fun p' hlt ↦ ?_⟩
    obtain ⟨p, τ, hτ, -, hlt_p, -, rfl⟩ := exists_paramLt_smul_eq hpStar hlt
    exact strongTractSumCond_smul_of_isStronglyTractable hT hcomp hpos hτ (hstrong p hlt_p)
  · rintro ⟨hpStar, hcond⟩
    refine ⟨hpStar, fun p hlt ↦ ?_⟩
    exact isStronglyTractable_of_strongTractSumCond hT.toIsBaseTractabilityFun hcomp hpos
      (hcond p hlt)

/-- For compact linear solution operators with infinitely many positive singular values and a
tractability function `T`, the Pareto-optimal strong `T`-tractability parameter sets defined via
`stronglyTractableClosure` and `stronglyTractSumClosure` coincide. -/
theorem optStronglyTractableParams_eq
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsTractabilityFun T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    optParams (stronglyTractableClosure sol T) = optParams (stronglyTractSumClosure sol T) := by
  rw [stronglyTractableClosure_eq hT hcomp hpos]

end StrongTractability

end Papers.arxiv_2310_17777
