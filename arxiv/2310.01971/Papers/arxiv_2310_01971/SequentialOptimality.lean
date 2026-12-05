module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Kosuke Okabe, "A
   second-order sequential optimality condition for nonlinear second-order cone programming
   problems", arXiv:2310.01971, https://arxiv.org/abs/2310.01971, DOI:
   https://doi.org/10.1007/s10589-025-00649-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.LorentzJordan
public import Papers.arxiv_2310_01971.Problem

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sequential Optimality Conditions for Nonlinear Second-Order Cone Programs

First- and second-order sequential optimality conditions (`IsAKKT`, `IsCAKKT`, `IsAKKT2`,
`IsCAKKT2`) for `SocpProblem` over `ProperCone.euclideanLorentz (d i)` across three sections:
(1) AKKT & strict AKKT extraction, (2) CAKKT & `[AN19]` Thm. 4.2, and (3) AKKT2 & CAKKT2.

## Main declarations

In `Papers.«arxiv-2310.01971».SocpProblem`:
`IsAKKTComplementarityAt`, `IsStrictAKKTComplementarityAt`, `IsAKKTSeqAt`, `IsStrictAKKTSeqAt`,
`IsAKKT`, `IsAKKTSeqAt.exists_strictAKKTSeqAt`, `isAKKT_iff_exists_strictAKKTSeq`, `IsCAKKTSeqAt`,
`IsCAKKT`, `IsCAKKTSeqAt.exists_isAKKTSeqAt`, `IsCAKKT.isAKKT`, `akkt2Matrix`,
`dotProduct_akkt2Matrix_mulVec`, `IsSecondOrderPosSemidefSeqAt`, `IsAKKT2`, `IsCAKKT2`,
`IsAKKT2.isAKKT`, `IsCAKKT2.isCAKKT`, `isAKKT2_of_jordan_and_posSemidef`, `IsCAKKT2.isAKKT2`,
`isAKKT2_iff_exists_strict`.

## Source correspondence

Anchored to `main.tex`: Section 3 (`sec:optimality`, lines
355–376) and Section 4 (`sec:akkt2`, `def:akkt2`, lines 506–537 & 1088).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_01971

open Filter Set Matrix Optimization ProperCone
open scoped Topology BigOperators InnerProductSpace Gradient

namespace SocpProblem

private lemma exists_strictMono_nat_rec {R : ℕ → ℕ → Prop}
    (hstep : ∀ N m : ℕ, ∃ k : ℕ, N < k ∧ R m k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, R m (φ m) := by
  choose step hgt hR using hstep
  refine ⟨Nat.rec (step 0 0) (fun m prev ↦ step prev (m + 1)),
    strictMono_nat_of_lt_succ fun m ↦ hgt _ (m + 1), fun m ↦ ?_⟩
  cases m with | zero => exact hR 0 0 | succ m => exact hR _ (m + 1)

private lemma continuous_toLp_socTail {m : ℕ} :
    Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ WithLp.toLp 2 (socTail z.ofLp)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ j.succ)

private lemma toLp_socTail_smul {m : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin (m + 1))) :
    WithLp.toLp 2 (socTail (c • w).ofLp) = c • WithLp.toLp 2 (socTail w.ofLp) := by ext j; rfl

private lemma tendsto_adjoint_apply {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContDiff ℝ 2 F)
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) {uSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    {uLim : EuclideanSpace ℝ (Fin m)} (hu : Tendsto uSeq atTop (𝓝 uLim)) :
    Tendsto (fun k ↦ (fderiv ℝ F (xSeq k)).adjoint (uSeq k)) atTop
      (𝓝 ((fderiv ℝ F xStar).adjoint uLim)) := by
  have hadj := ContinuousLinearMap.adjoint.continuous.tendsto _ |>.comp
    ((hF.continuous_fderiv (by norm_num)).tendsto xStar |>.comp hx)
  have hp : Tendsto (fun k ↦ ((fderiv ℝ F (xSeq k)).adjoint, uSeq k)) atTop
      (𝓝 ((fderiv ℝ F xStar).adjoint, uLim)) := by rw [nhds_prod_eq]; exact hadj.prodMk hu
  exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp hp

/-! ### 1. First-Order AKKT and Strict AKKT Sequential Optimality -/

section AKKT
variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

section CompDefs
variable (xStar : EuclideanSpace ℝ (Fin n))
  (ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))

/-- Asymptotic AKKT complementarity along `ωSeq`. -/
def IsAKKTComplementarityAt : Prop :=
  (∀ i ∈ P.intActiveSet xStar, Tendsto (fun k ↦ ωSeq k i) atTop (𝓝 0)) ∧
  (∀ i ∈ P.bdPosActiveSet xStar, ∀ ε > 0, ∀ᶠ k in atTop, ‖ωSeq k i‖ < ε ∨
    (ωSeq k i ∈ (euclideanLorentz (d i)).boundaryPos ∧ dist (‖WithLp.toLp 2 (socTail
      (ωSeq k i).ofLp)‖⁻¹ • WithLp.toLp 2 (socTail (ωSeq k i).ofLp)) (-(‖WithLp.toLp 2
        (socTail (P.socCon i xStar).ofLp)‖⁻¹ • WithLp.toLp 2 (socTail
          (P.socCon i xStar).ofLp))) < ε))

/-- Definitional unfolding of `SocpProblem.IsAKKTComplementarityAt`. -/
theorem isAKKTComplementarityAt_def : P.IsAKKTComplementarityAt xStar ωSeq =
    ((∀ i ∈ P.intActiveSet xStar, Tendsto (fun k ↦ ωSeq k i) atTop (𝓝 0)) ∧
    (∀ i ∈ P.bdPosActiveSet xStar, ∀ ε > 0, ∀ᶠ k in atTop, ‖ωSeq k i‖ < ε ∨
      (ωSeq k i ∈ (euclideanLorentz (d i)).boundaryPos ∧ dist (‖WithLp.toLp 2 (socTail
        (ωSeq k i).ofLp)‖⁻¹ • WithLp.toLp 2 (socTail (ωSeq k i).ofLp)) (-(‖WithLp.toLp 2
          (socTail (P.socCon i xStar).ofLp)‖⁻¹ • WithLp.toLp 2 (socTail
            (P.socCon i xStar).ofLp))) < ε))) := rfl

@[simp, grind =] theorem isAKKTComplementarityAt_iff : P.IsAKKTComplementarityAt xStar ωSeq ↔
    ((∀ i ∈ P.intActiveSet xStar, Tendsto (fun k ↦ ωSeq k i) atTop (𝓝 0)) ∧
    (∀ i ∈ P.bdPosActiveSet xStar, ∀ ε > 0, ∀ᶠ k in atTop, ‖ωSeq k i‖ < ε ∨
      (ωSeq k i ∈ (euclideanLorentz (d i)).boundaryPos ∧ dist (‖WithLp.toLp 2 (socTail
        (ωSeq k i).ofLp)‖⁻¹ • WithLp.toLp 2 (socTail (ωSeq k i).ofLp)) (-(‖WithLp.toLp 2
          (socTail (P.socCon i xStar).ofLp)‖⁻¹ • WithLp.toLp 2 (socTail
            (P.socCon i xStar).ofLp))) < ε))) := Iff.rfl

/-- Strict subsequence-level AKKT complementarity along `ωSeq`. -/
def IsStrictAKKTComplementarityAt : Prop :=
  (∀ i ∈ P.intActiveSet xStar, Tendsto (fun k ↦ ωSeq k i) atTop (𝓝 0)) ∧
  (∀ i ∈ P.bdPosActiveSet xStar, Tendsto (fun k ↦ ωSeq k i) atTop (𝓝 0) ∨
    ((∀ᶠ k in atTop, ωSeq k i ∈ (euclideanLorentz (d i)).boundaryPos) ∧ Tendsto (fun k ↦
      ‖WithLp.toLp 2 (socTail (ωSeq k i).ofLp)‖⁻¹ • WithLp.toLp 2 (socTail (ωSeq k i).ofLp))
      atTop (𝓝 (-(‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖⁻¹ • WithLp.toLp 2
        (socTail (P.socCon i xStar).ofLp))))))

/-- Definitional unfolding of `SocpProblem.IsStrictAKKTComplementarityAt`. -/
theorem isStrictAKKTComplementarityAt_def : P.IsStrictAKKTComplementarityAt xStar ωSeq =
    ((∀ i ∈ P.intActiveSet xStar, Tendsto (fun k ↦ ωSeq k i) atTop (𝓝 0)) ∧
    (∀ i ∈ P.bdPosActiveSet xStar, Tendsto (fun k ↦ ωSeq k i) atTop (𝓝 0) ∨
      ((∀ᶠ k in atTop, ωSeq k i ∈ (euclideanLorentz (d i)).boundaryPos) ∧ Tendsto (fun k ↦
        ‖WithLp.toLp 2 (socTail (ωSeq k i).ofLp)‖⁻¹ • WithLp.toLp 2 (socTail (ωSeq k i).ofLp))
        atTop (𝓝 (-(‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖⁻¹ • WithLp.toLp 2
          (socTail (P.socCon i xStar).ofLp))))))) := rfl

@[simp, grind =] theorem isStrictAKKTComplementarityAt_iff :
    P.IsStrictAKKTComplementarityAt xStar ωSeq ↔ ((∀ i ∈ P.intActiveSet xStar,
      Tendsto (fun k ↦ ωSeq k i) atTop (𝓝 0)) ∧ (∀ i ∈ P.bdPosActiveSet xStar,
      Tendsto (fun k ↦ ωSeq k i) atTop (𝓝 0) ∨ ((∀ᶠ k in atTop, ωSeq k i ∈
        (euclideanLorentz (d i)).boundaryPos) ∧ Tendsto (fun k ↦ ‖WithLp.toLp 2 (socTail
          (ωSeq k i).ofLp)‖⁻¹ • WithLp.toLp 2 (socTail (ωSeq k i).ofLp)) atTop
        (𝓝 (-(‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖⁻¹ • WithLp.toLp 2
          (socTail (P.socCon i xStar).ofLp))))))) := Iff.rfl

end CompDefs

section SeqDefs
variable (xStar : EuclideanSpace ℝ (Fin n)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
  (μSeq : ℕ → EuclideanSpace ℝ (Fin p))
  (ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))

/-- Approximate KKT (AKKT) primal–dual sequence at `xStar`. -/
def IsAKKTSeqAt : Prop := Tendsto xSeq atTop (𝓝 xStar) ∧
  (∀ k i, ωSeq k i ∈ euclideanLorentz (d i)) ∧
  Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0) ∧
  P.IsAKKTComplementarityAt xStar ωSeq

/-- Definitional unfolding of `SocpProblem.IsAKKTSeqAt`. -/
theorem isAKKTSeqAt_def : P.IsAKKTSeqAt xStar xSeq μSeq ωSeq = (Tendsto xSeq atTop (𝓝 xStar) ∧
    (∀ k i, ωSeq k i ∈ euclideanLorentz (d i)) ∧ Tendsto (fun k ↦
      P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0) ∧
    P.IsAKKTComplementarityAt xStar ωSeq) := rfl

@[simp, grind =] theorem isAKKTSeqAt_iff : P.IsAKKTSeqAt xStar xSeq μSeq ωSeq ↔
    (Tendsto xSeq atTop (𝓝 xStar) ∧ (∀ k i, ωSeq k i ∈ euclideanLorentz (d i)) ∧
    Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0) ∧
    P.IsAKKTComplementarityAt xStar ωSeq) := Iff.rfl

/-- Strict AKKT primal–dual sequence at `xStar`. -/
def IsStrictAKKTSeqAt : Prop := Tendsto xSeq atTop (𝓝 xStar) ∧
  (∀ k i, ωSeq k i ∈ euclideanLorentz (d i)) ∧
  Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0) ∧
  P.IsStrictAKKTComplementarityAt xStar ωSeq

/-- Definitional unfolding of `SocpProblem.IsStrictAKKTSeqAt`. -/
theorem isStrictAKKTSeqAt_def : P.IsStrictAKKTSeqAt xStar xSeq μSeq ωSeq =
    (Tendsto xSeq atTop (𝓝 xStar) ∧ (∀ k i, ωSeq k i ∈ euclideanLorentz (d i)) ∧
    Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0) ∧
    P.IsStrictAKKTComplementarityAt xStar ωSeq) := rfl

@[simp, grind =] theorem isStrictAKKTSeqAt_iff : P.IsStrictAKKTSeqAt xStar xSeq μSeq ωSeq ↔
    (Tendsto xSeq atTop (𝓝 xStar) ∧ (∀ k i, ωSeq k i ∈ euclideanLorentz (d i)) ∧
    Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0) ∧
    P.IsStrictAKKTComplementarityAt xStar ωSeq) := Iff.rfl

end SeqDefs

/-- Approximate KKT (AKKT) condition at `xStar`. -/
def IsAKKT (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq, P.IsAKKTSeqAt xStar xSeq μSeq ωSeq

/-- Definitional unfolding of `SocpProblem.IsAKKT`. -/
theorem isAKKT_def (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsAKKT xStar = (P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq, P.IsAKKTSeqAt xStar xSeq μSeq ωSeq) :=
  rfl

@[simp, grind =] theorem isAKKT_iff (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsAKKT xStar ↔ P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq, P.IsAKKTSeqAt xStar xSeq μSeq ωSeq :=
  Iff.rfl

variable {P}

/-- Every strict AKKT complementarity sequence satisfies asymptotic AKKT complementarity. -/
theorem IsStrictAKKTComplementarityAt.isAKKTComplementarityAt {xStar : EuclideanSpace ℝ (Fin n)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (h : P.IsStrictAKKTComplementarityAt xStar ωSeq) : P.IsAKKTComplementarityAt xStar ωSeq :=
  ⟨h.1, fun i hi ε hε ↦ (h.2 i hi).elim
    (fun h0 ↦ (h0.eventually (Metric.ball_mem_nhds 0 hε)).mono fun _ hk ↦
      Or.inl (by simpa [Metric.mem_ball, dist_zero_right] using hk))
    (fun ⟨hbd, hdir⟩ ↦ (hbd.and (hdir.eventually (Metric.ball_mem_nhds _ hε))).mono fun _ ⟨h1, h2⟩ ↦
      Or.inr ⟨h1, by simpa [Metric.mem_ball] using h2⟩)⟩

/-- Every strict AKKT sequence is an AKKT sequence. -/
theorem IsStrictAKKTSeqAt.isAKKTSeqAt {xStar : EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (h : P.IsStrictAKKTSeqAt xStar xSeq μSeq ωSeq) : P.IsAKKTSeqAt xStar xSeq μSeq ωSeq :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.isAKKTComplementarityAt⟩

private lemma IsStrictAKKTSeqAt.comp_strictMono {xStar : EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (h : P.IsStrictAKKTSeqAt xStar xSeq μSeq ωSeq) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    P.IsStrictAKKTSeqAt xStar (xSeq ∘ φ) (μSeq ∘ φ) (ωSeq ∘ φ) :=
  ⟨h.1.comp hφ.tendsto_atTop, fun k i ↦ h.2.1 (φ k) i, h.2.2.1.comp hφ.tendsto_atTop,
    fun i hi ↦ (h.2.2.2.1 i hi).comp hφ.tendsto_atTop, fun i hi ↦ (h.2.2.2.2 i hi).elim
      (fun h0 ↦ Or.inl (h0.comp hφ.tendsto_atTop))
      (fun ⟨hbd, hdir⟩ ↦ Or.inr ⟨hφ.tendsto_atTop.eventually hbd, hdir.comp hφ.tendsto_atTop⟩)⟩

end AKKT

private lemma exists_subseq_strict_dichotomy {E F : Type*} [NormedAddCommGroup E] [MetricSpace F]
    (u : ℕ → E) (Q : E → Prop) (dir : E → F) (target : F)
    (h : ∀ ε > 0, ∀ᶠ k in atTop, ‖u k‖ < ε ∨ (Q (u k) ∧ dist (dir (u k)) target < ε)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (Tendsto (u ∘ ψ) atTop (𝓝 0) ∨
      ((∀ᶠ k in atTop, Q (u (ψ k))) ∧ Tendsto (fun k ↦ dir (u (ψ k))) atTop (𝓝 target))) := by
  by_cases hfreq : ∀ m : ℕ, ∃ᶠ k in atTop, ‖u k‖ < ((m : ℝ) + 1)⁻¹
  · obtain ⟨ψ, hψ, hn⟩ := exists_strictMono_nat_rec (R := fun m k ↦ ‖u k‖ < ((m : ℝ) + 1)⁻¹)
      fun N m ↦ by obtain ⟨k, h1, h2⟩ := (frequently_atTop.mp (hfreq m)) (N + 1); exact ⟨k, h1, h2⟩
    exact ⟨ψ, hψ, Or.inl (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦
      norm_nonneg _) (fun m ↦ (hn m).le) (by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))⟩
  · push Not at hfreq; obtain ⟨m, hm⟩ := hfreq
    have hnot : ∀ᶠ k in atTop, ¬ (‖u k‖ < ((m : ℝ) + 1)⁻¹) := hm.mono fun _ hk ↦ not_lt.mpr hk
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    refine ⟨id, strictMono_id, Or.inr ⟨(h _ hm_pos).and hnot |>.mono fun _ ⟨h1, h2⟩ ↦
      (h1.resolve_left h2).1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((h (min ε ((m : ℝ) + 1)⁻¹) (lt_min hε hm_pos)).and hnot)
    exact ⟨N, fun k hk ↦ ((hN k hk).1.resolve_left fun hlt ↦
      (hN k hk).2 (hlt.trans_le (min_le_right _ _))).2.trans_le (min_le_left _ _)⟩

section AKKTExtract
variable {n p r : ℕ} {d : Fin r → ℕ}

/-- **Strict subsequence extraction for AKKT**: every AKKT sequence admits a subsequence
(`StrictMono φ`) satisfying strict AKKT complementarity (`IsStrictAKKTSeqAt`). -/
theorem IsAKKTSeqAt.exists_strictAKKTSeqAt {P : SocpProblem n p r d}
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (h : P.IsAKKTSeqAt xStar xSeq μSeq ωSeq) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ P.IsStrictAKKTSeqAt xStar (xSeq ∘ φ) (μSeq ∘ φ) (ωSeq ∘ φ) := by
  classical
  obtain ⟨hx, hω, hgrad, hcomp⟩ := h
  have hind : ∀ S : Finset (Fin r), (∀ i ∈ S, i ∈ P.bdPosActiveSet xStar) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ S, Tendsto (fun k ↦ ωSeq (φ k) i) atTop (𝓝 0) ∨
        ((∀ᶠ k in atTop, ωSeq (φ k) i ∈ (euclideanLorentz (d i)).boundaryPos) ∧ Tendsto (fun k ↦
          ‖WithLp.toLp 2 (socTail (ωSeq (φ k) i).ofLp)‖⁻¹ •
            WithLp.toLp 2 (socTail (ωSeq (φ k) i).ofLp)) atTop (𝓝 (-(‖WithLp.toLp 2
            (socTail (P.socCon i xStar).ofLp)‖⁻¹ • WithLp.toLp 2
              (socTail (P.socCon i xStar).ofLp))))) := by
    intro S; induction S using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨id, strictMono_id, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
    | @insert i S _ ih =>
        intro hS; obtain ⟨φ, hφm, hφ⟩ := ih (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
        obtain ⟨ψ, hψm, hψ⟩ := exists_subseq_strict_dichotomy (fun k ↦ ωSeq (φ k) i)
          (· ∈ (euclideanLorentz (d i)).boundaryPos) (fun w ↦ ‖WithLp.toLp 2 (socTail w.ofLp)‖⁻¹ •
            WithLp.toLp 2 (socTail w.ofLp)) (-(‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖⁻¹
            • WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)))
          (fun ε hε ↦ hφm.tendsto_atTop.eventually
            (hcomp.2 i (hS i (Finset.mem_insert_self i S)) ε hε))
        refine ⟨φ ∘ ψ, hφm.comp hψm, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact hψ
        · rcases hφ j hjS with h0 | ⟨hbd, hdir⟩
          · exact Or.inl (h0.comp hψm.tendsto_atTop)
          · exact Or.inr ⟨hψm.tendsto_atTop.eventually hbd, hdir.comp hψm.tendsto_atTop⟩
  obtain ⟨φ, hφm, hφ⟩ := hind (Finset.univ.filter (· ∈ P.bdPosActiveSet xStar))
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  exact ⟨φ, hφm, hx.comp hφm.tendsto_atTop, fun k i ↦ hω (φ k) i, hgrad.comp hφm.tendsto_atTop,
    fun i hi ↦ (hcomp.1 i hi).comp hφm.tendsto_atTop,
    fun i hi ↦ hφ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

/-- Equivalence between `IsAKKT` and existence of a feasible point admitting a strict AKKT
sequence. -/
theorem isAKKT_iff_exists_strictAKKTSeq {P : SocpProblem n p r d}
    {xStar : EuclideanSpace ℝ (Fin n)} : P.IsAKKT xStar ↔
      P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq, P.IsStrictAKKTSeqAt xStar xSeq μSeq ωSeq :=
  and_congr_right fun _ ↦ ⟨fun ⟨_, _, _, h⟩ ↦ let ⟨_, _, hφ⟩ := h.exists_strictAKKTSeqAt
    ⟨_, _, _, hφ⟩, fun ⟨_, _, _, h⟩ ↦ ⟨_, _, _, h.isAKKTSeqAt⟩⟩

end AKKTExtract

/-! ### 2. Complementary AKKT (CAKKT) and `[AN19]` Implication -/

section CAKKTDefs
variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d) (xStar : EuclideanSpace ℝ (Fin n))

section Seq
variable (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (μSeq : ℕ → EuclideanSpace ℝ (Fin p))
  (ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))

/-- Complementary Approximate KKT (CAKKT) primal–dual sequence at `xStar`. -/
def IsCAKKTSeqAt : Prop := Tendsto xSeq atTop (𝓝 xStar) ∧
  (∀ k i, ωSeq k i ∈ euclideanLorentz (d i)) ∧
  Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0) ∧
  (∀ i : Fin r,
    Tendsto (fun k ↦ socJordanMul (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp) atTop (𝓝 0)) ∧
  (∀ j : Fin p, Tendsto (fun k ↦ P.eqCon (xSeq k) j * μSeq k j) atTop (𝓝 0))

/-- Definitional unfolding of `SocpProblem.IsCAKKTSeqAt`. -/
theorem isCAKKTSeqAt_def : P.IsCAKKTSeqAt xStar xSeq μSeq ωSeq =
    (Tendsto xSeq atTop (𝓝 xStar) ∧ (∀ k i, ωSeq k i ∈ euclideanLorentz (d i)) ∧
    Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0) ∧
    (∀ i : Fin r, Tendsto (fun k ↦ socJordanMul (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp)
      atTop (𝓝 0)) ∧
    (∀ j : Fin p, Tendsto (fun k ↦ P.eqCon (xSeq k) j * μSeq k j) atTop (𝓝 0))) := rfl

@[simp, grind =] theorem isCAKKTSeqAt_iff : P.IsCAKKTSeqAt xStar xSeq μSeq ωSeq ↔
    (Tendsto xSeq atTop (𝓝 xStar) ∧ (∀ k i, ωSeq k i ∈ euclideanLorentz (d i)) ∧
    Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0) ∧
    (∀ i : Fin r, Tendsto (fun k ↦ socJordanMul (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp)
      atTop (𝓝 0)) ∧
    (∀ j : Fin p, Tendsto (fun k ↦ P.eqCon (xSeq k) j * μSeq k j) atTop (𝓝 0))) := Iff.rfl

end Seq

/-- Complementary Approximate KKT (CAKKT) condition at `xStar`. -/
def IsCAKKT : Prop := P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq, P.IsCAKKTSeqAt xStar xSeq μSeq ωSeq

/-- Definitional unfolding of `SocpProblem.IsCAKKT`. -/
theorem isCAKKT_def : P.IsCAKKT xStar =
    (P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq, P.IsCAKKTSeqAt xStar xSeq μSeq ωSeq) := rfl

@[simp, grind =] theorem isCAKKT_iff : P.IsCAKKT xStar ↔
    P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq, P.IsCAKKTSeqAt xStar xSeq μSeq ωSeq := Iff.rfl

end CAKKTDefs

section CAKKTProofs
variable {n p r : ℕ} {d : Fin r → ℕ}

private lemma inner_toLp_socTail_eq {m : ℕ} (a b : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪WithLp.toLp 2 (socTail a.ofLp), WithLp.toLp 2 (socTail b.ofLp)⟫_ℝ =
      socTail a.ofLp ⬝ᵥ socTail b.ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma toLp_socTail_socJordanMul {m : ℕ} (g ω : EuclideanSpace ℝ (Fin (m + 1))) :
    WithLp.toLp 2 (socTail (socJordanMul g.ofLp ω.ofLp)) =
      g 0 • WithLp.toLp 2 (socTail ω.ofLp) + ω 0 • WithLp.toLp 2 (socTail g.ofLp) := by
  ext j; simp [socTail_apply, socJordanMul_succ]

private lemma socJordanMul_gap_le {m : ℕ} {g ω : EuclideanSpace ℝ (Fin (m + 1))}
    (hg0 : 0 ≤ g 0) (hω : ω ∈ euclideanLorentz m) :
    ‖WithLp.toLp 2 (socTail g.ofLp)‖ * (ω 0 - ‖WithLp.toLp 2 (socTail ω.ofLp)‖) ≤
      max |(socJordanMul g.ofLp ω.ofLp) 0|
        ‖WithLp.toLp 2 (socTail (socJordanMul g.ofLp ω.ofLp))‖ := by
  set gB := WithLp.toLp 2 (socTail g.ofLp); set ωB := WithLp.toLp 2 (socTail ω.ofLp)
  have hω0 := (norm_nonneg _).trans (mem_euclideanLorentz_iff.mp hω)
  by_cases hle : ‖gB‖ ≤ g 0
  · have hcs := (abs_le.mp (abs_real_inner_le_norm gB ωB)).1
    have hhead : (socJordanMul g.ofLp ω.ofLp) 0 = g 0 * ω 0 + ⟪gB, ωB⟫_ℝ := by
      rw [socJordanMul_zero, dotProduct_eq_head_add_socTail, inner_toLp_socTail_eq]
    have hmul := mul_le_mul_of_nonneg_right hle hω0
    exact (show ‖gB‖ * (ω 0 - ‖ωB‖) ≤ (socJordanMul g.ofLp ω.ofLp) 0 by linarith).trans
      ((le_abs_self _).trans (le_max_left _ _))
  · have hmul := mul_le_mul_of_nonneg_right (not_le.mp hle).le (norm_nonneg ωB)
    have htri : ‖ω 0 • gB‖ ≤ ‖g 0 • ωB + ω 0 • gB‖ + ‖-(g 0 • ωB)‖ := by
      simpa [add_sub_cancel_left] using norm_add_le (g 0 • ωB + ω 0 • gB) (-(g 0 • ωB))
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hω0, Real.norm_of_nonneg hg0,
      ← toLp_socTail_socJordanMul g ω] at htri
    exact (show ‖gB‖ * (ω 0 - ‖ωB‖) ≤
      ‖WithLp.toLp 2 (socTail (socJordanMul g.ofLp ω.ofLp))‖ by linarith).trans (le_max_right _ _)

private noncomputable def bdPosProj {m : ℕ} (w : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons ‖WithLp.toLp 2 (socTail w.ofLp)‖ (socTail w.ofLp))

private lemma norm_bdPosProj_sub {m : ℕ} {w : EuclideanSpace ℝ (Fin (m + 1))}
    (hw : w ∈ euclideanLorentz m) : ‖bdPosProj w - w‖ = w 0 - ‖WithLp.toLp 2 (socTail w.ofLp)‖ := by
  have hsq : ‖bdPosProj w - w‖ ^ 2 = (w 0 - ‖WithLp.toLp 2 (socTail w.ofLp)‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun j _ ↦ by change ‖w j.succ - w j.succ‖ ^ 2 = 0; simp, add_zero]
    change ‖‖WithLp.toLp 2 (socTail w.ofLp)‖ - w 0‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs]; ring
  simpa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (sub_nonneg.mpr (mem_euclideanLorentz_iff.mp hw))] using congrArg Real.sqrt hsq

private noncomputable def bdPosModMultiplier (P : SocpProblem n p r d)
    (xStar : EuclideanSpace ℝ (Fin n)) (ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    [DecidablePred (· ∈ P.bdPosActiveSet xStar)] :
    ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)) :=
  fun k i ↦ if i ∈ P.bdPosActiveSet xStar then bdPosProj (ωSeq k i) else ωSeq k i

private lemma tendsto_socJordanMul_tail_norm {m : ℕ}
    {gSeq ωSeq : ℕ → EuclideanSpace ℝ (Fin (m + 1))}
    (hj : Tendsto (fun k ↦ socJordanMul (gSeq k).ofLp (ωSeq k).ofLp) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖WithLp.toLp 2 (socTail (socJordanMul (gSeq k).ofLp (ωSeq k).ofLp))‖)
      atTop (𝓝 0) := by
  have hsub : Continuous (fun z : Fin (m + 1) → ℝ ↦ ‖WithLp.toLp 2 (socTail z)‖) :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun (j : Fin m) ↦
      continuous_apply j.succ))
  rw [show (0 : ℝ) = ‖WithLp.toLp 2 (socTail (0 : Fin (m + 1) → ℝ))‖ by simp [socTail_zero]]
  exact (hsub.tendsto 0).comp hj

private lemma tendsto_bdPos_gap_zero {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) (hω : ∀ k i, ωSeq k i ∈ euclideanLorentz (d i))
    (hjordan : ∀ i : Fin r,
      Tendsto (fun k ↦ socJordanMul (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp) atTop (𝓝 0))
    {i : Fin r} (hiB : i ∈ P.bdPosActiveSet xStar) :
    Tendsto (fun k ↦ ωSeq k i 0 - ‖WithLp.toLp 2 (socTail (ωSeq k i).ofLp)‖) atTop (𝓝 0) := by
  have hpos := P.eventually_pos_of_mem_bdPosActiveSet hx (P.mem_bdPosActiveSet_iff.mp hiB)
    (hP.continuous_socCon i).continuousAt
  have hr_pos := (P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hiB).2.2.1
  have hr_lim := (continuous_norm.comp continuous_toLp_socTail).tendsto _ |>.comp
    ((hP.continuous_socCon i).continuousAt.tendsto.comp hx)
  have hj0 : Tendsto (fun k ↦ |(socJordanMul (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp) 0|)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_abs.comp (continuous_apply 0)).tendsto 0).comp (hjordan i)
  have ht := (hj0.max (tendsto_socJordanMul_tail_norm (hjordan i))).div hr_lim hr_pos.ne'
  rw [max_self, zero_div] at ht
  exact squeeze_zero' (Eventually.of_forall fun k ↦ sub_nonneg.mpr
    (mem_euclideanLorentz_iff.mp (hω k i))) (hpos.mono fun _ ⟨hg0, hgr⟩ ↦
      (le_div_iff₀' hgr).mpr (socJordanMul_gap_le hg0.le (hω _ i))) ht

private lemma tendsto_int_omega_zero_of_jordan {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) (hω : ∀ k i, ωSeq k i ∈ euclideanLorentz (d i)) {i : Fin r}
    (hjordan : Tendsto (fun k ↦ socJordanMul (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp)
      atTop (𝓝 0)) (hiI : i ∈ P.intActiveSet xStar) : Tendsto (fun k ↦ ωSeq k i) atTop (𝓝 0) := by
  rw [P.mem_intActiveSet_iff, mem_interior_euclideanLorentz_iff] at hiI
  let δ : ℝ := (P.socCon i xStar 0 - ‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hiI)
  have hev : ∀ᶠ k in atTop,
      δ ≤ P.socCon i (xSeq k) 0 - ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)‖ :=
    (((((PiLp.continuous_apply 2 _ 0).comp (hP.continuous_socCon i)).sub (continuous_norm.comp
      (continuous_toLp_socTail.comp (hP.continuous_socCon i)))).tendsto xStar |>.comp hx).eventually
      (Ioi_mem_nhds (by dsimp [δ]; linarith))).mono fun _ hk ↦ hk.le
  have hω0 : Tendsto (fun k ↦ ωSeq k i 0) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ (norm_nonneg _).trans
      (mem_euclideanLorentz_iff.mp (hω k i))) (hev.mono fun k hk ↦ ?_)
      (by simpa using (((continuous_apply 0).tendsto 0).comp hjordan).div_const δ)
    have hωk := mem_euclideanLorentz_iff.mp (hω k i)
    have hcs := (abs_le.mp (abs_real_inner_le_norm (WithLp.toLp 2 (socTail
      (P.socCon i (xSeq k)).ofLp)) (WithLp.toLp 2 (socTail (ωSeq k i).ofLp)))).1
    rw [inner_toLp_socTail_eq] at hcs
    have h1 := mul_le_mul_of_nonneg_right hk ((norm_nonneg _).trans hωk)
    have h2 := mul_le_mul_of_nonneg_left hωk
      (norm_nonneg (WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)))
    rw [dotProduct_eq_head_add_socTail]; exact (le_div_iff₀ hδ).mpr (by linarith)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using (tendsto_const_nhds (x := √2)).mul hω0))
  have hωk := mem_euclideanLorentz_iff.mp (hω k i)
  have hts := pow_le_pow_left₀ (norm_nonneg _) hωk 2
  rw [PiLp.norm_sq_eq_of_L2 (x := WithLp.toLp 2 (socTail (ωSeq k i).ofLp))] at hts
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    ((norm_nonneg _).trans hωk))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt zero_le_two]
  have hs : ∑ j : Fin (d i), ‖(ωSeq k i).ofLp j.succ‖ ^ 2 ≤ (ωSeq k i 0) ^ 2 := by
    simpa [socTail_apply] using hts
  linarith

private lemma norm_unit_tail_add_le {m : ℕ} (g₀ ω₀ : ℝ) (gBar ωBar : EuclideanSpace ℝ (Fin m))
    (hω_pos : 0 < ‖ωBar‖) : ‖‖gBar‖ • (‖ωBar‖⁻¹ • ωBar) + gBar‖ ≤
      |‖gBar‖ - g₀| + |ω₀ - ‖ωBar‖| / ‖ωBar‖ * ‖gBar‖ + ‖g₀ • ωBar + ω₀ • gBar‖ / ‖ωBar‖ := by
  set uω := ‖ωBar‖⁻¹ • ωBar
  have huω : ‖uω‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hω_pos.ne']
  have hid : ‖gBar‖ • uω + gBar =
      (‖gBar‖ - g₀) • uω + (1 - ω₀ / ‖ωBar‖) • gBar + ‖ωBar‖⁻¹ • (g₀ • ωBar + ω₀ • gBar) := by
    ext j; simp only [uω, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hω_pos.ne']; ring
  have h1 := norm_add_le ((‖gBar‖ - g₀) • uω + (1 - ω₀ / ‖ωBar‖) • gBar)
    (‖ωBar‖⁻¹ • (g₀ • ωBar + ω₀ • gBar))
  rw [← hid] at h1
  have htri := h1.trans (add_le_add (norm_add_le ((‖gBar‖ - g₀) • uω)
    ((1 - ω₀ / ‖ωBar‖) • gBar)) le_rfl)
  rw [norm_smul, huω, mul_one, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
    show 1 - ω₀ / ‖ωBar‖ = -(ω₀ - ‖ωBar‖) / ‖ωBar‖ by field_simp [hω_pos.ne']; ring,
    abs_div, abs_neg, abs_of_pos hω_pos, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div] at htri
  exact htri

private lemma bdPos_akkt_compl_of_jordan {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))} {i : Fin r}
    (hx : Tendsto xSeq atTop (𝓝 xStar))
    (hjordan : Tendsto (fun k ↦ socJordanMul (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp)
      atTop (𝓝 0))
    (hgap : Tendsto (fun k ↦ ωSeq k i 0 - ‖WithLp.toLp 2 (socTail (ωSeq k i).ofLp)‖)
      atTop (𝓝 0)) (hiB : i ∈ P.bdPosActiveSet xStar) :
    ∀ ε > 0, ∀ᶠ k in atTop, ‖bdPosProj (ωSeq k i)‖ < ε ∨
      (bdPosProj (ωSeq k i) ∈ (euclideanLorentz (d i)).boundaryPos ∧
        dist (‖WithLp.toLp 2 (socTail (bdPosProj (ωSeq k i)).ofLp)‖⁻¹ •
            WithLp.toLp 2 (socTail (bdPosProj (ωSeq k i)).ofLp))
          (-(‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖⁻¹ •
            WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp))) < ε) := by
  intro ε hε; have hg_lim := (hP.continuous_socCon i).continuousAt.tendsto.comp hx
  obtain ⟨_, _, hr_pos, hr_eq⟩ := P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hiB
  set gBStar := WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp); set rStar := ‖gBStar‖
  have hr_lim := (continuous_norm.comp continuous_toLp_socTail).tendsto _ |>.comp hg_lim
  have ha_lim : Tendsto (fun k ↦ |‖WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)‖ -
      P.socCon i (xSeq k) 0|) atTop (𝓝 0) := by
    simpa [rStar, gBStar, hr_eq] using (hr_lim.sub (((PiLp.continuous_apply 2 _ 0).comp
      (hP.continuous_socCon i)).tendsto _ |>.comp hx)).abs
  have hdir_lim := (hr_lim.inv₀ hr_pos.ne').smul (continuous_toLp_socTail.tendsto _ |>.comp hg_lim)
  have hbc_lim : Tendsto (fun k ↦ (√2 / ε) * (|ωSeq k i 0 - ‖WithLp.toLp 2 (socTail
        (ωSeq k i).ofLp)‖| * (2 * rStar) + ‖WithLp.toLp 2 (socTail (socJordanMul
        (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp))‖)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((hgap.abs.mul tendsto_const_nhds).add (tendsto_socJordanMul_tail_norm hjordan))
  filter_upwards [hr_lim.eventually (Ioo_mem_nhds (half_lt_self hr_pos) (lt_two_mul_self hr_pos)),
    ha_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < rStar * ε / 8)),
    hbc_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < rStar * ε / 8)),
    hdir_lim.eventually (Metric.ball_mem_nhds (rStar⁻¹ • gBStar) (half_pos hε))]
    with k hnk ha hbc hdir
  by_cases hlt : ‖bdPosProj (ωSeq k i)‖ < ε
  · exact Or.inl hlt
  · have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
    have hnorm_bd : ‖bdPosProj (ωSeq k i)‖ = √2 * ‖WithLp.toLp 2 (socTail (ωSeq k i).ofLp)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, show (∑ j : Fin (d i),
        ‖bdPosProj (ωSeq k i) j.succ‖ ^ 2) = ‖WithLp.toLp 2 (socTail (ωSeq k i).ofLp)‖ ^ 2 from
        by rw [PiLp.norm_sq_eq_of_L2]; rfl]
      change ‖‖WithLp.toLp 2 (socTail (ωSeq k i).ofLp)‖‖ ^ 2 + _ = _
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt zero_le_two]; ring
    have hω_ge : ε / √2 ≤ ‖WithLp.toLp 2 (socTail (ωSeq k i).ofLp)‖ := by
      rw [div_le_iff₀ hsqrt2, mul_comm, ← hnorm_bd]; exact not_lt.mp hlt
    have hω_pos := lt_of_lt_of_le (div_pos hε hsqrt2) hω_ge
    refine Or.inr ⟨by
      rw [mem_boundaryPos_euclideanLorentz_iff]; exact ⟨rfl, fun h0 ↦ hω_pos.ne' (by
        have h00 : bdPosProj (ωSeq k i) 0 = 0 := by rw [h0]; rfl
        simpa [bdPosProj] using h00)⟩, ?_⟩
    set gB := WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)
    set ωB := WithLp.toLp 2 (socTail (ωSeq k i).ofLp)
    change dist (‖ωB‖⁻¹ • ωB) (-(rStar⁻¹ • gBStar)) < ε
    have hnb := norm_unit_tail_add_le (P.socCon i (xSeq k) 0) (ωSeq k i 0) gB ωB hω_pos
    rw [← toLp_socTail_socJordanMul (P.socCon i (xSeq k)) (ωSeq k i)] at hnb
    have hinv_le : ‖ωB‖⁻¹ ≤ √2 / ε := by
      rw [inv_eq_one_div, div_le_div_iff₀ hω_pos hε]; rw [div_le_iff₀ hsqrt2] at hω_ge; linarith
    have h1 : |ωSeq k i 0 - ‖ωB‖| * ‖gB‖ ≤ |ωSeq k i 0 - ‖ωB‖| * (2 * rStar) :=
      mul_le_mul_of_nonneg_left hnk.2.le (abs_nonneg _)
    have h34_l : |ωSeq k i 0 - ‖ωB‖| * ‖gB‖ + ‖WithLp.toLp 2 (socTail (socJordanMul
          (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp))‖ ≤ |ωSeq k i 0 - ‖ωB‖| * (2 * rStar) +
        ‖WithLp.toLp 2 (socTail (socJordanMul (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp))‖ :=
      add_le_add h1 le_rfl
    have h34 := mul_le_mul h34_l hinv_le (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    have hbound : ‖‖gB‖ • (‖ωB‖⁻¹ • ωB) + gB‖ < rStar * ε / 4 := by
      rw [div_eq_mul_inv, div_eq_mul_inv] at hnb; linarith
    have hgk_pos : 0 < ‖gB‖ := (half_pos hr_pos).trans hnk.1
    have hdist1 : ‖‖ωB‖⁻¹ • ωB + ‖gB‖⁻¹ • gB‖ < ε / 2 := by
      rw [show ‖ωB‖⁻¹ • ωB + ‖gB‖⁻¹ • gB = ‖gB‖⁻¹ • (‖gB‖ • (‖ωB‖⁻¹ • ωB) + gB) by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hgk_pos.ne', one_smul],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      have hlt_inv := (mul_lt_mul_of_pos_left hbound (inv_pos.mpr hgk_pos)).trans_le
        (mul_le_mul_of_nonneg_right ((inv_lt_inv₀ hgk_pos (half_pos hr_pos)).mpr hnk.1).le
          (by positivity))
      have heq_half : (rStar / 2)⁻¹ * (rStar * ε / 4) = ε / 2 := by
        calc _ = (2 / rStar) * (rStar * ε / 4) := by ring
          _ = ε / 2 := by field_simp [hr_pos.ne']; ring
      linarith
    have hdir' : ‖‖gB‖⁻¹ • gB - rStar⁻¹ • gBStar‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hdir
    rw [dist_eq_norm, sub_neg_eq_add]
    have htri : ‖‖ωB‖⁻¹ • ωB + rStar⁻¹ • gBStar‖ ≤
        ‖‖ωB‖⁻¹ • ωB + ‖gB‖⁻¹ • gB‖ + ‖‖gB‖⁻¹ • gB - rStar⁻¹ • gBStar‖ := by
      rw [norm_sub_rev (‖gB‖⁻¹ • gB)]; simpa [sub_eq_add_neg, add_assoc] using
        norm_add_le (‖ωB‖⁻¹ • ωB + ‖gB‖⁻¹ • gB) (rStar⁻¹ • gBStar - ‖gB‖⁻¹ • gB)
    linarith

private lemma isAKKTSeqAt_bdPosModMultiplier_of_jordan {P : SocpProblem n p r d}
    (hP : P.IsC2) {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    [DecidablePred (· ∈ P.bdPosActiveSet xStar)]
    (hx : Tendsto xSeq atTop (𝓝 xStar)) (hω : ∀ k i, ωSeq k i ∈ euclideanLorentz (d i))
    (hgrad : Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0))
    (hjordan : ∀ i : Fin r,
      Tendsto (fun k ↦ socJordanMul (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp) atTop (𝓝 0)) :
    let ωTildeSeq := P.bdPosModMultiplier xStar ωSeq
    P.IsAKKTSeqAt xStar xSeq μSeq ωTildeSeq ∧
      ∀ i : Fin r, Tendsto (fun k ↦ ωTildeSeq k i - ωSeq k i) atTop (𝓝 0) := by
  intro ωTildeSeq
  have hbd_gap : ∀ i ∈ P.bdPosActiveSet xStar,
      Tendsto (fun k ↦ ωSeq k i 0 - ‖WithLp.toLp 2 (socTail (ωSeq k i).ofLp)‖) atTop (𝓝 0) :=
    fun i hiB ↦ tendsto_bdPos_gap_zero hP hx hω hjordan hiB
  have hdiff_lim : ∀ i : Fin r, Tendsto (fun k ↦ ωTildeSeq k i - ωSeq k i) atTop (𝓝 0) := fun i ↦ by
    by_cases hiB : i ∈ P.bdPosActiveSet xStar
    · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have heq : (fun k ↦ ‖ωTildeSeq k i - ωSeq k i‖) =
          fun k ↦ ωSeq k i 0 - ‖WithLp.toLp 2 (socTail (ωSeq k i).ofLp)‖ := funext fun k ↦ by
        simp only [ωTildeSeq, bdPosModMultiplier, hiB, ↓reduceIte]
        exact norm_bdPosProj_sub (hω k i)
      rw [heq]; exact hbd_gap i hiB
    · simp [ωTildeSeq, bdPosModMultiplier, hiB]
  have hω_tilde : ∀ k i, ωTildeSeq k i ∈ euclideanLorentz (d i) := fun k i ↦ by
    dsimp only [ωTildeSeq, bdPosModMultiplier]; split_ifs
    · rw [mem_euclideanLorentz_iff]; rfl
    · exact hω k i
  have hgrad_tilde : Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωTildeSeq k))
      atTop (𝓝 0) := by
    have heq : (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωTildeSeq k)) =
        fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k) -
          ∑ i : Fin r, (fderiv ℝ (P.socCon i) (xSeq k)).adjoint (ωTildeSeq k i - ωSeq k i) := by
      funext k; rw [P.lagrangianGrad_eq hP, P.lagrangianGrad_eq hP]
      have hsub : ∀ i : Fin r, (fderiv ℝ (P.socCon i) (xSeq k)).adjoint (ωTildeSeq k i - ωSeq k i) =
          (fderiv ℝ (P.socCon i) (xSeq k)).adjoint (ωTildeSeq k i) -
            (fderiv ℝ (P.socCon i) (xSeq k)).adjoint (ωSeq k i) := fun i ↦ map_sub _ _ _
      simp_rw [hsub, Finset.sum_sub_distrib]; abel
    rw [heq]
    have hsum0 : Tendsto (fun k ↦ ∑ i : Fin r, (fderiv ℝ (P.socCon i) (xSeq k)).adjoint
        (ωTildeSeq k i - ωSeq k i)) atTop (𝓝 0) := by
      rw [show (0 : EuclideanSpace ℝ (Fin n)) = ∑ i : Fin r, 0 from Finset.sum_const_zero.symm]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have ht := tendsto_adjoint_apply (hP.2.2 i) hx (hdiff_lim i)
      have h0 : (fderiv ℝ (P.socCon i) xStar).adjoint 0 = 0 := map_zero _; rwa [h0] at ht
    simpa using hgrad.sub hsum0
  refine ⟨⟨hx, hω_tilde, hgrad_tilde, fun i hiI ↦ ?_, fun i hiB ε hε ↦ ?_⟩, hdiff_lim⟩
  · have hi_notB := (P.bdPosActiveSet_disjoint_intActiveSet xStar).notMem_of_mem_right hiI
    rw [show (fun k ↦ ωTildeSeq k i) = fun k ↦ ωSeq k i from
      funext fun k ↦ by simp [ωTildeSeq, bdPosModMultiplier, hi_notB]]
    exact tendsto_int_omega_zero_of_jordan hP hx hω (hjordan i) hiI
  · have heq : ∀ k, ωTildeSeq k i = bdPosProj (ωSeq k i) := fun k ↦ by
      simp [ωTildeSeq, bdPosModMultiplier, hiB]
    simp only [heq]; exact bdPos_akkt_compl_of_jordan hP hx (hjordan i) (hbd_gap i hiB) hiB ε hε

/-- **`[AN19]` Theorem 4.2 (CAKKT implies AKKT)**: under `C^2` regularity, any CAKKT sequence
`(xSeq, μSeq, ωSeq)` admits a modified cone multiplier sequence `ωTildeSeq` such that
`(xSeq, μSeq, ωTildeSeq)` is an AKKT sequence. -/
theorem IsCAKKTSeqAt.exists_isAKKTSeqAt {P : SocpProblem n p r d}
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (h : P.IsCAKKTSeqAt xStar xSeq μSeq ωSeq) (hP : P.IsC2) :
    ∃ ωTildeSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)),
      P.IsAKKTSeqAt xStar xSeq μSeq ωTildeSeq := by
  classical
  exact ⟨P.bdPosModMultiplier xStar ωSeq,
    (isAKKTSeqAt_bdPosModMultiplier_of_jordan hP h.1 h.2.1 h.2.2.1 h.2.2.2.1).1⟩

/-- Every `C^2` CAKKT point is an AKKT point. -/
theorem IsCAKKT.isAKKT {P : SocpProblem n p r d} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : P.IsCAKKT xStar) (hP : P.IsC2) : P.IsAKKT xStar :=
  let ⟨hfeas, _, _, _, hseq⟩ := h; let ⟨ωTilde, hA⟩ := hseq.exists_isAKKTSeqAt hP
  ⟨hfeas, _, _, ωTilde, hA⟩

end CAKKTProofs

/-! ### 3. Second-Order Sequential Optimality Conditions (AKKT2 and CAKKT2) -/

section AKKT2Defs
variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

/-- Augmented second-order matrix from Definition 4.1 (`def:akkt2`, lines 512–523). -/
noncomputable def akkt2Matrix (xStar x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (η : Fin p → ℝ) (θ γ : Fin r → ℝ)
    (δ : ℝ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact P.lagrangianHessian x μ ω + P.sigmaTermAt xStar x ω + ∑ j : Fin p, η j •
      Matrix.vecMulVec ((jacobianMatrix P.eqCon x).row j) ((jacobianMatrix P.eqCon x).row j) +
    ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then γ i else 0) • Matrix.vecMulVec
      ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ (Matrix.lorentzSignature (d i) *ᵥ
        socBoundaryTilde (P.socCon i x).ofLp)) ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
        (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp)) +
    ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then θ i else 0) •
      ((jacobianMatrix (P.socCon i) x)ᵀ * jacobianMatrix (P.socCon i) x) +
    δ • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `SocpProblem.akkt2Matrix` with explicit decidability instances. -/
theorem akkt2Matrix_eq (xStar x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (η : Fin p → ℝ) (θ γ : Fin r → ℝ)
    (δ : ℝ) [DecidablePred (· ∈ P.bdPosActiveSet xStar)]
    [DecidablePred (· ∈ P.zeroActiveSet xStar)] :
    P.akkt2Matrix xStar x μ ω η θ γ δ = P.lagrangianHessian x μ ω + P.sigmaTermAt xStar x ω +
      ∑ j : Fin p, η j •
        Matrix.vecMulVec ((jacobianMatrix P.eqCon x).row j) ((jacobianMatrix P.eqCon x).row j) +
      ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then γ i else 0) • Matrix.vecMulVec
        ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ (Matrix.lorentzSignature (d i) *ᵥ
          socBoundaryTilde (P.socCon i x).ofLp)) ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
          (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp)) +
      ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then θ i else 0) •
        ((jacobianMatrix (P.socCon i) x)ᵀ * jacobianMatrix (P.socCon i) x) +
      δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  dsimp only [akkt2Matrix]; congr 2
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i ∈ P.bdPosActiveSet xStar <;> simp [hi]
  · exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ P.zeroActiveSet xStar <;> simp [hi]

section PSDDefs
variable (xStar : EuclideanSpace ℝ (Fin n)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
  (μSeq : ℕ → EuclideanSpace ℝ (Fin p))
  (ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))

/-- Second-order positive-semidefiniteness condition along `(xSeq, μSeq, ωSeq)`. -/
def IsSecondOrderPosSemidefSeqAt : Prop :=
  ∃ (ηSeq : ℕ → Fin p → ℝ) (θSeq γSeq : ℕ → Fin r → ℝ) (δSeq : ℕ → ℝ), (∀ k, 0 ≤ δSeq k) ∧
    Tendsto δSeq atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ dVec : EuclideanSpace ℝ (Fin n), 0 ≤ dVec.ofLp ⬝ᵥ
      (P.akkt2Matrix xStar (xSeq k) (μSeq k) (ωSeq k) (ηSeq k) (θSeq k) (γSeq k) (δSeq k) *ᵥ
        dVec.ofLp)

/-- Definitional unfolding of `SocpProblem.IsSecondOrderPosSemidefSeqAt`. -/
theorem isSecondOrderPosSemidefSeqAt_def : P.IsSecondOrderPosSemidefSeqAt xStar xSeq μSeq ωSeq =
    (∃ (ηSeq : ℕ → Fin p → ℝ) (θSeq γSeq : ℕ → Fin r → ℝ) (δSeq : ℕ → ℝ), (∀ k, 0 ≤ δSeq k) ∧
      Tendsto δSeq atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ dVec : EuclideanSpace ℝ (Fin n), 0 ≤
        dVec.ofLp ⬝ᵥ (P.akkt2Matrix xStar (xSeq k) (μSeq k) (ωSeq k)
          (ηSeq k) (θSeq k) (γSeq k) (δSeq k) *ᵥ dVec.ofLp)) := rfl

@[simp, grind =] theorem isSecondOrderPosSemidefSeqAt_iff :
    P.IsSecondOrderPosSemidefSeqAt xStar xSeq μSeq ωSeq ↔
      ∃ (ηSeq : ℕ → Fin p → ℝ) (θSeq γSeq : ℕ → Fin r → ℝ) (δSeq : ℕ → ℝ), (∀ k, 0 ≤ δSeq k) ∧
        Tendsto δSeq atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ dVec : EuclideanSpace ℝ (Fin n), 0 ≤
          dVec.ofLp ⬝ᵥ (P.akkt2Matrix xStar (xSeq k) (μSeq k) (ωSeq k)
            (ηSeq k) (θSeq k) (γSeq k) (δSeq k) *ᵥ dVec.ofLp) := Iff.rfl

end PSDDefs

section Order2Defs
variable (xStar : EuclideanSpace ℝ (Fin n))

/-- Second-order Approximate KKT (AKKT2) condition (`def:akkt2`) at `xStar`. -/
def IsAKKT2 : Prop := P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq,
  P.IsAKKTSeqAt xStar xSeq μSeq ωSeq ∧ P.IsSecondOrderPosSemidefSeqAt xStar xSeq μSeq ωSeq

/-- Definitional unfolding of `SocpProblem.IsAKKT2`. -/
theorem isAKKT2_def : P.IsAKKT2 xStar = (P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq,
    P.IsAKKTSeqAt xStar xSeq μSeq ωSeq ∧ P.IsSecondOrderPosSemidefSeqAt xStar xSeq μSeq ωSeq) := rfl

@[simp, grind =] theorem isAKKT2_iff : P.IsAKKT2 xStar ↔ (P.IsFeasible xStar ∧
    ∃ xSeq μSeq ωSeq, P.IsAKKTSeqAt xStar xSeq μSeq ωSeq ∧
      P.IsSecondOrderPosSemidefSeqAt xStar xSeq μSeq ωSeq) := Iff.rfl

/-- Second-order Complementary Approximate KKT (CAKKT2) condition at `xStar`. -/
def IsCAKKT2 : Prop := P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq,
  P.IsCAKKTSeqAt xStar xSeq μSeq ωSeq ∧ P.IsSecondOrderPosSemidefSeqAt xStar xSeq μSeq ωSeq

/-- Definitional unfolding of `SocpProblem.IsCAKKT2`. -/
theorem isCAKKT2_def : P.IsCAKKT2 xStar = (P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq,
    P.IsCAKKTSeqAt xStar xSeq μSeq ωSeq ∧
      P.IsSecondOrderPosSemidefSeqAt xStar xSeq μSeq ωSeq) := rfl

@[simp, grind =] theorem isCAKKT2_iff : P.IsCAKKT2 xStar ↔ (P.IsFeasible xStar ∧
    ∃ xSeq μSeq ωSeq, P.IsCAKKTSeqAt xStar xSeq μSeq ωSeq ∧
      P.IsSecondOrderPosSemidefSeqAt xStar xSeq μSeq ωSeq) := Iff.rfl

end Order2Defs

variable {P}

/-- Passing to a strictly monotone subsequence preserves `IsSecondOrderPosSemidefSeqAt`. -/
theorem IsSecondOrderPosSemidefSeqAt.comp_strictMono {xStar : EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (h : P.IsSecondOrderPosSemidefSeqAt xStar xSeq μSeq ωSeq) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    P.IsSecondOrderPosSemidefSeqAt xStar (xSeq ∘ φ) (μSeq ∘ φ) (ωSeq ∘ φ) :=
  let ⟨η, θ, γ, δ, h0, hl, hp⟩ := h
  ⟨η ∘ φ, θ ∘ φ, γ ∘ φ, δ ∘ φ, fun k ↦ h0 (φ k), hl.comp hφ.tendsto_atTop,
    hφ.tendsto_atTop.eventually hp⟩

/-- Every AKKT2 point is an AKKT point. -/
theorem IsAKKT2.isAKKT {xStar : EuclideanSpace ℝ (Fin n)} (h : P.IsAKKT2 xStar) : P.IsAKKT xStar :=
  ⟨h.1, let ⟨x, μ, ω, h1, _⟩ := h.2; ⟨x, μ, ω, h1⟩⟩

/-- Every CAKKT2 point is a CAKKT point. -/
theorem IsCAKKT2.isCAKKT {xStar : EuclideanSpace ℝ (Fin n)} (h : P.IsCAKKT2 xStar) :
    P.IsCAKKT xStar := ⟨h.1, let ⟨x, μ, ω, h1, _⟩ := h.2; ⟨x, μ, ω, h1⟩⟩

end AKKT2Defs

section AKKT2Proofs
variable {n p r : ℕ} {d : Fin r → ℕ}

private lemma dotProduct_vecMulVec_mulVec_self {m : ℕ} (v w : Fin m → ℝ) :
    w ⬝ᵥ (Matrix.vecMulVec v v *ᵥ w) = (v ⬝ᵥ w) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w v, sq]

private lemma dotProduct_transpose_mulVec {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Quadratic-form expansion of `dVecᵀ (akkt2Matrix P xStar x μ ω η θ γ δ) dVec`. -/
theorem dotProduct_akkt2Matrix_mulVec (P : SocpProblem n p r d)
    (xStar x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (η : Fin p → ℝ) (θ γ : Fin r → ℝ)
    (δ : ℝ) (dVec : EuclideanSpace ℝ (Fin n)) [DecidablePred (· ∈ P.bdPosActiveSet xStar)]
    [DecidablePred (· ∈ P.zeroActiveSet xStar)] :
    dVec.ofLp ⬝ᵥ (P.akkt2Matrix xStar x μ ω η θ γ δ *ᵥ dVec.ofLp) =
      dVec.ofLp ⬝ᵥ (P.lagrangianHessian x μ ω *ᵥ dVec.ofLp) +
        dVec.ofLp ⬝ᵥ (P.sigmaTermAt xStar x ω *ᵥ dVec.ofLp) +
        ∑ j : Fin p, η j * ((fderiv ℝ P.eqCon x dVec).ofLp j) ^ 2 +
        ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then γ i else 0) *
          (socBoundaryTilde (P.socCon i x).ofLp ⬝ᵥ
            (Matrix.lorentzSignature (d i) *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp)) ^ 2 +
        ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then θ i else 0) *
          ‖fderiv ℝ (P.socCon i) x dVec‖ ^ 2 + δ * ‖dVec‖ ^ 2 := by
  rw [P.akkt2Matrix_eq xStar x μ ω η θ γ δ]
  simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [dotProduct_vecMulVec_mulVec_self]; congr 2
        change (jacobianMatrix P.eqCon x *ᵥ dVec.ofLp) j = (fderiv ℝ P.eqCon x dVec).ofLp j
        rw [jacobianMatrix_mulVec]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [dotProduct_vecMulVec_mulVec_self]; congr 2
        rw [dotProduct_comm ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ _) dVec.ofLp,
          dotProduct_transpose_mulVec, jacobianMatrix_mulVec,
          ← Matrix.lorentzSignature_transpose (d i), dotProduct_transpose_mulVec,
          Matrix.lorentzSignature_transpose, dotProduct_comm]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, jacobianMatrix_mulVec,
        PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  · rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]

private lemma abs_dotProduct_mulVec_le_sum_abs {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    |v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| ≤ (∑ a : Fin m, ∑ b : Fin m, |M a b|) * ‖v‖ ^ 2 := by
  rw [dotProduct]
  have h1 : |∑ a : Fin m, v.ofLp a * (M *ᵥ v.ofLp) a| ≤
      ∑ a : Fin m, |v.ofLp a| * ∑ b : Fin m, |M a b| * |v.ofLp b| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by
      rw [abs_mul, Matrix.mulVec, dotProduct]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun (b : Fin m) _ ↦ (abs_mul (M a b) (v.ofLp b)).le)) (abs_nonneg _))
  have h2 : ∑ a : Fin m, |v.ofLp a| * ∑ b : Fin m, |M a b| * |v.ofLp b| ≤
      ∑ a : Fin m, ‖v‖ * ∑ b : Fin m, |M a b| * ‖v‖ := Finset.sum_le_sum fun a _ ↦ mul_le_mul
    (PiLp.norm_apply_le v a) (Finset.sum_le_sum fun (b : Fin m) _ ↦ mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le v b) (abs_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (norm_nonneg v)
  have h3 : (∑ a : Fin m, ‖v‖ * ∑ b : Fin m, |M a b| * ‖v‖) =
      (∑ a : Fin m, ∑ b : Fin m, |M a b|) * ‖v‖ ^ 2 := by
    simp_rw [mul_comm ‖v‖, ← Finset.sum_mul, mul_assoc, sq]
  exact h1.trans (h2.trans_eq h3)

private lemma sigmaTermAt_sub_omega (P : SocpProblem n p r d) (xStar x : EuclideanSpace ℝ (Fin n))
    (ω₁ ω₂ : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.sigmaTermAt xStar x ω₁ - P.sigmaTermAt xStar x ω₂ = P.sigmaTermAt xStar x (ω₁ - ω₂) := by
  classical
  rw [P.sigmaTermAt_eq, P.sigmaTermAt_eq, P.sigmaTermAt_eq, show ∀ A B : Matrix (Fin n) (Fin n) ℝ,
    (-A) - (-B) = -(A - B) from fun _ _ ↦ by abel, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : i ∈ P.bdPosActiveSet xStar <;>
    simp only [hi, ↓reduceIte, Pi.sub_apply, PiLp.sub_apply, sub_div, sub_smul, sub_self]

private lemma tendsto_hessian_sub_omega_zero {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (μSeq : ℕ → EuclideanSpace ℝ (Fin p))
    {ω₁ ω₂ : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (hx : Tendsto xSeq atTop (𝓝 xStar))
    (hdiff : ∀ i : Fin r, Tendsto (fun k ↦ ω₁ k i - ω₂ k i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ P.lagrangianHessian (xSeq k) (μSeq k) (ω₁ k) -
      P.lagrangianHessian (xSeq k) (μSeq k) (ω₂ k)) atTop (𝓝 0) := by
  have heq : (fun k ↦ P.lagrangianHessian (xSeq k) (μSeq k) (ω₁ k) -
        P.lagrangianHessian (xSeq k) (μSeq k) (ω₂ k)) = fun k ↦ - ∑ i : Fin r, ∑ ℓ : Fin (d i + 1),
        (ω₁ k i ℓ - ω₂ k i ℓ) • Optimization.hessianMatrix (fun z ↦ P.socCon i z ℓ) (xSeq k) := by
    ext k a b; rw [P.lagrangianHessian_eq hP, P.lagrangianHessian_eq hP,
      show ∀ u v w : Matrix (Fin n) (Fin n) ℝ, (u - v) - (u - w) = -(v - w) from fun _ _ _ ↦
        by abel, ← Finset.sum_sub_distrib (s := Finset.univ)]
    simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_; ring
  rw [heq, ← neg_zero]; refine Tendsto.neg ?_
  rw [show (0 : Matrix (Fin n) (Fin n) ℝ) = ∑ i : Fin r, 0 from Finset.sum_const_zero.symm]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  rw [show (0 : Matrix (Fin n) (Fin n) ℝ) = ∑ ℓ : Fin (d i + 1), 0 from Finset.sum_const_zero.symm]
  refine tendsto_finsetSum Finset.univ fun ℓ _ ↦ ?_
  have hcSoc : ContDiff ℝ 2 (fun z ↦ P.socCon i z ℓ) := by
    rw [show (fun z ↦ P.socCon i z ℓ) = (innerSL ℝ (EuclideanSpace.single ℓ (1 : ℝ))) ∘ P.socCon i
      from funext fun z ↦ by simp [real_inner_comm, EuclideanSpace.inner_single_right]]
    exact (innerSL ℝ (EuclideanSpace.single ℓ (1 : ℝ))).contDiff.comp (hP.2.2 i)
  have hHessCont : Continuous (Optimization.hessianMatrix (fun z ↦ P.socCon i z ℓ)) := by
    refine continuous_matrix fun a b ↦ ?_
    rw [show (fun x ↦ Optimization.hessianMatrix (fun z ↦ P.socCon i z ℓ) x a b) =
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))) ∘
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
            (EuclideanSpace.single a (1 : ℝ))) ∘ fderiv ℝ (fderiv ℝ fun z ↦ P.socCon i z ℓ)) from
      funext fun z ↦ Optimization.hessianMatrix_apply _ z a b]
    exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ _).continuous.comp
        ((hcSoc.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero))
  have hsc : Tendsto (fun k ↦ ω₁ k i ℓ - ω₂ k i ℓ) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((PiLp.continuous_apply 2 _ ℓ).tendsto 0).comp (hdiff i)
  simpa using hsc.smul (hHessCont.tendsto xStar |>.comp hx)

/-- Any feasible point `xStar` admitting `(xSeq, μSeq, ωSeq)` with `xSeq → xStar`,
`ωSeq k i ∈ K_i`, `∇_x L(x^k, μ^k, ω^k) → 0`, Jordan complementarity
`g_i(x^k) ∘ ω_i^k → 0`, and `IsSecondOrderPosSemidefSeqAt` satisfies `IsAKKT2`
(without requiring equality complementarity `h_j(x^k) μ_j^k → 0`). -/
theorem isAKKT2_of_jordan_and_posSemidef {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hfeas : P.IsFeasible xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) (hω : ∀ k i, ωSeq k i ∈ euclideanLorentz (d i))
    (hgrad : Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0))
    (hjordan : ∀ i : Fin r,
      Tendsto (fun k ↦ socJordanMul (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp) atTop (𝓝 0))
    (hpsd : P.IsSecondOrderPosSemidefSeqAt xStar xSeq μSeq ωSeq) : P.IsAKKT2 xStar := by
  classical
  obtain ⟨ηSeq, θSeq, γSeq, δSeq, hδ0, hδ_lim, hpsd_ev⟩ := hpsd
  obtain ⟨hAKKT, hdiff_lim⟩ := isAKKTSeqAt_bdPosModMultiplier_of_jordan hP hx hω hgrad hjordan
  set ωTildeSeq := P.bdPosModMultiplier xStar ωSeq
  have hneg : ∀ i : Fin r, Tendsto (fun k ↦ ωSeq k i - ωTildeSeq k i) atTop (𝓝 0) :=
    fun i ↦ by simpa using (hdiff_lim i).neg
  let E : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (P.lagrangianHessian (xSeq k) (μSeq k) (ωSeq k)
    - P.lagrangianHessian (xSeq k) (μSeq k) (ωTildeSeq k)) + P.sigmaTermAt xStar (xSeq k)
    (ωSeq k - ωTildeSeq k)
  have hE : Tendsto E atTop (𝓝 0) := by
    have hsig0 : P.sigmaTermAt xStar xStar 0 = 0 := by rw [P.sigmaTermAt_eq]; simp
    have hp : Tendsto (fun k ↦ (xSeq k, ωSeq k - ωTildeSeq k)) atTop (𝓝 (xStar, 0)) := by
      rw [nhds_prod_eq]; exact hx.prodMk (tendsto_pi_nhds.mpr hneg)
    have hS := (P.continuousAt_sigmaTermAt hP xStar 0).tendsto.comp hp
    dsimp only [Function.comp_def] at hS; rw [hsig0] at hS
    simpa [E] using (tendsto_hessian_sub_omega_zero hP μSeq hx hneg).add hS
  let δT : ℕ → ℝ := fun k ↦ δSeq k + ∑ a : Fin n, ∑ b : Fin n, |E k a b|
  refine ⟨hfeas, xSeq, μSeq, ωTildeSeq, hAKKT, ηSeq, θSeq, γSeq, δT, fun k ↦ add_nonneg (hδ0 k)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ?_,
    hpsd_ev.mono fun k hk dVec ↦ ?_⟩
  · have hsum : Tendsto (fun k ↦ ∑ a : Fin n, ∑ b : Fin n, |E k a b|) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ a : Fin n, 0 from Finset.sum_const_zero.symm]
      refine tendsto_finsetSum Finset.univ fun a _ ↦ ?_
      rw [show (0 : ℝ) = ∑ b : Fin n, 0 from Finset.sum_const_zero.symm]
      refine tendsto_finsetSum Finset.univ fun b _ ↦ ?_
      rw [show (0 : ℝ) = |(0 : Matrix (Fin n) (Fin n) ℝ) a b| from abs_zero.symm]
      exact ((continuous_abs.comp ((continuous_apply b).comp (continuous_apply a))).tendsto 0).comp
        hE
    simpa using hδ_lim.add hsum
  · have hqd := hk dVec
    have hdm : P.akkt2Matrix xStar (xSeq k) (μSeq k) (ωSeq k) (ηSeq k) (θSeq k) (γSeq k) (δSeq k)
        = P.akkt2Matrix xStar (xSeq k) (μSeq k) (ωTildeSeq k) (ηSeq k) (θSeq k) (γSeq k) (δT k) +
        E k - (∑ a : Fin n, ∑ b : Fin n, |E k a b|) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [P.akkt2Matrix_eq, P.akkt2Matrix_eq]; dsimp only [E, δT]
      rw [add_smul, ← sigmaTermAt_sub_omega P xStar (xSeq k) (ωSeq k) (ωTildeSeq k)]; abel
    have hde : dVec.ofLp ⬝ᵥ (P.akkt2Matrix xStar (xSeq k) (μSeq k) (ωSeq k) (ηSeq k) (θSeq k)
          (γSeq k) (δSeq k) *ᵥ dVec.ofLp) = dVec.ofLp ⬝ᵥ (P.akkt2Matrix xStar (xSeq k) (μSeq k)
          (ωTildeSeq k) (ηSeq k) (θSeq k) (γSeq k) (δT k) *ᵥ dVec.ofLp) + dVec.ofLp ⬝ᵥ
          (E k *ᵥ dVec.ofLp) - (∑ a : Fin n, ∑ b : Fin n, |E k a b|) * ‖dVec‖ ^ 2 := by
      rw [hdm, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        show dVec.ofLp ⬝ᵥ dVec.ofLp = ‖dVec‖ ^ 2 by
          rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]]
    linarith [(le_abs_self _).trans (abs_dotProduct_mulVec_le_sum_abs (E k) dVec)]

/-- Every `C^2` CAKKT2 point is an AKKT2 point (by projecting positive-boundary multipliers onto
`bd⁺(K_i)` and absorbing the vanishing `(∇²L + σ)(ω - ω̃)` perturbation into `δ_k`). -/
theorem IsCAKKT2.isAKKT2 {P : SocpProblem n p r d} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : P.IsCAKKT2 xStar) (hP : P.IsC2) : P.IsAKKT2 xStar :=
  let ⟨hfeas, _, _, _, ⟨hx, hω, hgrad, hjordan, _⟩, hpsd⟩ := h
  isAKKT2_of_jordan_and_posSemidef hP hfeas hx hω hgrad hjordan hpsd

/-- Equivalence between `IsAKKT2` and existence of a feasible point admitting a strict AKKT
sequence that also satisfies `IsSecondOrderPosSemidefSeqAt`. -/
theorem isAKKT2_iff_exists_strict {P : SocpProblem n p r d} {xStar : EuclideanSpace ℝ (Fin n)} :
    P.IsAKKT2 xStar ↔ P.IsFeasible xStar ∧ ∃ xSeq μSeq ωSeq,
      P.IsStrictAKKTSeqAt xStar xSeq μSeq ωSeq ∧
      P.IsSecondOrderPosSemidefSeqAt xStar xSeq μSeq ωSeq :=
  and_congr_right fun _ ↦ ⟨fun ⟨_, _, _, h1, h2⟩ ↦ let ⟨_, hφm, hφ⟩ := h1.exists_strictAKKTSeqAt
    ⟨_, _, _, hφ, h2.comp_strictMono hφm⟩, fun ⟨_, _, _, h1, h2⟩ ↦ ⟨_, _, _, h1.isAKKTSeqAt, h2⟩⟩

end AKKT2Proofs


end SocpProblem
end Papers.arxiv_2310_01971
