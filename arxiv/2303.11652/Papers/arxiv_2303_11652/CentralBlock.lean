module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, "Boundedness of $p$-adic
   Hardy-Hilbert type integral operator on Block spaces", arXiv:2303.11652 (v1),
   https://arxiv.org/abs/2303.11652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11652.MorreySpaces
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# $p$-Adic Central Block Spaces and the Origin Singularity Counterexample

This module formalizes central $(r, \alpha)$-blocks and the block Banach space
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ from Section 2.2 of `arXiv:2303.11652v1` in Lean with
standard axioms, together with automatic $L^r_{\mathrm{loc}}(\mathbb{Q}_p^*)$ integrability away
from $0$ and the origin singularity counterexample to literal $L^r_{\mathrm{loc}}(\mathbb{Q}_p)$
membership in Definition 2.3 when $\alpha > 0$.

## Main declarations

* `Papers.arxiv_2303_11652.IsCentralBlock`, `Papers.arxiv_2303_11652.IsCentralBlockDecomp`,
  `Papers.arxiv_2303_11652.eCentralBlockNorm`, `Papers.arxiv_2303_11652.MemCentralBlock`,
  `Papers.arxiv_2303_11652.centralBlockNorm`, `Papers.arxiv_2303_11652.CentralBlockSpace`:
  central $(r, \alpha)$-blocks, block series decompositions, extended and real block norms,
  $L^r_{\mathrm{loc}}(\mathbb{Q}_p^*)$ integrability, countable subadditivity, and complete Banach
  space structure on $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ ($1 \le r < \infty$, $\alpha \ge 0$).
* `Papers.arxiv_2303_11652.originSingularBlock`,
  `Papers.arxiv_2303_11652.originSingularBlockSeries`,
  `Papers.arxiv_2303_11652.memCentralBlock_originSingularBlockSeries`,
  `Papers.arxiv_2303_11652.not_memLp_originSingularBlockSeries_centralBall_zero`,
  `Papers.arxiv_2303_11652.not_memLp_compact_originSingularBlockSeries`:
  formalized counterexample showing a convergent central $(r, \alpha)$-block series ($r > 0$,
  $\alpha > 0$) fails local $L^r$ integrability on $B^0$ around $0 \in \mathbb{Q}_p$.

## Source correspondence

* `main.tex` (Section 2.2, lines 237--263):
  - Central $(r, \alpha)$-blocks and block space (Definition 2.3):
    `IsCentralBlock`, `IsCentralBlockDecomp`, `eCentralBlockNorm`, `MemCentralBlock`,
    `centralBlockNorm`, `eCentralBlockNorm_le_one_of_isCentralBlock`,
    `centralBlockNorm_le_one_of_isCentralBlock`, `CentralBlockSpace`.

## Formalization Notes

* Section 2.2, Definition 2.3 (line 246): writing $f \in L^r_{\mathrm{loc}}(\mathbb{Q}_p)$ inside
  the set-builder for $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ conflicts with completeness and
  unconditional summability of block series at the origin $0 \in \mathbb{Q}_p$ whenever
  $\alpha > 0$: blocks supported on $S^{-(k+1)} \subseteq B^{-(k+1)}$ have permissible $L^r$ norm
  $p^{(k+1)\alpha} \to \infty$, so `originSingularBlockSeries` converges everywhere with
  $\sum_k |\lambda_k| < \infty$ (`memCentralBlock_originSingularBlockSeries`) yet has
  $\|f\|_{L^r(B^0)} = \infty$ (`not_memLp_originSingularBlockSeries_centralBall_zero`). Away from
  $0$, every element of $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ ($1 \le r$, $\alpha \ge 0$) is
  automatically in $L^r_{\mathrm{loc}}(\mathbb{Q}_p^*)$ (`MemCentralBlock.memLp_compact_punctured`),
  and defining $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ via a.e.-convergent block series yields a
  complete Banach space.
-/

public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2303_11652

open scoped Papers.arxiv_2303_11652

private lemma prime_pos (p : ℕ) [Fact p.Prime] : (0 : ℝ) < p :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma one_lt_prime_real (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

private lemma one_sub_prime_inv_pos_real (p : ℕ) [Fact p.Prime] :
    (0 : ℝ) < 1 - (p : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_prime_real p))

private lemma padicHaar_centralBall_ne_zero (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicHaar p (centralBall p k) ≠ 0 := by
  rw [padicHaar_centralBall]
  exact (ENNReal.zpow_pos (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k).ne'

private lemma padicHaar_centralBall_ne_top (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicHaar p (centralBall p k) ≠ ⊤ := by
  rw [padicHaar_centralBall]
  exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k

private lemma padicHaar_centralBall_rpow_ne_zero (p : ℕ) [Fact p.Prime] (α : ℝ) (k : ℤ) :
    (padicHaar p (centralBall p k)) ^ α ≠ 0 := by
  intro h0
  rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact padicHaar_centralBall_ne_zero p k h1
  · exact padicHaar_centralBall_ne_top p k h1

private lemma padicHaar_centralBall_rpow_ne_top (p : ℕ) [Fact p.Prime] (α : ℝ) (k : ℤ) :
    (padicHaar p (centralBall p k)) ^ α ≠ ⊤ := by
  intro htop
  rcases ENNReal.rpow_eq_top_iff.mp htop with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact padicHaar_centralBall_ne_zero p k h1
  · exact padicHaar_centralBall_ne_top p k h1

private lemma nat_rpow_zpow_eq_ofReal (p : ℕ) [Fact p.Prime] (k : ℤ) :
    (p : ℝ≥0∞) ^ k = ENNReal.ofReal ((p : ℝ) ^ k) := by
  rw [← Real.rpow_intCast (p : ℝ) k,
    ← ENNReal.ofReal_rpow_of_pos (prime_pos p), ENNReal.ofReal_natCast, ENNReal.rpow_intCast]

/-! ### Central $(r, \alpha)$-Blocks and Block Norm Algebra -/

section CentralBlock

variable (p : ℕ) [Fact p.Prime]

/-- Predicate for a central $(r, \alpha)$-block $a : \mathbb{Q}_p \to \mathbb{C}$: a.e. strong
measurability together with support in some central ball $B^n$ and
$\|a\|_{L^r(\mathbb{Q}_p)} \le |B^n|^{-\alpha}$. -/
@[expose]
def IsCentralBlock (r α : ℝ) (a : ℚ_[p] → ℂ) : Prop :=
  AEStronglyMeasurable a (padicHaar p) ∧
    ∃ n : ℤ, Function.support a ⊆ centralBall p n ∧
      eLpNorm a (ENNReal.ofReal r) (padicHaar p) ≤ (padicHaar p (centralBall p n)) ^ (-α)

theorem isCentralBlock_def (r α : ℝ) (a : ℚ_[p] → ℂ) :
    IsCentralBlock p r α a = (AEStronglyMeasurable a (padicHaar p) ∧
      ∃ n : ℤ, Function.support a ⊆ centralBall p n ∧
        eLpNorm a (ENNReal.ofReal r) (padicHaar p) ≤ (padicHaar p (centralBall p n)) ^ (-α)) := rfl

@[simp, grind =] theorem isCentralBlock_iff {r α : ℝ} {a : ℚ_[p] → ℂ} :
    IsCentralBlock p r α a ↔ AEStronglyMeasurable a (padicHaar p) ∧
      ∃ n : ℤ, Function.support a ⊆ centralBall p n ∧
        eLpNorm a (ENNReal.ofReal r) (padicHaar p) ≤ (padicHaar p (centralBall p n)) ^ (-α) :=
  Iff.rfl

/-- Predicate stating that $(\lambda_k)_{k \in \mathbb{N}}$ and $(a_k)_{k \in \mathbb{N}}$ form a
central $(r, \alpha)$-block decomposition of $f$ almost everywhere on $\mathbb{Q}_p$. -/
@[expose]
def IsCentralBlockDecomp (r α : ℝ) (f : ℚ_[p] → ℂ)
    (lam : ℕ → ℂ) (a : ℕ → ℚ_[p] → ℂ) : Prop :=
  Summable (fun k ↦ ‖lam k‖) ∧ (∀ k, IsCentralBlock p r α (a k)) ∧
    ∀ᵐ x ∂(padicHaar p), HasSum (fun k ↦ lam k • a k x) (f x)

theorem isCentralBlockDecomp_def (r α : ℝ) (f : ℚ_[p] → ℂ)
    (lam : ℕ → ℂ) (a : ℕ → ℚ_[p] → ℂ) :
    IsCentralBlockDecomp p r α f lam a =
      (Summable (fun k ↦ ‖lam k‖) ∧ (∀ k, IsCentralBlock p r α (a k)) ∧
        ∀ᵐ x ∂(padicHaar p), HasSum (fun k ↦ lam k • a k x) (f x)) := rfl

@[simp, grind =] theorem isCentralBlockDecomp_iff {r α : ℝ} {f : ℚ_[p] → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → ℚ_[p] → ℂ} :
    IsCentralBlockDecomp p r α f lam a ↔
      Summable (fun k ↦ ‖lam k‖) ∧ (∀ k, IsCentralBlock p r α (a k)) ∧
        ∀ᵐ x ∂(padicHaar p), HasSum (fun k ↦ lam k • a k x) (f x) := Iff.rfl

/-- Extended central block seminorm
$\|f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)} = \inf \{\sum_{k=0}^\infty \|\lambda_k\|_e\}
\in [0, \infty]$ over all central $(r, \alpha)$-block decompositions of $f$. -/
@[expose]
noncomputable def eCentralBlockNorm (r α : ℝ) (f : ℚ_[p] → ℂ) : ℝ≥0∞ :=
  ⨅ (lam : ℕ → ℂ) (a : ℕ → ℚ_[p] → ℂ) (_ : IsCentralBlockDecomp p r α f lam a), ∑' k : ℕ, ‖lam k‖ₑ

theorem eCentralBlockNorm_def (r α : ℝ) (f : ℚ_[p] → ℂ) :
    eCentralBlockNorm p r α f =
      ⨅ (lam : ℕ → ℂ) (a : ℕ → ℚ_[p] → ℂ) (_ : IsCentralBlockDecomp p r α f lam a),
        ∑' k : ℕ, ‖lam k‖ₑ := rfl

/-- Equivalence of `eCentralBlockNorm` with the infimum of `ENNReal.ofReal (∑' k, ‖lam k‖)`. -/
theorem eCentralBlockNorm_eq_iInf_ofReal_tsum (r α : ℝ) (f : ℚ_[p] → ℂ) :
    eCentralBlockNorm p r α f =
      ⨅ (lam : ℕ → ℂ) (a : ℕ → ℚ_[p] → ℂ) (_ : IsCentralBlockDecomp p r α f lam a),
        ENNReal.ofReal (∑' k : ℕ, ‖lam k‖) := by
  rw [eCentralBlockNorm_def]
  refine iInf_congr fun lam ↦ iInf_congr fun a ↦ iInf_congr fun hdec ↦ ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hdec.1]
  exact tsum_congr fun k ↦ (ofReal_norm (lam k)).symm

/-- Membership predicate for the $p$-adic central block space
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$. -/
@[expose]
def MemCentralBlock (r α : ℝ) (f : ℚ_[p] → ℂ) : Prop :=
  AEStronglyMeasurable f (padicHaar p) ∧ eCentralBlockNorm p r α f < ⊤

theorem memCentralBlock_def (r α : ℝ) (f : ℚ_[p] → ℂ) :
    MemCentralBlock p r α f =
      (AEStronglyMeasurable f (padicHaar p) ∧ eCentralBlockNorm p r α f < ⊤) := rfl

@[simp, grind =] theorem memCentralBlock_iff {r α : ℝ} {f : ℚ_[p] → ℂ} :
    MemCentralBlock p r α f ↔
      AEStronglyMeasurable f (padicHaar p) ∧ eCentralBlockNorm p r α f < ⊤ := Iff.rfl

/-- Real-valued $p$-adic central block norm $\|f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)}$. -/
@[expose]
noncomputable def centralBlockNorm (r α : ℝ) (f : ℚ_[p] → ℂ) : ℝ :=
  (eCentralBlockNorm p r α f).toReal

theorem centralBlockNorm_def (r α : ℝ) (f : ℚ_[p] → ℂ) :
    centralBlockNorm p r α f = (eCentralBlockNorm p r α f).toReal := rfl

/-- The zero function is a central $(r, \alpha)$-block for all $r, \alpha \in \mathbb{R}$. -/
theorem isCentralBlock_zero (r α : ℝ) : IsCentralBlock p r α (0 : ℚ_[p] → ℂ) :=
  ⟨aestronglyMeasurable_zero, 0, by simp, by simp⟩

/-- Negation preserves central $(r, \alpha)$-blocks. -/
theorem IsCentralBlock.neg {r α : ℝ} {a : ℚ_[p] → ℂ} (ha : IsCentralBlock p r α a) :
    IsCentralBlock p r α (-a) := by
  rcases ha with ⟨hmeas, n, hsupp, hnorm⟩
  exact ⟨hmeas.neg, n, by simpa using hsupp, by simpa using hnorm⟩

/-- Every central $(r, \alpha)$-block decomposition bounds `eCentralBlockNorm`. -/
theorem eCentralBlockNorm_le_of_isCentralBlockDecomp {r α : ℝ} {f : ℚ_[p] → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → ℚ_[p] → ℂ} (hdec : IsCentralBlockDecomp p r α f lam a) :
    eCentralBlockNorm p r α f ≤ ∑' k : ℕ, ‖lam k‖ₑ :=
  iInf_le_of_le lam (iInf_le_of_le a (iInf_le _ hdec))

private lemma tsum_enorm_lt_top_of_summable {lam : ℕ → ℂ} (hlam : Summable (fun k ↦ ‖lam k‖)) :
    (∑' k : ℕ, ‖lam k‖ₑ) < ⊤ := by
  rw [show (∑' k : ℕ, ‖lam k‖ₑ) = ENNReal.ofReal (∑' k : ℕ, ‖lam k‖) by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hlam]
    exact tsum_congr fun k ↦ (ofReal_norm (lam k)).symm]
  exact ENNReal.ofReal_lt_top

private lemma aestronglyMeasurable_of_isCentralBlockDecomp {r α : ℝ} {f : ℚ_[p] → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → ℚ_[p] → ℂ} (hdec : IsCentralBlockDecomp p r α f lam a) :
    AEStronglyMeasurable f (padicHaar p) :=
  aestronglyMeasurable_of_tendsto_ae atTop (f := fun N x ↦ ∑ k ∈ Finset.range N, lam k • a k x)
    (fun _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hdec.2.1 k).1.const_smul (lam k))
    (hdec.2.2.mono fun _ hx ↦ hx.tendsto_sum_nat)

/-- Extraction of a nearly optimal central $(r, \alpha)$-block decomposition whenever
`eCentralBlockNorm p r α f < c`. -/
theorem exists_isCentralBlockDecomp_tsum_lt {r α : ℝ} {f : ℚ_[p] → ℂ} {c : ℝ≥0∞}
    (hc : eCentralBlockNorm p r α f < c) :
    ∃ lam a, IsCentralBlockDecomp p r α f lam a ∧ (∑' k : ℕ, ‖lam k‖ₑ) < c := by
  simp only [eCentralBlockNorm_def, iInf_lt_iff] at hc
  rcases hc with ⟨lam, a, hdec, hlt⟩
  exact ⟨lam, a, hdec, hlt⟩

/-- Characterization of `MemCentralBlock`: a function belongs to
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ if and only if it admits a central $(r, \alpha)$-block
decomposition (a.e. strong measurability follows automatically from the block series). -/
theorem memCentralBlock_iff_exists_decomp {r α : ℝ} {f : ℚ_[p] → ℂ} :
    MemCentralBlock p r α f ↔ ∃ lam a, IsCentralBlockDecomp p r α f lam a :=
  ⟨fun ⟨_, hlt⟩ ↦
     let ⟨lam, a, hdec, _⟩ := exists_isCentralBlockDecomp_tsum_lt p hlt
     ⟨lam, a, hdec⟩,
   fun ⟨_, _, hdec⟩ ↦ ⟨aestronglyMeasurable_of_isCentralBlockDecomp p hdec,
     (eCentralBlockNorm_le_of_isCentralBlockDecomp p hdec).trans_lt
       (tsum_enorm_lt_top_of_summable hdec.1)⟩⟩

/-- Generic bound `A ≤ C * eCentralBlockNorm p r α f` for `0 < C < ⊤` proved decomposition by
decomposition. -/
theorem le_mul_eCentralBlockNorm_of_forall_decomp {r α : ℝ} {f : ℚ_[p] → ℂ}
    {A C : ℝ≥0∞} (hC0 : C ≠ 0) (hC_top : C ≠ ⊤)
    (h : ∀ lam a, IsCentralBlockDecomp p r α f lam a → A ≤ C * ∑' k : ℕ, ‖lam k‖ₑ) :
    A ≤ C * eCentralBlockNorm p r α f := by
  rw [eCentralBlockNorm_def, ENNReal.mul_iInf_of_ne hC0 hC_top]
  refine le_iInf fun lam ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hC0 hC_top]
  refine le_iInf fun a ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hC0 hC_top]
  exact le_iInf (h lam a)

/-- Every central $(r, \alpha)$-block belongs to $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ and has
extended block norm at most $1$. -/
theorem eCentralBlockNorm_le_one_of_isCentralBlock {r α : ℝ} {b : ℚ_[p] → ℂ}
    (hb : IsCentralBlock p r α b) : eCentralBlockNorm p r α b ≤ 1 := by
  let lam : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  let a : ℕ → ℚ_[p] → ℂ := fun k ↦ if k = 0 then b else 0
  have hdec : IsCentralBlockDecomp p r α b lam a := by
    refine ⟨⟨1, ?_⟩, fun k ↦ ?_, Eventually.of_forall fun x ↦ ?_⟩
    · convert hasSum_single (f := fun k : ℕ ↦ ‖lam k‖) 0 (fun k hk ↦ by simp [lam, hk]) using 1
      simp [lam]
    · by_cases hk : k = 0
      · simpa [a, hk] using hb
      · change IsCentralBlock p r α (if k = 0 then b else 0)
        rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]; exact isCentralBlock_zero p r α
    · convert hasSum_single (f := fun k : ℕ ↦ lam k • a k x) 0 (fun k hk ↦ by simp [lam, hk])
        using 1
      simp [lam, a]
  refine (eCentralBlockNorm_le_of_isCentralBlockDecomp p hdec).trans ?_
  rw [tsum_eq_single 0 (fun k hk ↦ by simp [lam, hk])]; simp [lam]

/-- Every central $(r, \alpha)$-block belongs to $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$. -/
theorem IsCentralBlock.memCentralBlock {r α : ℝ} {b : ℚ_[p] → ℂ}
    (hb : IsCentralBlock p r α b) : MemCentralBlock p r α b :=
  ⟨hb.1, (eCentralBlockNorm_le_one_of_isCentralBlock p hb).trans_lt ENNReal.one_lt_top⟩

/-- Every central $(r, \alpha)$-block $b$ satisfies $\|b\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)}
\le 1$. -/
theorem centralBlockNorm_le_one_of_isCentralBlock {r α : ℝ} {b : ℚ_[p] → ℂ}
    (hb : IsCentralBlock p r α b) : centralBlockNorm p r α b ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top
    (eCentralBlockNorm_le_one_of_isCentralBlock p hb)).trans_eq ENNReal.toReal_one

/-- Almost-everywhere congruence invariance of `IsCentralBlockDecomp`. -/
theorem IsCentralBlockDecomp.congr_ae {r α : ℝ} {f g : ℚ_[p] → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → ℚ_[p] → ℂ}
    (hdec : IsCentralBlockDecomp p r α f lam a) (hfg : f =ᵐ[padicHaar p] g) :
    IsCentralBlockDecomp p r α g lam a :=
  ⟨hdec.1, hdec.2.1, by filter_upwards [hdec.2.2, hfg] with _ hx hxeq; rwa [← hxeq]⟩

private lemma eCentralBlockNorm_congr_ae_le {r α : ℝ} {f g : ℚ_[p] → ℂ}
    (hfg : f =ᵐ[padicHaar p] g) : eCentralBlockNorm p r α f ≤ eCentralBlockNorm p r α g := by
  rw [eCentralBlockNorm_def]
  exact le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hdec ↦
    eCentralBlockNorm_le_of_isCentralBlockDecomp p (hdec.congr_ae p hfg.symm)

/-- Almost-everywhere congruence invariance of `eCentralBlockNorm`. -/
theorem eCentralBlockNorm_congr_ae {r α : ℝ} {f g : ℚ_[p] → ℂ} (hfg : f =ᵐ[padicHaar p] g) :
    eCentralBlockNorm p r α f = eCentralBlockNorm p r α g :=
  le_antisymm (eCentralBlockNorm_congr_ae_le p hfg) (eCentralBlockNorm_congr_ae_le p hfg.symm)

/-- `eCentralBlockNorm` of $0$ vanishes. -/
@[simp, grind =] theorem eCentralBlockNorm_zero (r α : ℝ) :
    eCentralBlockNorm p r α (0 : ℚ_[p] → ℂ) = 0 := by
  rw [← nonpos_iff_eq_zero]
  simpa using eCentralBlockNorm_le_of_isCentralBlockDecomp p
    (⟨by simp, fun _ ↦ isCentralBlock_zero p r α, Eventually.of_forall fun _ ↦ by simp⟩ :
      IsCentralBlockDecomp p r α 0 (fun _ ↦ 0) (fun _ ↦ 0))

/-- Homogeneous scalar multiplication inequality for `eCentralBlockNorm` over a normed ring. -/
theorem eCentralBlockNorm_smul_le {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ]
    [IsBoundedSMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] (r α : ℝ) (c : 𝕜) (f : ℚ_[p] → ℂ) :
    eCentralBlockNorm p r α (c • f) ≤ ‖c‖ₑ * eCentralBlockNorm p r α f := by
  by_cases hc0 : ‖c‖ₑ = 0
  · rw [hc0, zero_mul, nonpos_iff_eq_zero, eNorm_eq_zero.mp hc0, zero_smul, eCentralBlockNorm_zero]
  refine le_mul_eCentralBlockNorm_of_forall_decomp p hc0 eNorm_ne_top fun lam a hdec ↦ ?_
  have hdec_c : IsCentralBlockDecomp p r α (c • f) (fun k ↦ c • lam k) a :=
    ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_smul_le c (lam k))
      (hdec.1.mul_left ‖c‖), hdec.2.1,
      hdec.2.2.mono fun _ hx ↦ by simpa only [Pi.smul_apply, smul_assoc] using hx.const_smul c⟩
  refine (eCentralBlockNorm_le_of_isCentralBlockDecomp p hdec_c).trans ?_
  rw [← ENNReal.tsum_mul_left]
  exact CompleteLattice.summable.tsum_le_tsum (fun k ↦ eNorm_smul_le) CompleteLattice.summable

/-- Homogeneous scalar multiplication for `eCentralBlockNorm`. -/
theorem eCentralBlockNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 ℂ]
    [NormSMulClass 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] (r α : ℝ) (c : 𝕜) (f : ℚ_[p] → ℂ) :
    eCentralBlockNorm p r α (c • f) = ‖c‖ₑ * eCentralBlockNorm p r α f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine le_antisymm (eCentralBlockNorm_smul_le p r α c f) ?_
  have hinv := eCentralBlockNorm_smul_le p r α c⁻¹ (c • f)
  rw [inv_smul_smul₀ hc] at hinv
  calc ‖c‖ₑ * eCentralBlockNorm p r α f
    _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * eCentralBlockNorm p r α (c • f)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (‖c‖ₑ * ‖c⁻¹‖ₑ) * eCentralBlockNorm p r α (c • f) := (mul_assoc _ _ _).symm
    _ = eCentralBlockNorm p r α (c • f) := by
        rw [← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

/-- `eCentralBlockNorm` is invariant under negation. -/
@[simp, grind =] theorem eCentralBlockNorm_neg (r α : ℝ) (f : ℚ_[p] → ℂ) :
    eCentralBlockNorm p r α (-f) = eCentralBlockNorm p r α f := by
  rw [← neg_one_smul ℂ f, eCentralBlockNorm_smul, eNorm_neg, eNorm_one, one_mul]

private lemma hasSum_sum_elim {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {g₁ g₂ : ℕ → M} {a₁ a₂ : M} (h₁ : HasSum g₁ a₁) (h₂ : HasSum g₂ a₂) :
    HasSum (Sum.elim g₁ g₂) (a₁ + a₂) :=
  HasSum.sum (f := Sum.elim g₁ g₂) h₁ h₂

private lemma summable_sum_elim {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {g₁ g₂ : ℕ → M} (h₁ : Summable g₁) (h₂ : Summable g₂) :
    Summable (Sum.elim g₁ g₂) :=
  (hasSum_sum_elim h₁.hasSum h₂.hasSum).summable

private lemma tsum_sum_elim_ennreal (g₁ g₂ : ℕ → ℝ≥0∞) :
    (∑' s : ℕ ⊕ ℕ, Sum.elim g₁ g₂ s) = (∑' k : ℕ, g₁ k) + ∑' k : ℕ, g₂ k :=
  (hasSum_sum_elim CompleteLattice.summable.hasSum CompleteLattice.summable.hasSum).tsum_eq

/-- Subadditivity (triangle inequality) for `eCentralBlockNorm`. -/
theorem eCentralBlockNorm_add_le (r α : ℝ) (f g : ℚ_[p] → ℂ) :
    eCentralBlockNorm p r α (f + g) ≤
      eCentralBlockNorm p r α f + eCentralBlockNorm p r α g := by
  by_cases hf_top : eCentralBlockNorm p r α f = ⊤
  · simp [hf_top]
  by_cases hg_top : eCentralBlockNorm p r α g = ⊤
  · simp [hg_top]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofNat_ne_top
  obtain ⟨lam₁, a₁, hdec₁, hlt₁⟩ := exists_isCentralBlockDecomp_tsum_lt p
    (ENNReal.lt_add_right hf_top hε2.ne')
  obtain ⟨lam₂, a₂, hdec₂, hlt₂⟩ := exists_isCentralBlockDecomp_tsum_lt p
    (ENNReal.lt_add_right hg_top hε2.ne')
  obtain ⟨e, -⟩ : ∃ e : ℕ ⊕ ℕ ≃ ℕ, True := ⟨Equiv.natSumNatEquivNat, trivial⟩
  let lam : ℕ → ℂ := Sum.elim lam₁ lam₂ ∘ e.symm
  let a : ℕ → ℚ_[p] → ℂ := Sum.elim a₁ a₂ ∘ e.symm
  have hdec : IsCentralBlockDecomp p r α (f + g) lam a := by
    refine ⟨?_, fun k ↦ ?_, ?_⟩
    · have hfun : (fun k : ℕ ↦ ‖lam k‖) =
          (Sum.elim (fun k ↦ ‖lam₁ k‖) (fun k ↦ ‖lam₂ k‖)) ∘ e.symm := by
        ext k; simp only [lam, Function.comp_apply]; rcases e.symm k with j | j <;> rfl
      rw [hfun, e.symm.summable_iff]; exact summable_sum_elim hdec₁.1 hdec₂.1
    · dsimp only [a, Function.comp_apply]; rcases e.symm k with j | j
      · exact hdec₁.2.1 j
      · exact hdec₂.2.1 j
    · filter_upwards [hdec₁.2.2, hdec₂.2.2] with x hx₁ hx₂
      have hfun : (fun k : ℕ ↦ lam k • a k x) =
          (Sum.elim (fun k ↦ lam₁ k • a₁ k x) (fun k ↦ lam₂ k • a₂ k x)) ∘ e.symm := by
        ext k; simp only [lam, a, Function.comp_apply]; rcases e.symm k with j | j <;> rfl
      rw [hfun, e.symm.hasSum_iff]; exact hasSum_sum_elim hx₁ hx₂
  have htsum_eq : (∑' k : ℕ, ‖lam k‖ₑ) = (∑' k : ℕ, ‖lam₁ k‖ₑ) + (∑' k : ℕ, ‖lam₂ k‖ₑ) := by
    have hfun : ∀ k : ℕ, ‖lam k‖ₑ =
        (Sum.elim (fun j ↦ ‖lam₁ j‖ₑ) (fun j ↦ ‖lam₂ j‖ₑ)) (e.symm k) := by
      intro k; simp only [lam, Function.comp_apply]; rcases e.symm k with j | j <;> rfl
    simp_rw [hfun]; rw [tsum_comp_eq_tsum_of_equiv e.symm, tsum_sum_elim_ennreal]
  calc eCentralBlockNorm p r α (f + g)
    _ ≤ ∑' k : ℕ, ‖lam k‖ₑ := eCentralBlockNorm_le_of_isCentralBlockDecomp p hdec
    _ = (∑' k : ℕ, ‖lam₁ k‖ₑ) + (∑' k : ℕ, ‖lam₂ k‖ₑ) := htsum_eq
    _ ≤ (eCentralBlockNorm p r α f + (ε : ℝ≥0∞) / 2) +
          (eCentralBlockNorm p r α g + (ε : ℝ≥0∞) / 2) := add_le_add hlt₁.le hlt₂.le
    _ = eCentralBlockNorm p r α f + eCentralBlockNorm p r α g + ε := by
        rw [add_add_add_comm, ENNReal.add_halves]

/-- Single-block $L^r$ bound away from a central ball $B^m$: if $\alpha \ge 0$ and
$K \subseteq (B^m)^c$, every central $(r, \alpha)$-block $b$ satisfies
$\|b\|_{L^r(K)} \le |B^m|^{-\alpha}$. -/
theorem IsCentralBlock.eLpNorm_restrict_compl_centralBall_le
    {r α : ℝ} (hα : 0 ≤ α) {K : Set ℚ_[p]} {m : ℤ} (hKm : K ⊆ (centralBall p m)ᶜ)
    {b : ℚ_[p] → ℂ} (hb : IsCentralBlock p r α b) :
    eLpNorm b (ENNReal.ofReal r) ((padicHaar p).restrict K) ≤
      (padicHaar p (centralBall p m)) ^ (-α) := by
  rcases hb with ⟨_, n, hsupp, hnorm⟩
  rcases le_or_gt n m with hnm | hmn
  · have hzero : b =ᵐ[(padicHaar p).restrict K] 0 := by
      refine ae_restrict_of_ae_restrict_of_subset hKm ?_
      change ∀ᵐ x ∂((padicHaar p).restrict (centralBall p m)ᶜ), b x = 0
      rw [ae_restrict_iff' (measurableSet_centralBall p m).compl]
      refine Eventually.of_forall fun x hx ↦ ?_
      by_contra hbx; exact hx (centralBall_mono p hnm (hsupp (Function.mem_support.mpr hbx)))
    rw [eLpNorm_congr_ae hzero, eLpNorm_zero]; exact (by positivity)
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hnorm.trans ?_)
    rw [padicHaar_centralBall, padicHaar_centralBall,
      nat_rpow_zpow_eq_ofReal p n, nat_rpow_zpow_eq_ofReal p m,
      ENNReal.ofReal_rpow_of_pos (zpow_pos (prime_pos p) n),
      ENNReal.ofReal_rpow_of_pos (zpow_pos (prime_pos p) m)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_intCast (p : ℝ) n, ← Real.rpow_intCast (p : ℝ) m,
      ← Real.rpow_mul (prime_pos p).le, ← Real.rpow_mul (prime_pos p).le]
    refine Real.rpow_le_rpow_of_exponent_le (one_lt_prime_real p).le ?_
    have hmn_real : (m : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hmn.le
    nlinarith

/-- Extended $L^r(K)$ bound in terms of `eCentralBlockNorm` for $1 \le r$, $\alpha \ge 0$, and
any set $K \subseteq (B^m)^c$. -/
theorem eLpNorm_restrict_compl_centralBall_le_mul_eCentralBlockNorm
    {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α) {K : Set ℚ_[p]} {m : ℤ} (hKm : K ⊆ (centralBall p m)ᶜ)
    (f : ℚ_[p] → ℂ) :
    eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict K) ≤
      (padicHaar p (centralBall p m)) ^ (-α) * eCentralBlockNorm p r α f := by
  refine le_mul_eCentralBlockNorm_of_forall_decomp p
    (padicHaar_centralBall_rpow_ne_zero p (-α) m) (padicHaar_centralBall_rpow_ne_top p (-α) m)
    fun lam a hdec ↦ ?_
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hS (N : ℕ) :
      eLpNorm (fun x ↦ ∑ k ∈ Finset.range N, lam k • a k x) (ENNReal.ofReal r)
          ((padicHaar p).restrict K) ≤
        (padicHaar p (centralBall p m)) ^ (-α) * ∑ k ∈ Finset.range N, ‖lam k‖ₑ := by
    rw [show (fun x ↦ ∑ k ∈ Finset.range N, lam k • a k x) =
        ∑ k ∈ Finset.range N, fun x ↦ lam k • a k x by ext x; simp]
    calc eLpNorm (∑ k ∈ Finset.range N, fun x ↦ lam k • a k x) (ENNReal.ofReal r)
            ((padicHaar p).restrict K)
      _ ≤ ∑ k ∈ Finset.range N,
            eLpNorm (fun x ↦ lam k • a k x) (ENNReal.ofReal r) ((padicHaar p).restrict K) :=
          eLpNorm_sum_le hr1
      _ ≤ ∑ k ∈ Finset.range N,
            ‖lam k‖ₑ * eLpNorm (a k) (ENNReal.ofReal r) ((padicHaar p).restrict K) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simpa only [Pi.smul_def] using eLpNorm_const_smul_le (c := lam k)
      _ ≤ ∑ k ∈ Finset.range N, ‖lam k‖ₑ * (padicHaar p (centralBall p m)) ^ (-α) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (hdec.2.1 k).eLpNorm_restrict_compl_centralBall_le p hα hKm
      _ = (padicHaar p (centralBall p m)) ^ (-α) * ∑ k ∈ Finset.range N, ‖lam k‖ₑ := by
          rw [← Finset.sum_mul, mul_comm]
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun N ↦
      (hS N).trans (mul_le_mul_of_nonneg_left (sum_le_tsum (Finset.range N)) (by positivity)))
    (fun _ ↦ (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (hdec.2.1 k).1.const_smul (lam k)).restrict)
    (aestronglyMeasurable_of_isCentralBlockDecomp p hdec).restrict
    ((ae_restrict_of_ae hdec.2.2).mono fun _ hx ↦ hx.tendsto_sum_nat)

/-- Every function $f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ with $1 \le r$ and $\alpha \ge 0$
is locally $L^r$ integrable on every compact subset $K \subseteq \mathbb{Q}_p^*$. -/
theorem MemCentralBlock.memLp_compact_punctured {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α)
    {f : ℚ_[p] → ℂ} (hf : MemCentralBlock p r α f)
    {K : Set ℚ_[p]} (hK : IsCompact K) (hK0 : K ⊆ puncturedPadic p) :
    MemLp f (ENNReal.ofReal r) ((padicHaar p).restrict K) := by
  obtain ⟨m, _, _, hmM⟩ :=
    exists_centralBall_annulus_of_isCompact_subset_puncturedPadic p hK hK0
  rw [memLp_iff]
  exact (eLpNorm_restrict_compl_centralBall_le_mul_eCentralBlockNorm p hr hα
    (hmM.trans (Set.sdiff_subset_compl _ _)) f).trans_lt
      (ENNReal.mul_lt_top (padicHaar_centralBall_rpow_ne_top p (-α) m).lt_top hf.2)

private lemma exists_mem_centralBall_annulus_of_ne_zero {x : ℚ_[p]} (hx0 : x ≠ 0) :
    ∃ N : ℕ, x ∈ centralBall p (N : ℤ) \ centralBall p (-(N : ℤ)) := by
  obtain ⟨k₁, hxk₁⟩ := mem_iUnion.mp (Eq.subset (iUnion_centralBall p).symm (mem_univ x))
  have hnot : x ∉ ⋂ k : ℤ, centralBall p k := by rw [iInter_centralBall]; simpa using hx0
  obtain ⟨k₂, hxk₂⟩ := by simpa only [mem_iInter, not_forall] using hnot
  set N : ℕ := max k₁.natAbs k₂.natAbs
  have hNk₂ : -(N : ℤ) ≤ k₂ := by
    have : -k₂ ≤ k₂.natAbs := by omega
    omega
  exact ⟨N, centralBall_mono p (Int.le_natAbs.trans (by omega)) hxk₁,
    fun hxm ↦ hxk₂ (centralBall_mono p hNk₂ hxm)⟩

/-- For $1 \le r$ and $\alpha \ge 0$, `eCentralBlockNorm p r α f = 0` iff $f = 0$ almost
everywhere. -/
theorem eCentralBlockNorm_eq_zero_iff {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α) {f : ℚ_[p] → ℂ} :
    eCentralBlockNorm p r α f = 0 ↔ f =ᵐ[padicHaar p] 0 := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hr)).ne'
  refine ⟨fun h0 ↦ ?_,
    fun h0 ↦ (eCentralBlockNorm_congr_ae p h0).trans (eCentralBlockNorm_zero p r α)⟩
  have hk0 (N : ℕ) :
      f =ᵐ[(padicHaar p).restrict (centralBall p (N : ℤ) \ centralBall p (-(N : ℤ)))] 0 := by
    have hle := eLpNorm_restrict_compl_centralBall_le_mul_eCentralBlockNorm p hr hα
      (K := centralBall p (N : ℤ) \ centralBall p (-(N : ℤ)))
      (m := -(N : ℤ)) (Set.sdiff_subset_compl _ _) f
    rw [h0, mul_zero, nonpos_iff_eq_zero] at hle
    exact (eLpNorm_eq_zero_iff hr0).mp hle
  have hall : ∀ᵐ x ∂(padicHaar p), ∀ N : ℕ,
      x ∈ centralBall p (N : ℤ) \ centralBall p (-(N : ℤ)) → f x = 0 :=
    ae_all_iff.mpr fun N ↦ (ae_restrict_iff'
      ((measurableSet_centralBall p (N : ℤ)).diff (measurableSet_centralBall p (-(N : ℤ))))).mp
      (hk0 N)
  filter_upwards [hall, padicHaar_compl_zero_ae p] with x hx hx0
  obtain ⟨N, hN⟩ := exists_mem_centralBall_annulus_of_ne_zero p (by simpa using hx0)
  exact hx N hN

/-- Almost-everywhere absolute summability and convergence of any series of central
$(r, \alpha)$-blocks with $\sum_{k=0}^\infty \|\lambda_k\| < \infty$ when $1 \le r$ and
$\alpha \ge 0$. -/
theorem exists_hasSum_ae_of_summable_blocks {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α)
    {lam : ℕ → ℂ} (hlam : Summable (fun k ↦ ‖lam k‖))
    {a : ℕ → ℚ_[p] → ℂ} (ha : ∀ k, IsCentralBlock p r α (a k)) :
    ∃ f : ℚ_[p] → ℂ, IsCentralBlockDecomp p r α f lam a := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hsum_ann (N : ℕ) :
      ∀ᵐ x ∂((padicHaar p).restrict (centralBall p (N : ℤ) \ centralBall p (-(N : ℤ)))),
        Summable (fun k ↦ lam k • a k x) := by
    let AN : Set ℚ_[p] := centralBall p (N : ℤ) \ centralBall p (-(N : ℤ))
    let μN : Measure ℚ_[p] := (padicHaar p).restrict AN
    have hAN_fin : μN Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Set.sdiff_subset).trans_lt (padicHaar_centralBall_ne_top p (N : ℤ)).lt_top
    have hae_enorm (k : ℕ) : AEMeasurable (fun x ↦ ‖lam k • a k x‖ₑ) μN :=
      ((ha k).1.const_smul (lam k)).restrict.eNorm
    have hterm_le (k : ℕ) :
        ∫⁻ x, ‖lam k • a k x‖ₑ ∂μN ≤
          ‖lam k‖ₑ * (padicHaar p (centralBall p (-(N : ℤ)))) ^ (-α) *
            (μN Set.univ) ^ (1 - 1 / r) := by
      have h1 : ∫⁻ x, ‖lam k • a k x‖ₑ ∂μN = eLpNorm (fun x ↦ lam k • a k x) 1 μN :=
        (eLpNorm_one_eq_lintegral_eNorm ((ha k).1.const_smul (lam k)).restrict).symm
      rw [h1]
      have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μN) hr1
        ((ha k).1.const_smul (lam k)).restrict
      rw [ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal (zero_le_one.trans hr)] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      calc eLpNorm (fun x ↦ lam k • a k x) (ENNReal.ofReal r) μN
        _ ≤ ‖lam k‖ₑ * eLpNorm (a k) (ENNReal.ofReal r) μN := by
            simpa only [Pi.smul_def] using eLpNorm_const_smul_le (c := lam k)
        _ ≤ ‖lam k‖ₑ * (padicHaar p (centralBall p (-(N : ℤ)))) ^ (-α) :=
            mul_le_mul_of_nonneg_left ((ha k).eLpNorm_restrict_compl_centralBall_le p hα
              (K := AN) (m := -(N : ℤ)) (Set.sdiff_subset_compl _ _)) (by positivity)
    have htsum_lt : ∫⁻ x, ∑' k : ℕ, ‖lam k • a k x‖ₑ ∂μN < ⊤ := by
      rw [lintegral_tsum hae_enorm]
      refine (CompleteLattice.summable.tsum_le_tsum hterm_le CompleteLattice.summable).trans_lt ?_
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
      refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (tsum_enorm_lt_top_of_summable hlam)
        (padicHaar_centralBall_rpow_ne_top p (-α) (-(N : ℤ))).lt_top) ?_
      exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (div_le_self zero_le_one hr)) hAN_fin.ne
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hae_enorm) htsum_lt.ne] with x hx
    exact Summable.of_eNorm hx.ne
  have hall : ∀ᵐ x ∂(padicHaar p), ∀ N : ℕ,
      x ∈ centralBall p (N : ℤ) \ centralBall p (-(N : ℤ)) →
        Summable (fun k ↦ lam k • a k x) :=
    ae_all_iff.mpr fun N ↦ (ae_restrict_iff'
      ((measurableSet_centralBall p (N : ℤ)).diff (measurableSet_centralBall p (-(N : ℤ))))).mp
      (hsum_ann N)
  have hae_sum : ∀ᵐ x ∂(padicHaar p), Summable (fun k ↦ lam k • a k x) := by
    filter_upwards [hall, padicHaar_compl_zero_ae p] with x hx hx0
    obtain ⟨N, hN⟩ := exists_mem_centralBall_annulus_of_ne_zero p (by simpa using hx0)
    exact hx N hN
  refine ⟨fun x ↦ ∑' k : ℕ, lam k • a k x, hlam, ha, ?_⟩
  filter_upwards [hae_sum] with x hx
  exact hx.hasSum

private lemma tsum_inv_two_pow_succ : (∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (j + 1)) = 1 := by
  have heq : (fun j : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (j + 1)) =
      fun j ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ j := funext fun j ↦ pow_succ' _ j
  rw [heq, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h12 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    calc (1 : ℝ≥0∞) - 2⁻¹ = (2⁻¹ + 2⁻¹) - 2⁻¹ := by rw [ENNReal.inv_two_add_inv_two]
      _ = 2⁻¹ := ENNReal.add_sub_cancel_left (by simp)
  rw [h12, inv_inv, ENNReal.inv_mul_cancel (by simp) (by simp)]

private lemma exists_ae_hasSum_of_tsum_eCentralBlockNorm_ne_top {r α : ℝ} (hr : 1 ≤ r)
    (hα : 0 ≤ α) {u : ℕ → ℚ_[p] → ℂ}
    (htop : (∑' j : ℕ, eCentralBlockNorm p r α (u j)) ≠ ⊤) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ f_lim : ℚ_[p] → ℂ, MemCentralBlock p r α f_lim ∧
      eCentralBlockNorm p r α f_lim ≤ (∑' j : ℕ, eCentralBlockNorm p r α (u j)) + ε ∧
      ∀ᵐ x ∂(padicHaar p), HasSum (fun j ↦ u j x) (f_lim x) := by
  have hterm_lt_top (j : ℕ) : eCentralBlockNorm p r α (u j) < ⊤ :=
    (le_tsum (fun k ↦ eCentralBlockNorm p r α (u k)) j).trans_lt (lt_top_iff_ne_top.mpr htop)
  let δ : ℕ → ℝ≥0∞ := fun j ↦ (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (j + 1)
  have hδ_pos (j : ℕ) : 0 < δ j :=
    ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne' (ENNReal.pow_ne_zero (by simp) _)
  choose lam a hdec_j hsum_j using fun j ↦
    exists_isCentralBlockDecomp_tsum_lt p (ENNReal.lt_add_right (hterm_lt_top j).ne (hδ_pos j).ne')
  obtain ⟨e, -⟩ : ∃ e : ℕ × ℕ ≃ ℕ, True := ⟨Nat.pairEquiv, trivial⟩
  let Λ : ℕ → ℂ := fun m ↦ lam (e.symm m).1 (e.symm m).2
  let A : ℕ → ℚ_[p] → ℂ := fun m ↦ a (e.symm m).1 (e.symm m).2
  have hΛ_enorm : (∑' m : ℕ, ‖Λ m‖ₑ) ≤ (∑' j : ℕ, eCentralBlockNorm p r α (u j)) + ε := by
    have hprod_sum : (∑' m : ℕ, ‖Λ m‖ₑ) = ∑' j : ℕ, ∑' k : ℕ, ‖lam j k‖ₑ := by
      change (∑' m : ℕ, (fun q : ℕ × ℕ ↦ ‖lam q.1 q.2‖ₑ) (e.symm m)) = _
      rw [tsum_comp_eq_tsum_of_equiv e.symm (fun q : ℕ × ℕ ↦ ‖lam q.1 q.2‖ₑ), tsum_prod']
    rw [hprod_sum]
    calc ∑' j : ℕ, ∑' k : ℕ, ‖lam j k‖ₑ
      _ ≤ ∑' j : ℕ, (eCentralBlockNorm p r α (u j) + δ j) :=
          CompleteLattice.summable.tsum_le_tsum (fun j ↦ (hsum_j j).le) CompleteLattice.summable
      _ = (∑' j : ℕ, eCentralBlockNorm p r α (u j)) + ∑' j : ℕ, δ j :=
          CompleteLattice.summable.tsum_add CompleteLattice.summable
      _ = (∑' j : ℕ, eCentralBlockNorm p r α (u j)) + ε := by
          dsimp only [δ]; rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_succ, mul_one]
  have hΛ_summable : Summable (fun m : ℕ ↦ ‖Λ m‖) := by
    rw [← tsum_eNorm_ne_top_iff_summable_norm]
    exact (hΛ_enorm.trans_lt (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr htop, ENNReal.coe_lt_top⟩)).ne
  obtain ⟨f_lim, hf_lim⟩ :=
    exists_hasSum_ae_of_summable_blocks p hr hα hΛ_summable fun m ↦ (hdec_j _).2.1 _
  refine ⟨f_lim, (memCentralBlock_iff_exists_decomp p).mpr ⟨Λ, A, hf_lim⟩,
    (eCentralBlockNorm_le_of_isCentralBlockDecomp p hf_lim).trans hΛ_enorm, ?_⟩
  filter_upwards [hf_lim.2.2, ae_all_iff.mpr fun j ↦ (hdec_j j).2.2] with x hlimx hjx
  have hfun : (fun m : ℕ ↦ Λ m • A m x) =
      (fun q : ℕ × ℕ ↦ lam q.1 q.2 • a q.1 q.2 x) ∘ e.symm := rfl
  rw [hfun] at hlimx
  exact (e.symm.hasSum_iff.mp hlimx).prod_fiberwise hjx

/-- Countable subadditivity for `eCentralBlockNorm` when $1 \le r$ and $\alpha \ge 0$: if
$f(x) = \sum_{j=0}^\infty u_j(x)$ a.e. and $\sum_{j=0}^\infty \|u_j\|_{\mathfrak{B}_{r,\alpha}}
< \infty$, then $\|f\|_{\mathfrak{B}_{r,\alpha}} \le \sum_{j=0}^\infty
\|u_j\|_{\mathfrak{B}_{r,\alpha}}$. -/
theorem eCentralBlockNorm_tsum_le {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α)
    {u : ℕ → ℚ_[p] → ℂ} {f : ℚ_[p] → ℂ}
    (hf : ∀ᵐ x ∂(padicHaar p), HasSum (fun j ↦ u j x) (f x)) :
    eCentralBlockNorm p r α f ≤ ∑' j : ℕ, eCentralBlockNorm p r α (u j) := by
  by_cases htop : (∑' j : ℕ, eCentralBlockNorm p r α (u j)) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨f_lim, _, hnorm, hae⟩ :=
    exists_ae_hasSum_of_tsum_eCentralBlockNorm_ne_top p hr hα htop hε
  have hf_eq : f =ᵐ[padicHaar p] f_lim := by
    filter_upwards [hf, hae] with x hfx hlimx using hfx.unique hlimx
  exact (eCentralBlockNorm_congr_ae p hf_eq).trans_le hnorm

end CentralBlock

/-! ### Singularity Counterexample at $0 \in \mathbb{Q}_p$ -/

section OriginCounterexample

variable (p : ℕ) [Fact p.Prime]

/-- Explicit central $(r, \alpha)$-block supported on the sphere $S^{-(k+1)} \subseteq B^{-(k+1)}$
with $L^r$ norm exactly $|B^{-(k+1)}|^{-\alpha} = p^{(k+1)\alpha}$. -/
@[expose]
noncomputable def originSingularBlock (r α : ℝ) (k : ℕ) : ℚ_[p] → ℂ :=
  (centralSphere p (-(k + 1 : ℤ))).indicator fun _ ↦
    ((((1 - (p : ℝ)⁻¹) ^ (-1 / r) * ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 / r - α)) : ℝ) : ℂ)

theorem originSingularBlock_def (r α : ℝ) (k : ℕ) :
    originSingularBlock p r α k =
      (centralSphere p (-(k + 1 : ℤ))).indicator fun _ ↦
        ((((1 - (p : ℝ)⁻¹) ^ (-1 / r) * ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 / r - α)) : ℝ) : ℂ) :=
  rfl

/-- Every `originSingularBlock p r α k` ($0 < r$) is a central $(r, \alpha)$-block with support in
$B^{-(k+1)}$. -/
theorem isCentralBlock_originSingularBlock {r : ℝ} (hr : 0 < r) (α : ℝ) (k : ℕ) :
    IsCentralBlock p r α (originSingularBlock p r α k) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨(measurable_const.indicator (measurableSet_centralSphere p _)).aestronglyMeasurable,
    -(k + 1 : ℤ), fun x hx ↦ ?_, ?_⟩
  · rw [Function.mem_support] at hx
    have hxs : x ∈ centralSphere p (-(k + 1 : ℤ)) := by
      by_contra hnot; exact hx (Set.indicator_of_notMem hnot _)
    rw [centralSphere_eq_sdiff] at hxs; exact hxs.1
  · set c : ℝ := (1 - (p : ℝ)⁻¹) ^ (-1 / r) * ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 / r - α)
    have hc_nonneg : 0 ≤ c := by
      have := one_sub_prime_inv_pos_real p
      have := zpow_pos (prime_pos p) (-(k + 1 : ℤ)); positivity
    rw [originSingularBlock_def,
      eLpNorm_indicator_const (measurableSet_centralSphere p _).nullMeasurableSet hr0 hr_top,
      padicHaar_centralSphere]
    have h1_sub : (1 - (p : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 - (p : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_inv_of_pos (prime_pos p), ENNReal.ofReal_natCast]
    have hc_enorm : ‖(c : ℂ)‖ₑ = ENNReal.ofReal c := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
    rw [hc_enorm, ENNReal.toReal_ofReal hr.le, nat_rpow_zpow_eq_ofReal p (-(k + 1 : ℤ)),
      h1_sub, ← ENNReal.ofReal_mul (zpow_pos (prime_pos p) _).le,
      ENNReal.ofReal_rpow_of_pos (mul_pos (zpow_pos (prime_pos p) _)
        (one_sub_prime_inv_pos_real p)),
      ← ENNReal.ofReal_mul hc_nonneg,
      padicHaar_centralBall, nat_rpow_zpow_eq_ofReal p (-(k + 1 : ℤ)),
      ENNReal.ofReal_rpow_of_pos (zpow_pos (prime_pos p) _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h1p : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := one_sub_prime_inv_pos_real p
    have hpk : (0 : ℝ) < (p : ℝ) ^ (-(k + 1 : ℤ)) := zpow_pos (prime_pos p) _
    rw [Real.mul_rpow hpk.le h1p.le]
    have h1p_mul : (1 - (p : ℝ)⁻¹) ^ (-1 / r) * (1 - (p : ℝ)⁻¹) ^ (1 / r) = 1 := by
      rw [← Real.rpow_add h1p, neg_div, neg_add_cancel, Real.rpow_zero]
    have hpk_mul : ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 / r - α) *
        ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (1 / r) = ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-α) := by
      rw [← Real.rpow_add hpk]; congr 1; ring
    dsimp only [c]
    calc ((1 - (p : ℝ)⁻¹) ^ (-1 / r) * ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 / r - α)) *
          (((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (1 / r) * (1 - (p : ℝ)⁻¹) ^ (1 / r))
      _ = ((1 - (p : ℝ)⁻¹) ^ (-1 / r) * (1 - (p : ℝ)⁻¹) ^ (1 / r)) *
            (((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 / r - α) *
              ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (1 / r)) := by ring
      _ = ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-α) := by rw [h1p_mul, hpk_mul, one_mul]

/-- Series of shrinking-radius central $(r, \alpha)$-blocks with $\lambda_k = (k + 1)^{-2}$
converging everywhere on $\mathbb{Q}_p$ while failing $L^r(B^0)$ when $\alpha > 0$. -/
@[expose]
noncomputable def originSingularBlockSeries (r α : ℝ) (x : ℚ_[p]) : ℂ :=
  ∑' k : ℕ, (((k + 1 : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) * originSingularBlock p r α k x

theorem originSingularBlockSeries_def (r α : ℝ) (x : ℚ_[p]) :
    originSingularBlockSeries p r α x =
      ∑' k : ℕ, (((k + 1 : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) * originSingularBlock p r α k x := rfl

private lemma originSingularBlockSeries_eq_on_sphere (r α : ℝ) (k : ℕ) {x : ℚ_[p]}
    (hx : x ∈ centralSphere p (-(k + 1 : ℤ))) :
    originSingularBlockSeries p r α x =
      ((((k + 1 : ℝ) ^ (-2 : ℝ) * (1 - (p : ℝ)⁻¹) ^ (-1 / r) *
        ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 / r - α)) : ℝ) : ℂ) := by
  rw [originSingularBlockSeries_def, tsum_eq_single k]
  · rw [originSingularBlock_def, Set.indicator_of_mem hx]; push_cast; ring
  · intro m hmk
    refine mul_eq_zero_of_right _ (Set.indicator_of_notMem (fun hxm ↦ hmk ?_) _)
    have hinj : (-(m + 1 : ℤ)) = (-(k + 1 : ℤ)) := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_centralSphere p hne) hxm hx
    omega

private lemma summable_neg_two_real : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-2 : ℝ))) :=
  ((summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ))).mpr
    (Real.summable_nat_rpow.mpr (by norm_num))).congr fun _ ↦ by push_cast; rfl

/-- For every $r > 0$ and $\alpha \in \mathbb{R}$, `originSingularBlockSeries p r α` admits a
central $(r, \alpha)$-block decomposition converging everywhere on $\mathbb{Q}_p$, and therefore
belongs to `MemCentralBlock p r α`. -/
theorem memCentralBlock_originSingularBlockSeries {r : ℝ} (hr : 0 < r) (α : ℝ) :
    MemCentralBlock p r α (originSingularBlockSeries p r α) := by
  refine (memCentralBlock_iff_exists_decomp p).mpr ?_
  refine ⟨fun k ↦ (((k + 1 : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ), originSingularBlock p r α, ?_,
    fun k ↦ isCentralBlock_originSingularBlock p hr α k, Eventually.of_forall fun x ↦ ?_⟩
  · exact summable_neg_two_real.congr fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · by_cases hx : ∃ k : ℕ, x ∈ centralSphere p (-(k + 1 : ℤ))
    · rcases hx with ⟨k, hxk⟩
      rw [originSingularBlockSeries_eq_on_sphere p r α k hxk]
      convert hasSum_single (f := fun m : ℕ ↦
          (((m + 1 : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) • originSingularBlock p r α m x) k (fun m hmk ↦ ?_)
        using 1
      · simp only [smul_eq_mul, originSingularBlock_def, Set.indicator_of_mem hxk]; push_cast; ring
      · rw [smul_eq_mul, originSingularBlock_def, Set.indicator_of_notMem, mul_zero]
        intro hxm; apply hmk
        have hinj : (-(m + 1 : ℤ)) = (-(k + 1 : ℤ)) := by
          by_contra hne
          exact Set.disjoint_left.mp (pairwiseDisjoint_centralSphere p hne) hxm hxk
        omega
    · push Not at hx
      have h0 : ∀ k : ℕ,
          (((k + 1 : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) • originSingularBlock p r α k x = 0 := fun k ↦ by
        rw [smul_eq_mul, originSingularBlock_def, Set.indicator_of_notMem (hx k), mul_zero]
      have hts0 : originSingularBlockSeries p r α x = 0 := by
        rw [originSingularBlockSeries_def]
        simp_rw [show ∀ k : ℕ,
          (((k + 1 : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) * originSingularBlock p r α k x = 0 from h0,
          tsum_zero]
      rw [hts0]; simp_rw [h0]; exact hasSum_zero

/-- **Counterexample to literal $L^r_{\mathrm{loc}}(\mathbb{Q}_p)$ membership of convergent central
block series:** for every $r > 0$ and $\alpha > 0$, `originSingularBlockSeries p r α` belongs to
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ (`memCentralBlock_originSingularBlockSeries`), yet
$\|f\|_{L^r(B^0)} = \infty$, so it is not in $L^r_{\mathrm{loc}}(\mathbb{Q}_p)$. -/
theorem not_memLp_originSingularBlockSeries_centralBall_zero
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ¬ MemLp (originSingularBlockSeries p r α) (ENNReal.ofReal r)
      ((padicHaar p).restrict (centralBall p 0)) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  intro hmem
  have hlint_lt :
      ∫⁻ x in centralBall p 0, ‖originSingularBlockSeries p r α x‖ₑ ^ r ∂(padicHaar p) < ⊤ := by
    have hpow := ENNReal.rpow_lt_top_of_nonneg hr.le hmem.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hmem.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
      ENNReal.rpow_one] at hpow
    exact hpow
  have hp1 : (1 : ℝ) < p := one_lt_prime_real p
  have hp_pos : (0 : ℝ) < p := prime_pos p
  have h1p : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := one_sub_prime_inv_pos_real p
  have hterm_ge (k : ℕ) :
      ENNReal.ofReal (((k + 1 : ℝ) ^ (-2 * r)) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (α * r))) ≤
        ∫⁻ x in centralSphere p (-(k + 1 : ℤ)),
          ‖originSingularBlockSeries p r α x‖ₑ ^ r ∂(padicHaar p) := by
    have hcongr : ∀ x ∈ centralSphere p (-(k + 1 : ℤ)),
        ‖originSingularBlockSeries p r α x‖ₑ ^ r =
          ENNReal.ofReal (((k + 1 : ℝ) ^ (-2 * r)) * (1 - (p : ℝ)⁻¹)⁻¹ *
            ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 - α * r)) := by
      intro x hx
      rw [originSingularBlockSeries_eq_on_sphere p r α k hx, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1
      have hpk : (0 : ℝ) < (p : ℝ) ^ (-(k + 1 : ℤ)) := zpow_pos hp_pos _
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul h1p.le, ← Real.rpow_mul hpk.le]
      have h_e2 : (1 - (p : ℝ)⁻¹) ^ ((-1 / r) * r) = (1 - (p : ℝ)⁻¹)⁻¹ := by
        rw [show (-1 / r) * r = -1 by field_simp [hr.ne'], Real.rpow_neg_one]
      have h_e3 : ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ ((-1 / r - α) * r) =
          ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 - α * r) := by congr 1; field_simp [hr.ne']
      rw [h_e2, h_e3]
    rw [setLIntegral_congr_fun (measurableSet_centralSphere p _) hcongr,
      setLIntegral_const, padicHaar_centralSphere]
    have h1_sub : (1 - (p : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 - (p : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_natCast]
    rw [nat_rpow_zpow_eq_ofReal p (-(k + 1 : ℤ)), h1_sub,
      ← ENNReal.ofReal_mul (zpow_pos hp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpk : (0 : ℝ) < (p : ℝ) ^ (-(k + 1 : ℤ)) := zpow_pos hp_pos _
    have hexp_p : (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (α * r)) =
        ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 - α * r) * (p : ℝ) ^ (-(k + 1 : ℤ)) := by
      conv_rhs => rhs; rw [(Real.rpow_one ((p : ℝ) ^ (-(k + 1 : ℤ)))).symm]
      rw [← Real.rpow_add hpk, ← Real.rpow_intCast (p : ℝ) (-(k + 1 : ℤ)),
        ← Real.rpow_mul hp_pos.le]
      congr 1; push_cast; ring
    rw [hexp_p]
    calc ((k + 1 : ℝ) ^ (-2 * r)) * (((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 - α * r) *
          (p : ℝ) ^ (-(k + 1 : ℤ)))
      _ = ((k + 1 : ℝ) ^ (-2 * r)) * ((1 - (p : ℝ)⁻¹)⁻¹ * (1 - (p : ℝ)⁻¹)) *
            (((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 - α * r) * (p : ℝ) ^ (-(k + 1 : ℤ))) := by
          rw [inv_mul_cancel₀ h1p.ne', mul_one]
      _ = (((k + 1 : ℝ) ^ (-2 * r)) * (1 - (p : ℝ)⁻¹)⁻¹ *
            ((p : ℝ) ^ (-(k + 1 : ℤ))) ^ (-1 - α * r)) *
            ((p : ℝ) ^ (-(k + 1 : ℤ)) * (1 - (p : ℝ)⁻¹)) := by ring
  have hlt_exp : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-2 * r)) *
      (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (α * r))) atTop atTop := by
    have h_a : 0 < Real.log p * (α * r) := mul_pos (Real.log_pos hp1) (mul_pos hα hr)
    have h_comp := (tendsto_exp_mul_div_rpow_atTop (2 * r) (Real.log p * (α * r)) h_a).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
        Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop)
    refine h_comp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k _
    rw [Function.comp_apply, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ k + 1),
      Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [show ((k : ℝ) + 1) ^ (-(2 * r)) = (k + 1 : ℝ) ^ (-2 * r) by congr 1; ring]
    congr 1; congr 1; push_cast; ring
  have hge_top : ∀ b : ℝ≥0∞, b < ⊤ →
      b < ∫⁻ x in centralBall p 0, ‖originSingularBlockSeries p r α x‖ₑ ^ r ∂(padicHaar p) := by
    intro b hb; lift b to ℝ≥0 using hb.ne
    obtain ⟨k, hk⟩ := (hlt_exp.eventually_gt_atTop (b : ℝ)).exists
    have hsub : centralSphere p (-(k + 1 : ℤ)) ⊆ centralBall p 0 := by
      rw [centralSphere_eq_sdiff]; exact Set.sdiff_subset.trans (centralBall_mono p (by omega))
    have hblt : (b : ℝ≥0∞) <
        ENNReal.ofReal (((k + 1 : ℝ) ^ (-2 * r)) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (α * r))) := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hk
    exact hblt.trans_le ((hterm_ge k).trans (lintegral_mono_set hsub))
  exact hlint_lt.ne (eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ hge_top c hc))

/-- Corollary: `originSingularBlockSeries p r α` fails $L^r_{\mathrm{loc}}(\mathbb{Q}_p)$
(compact local $L^r$ integrability) for every $r > 0$ and $\alpha > 0$. -/
theorem not_memLp_compact_originSingularBlockSeries
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ¬ ∀ K : Set ℚ_[p], IsCompact K →
      MemLp (originSingularBlockSeries p r α) (ENNReal.ofReal r)
        ((padicHaar p).restrict K) :=
  fun h ↦ not_memLp_originSingularBlockSeries_centralBall_zero p hr hα
    (h (centralBall p 0) (isCompact_centralBall p 0))

end OriginCounterexample

/-! ### Central Block Banach Space $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ -/

section BlockBanachSpace

variable (p : ℕ) [Fact p.Prime]

/-- The $p$-adic central block space $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ of a.e. equivalence
classes with finite central block norm. -/
structure CentralBlockSpace (r α : ℝ) where
  /-- Underlying a.e. equivalence class in $L^0(\mathbb{Q}_p, \mathbb{C})$. -/
  toAEEqFun : ℚ_[p] →ₘ[padicHaar p] ℂ
  /-- Finiteness of the central block seminorm. -/
  mem : eCentralBlockNorm p r α toAEEqFun < ⊤

namespace CentralBlockSpace

variable {p}

@[ext]
theorem ext {r α : ℝ} {u v : CentralBlockSpace p r α} (h : u.toAEEqFun = v.toAEEqFun) :
    u = v := by cases u; cases v; congr

lemma smul_mem_aux {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] (r α : ℝ) (c : 𝕜) (u : CentralBlockSpace p r α) :
    eCentralBlockNorm p r α (c • u.toAEEqFun : ℚ_[p] →ₘ[padicHaar p] ℂ) < ⊤ := by
  rw [eCentralBlockNorm_congr_ae p (AEEqFun.coeFn_smul c u.toAEEqFun)]
  exact (eCentralBlockNorm_smul_le p r α c u.toAEEqFun).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top u.mem)

noncomputable instance instZero (r α : ℝ) : Zero (CentralBlockSpace p r α) :=
  ⟨⟨0, by rw [eCentralBlockNorm_congr_ae p AEEqFun.coeFn_zero, eCentralBlockNorm_zero]; simp⟩⟩

noncomputable instance instNeg (r α : ℝ) : Neg (CentralBlockSpace p r α) :=
  ⟨fun u ↦ ⟨-u.toAEEqFun, by
    rw [eCentralBlockNorm_congr_ae p (AEEqFun.coeFn_neg u.toAEEqFun), eCentralBlockNorm_neg]
    exact u.mem⟩⟩

noncomputable instance instAdd (r α : ℝ) : Add (CentralBlockSpace p r α) :=
  ⟨fun u v ↦ ⟨u.toAEEqFun + v.toAEEqFun, by
    rw [eCentralBlockNorm_congr_ae p (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)]
    exact (eCentralBlockNorm_add_le p r α _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨u.mem, v.mem⟩)⟩⟩

noncomputable instance instSub (r α : ℝ) : Sub (CentralBlockSpace p r α) :=
  ⟨fun u v ↦ ⟨u.toAEEqFun - v.toAEEqFun, by rw [sub_eq_add_neg]; exact (u + -v).mem⟩⟩

noncomputable instance instSMulNat (r α : ℝ) : SMul ℕ (CentralBlockSpace p r α) :=
  ⟨fun n u ↦ ⟨n • u.toAEEqFun, by
    rw [← Nat.cast_smul_eq_nsmul ℝ n u.toAEEqFun]; exact smul_mem_aux (𝕜 := ℝ) r α (n : ℝ) u⟩⟩

noncomputable instance instSMulInt (r α : ℝ) : SMul ℤ (CentralBlockSpace p r α) :=
  ⟨fun n u ↦ ⟨n • u.toAEEqFun, by
    rw [← Int.cast_smul_eq_zsmul ℝ n u.toAEEqFun]; exact smul_mem_aux (𝕜 := ℝ) r α (n : ℝ) u⟩⟩

noncomputable instance instSMul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] (r α : ℝ) : SMul 𝕜 (CentralBlockSpace p r α) :=
  ⟨fun c u ↦ ⟨c • u.toAEEqFun, smul_mem_aux r α c u⟩⟩

@[simp, grind =] theorem toAEEqFun_zero (r α : ℝ) :
    (0 : CentralBlockSpace p r α).toAEEqFun = 0 := rfl
@[simp, grind =] theorem toAEEqFun_neg {r α : ℝ} (u : CentralBlockSpace p r α) :
    (-u).toAEEqFun = -u.toAEEqFun := rfl
@[simp, grind =] theorem toAEEqFun_add {r α : ℝ} (u v : CentralBlockSpace p r α) :
    (u + v).toAEEqFun = u.toAEEqFun + v.toAEEqFun := rfl
@[simp, grind =] theorem toAEEqFun_sub {r α : ℝ} (u v : CentralBlockSpace p r α) :
    (u - v).toAEEqFun = u.toAEEqFun - v.toAEEqFun := rfl
@[simp, grind =] theorem toAEEqFun_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ]
    [IsBoundedSMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] {r α : ℝ} (c : 𝕜) (u : CentralBlockSpace p r α) :
    (c • u).toAEEqFun = c • u.toAEEqFun := rfl

noncomputable instance instAddCommGroup (r α : ℝ) : AddCommGroup (CentralBlockSpace p r α) :=
  Function.Injective.addCommGroup toAEEqFun (fun _ _ ↦ CentralBlockSpace.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] (r α : ℝ) : Module 𝕜 (CentralBlockSpace p r α) :=
  Function.Injective.module 𝕜 ⟨⟨toAEEqFun, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ CentralBlockSpace.ext) (fun _ _ ↦ rfl)

instance instIsScalarTower (r α : ℝ) : IsScalarTower ℝ ℂ (CentralBlockSpace p r α) where
  smul_assoc a b u := CentralBlockSpace.ext (smul_assoc a b u.toAEEqFun)

/-- Constructor lifting a function $f$ satisfying `MemCentralBlock p r α f` to
`CentralBlockSpace p r α`. -/
@[expose]
noncomputable def ofFn {r α : ℝ} (f : ℚ_[p] → ℂ) (hf : MemCentralBlock p r α f) :
    CentralBlockSpace p r α :=
  ⟨AEEqFun.mk f hf.1, (eCentralBlockNorm_congr_ae p (AEEqFun.coeFn_mk f hf.1)).trans_lt hf.2⟩

theorem coeFn_ofFn {r α : ℝ} (f : ℚ_[p] → ℂ) (hf : MemCentralBlock p r α f) :
    ((ofFn f hf).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p] f :=
  AEEqFun.coeFn_mk f hf.1

noncomputable instance instNorm (r α : ℝ) : Norm (CentralBlockSpace p r α) :=
  ⟨fun u ↦ centralBlockNorm p r α u.toAEEqFun⟩

theorem norm_def {r α : ℝ} (u : CentralBlockSpace p r α) :
    ‖u‖ = (eCentralBlockNorm p r α u.toAEEqFun).toReal := rfl

@[simp, grind =]
theorem norm_ofFn {r α : ℝ} (f : ℚ_[p] → ℂ) (hf : MemCentralBlock p r α f) :
    ‖(ofFn f hf : CentralBlockSpace p r α)‖ = centralBlockNorm p r α f := by
  rw [norm_def, centralBlockNorm_def, eCentralBlockNorm_congr_ae p (coeFn_ofFn f hf)]

section Normed

variable (r α : ℝ) [Fact (1 ≤ r)] [Fact (0 ≤ α)]

lemma normedSpaceCore : NormedSpace.Core ℂ (CentralBlockSpace p r α) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c u := by
    rw [norm_def, norm_def, toAEEqFun_smul,
      eCentralBlockNorm_congr_ae p (AEEqFun.coeFn_smul c u.toAEEqFun),
      eCentralBlockNorm_smul, ENNReal.toReal_mul, toReal_eNorm]
  norm_triangle u v := by
    rw [norm_def, norm_def, norm_def, toAEEqFun_add,
      eCentralBlockNorm_congr_ae p (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨u.mem.ne, v.mem.ne⟩)
      (eCentralBlockNorm_add_le p r α _ _)).trans_eq (ENNReal.toReal_add u.mem.ne v.mem.ne)
  norm_eq_zero_iff u := by
    rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left u.mem.ne,
      eCentralBlockNorm_eq_zero_iff p (Fact.out : 1 ≤ r) (Fact.out : 0 ≤ α)]
    exact ⟨fun h0 ↦ CentralBlockSpace.ext (AEEqFun.ext (h0.trans AEEqFun.coeFn_zero.symm)),
      fun hu0 ↦ by rw [hu0, toAEEqFun_zero]; exact AEEqFun.coeFn_zero⟩

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (CentralBlockSpace p r α) :=
  NormedAddCommGroup.ofCore (normedSpaceCore r α)

noncomputable instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] : NormedSpace 𝕜 (CentralBlockSpace p r α) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, toAEEqFun_smul,
      eCentralBlockNorm_congr_ae p (AEEqFun.coeFn_smul c u.toAEEqFun),
      eCentralBlockNorm_smul, ENNReal.toReal_mul, toReal_eNorm]

private lemma tsum_eCentralBlockNorm_eq_ofReal (u : ℕ → CentralBlockSpace p r α)
    (hu : Summable (fun j ↦ ‖u j‖)) :
    (∑' j : ℕ, eCentralBlockNorm p r α (u j).toAEEqFun) = ENNReal.ofReal (∑' j : ℕ, ‖u j‖) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hu]
  exact tsum_congr fun j ↦ by rw [norm_def, ENNReal.ofReal_toReal (u j).mem.ne]

instance instCompleteSpace : CompleteSpace (CentralBlockSpace p r α) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  have hr : 1 ≤ r := Fact.out
  have hα : 0 ≤ α := Fact.out
  have htop : (∑' j : ℕ, eCentralBlockNorm p r α (u j).toAEEqFun) ≠ ⊤ := by
    rw [tsum_eCentralBlockNorm_eq_ofReal r α u hu]; exact ENNReal.ofReal_ne_top
  obtain ⟨f_lim, hf_mem, _, hae_tsum⟩ :=
    exists_ae_hasSum_of_tsum_eCentralBlockNorm_ne_top p hr hα htop (ε := 1) one_pos
  let u_lim : CentralBlockSpace p r α := ofFn f_lim hf_mem
  refine ⟨u_lim, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_tail_bound (n : ℕ) :
      ‖(∑ i ∈ Finset.range n, u i) - u_lim‖ ≤ ∑' j : ℕ, ‖u (n + j)‖ := by
    have hae_tail : ∀ᵐ x ∂(padicHaar p),
        HasSum (fun j : ℕ ↦ (u (n + j)).toAEEqFun x)
          ((u_lim - ∑ i ∈ Finset.range n, u i).toAEEqFun x) := by
      have hae_sum_fn : ⇑(∑ i ∈ Finset.range n, u i).toAEEqFun =ᵐ[padicHaar p]
          fun x ↦ ∑ i ∈ Finset.range n, (u i).toAEEqFun x := by
        induction n with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, toAEEqFun_zero]
          exact AEEqFun.coeFn_zero
        | succ n ih =>
          rw [Finset.sum_range_succ, toAEEqFun_add]
          filter_upwards [AEEqFun.coeFn_add (∑ i ∈ Finset.range n, u i).toAEEqFun
            (u n).toAEEqFun, ih] with x hx1 hx2
          rw [hx1, Pi.add_apply, hx2, Finset.sum_range_succ]
      filter_upwards [hae_tsum, coeFn_ofFn f_lim hf_mem,
        AEEqFun.coeFn_sub u_lim.toAEEqFun (∑ i ∈ Finset.range n, u i).toAEEqFun,
        hae_sum_fn] with x hxs hlim hsub hsum
      rw [toAEEqFun_sub, hsub, Pi.sub_apply, hlim, hsum]
      have hxs' : HasSum (fun j : ℕ ↦ (u j).toAEEqFun x)
          ((f_lim x - ∑ i ∈ Finset.range n, (u i).toAEEqFun x) +
            ∑ i ∈ Finset.range n, (u i).toAEEqFun x) := by simpa [sub_add_cancel] using hxs
      exact ((hasSum_nat_add_iff n).mpr hxs').congr_fun fun j ↦ by simp [add_comm]
    have hnorm_le := eCentralBlockNorm_tsum_le p hr hα hae_tail
    rw [← norm_neg, neg_sub, norm_def]
    have hsub_sum : Summable (fun j : ℕ ↦ ‖u (n + j)‖) := by
      simpa only [add_comm] using (summable_nat_add_iff n).mpr hu
    have heq := tsum_eCentralBlockNorm_eq_ofReal r α (fun j ↦ u (n + j)) hsub_sum
    have hfin : (∑' j : ℕ, eCentralBlockNorm p r α (u (n + j)).toAEEqFun) ≠ ⊤ := by
      rw [heq]; exact ENNReal.ofReal_ne_top
    refine (ENNReal.toReal_mono hfin hnorm_le).trans_eq ?_
    rw [heq, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) h_tail_bound ?_
  have hzero : Tendsto (fun n : ℕ ↦ (∑' j : ℕ, ‖u j‖) - ∑ i ∈ Finset.range n, ‖u i‖) atTop
      (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ (∑' j : ℕ, ‖u j‖) - ∑ i ∈ Finset.range n, ‖u i‖) atTop
        (𝓝 ((∑' j : ℕ, ‖u j‖) - ∑' j : ℕ, ‖u j‖)) :=
      tendsto_const_nhds.sub hu.tendsto_sum_tsum_nat
    simpa [sub_self] using ht
  refine hzero.congr fun n ↦ ?_
  have hsum_nat := hu.sum_add_tsum_nat_add n
  have htsum_comm : (∑' i : ℕ, ‖u (i + n)‖) = ∑' j : ℕ, ‖u (n + j)‖ :=
    tsum_congr fun i ↦ by rw [add_comm]
  rw [htsum_comm] at hsum_nat; linarith

end Normed

end CentralBlockSpace

end BlockBanachSpace

end Papers.arxiv_2303_11652


