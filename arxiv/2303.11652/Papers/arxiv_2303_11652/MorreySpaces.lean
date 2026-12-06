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

public import Papers.arxiv_2303_11652.Preliminaries
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.Module.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# $p$-Adic Central Morrey Spaces and the Zorko Subspace

This module formalizes Sections 2.2--2.3 of `arXiv:2303.11652v1` under standard Lean axioms:
the $p$-adic central Morrey space $M_{r,\alpha}(\mathbb{Q}_p)$, its Banach space structure, its
$M_{r,0}(\mathbb{Q}_p) = L^r(\mathbb{Q}_p)$ specialization, the Zorko subspace
$\widetilde{M}_{r,\alpha}(\mathbb{Q}_p)$, the divergence counterexample for the literal power-law
formula in Section 2.3, and the repaired lacunary-shell non-density theorem.

## Main declarations

* `Papers.arxiv_2303_11652.eCentralMorreyNorm`, `Papers.arxiv_2303_11652.MemCentralMorrey`,
  `Papers.arxiv_2303_11652.memCentralMorrey_iff_compact_memLp`,
  `Papers.arxiv_2303_11652.centralMorreyNorm`, `Papers.arxiv_2303_11652.CentralMorreySpace`,
  `Papers.arxiv_2303_11652.centralMorreyZeroLinearIsometryEquivLp`:
  $p$-adic central Morrey seminorm, membership predicate and $L^r_{\mathrm{loc}}(\mathbb{Q}_p)$
  characterization, complete Banach space structure, and $M_{r,0}(\mathbb{Q}_p) \simeq_{\mathrm{li}}
  L^r(\mathbb{Q}_p)$ linear isometric identification.
* `Papers.arxiv_2303_11652.paperLiteralMorreyWitness`,
  `Papers.arxiv_2303_11652.eCentralMorreyNorm_paperLiteralMorreyWitness_eq_top`,
  `Papers.arxiv_2303_11652.not_memCentralMorrey_paperLiteralMorreyWitness`:
  formalized counterexample showing the literal power-law formula has infinite
  $M_{r,\alpha}(\mathbb{Q}_p)$ norm for all $1 < r < \infty$ and $\alpha > 0$.
* `Papers.arxiv_2303_11652.morreyNonDensityWitness`,
  `Papers.arxiv_2303_11652.memCentralMorrey_morreyNonDensityWitness`,
  `Papers.arxiv_2303_11652.exists_pos_le_eCentralMorreyNorm_morreyNonDensityWitness_sub`,
  `Papers.arxiv_2303_11652.zorkoCentralMorreySubspace`,
  `Papers.arxiv_2303_11652.zorkoCentralMorreySubspace_lt_top`:
  repaired lacunary-shell witness proving $S(\mathbb{Q}_p)$ is not dense in
  $M_{r,\alpha}(\mathbb{Q}_p)$ and $\widetilde{M}_{r,\alpha}(\mathbb{Q}_p) < \top$ for all
  $1 \le r < \infty$ and $\alpha > 0$.

## Source correspondence

* `main.tex` (Sections 2.2--2.3, lines 224--295):
  - Central Morrey space (Definition 2.2): `eCentralMorreyNorm`, `MemCentralMorrey`,
    `memCentralMorrey_iff_compact_memLp`, `centralMorreyNorm`,
    `eCentralMorreyNorm_eq_iSup_lintegral_rpow`, `eCentralMorreyNorm_zero_alpha`,
    `memCentralMorrey_zero_alpha_iff`, `CentralMorreySpace`,
    `centralMorreyZeroLinearIsometryEquivLp`.
  - Subspace $\widetilde{M}_{r,\alpha}(\mathbb{Q}_p)$ and non-density (Section 2.3):
    `paperLiteralMorreyWitness`, `eCentralMorreyNorm_paperLiteralMorreyWitness_eq_top`,
    `morreyNonDensityWitness`, `memCentralMorrey_morreyNonDensityWitness`,
    `exists_pos_le_eCentralMorreyNorm_morreyNonDensityWitness_sub`,
    `zorkoCentralMorreySubspace`, `zorkoCentralMorreySubspace_lt_top`.

## Formalization Notes

* Section 2.3 (lines 281--292): the literal formula $f(x) = |x|_p^{(\alpha - 1)/r}$ on
  $|x|_p \le 1$ satisfies $|B^{-n}|^{-\alpha r} \int_{B^{-n}} |f(x)|^r \, dx \ge (1 - p^{-1})
  p^{n \alpha (r - 1)} \to \infty$ ($n \to \infty$) for every $1 < r < \infty$ and $\alpha > 0$.
  Formalized in `eCentralMorreyNorm_paperLiteralMorreyWitness_eq_top` and
  `not_memCentralMorrey_paperLiteralMorreyWitness`, and repaired for all $1 \le r < \infty$ and
  $\alpha > 0$ (including $\alpha = 1/r$) by `morreyNonDensityWitness`.
  Because Schwartz functions nonzero at $0$ leave $M_{r,\alpha}(\mathbb{Q}_p)$ when
  $\alpha > 1/r$, `zorkoCentralMorreySubspace` is defined as the closure of
  $S(\mathbb{Q}_p) \cap M_{r,\alpha}(\mathbb{Q}_p)$ in $M_{r,\alpha}(\mathbb{Q}_p)$.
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

scoped instance instFactOneLeOfReal {r : ℝ} [Fact (1 ≤ r)] : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨ENNReal.one_le_ofReal.mpr Fact.out⟩

/-! ### Section 2.2: $p$-Adic Central Morrey Space $M_{r,\alpha}(\mathbb{Q}_p)$ -/

section CentralMorrey

variable (p : ℕ) [Fact p.Prime]

/-- Extended $p$-adic central Morrey seminorm
$\|f\|_{M_{r,\alpha}(\mathbb{Q}_p)} = \sup_{k \in \mathbb{Z}} |B^k|^{-\alpha}
\|f\|_{L^r(B^k)} \in [0, \infty]$. -/
@[expose]
noncomputable def eCentralMorreyNorm (r α : ℝ) (f : ℚ_[p] → ℂ) : ℝ≥0∞ :=
  ⨆ k : ℤ, (padicHaar p (centralBall p k)) ^ (-α) *
    eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k))

theorem eCentralMorreyNorm_def (r α : ℝ) (f : ℚ_[p] → ℂ) :
    eCentralMorreyNorm p r α f =
      ⨆ k : ℤ, (padicHaar p (centralBall p k)) ^ (-α) *
        eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k)) := rfl

/-- Membership predicate for the $p$-adic central Morrey space $M_{r,\alpha}(\mathbb{Q}_p)$. -/
@[expose]
def MemCentralMorrey (r α : ℝ) (f : ℚ_[p] → ℂ) : Prop :=
  AEStronglyMeasurable f (padicHaar p) ∧ eCentralMorreyNorm p r α f < ⊤

theorem memCentralMorrey_def (r α : ℝ) (f : ℚ_[p] → ℂ) :
    MemCentralMorrey p r α f =
      (AEStronglyMeasurable f (padicHaar p) ∧ eCentralMorreyNorm p r α f < ⊤) := rfl

@[simp, grind =]
theorem memCentralMorrey_iff {r α : ℝ} {f : ℚ_[p] → ℂ} :
    MemCentralMorrey p r α f ↔
      AEStronglyMeasurable f (padicHaar p) ∧ eCentralMorreyNorm p r α f < ⊤ := Iff.rfl

/-- Real-valued $p$-adic central Morrey norm $\|f\|_{M_{r,\alpha}(\mathbb{Q}_p)}$. -/
@[expose]
noncomputable def centralMorreyNorm (r α : ℝ) (f : ℚ_[p] → ℂ) : ℝ :=
  (eCentralMorreyNorm p r α f).toReal

theorem centralMorreyNorm_def (r α : ℝ) (f : ℚ_[p] → ℂ) :
    centralMorreyNorm p r α f = (eCentralMorreyNorm p r α f).toReal := rfl

private lemma padicHaar_centralBall_ne_zero (k : ℤ) :
    padicHaar p (centralBall p k) ≠ 0 := by
  rw [padicHaar_centralBall]
  exact (ENNReal.zpow_pos (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k).ne'

private lemma padicHaar_centralBall_ne_top (k : ℤ) :
    padicHaar p (centralBall p k) ≠ ⊤ := by
  rw [padicHaar_centralBall]
  exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k

private lemma padicHaar_centralBall_rpow_ne_zero (α : ℝ) (k : ℤ) :
    (padicHaar p (centralBall p k)) ^ α ≠ 0 := by
  intro h0
  rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact padicHaar_centralBall_ne_zero p k h1
  · exact padicHaar_centralBall_ne_top p k h1

private lemma padicHaar_centralBall_rpow_ne_top (α : ℝ) (k : ℤ) :
    (padicHaar p (centralBall p k)) ^ α ≠ ⊤ := by
  intro htop
  rcases ENNReal.rpow_eq_top_iff.mp htop with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact padicHaar_centralBall_ne_zero p k h1
  · exact padicHaar_centralBall_ne_top p k h1

private lemma term_le_eCentralMorreyNorm (r α : ℝ) (f : ℚ_[p] → ℂ) (k : ℤ) :
    (padicHaar p (centralBall p k)) ^ (-α) *
      eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k)) ≤
      eCentralMorreyNorm p r α f :=
  le_iSup (fun j : ℤ ↦ (padicHaar p (centralBall p j)) ^ (-α) *
    eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p j))) k

/-- Almost-everywhere congruence invariance of `eCentralMorreyNorm`. -/
theorem eCentralMorreyNorm_congr_ae {r α : ℝ} {f g : ℚ_[p] → ℂ}
    (hfg : f =ᵐ[padicHaar p] g) :
    eCentralMorreyNorm p r α f = eCentralMorreyNorm p r α g :=
  iSup_congr fun _ ↦ congrArg _ (eLpNorm_congr_ae (ae_restrict_of_ae hfg))

/-- `eCentralMorreyNorm` of $0$ vanishes. -/
@[simp, grind =]
theorem eCentralMorreyNorm_zero (r α : ℝ) :
    eCentralMorreyNorm p r α (0 : ℚ_[p] → ℂ) = 0 := by simp [eCentralMorreyNorm_def]

/-- `eCentralMorreyNorm` is invariant under negation. -/
@[simp, grind =]
theorem eCentralMorreyNorm_neg (r α : ℝ) (f : ℚ_[p] → ℂ) :
    eCentralMorreyNorm p r α (-f) = eCentralMorreyNorm p r α f := by
  simp [eCentralMorreyNorm_def]

/-- Homogeneous scalar multiplication for `eCentralMorreyNorm` over a normed division ring. -/
theorem eCentralMorreyNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 ℂ]
    [NormSMulClass 𝕜 ℂ] (r α : ℝ) (c : 𝕜) (f : ℚ_[p] → ℂ) :
    eCentralMorreyNorm p r α (c • f) = ‖c‖ₑ * eCentralMorreyNorm p r α f := by
  rw [eCentralMorreyNorm_def, eCentralMorreyNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun k ↦ ?_
  rw [eLpNorm_const_smul, ← mul_assoc, mul_comm _ ‖c‖ₑ, mul_assoc]

/-- Triangle inequality for `eCentralMorreyNorm` when $1 \le r$. -/
theorem eCentralMorreyNorm_add_le {r α : ℝ} (hr : 1 ≤ r) (f g : ℚ_[p] → ℂ) :
    eCentralMorreyNorm p r α (f + g) ≤
      eCentralMorreyNorm p r α f + eCentralMorreyNorm p r α g := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  rw [eCentralMorreyNorm_def]
  refine iSup_le fun k ↦ ?_
  calc (padicHaar p (centralBall p k)) ^ (-α) *
        eLpNorm (f + g) (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k))
    _ ≤ (padicHaar p (centralBall p k)) ^ (-α) *
          (eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k)) +
            eLpNorm g (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k))) :=
        mul_le_mul_of_nonneg_left (eLpNorm_add_le hr1) (by positivity)
    _ = (padicHaar p (centralBall p k)) ^ (-α) *
          eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k)) +
        (padicHaar p (centralBall p k)) ^ (-α) *
          eLpNorm g (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k)) := mul_add _ _ _
    _ ≤ eCentralMorreyNorm p r α f + eCentralMorreyNorm p r α g :=
        add_le_add (term_le_eCentralMorreyNorm p r α f k) (term_le_eCentralMorreyNorm p r α g k)

/-- Bound on $\|f\|_{L^r(B^k)}$ in terms of `eCentralMorreyNorm`. -/
theorem eLpNorm_restrict_centralBall_le_mul_eCentralMorreyNorm
    (r α : ℝ) (f : ℚ_[p] → ℂ) (k : ℤ) :
    eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k)) ≤
      (padicHaar p (centralBall p k)) ^ α * eCentralMorreyNorm p r α f := by
  have hle := term_le_eCentralMorreyNorm p r α f k
  calc eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k))
    _ = ((padicHaar p (centralBall p k)) ^ α * (padicHaar p (centralBall p k)) ^ (-α)) *
          eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k)) := by
        rw [← ENNReal.rpow_add _ _ (padicHaar_centralBall_ne_zero p k)
          (padicHaar_centralBall_ne_top p k), add_neg_cancel, ENNReal.rpow_zero, one_mul]
    _ = (padicHaar p (centralBall p k)) ^ α *
          ((padicHaar p (centralBall p k)) ^ (-α) *
            eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k))) :=
        mul_assoc _ _ _
    _ ≤ (padicHaar p (centralBall p k)) ^ α * eCentralMorreyNorm p r α f :=
        mul_le_mul_of_nonneg_left hle (by positivity)

/-- Every $f \in M_{r,\alpha}(\mathbb{Q}_p)$ belongs to $L^r(B^k)$ on every central ball $B^k$. -/
theorem MemCentralMorrey.memLp_centralBall {r α : ℝ} {f : ℚ_[p] → ℂ}
    (hf : MemCentralMorrey p r α f) (k : ℤ) :
    MemLp f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k)) :=
  (eLpNorm_restrict_centralBall_le_mul_eCentralMorreyNorm p r α f k).trans_lt
    (ENNReal.mul_lt_top (padicHaar_centralBall_rpow_ne_top p α k).lt_top hf.2)

private lemma exists_centralBall_superset_of_isCompact {K : Set ℚ_[p]} (hK : IsCompact K) :
    ∃ k : ℤ, K ⊆ centralBall p k := by
  have hcov : K ⊆ ⋃ k : ℤ, centralBall p k := by rw [iUnion_centralBall]; exact subset_univ K
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (centralBall p) (isOpen_centralBall p) hcov
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx ↦ by exfalso; simpa using hs_cov hx⟩
  · refine ⟨s.max' hne, fun x hx ↦ ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨k, hks, hxk⟩
    exact centralBall_mono p (s.le_max' k hks) hxk

/-- Equivalence of `MemCentralMorrey` with local $L^r$ integrability on all compact subsets
$K \subseteq \mathbb{Q}_p$ ($f \in L^r_{\mathrm{loc}}(\mathbb{Q}_p)$) together with finiteness of
the central Morrey seminorm. -/
theorem memCentralMorrey_iff_compact_memLp {r α : ℝ} {f : ℚ_[p] → ℂ} :
    MemCentralMorrey p r α f ↔
      (∀ K : Set ℚ_[p], IsCompact K →
        MemLp f (ENNReal.ofReal r) ((padicHaar p).restrict K)) ∧
      eCentralMorreyNorm p r α f < ⊤ := by
  refine ⟨fun hf ↦ ⟨fun K hK ↦ ?_, hf.2⟩, fun ⟨hK, hnorm⟩ ↦ ⟨?_, hnorm⟩⟩
  · obtain ⟨k, hk⟩ := exists_centralBall_superset_of_isCompact p hK
    exact (hf.memLp_centralBall p k).mono_measure (Measure.restrict_mono hk le_rfl)
  · have hmeas : AEStronglyMeasurable f ((padicHaar p).restrict (⋃ k : ℤ, centralBall p k)) :=
      aestronglyMeasurable_iUnion_iff.mpr fun k ↦
        (hK (centralBall p k) (isCompact_centralBall p k)).aestronglyMeasurable
    rwa [iUnion_centralBall, Measure.restrict_univ] at hmeas

/-- Every $f \in M_{r,\alpha}(\mathbb{Q}_p)$ with $1 \le r$ is locally integrable on
$\mathbb{Q}_p$. -/
theorem MemCentralMorrey.locallyIntegrable {r α : ℝ} (hr : 1 ≤ r) {f : ℚ_[p] → ℂ}
    (hf : MemCentralMorrey p r α f) : LocallyIntegrable f (padicHaar p) := by
  intro x
  rcases mem_iUnion.mp (Eq.subset (iUnion_centralBall p).symm (mem_univ x)) with ⟨k, hxk⟩
  have _ : IsFiniteMeasure ((padicHaar p).restrict (centralBall p k)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (padicHaar_centralBall_ne_top p k).lt_top⟩
  exact ⟨centralBall p k, (isOpen_centralBall p k).mem_nhds hxk,
    (hf.memLp_centralBall p k).integrable (ENNReal.one_le_ofReal.mpr hr)⟩

/-- For $0 < r$, `eCentralMorreyNorm p r α f = 0` iff $f = 0$ almost everywhere. -/
theorem eCentralMorreyNorm_eq_zero_iff {r α : ℝ} (hr : 0 < r) {f : ℚ_[p] → ℂ} :
    eCentralMorreyNorm p r α f = 0 ↔ f =ᵐ[padicHaar p] 0 := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  refine ⟨fun h0 ↦ ?_,
    fun h0 ↦ (eCentralMorreyNorm_congr_ae p h0).trans (eCentralMorreyNorm_zero p r α)⟩
  have hk0 (k : ℤ) : f =ᵐ[(padicHaar p).restrict (centralBall p k)] 0 := by
    have hm := ENNReal.iSup_eq_zero.mp h0 k
    have he : eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k)) = 0 :=
      (mul_eq_zero.mp hm).resolve_left (padicHaar_centralBall_rpow_ne_zero p (-α) k)
    exact (eLpNorm_eq_zero_iff hr0).mp he
  have hall : ∀ᵐ x ∂(padicHaar p), ∀ k : ℤ, x ∈ centralBall p k → f x = 0 :=
    ae_all_iff.mpr fun k ↦ (ae_restrict_iff' (measurableSet_centralBall p k)).mp (hk0 k)
  filter_upwards [hall] with x hx
  rcases mem_iUnion.mp (Eq.subset (iUnion_centralBall p).symm (mem_univ x)) with ⟨k, hxk⟩
  exact hx k hxk

/-- Equivalence of `eCentralMorreyNorm` with the integral-power supremum formula
$\bigl(\sup_{k \in \mathbb{Z}} |B^k|^{-\alpha r} \int_{B^k} \|f(x)\|^r \, dx\bigr)^{1/r}$ for
$0 < r$ and a.e. strongly measurable $f$. -/
theorem eCentralMorreyNorm_eq_iSup_lintegral_rpow {r α : ℝ} (hr : 0 < r) {f : ℚ_[p] → ℂ}
    (hf : AEStronglyMeasurable f (padicHaar p)) :
    eCentralMorreyNorm p r α f =
      (⨆ k : ℤ, (padicHaar p (centralBall p k)) ^ (-α * r) *
        ∫⁻ x in centralBall p k, ‖f x‖ₑ ^ r ∂(padicHaar p)) ^ (1 / r) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1r_pos : 0 < 1 / r := one_div_pos.mpr hr
  let iso := (ENNReal.strictMono_rpow_of_pos h1r_pos).orderIsoOfSurjective _
    (ENNReal.rpow_left_bijective h1r_pos.ne').2
  change eCentralMorreyNorm p r α f =
    iso (⨆ k : ℤ, (padicHaar p (centralBall p k)) ^ (-α * r) *
      ∫⁻ x in centralBall p k, ‖f x‖ₑ ^ r ∂(padicHaar p))
  rw [_root_.map_iSup, eCentralMorreyNorm_def]
  refine iSup_congr fun k ↦ ?_
  change (padicHaar p (centralBall p k)) ^ (-α) *
      eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p k)) =
    ((padicHaar p (centralBall p k)) ^ (-α * r) *
      ∫⁻ x in centralBall p k, ‖f x‖ₑ ^ r ∂(padicHaar p)) ^ (1 / r)
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1r_pos.le, ← ENNReal.rpow_mul,
    show (-α * r) * (1 / r) = -α by field_simp [hr.ne'],
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hf.restrict,
    ENNReal.toReal_ofReal hr.le]

/-- At $\alpha = 0$, the central Morrey seminorm coincides with the global $L^r(\mathbb{Q}_p)$
seminorm for $0 < r$ and a.e. strongly measurable $f$. -/
theorem eCentralMorreyNorm_zero_alpha {r : ℝ} (hr : 0 < r) {f : ℚ_[p] → ℂ}
    (hf : AEStronglyMeasurable f (padicHaar p)) :
    eCentralMorreyNorm p r 0 f = eLpNorm f (ENNReal.ofReal r) (padicHaar p) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eCentralMorreyNorm_eq_iSup_lintegral_rpow p hr hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hf, ENNReal.toReal_ofReal hr.le]
  congr 1
  simp only [neg_zero, zero_mul, ENNReal.rpow_zero, one_mul]
  have hdir : Directed (· ⊆ ·) (centralBall p) :=
    Monotone.directed_le fun _ _ h ↦ centralBall_mono p h
  rw [← setLIntegral_iUnion_of_directed _ hdir, iUnion_centralBall, Measure.restrict_univ]

/-- Identification $M_{r, 0}(\mathbb{Q}_p) = L^r(\mathbb{Q}_p)$ for $0 < r$. -/
theorem memCentralMorrey_zero_alpha_iff {r : ℝ} (hr : 0 < r) {f : ℚ_[p] → ℂ} :
    MemCentralMorrey p r 0 f ↔ MemLp f (ENNReal.ofReal r) (padicHaar p) := by
  rw [memCentralMorrey_iff, memLp_iff]
  refine ⟨fun ⟨hf, hlt⟩ ↦ (eCentralMorreyNorm_zero_alpha p hr hf) ▸ hlt, fun hlp ↦ ?_⟩
  have hf := aestronglyMeasurable_of_eLpNorm_ne_top hlp.ne
  exact ⟨hf, (eCentralMorreyNorm_zero_alpha p hr hf).trans_lt hlp⟩

/-- The $p$-adic central Morrey space $M_{r,\alpha}(\mathbb{Q}_p)$ of a.e. equivalence classes
with finite central Morrey norm. -/
structure CentralMorreySpace (r α : ℝ) where
  /-- Underlying a.e. equivalence class in $L^0(\mathbb{Q}_p, \mathbb{C})$. -/
  toAEEqFun : ℚ_[p] →ₘ[padicHaar p] ℂ
  /-- Finiteness of the central Morrey seminorm. -/
  mem : eCentralMorreyNorm p r α toAEEqFun < ⊤

namespace CentralMorreySpace

variable {p}

@[ext]
theorem ext {r α : ℝ} {u v : CentralMorreySpace p r α} (h : u.toAEEqFun = v.toAEEqFun) :
    u = v := by cases u; cases v; congr

lemma smul_mem_aux {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    (r α : ℝ) (c : 𝕜) (u : CentralMorreySpace p r α) :
    eCentralMorreyNorm p r α (c • u.toAEEqFun : ℚ_[p] →ₘ[padicHaar p] ℂ) < ⊤ := by
  rw [eCentralMorreyNorm_congr_ae p (AEEqFun.coeFn_smul c u.toAEEqFun)]
  have hle : eCentralMorreyNorm p r α (c • ⇑u.toAEEqFun) ≤
      ‖c‖ₑ * eCentralMorreyNorm p r α u.toAEEqFun := by
    rw [eCentralMorreyNorm_def]
    refine iSup_le fun k ↦ ?_
    calc (padicHaar p (centralBall p k)) ^ (-α) *
          eLpNorm (c • ⇑u.toAEEqFun) (ENNReal.ofReal r)
            ((padicHaar p).restrict (centralBall p k))
      _ ≤ (padicHaar p (centralBall p k)) ^ (-α) *
            (‖c‖ₑ * eLpNorm u.toAEEqFun (ENNReal.ofReal r)
              ((padicHaar p).restrict (centralBall p k))) :=
          mul_le_mul_of_nonneg_left (eLpNorm_const_smul_le) (by positivity)
      _ = ‖c‖ₑ * ((padicHaar p (centralBall p k)) ^ (-α) *
            eLpNorm u.toAEEqFun (ENNReal.ofReal r)
              ((padicHaar p).restrict (centralBall p k))) := by ring
      _ ≤ ‖c‖ₑ * eCentralMorreyNorm p r α u.toAEEqFun :=
          mul_le_mul_of_nonneg_left (term_le_eCentralMorreyNorm p r α u.toAEEqFun k) (by positivity)
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top u.mem)

noncomputable instance instZero (r α : ℝ) : Zero (CentralMorreySpace p r α) :=
  ⟨⟨0, by
    rw [eCentralMorreyNorm_congr_ae p (AEEqFun.coeFn_zero), eCentralMorreyNorm_zero]
    exact ENNReal.zero_lt_top⟩⟩

noncomputable instance instNeg (r α : ℝ) : Neg (CentralMorreySpace p r α) :=
  ⟨fun u ↦ ⟨-u.toAEEqFun, by
    rw [eCentralMorreyNorm_congr_ae p (AEEqFun.coeFn_neg u.toAEEqFun), eCentralMorreyNorm_neg]
    exact u.mem⟩⟩

noncomputable instance instAdd (r α : ℝ) : Add (CentralMorreySpace p r α) :=
  ⟨fun u v ↦ ⟨u.toAEEqFun + v.toAEEqFun, by
    rw [eCentralMorreyNorm_congr_ae p (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)]
    have hle : eCentralMorreyNorm p r α (⇑u.toAEEqFun + ⇑v.toAEEqFun) ≤
        ENNReal.LpAddConst (ENNReal.ofReal r) *
          (eCentralMorreyNorm p r α u.toAEEqFun + eCentralMorreyNorm p r α v.toAEEqFun) := by
      rw [eCentralMorreyNorm_def]
      refine iSup_le fun k ↦ ?_
      calc (padicHaar p (centralBall p k)) ^ (-α) *
            eLpNorm (⇑u.toAEEqFun + ⇑v.toAEEqFun) (ENNReal.ofReal r)
              ((padicHaar p).restrict (centralBall p k))
        _ ≤ (padicHaar p (centralBall p k)) ^ (-α) *
              (ENNReal.LpAddConst (ENNReal.ofReal r) *
                (eLpNorm u.toAEEqFun (ENNReal.ofReal r)
                  ((padicHaar p).restrict (centralBall p k)) +
                eLpNorm v.toAEEqFun (ENNReal.ofReal r)
                  ((padicHaar p).restrict (centralBall p k)))) :=
            mul_le_mul_of_nonneg_left (eLpNorm_add_le' _) (by positivity)
        _ = ENNReal.LpAddConst (ENNReal.ofReal r) *
              ((padicHaar p (centralBall p k)) ^ (-α) *
                eLpNorm u.toAEEqFun (ENNReal.ofReal r)
                  ((padicHaar p).restrict (centralBall p k)) +
              (padicHaar p (centralBall p k)) ^ (-α) *
                eLpNorm v.toAEEqFun (ENNReal.ofReal r)
                  ((padicHaar p).restrict (centralBall p k))) := by ring
        _ ≤ ENNReal.LpAddConst (ENNReal.ofReal r) *
              (eCentralMorreyNorm p r α u.toAEEqFun + eCentralMorreyNorm p r α v.toAEEqFun) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (term_le_eCentralMorreyNorm p r α u.toAEEqFun k)
                (term_le_eCentralMorreyNorm p r α v.toAEEqFun k)) (by positivity)
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _)
      (ENNReal.add_lt_top.mpr ⟨u.mem, v.mem⟩))⟩⟩

noncomputable instance instSub (r α : ℝ) : Sub (CentralMorreySpace p r α) :=
  ⟨fun u v ↦ ⟨u.toAEEqFun - v.toAEEqFun, by
    rw [sub_eq_add_neg]; exact (u + -v).mem⟩⟩

noncomputable instance instSMulNat (r α : ℝ) : SMul ℕ (CentralMorreySpace p r α) :=
  ⟨fun n u ↦ ⟨n • u.toAEEqFun, by
    rw [← Nat.cast_smul_eq_nsmul ℝ n u.toAEEqFun]
    exact smul_mem_aux (𝕜 := ℝ) r α (n : ℝ) u⟩⟩

noncomputable instance instSMulInt (r α : ℝ) : SMul ℤ (CentralMorreySpace p r α) :=
  ⟨fun n u ↦ ⟨n • u.toAEEqFun, by
    rw [← Int.cast_smul_eq_zsmul ℝ n u.toAEEqFun]
    exact smul_mem_aux (𝕜 := ℝ) r α (n : ℝ) u⟩⟩

noncomputable instance instSMul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    (r α : ℝ) : SMul 𝕜 (CentralMorreySpace p r α) :=
  ⟨fun c u ↦ ⟨c • u.toAEEqFun, smul_mem_aux r α c u⟩⟩

@[simp, grind =] theorem toAEEqFun_zero (r α : ℝ) :
    (0 : CentralMorreySpace p r α).toAEEqFun = 0 := rfl

@[simp, grind =] theorem toAEEqFun_neg {r α : ℝ} (u : CentralMorreySpace p r α) :
    (-u).toAEEqFun = -u.toAEEqFun := rfl

@[simp, grind =] theorem toAEEqFun_add {r α : ℝ} (u v : CentralMorreySpace p r α) :
    (u + v).toAEEqFun = u.toAEEqFun + v.toAEEqFun := rfl

@[simp, grind =] theorem toAEEqFun_sub {r α : ℝ} (u v : CentralMorreySpace p r α) :
    (u - v).toAEEqFun = u.toAEEqFun - v.toAEEqFun := rfl

@[simp, grind =] theorem toAEEqFun_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ]
    [IsBoundedSMul 𝕜 ℂ] {r α : ℝ} (c : 𝕜) (u : CentralMorreySpace p r α) :
    (c • u).toAEEqFun = c • u.toAEEqFun := rfl

noncomputable instance instAddCommGroup (r α : ℝ) : AddCommGroup (CentralMorreySpace p r α) :=
  Function.Injective.addCommGroup toAEEqFun (fun _ _ ↦ CentralMorreySpace.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    (r α : ℝ) : Module 𝕜 (CentralMorreySpace p r α) :=
  Function.Injective.module 𝕜 ⟨⟨toAEEqFun, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ CentralMorreySpace.ext) (fun _ _ ↦ rfl)

instance instIsScalarTower (r α : ℝ) : IsScalarTower ℝ ℂ (CentralMorreySpace p r α) where
  smul_assoc a b u := CentralMorreySpace.ext (smul_assoc a b u.toAEEqFun)

/-- Constructor lifting a function $f$ satisfying `MemCentralMorrey p r α f` to
`CentralMorreySpace p r α`. -/
@[expose]
noncomputable def ofFn {r α : ℝ} (f : ℚ_[p] → ℂ) (hf : MemCentralMorrey p r α f) :
    CentralMorreySpace p r α :=
  ⟨AEEqFun.mk f hf.1, (eCentralMorreyNorm_congr_ae p (AEEqFun.coeFn_mk f hf.1)).trans_lt hf.2⟩

theorem coeFn_ofFn {r α : ℝ} (f : ℚ_[p] → ℂ) (hf : MemCentralMorrey p r α f) :
    ((ofFn f hf).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p] f :=
  AEEqFun.coeFn_mk f hf.1

noncomputable instance instNorm (r α : ℝ) : Norm (CentralMorreySpace p r α) :=
  ⟨fun u ↦ centralMorreyNorm p r α u.toAEEqFun⟩

theorem norm_def {r α : ℝ} (u : CentralMorreySpace p r α) :
    ‖u‖ = (eCentralMorreyNorm p r α u.toAEEqFun).toReal := rfl

@[simp, grind =]
theorem norm_ofFn {r α : ℝ} (f : ℚ_[p] → ℂ) (hf : MemCentralMorrey p r α f) :
    ‖(ofFn f hf : CentralMorreySpace p r α)‖ = centralMorreyNorm p r α f := by
  rw [norm_def, centralMorreyNorm_def, eCentralMorreyNorm_congr_ae p (coeFn_ofFn f hf)]

section Normed

variable (r α : ℝ) [Fact (1 ≤ r)]

lemma normedSpaceCore : NormedSpace.Core ℂ (CentralMorreySpace p r α) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c u := by
    rw [norm_def, norm_def, toAEEqFun_smul,
      eCentralMorreyNorm_congr_ae p (AEEqFun.coeFn_smul c u.toAEEqFun),
      eCentralMorreyNorm_smul, ENNReal.toReal_mul, toReal_eNorm]
  norm_triangle u v := by
    rw [norm_def, norm_def, norm_def, toAEEqFun_add,
      eCentralMorreyNorm_congr_ae p (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨u.mem.ne, v.mem.ne⟩)
      (eCentralMorreyNorm_add_le p (Fact.out : 1 ≤ r) _ _)).trans_eq
      (ENNReal.toReal_add u.mem.ne v.mem.ne)
  norm_eq_zero_iff u := by
    have hr_pos : 0 < r := zero_lt_one.trans_le (Fact.out : 1 ≤ r)
    rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left u.mem.ne,
      eCentralMorreyNorm_eq_zero_iff p hr_pos]
    exact ⟨fun h0 ↦ CentralMorreySpace.ext (AEEqFun.ext (h0.trans (AEEqFun.coeFn_zero).symm)),
      fun hu0 ↦ by rw [hu0, toAEEqFun_zero]; exact AEEqFun.coeFn_zero⟩

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (CentralMorreySpace p r α) :=
  NormedAddCommGroup.ofCore (normedSpaceCore r α)

noncomputable instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] :
    NormedSpace 𝕜 (CentralMorreySpace p r α) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, toAEEqFun_smul,
      eCentralMorreyNorm_congr_ae p (AEEqFun.coeFn_smul c u.toAEEqFun),
      eCentralMorreyNorm_smul, ENNReal.toReal_mul, toReal_eNorm]

instance instCompleteSpace : CompleteSpace (CentralMorreySpace p r α) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr (Fact.out : 1 ≤ r)
  obtain ⟨ϕ, hϕ_mono, hϕ_dist⟩ :=
    Metric.exists_subseq_bounded_of_cauchySeq u hu (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n))
      (fun _ ↦ by positivity)
  have hsub_dist (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      dist (u (ϕ n)) (u (ϕ m)) < 2 * ((1 / 2 : ℝ) ^ N) := by
    have h1 := hϕ_dist N (ϕ n) (hϕ_mono.monotone hn)
    have h2 := hϕ_dist N (ϕ m) (hϕ_mono.monotone hm)
    calc dist (u (ϕ n)) (u (ϕ m))
      _ ≤ dist (u (ϕ n)) (u (ϕ N)) + dist (u (ϕ N)) (u (ϕ m)) := dist_triangle _ _ _
      _ = dist (u (ϕ n)) (u (ϕ N)) + dist (u (ϕ m)) (u (ϕ N)) := by rw [dist_comm (u (ϕ N))]
      _ < (1 / 2 : ℝ) ^ N + (1 / 2 : ℝ) ^ N := add_lt_add h1 h2
      _ = 2 * ((1 / 2 : ℝ) ^ N) := by ring
  have hae_ball (k : ℤ) :
      ∀ᵐ x ∂((padicHaar p).restrict (centralBall p k)),
        ∃ l : ℂ, Tendsto (fun n : ℕ ↦ (u (ϕ n)).toAEEqFun x) atTop (𝓝 l) := by
    set Ck : ℝ≥0∞ := (padicHaar p (centralBall p k)) ^ α
    have hCk_0 : Ck ≠ 0 := padicHaar_centralBall_rpow_ne_zero p α k
    have hCk_top : Ck ≠ ⊤ := padicHaar_centralBall_rpow_ne_top p α k
    let B : ℕ → ℝ≥0∞ := fun N ↦ Ck * ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ N))
    have hB_sum : ∑' N : ℕ, B N ≠ ⊤ := by
      dsimp only [B]; rw [ENNReal.tsum_mul_left]
      refine ENNReal.mul_ne_top hCk_top ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)]
      exact ENNReal.ofReal_ne_top
    refine Lp.ae_tendsto_of_cauchy_eLpNorm
      (fun n ↦ (u (ϕ n)).toAEEqFun.aestronglyMeasurable.restrict) hr1 hB_sum
      fun N n m hn hm ↦ ?_
    have hae : (⇑(u (ϕ n)).toAEEqFun - ⇑(u (ϕ m)).toAEEqFun) =ᵐ[padicHaar p]
        ⇑(u (ϕ n) - u (ϕ m)).toAEEqFun :=
      (AEEqFun.coeFn_sub (u (ϕ n)).toAEEqFun (u (ϕ m)).toAEEqFun).symm
    have hle := eLpNorm_restrict_centralBall_le_mul_eCentralMorreyNorm p r α
      (u (ϕ n) - u (ϕ m)).toAEEqFun k
    rw [← eLpNorm_congr_ae (ae_restrict_of_ae hae)] at hle
    have hd_real : (eCentralMorreyNorm p r α (u (ϕ n) - u (ϕ m)).toAEEqFun).toReal <
        2 * ((1 / 2 : ℝ) ^ N) := by
      rw [← norm_def, ← dist_eq_norm]; exact hsub_dist N n m hn hm
    have hlt_norm : eCentralMorreyNorm p r α (u (ϕ n) - u (ϕ m)).toAEEqFun <
        ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ N)) := by
      rw [← ENNReal.ofReal_toReal (u (ϕ n) - u (ϕ m)).mem.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd_real
    exact hle.trans_lt (ENNReal.mul_lt_mul_right hCk_0 hCk_top hlt_norm)
  have hae_global : ∀ᵐ x ∂(padicHaar p),
      ∃ l : ℂ, Tendsto (fun n : ℕ ↦ (u (ϕ n)).toAEEqFun x) atTop (𝓝 l) := by
    have hall := ae_all_iff.mpr fun k : ℤ ↦
      (ae_restrict_iff' (measurableSet_centralBall p k)).mp (hae_ball k)
    filter_upwards [hall] with x hx
    rcases mem_iUnion.mp (Eq.subset (iUnion_centralBall p).symm (mem_univ x)) with ⟨k, hxk⟩
    exact hx k hxk
  obtain ⟨f_lim, hf_meas, hf_lim⟩ :=
    exists_stronglyMeasurable_limit_of_tendsto_ae
      (fun n ↦ (u (ϕ n)).toAEEqFun.aestronglyMeasurable) hae_global
  have hlim_sub (n : ℕ) :
      eCentralMorreyNorm p r α (⇑(u (ϕ n)).toAEEqFun - f_lim) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    rw [eCentralMorreyNorm_def]
    refine iSup_le fun k ↦ ?_
    have h_ae_k : ∀ᵐ x ∂((padicHaar p).restrict (centralBall p k)),
        Tendsto (fun m : ℕ ↦ (u (ϕ n)).toAEEqFun x - (u (ϕ m)).toAEEqFun x)
          atTop (𝓝 ((u (ϕ n)).toAEEqFun x - f_lim x)) := by
      filter_upwards [ae_restrict_of_ae hf_lim] with x hx
      exact tendsto_const_nhds.sub hx
    have hfatou : eLpNorm (⇑(u (ϕ n)).toAEEqFun - f_lim) (ENNReal.ofReal r)
          ((padicHaar p).restrict (centralBall p k)) ≤
        (padicHaar p (centralBall p k)) ^ α * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      refine Lp.eLpNorm_le_of_ae_tendsto ?_
        (fun m ↦ ((u (ϕ n)).toAEEqFun.aestronglyMeasurable.sub
          (u (ϕ m)).toAEEqFun.aestronglyMeasurable).restrict)
        ((u (ϕ n)).toAEEqFun.aestronglyMeasurable.sub hf_meas.aestronglyMeasurable).restrict
        h_ae_k
      filter_upwards [eventually_ge_atTop n] with m hm
      have hae : (⇑(u (ϕ n)).toAEEqFun - ⇑(u (ϕ m)).toAEEqFun) =ᵐ[padicHaar p]
          ⇑(u (ϕ n) - u (ϕ m)).toAEEqFun :=
        (AEEqFun.coeFn_sub (u (ϕ n)).toAEEqFun (u (ϕ m)).toAEEqFun).symm
      rw [eLpNorm_congr_ae (ae_restrict_of_ae hae)]
      refine (eLpNorm_restrict_centralBall_le_mul_eCentralMorreyNorm p r α _ k).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← ENNReal.ofReal_toReal (u (ϕ n) - u (ϕ m)).mem.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd := hϕ_dist n (ϕ m) (hϕ_mono.monotone hm)
      rw [dist_comm, dist_eq_norm, norm_def] at hd
      exact hd.le
    calc (padicHaar p (centralBall p k)) ^ (-α) *
          eLpNorm (⇑(u (ϕ n)).toAEEqFun - f_lim) (ENNReal.ofReal r)
            ((padicHaar p).restrict (centralBall p k))
      _ ≤ (padicHaar p (centralBall p k)) ^ (-α) *
            ((padicHaar p (centralBall p k)) ^ α * ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) :=
          mul_le_mul_of_nonneg_left hfatou (by positivity)
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          rw [← mul_assoc, ← ENNReal.rpow_add _ _ (padicHaar_centralBall_ne_zero p k)
            (padicHaar_centralBall_ne_top p k), neg_add_cancel, ENNReal.rpow_zero, one_mul]
  have hf_mem : MemCentralMorrey p r α f_lim := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have hdecomp : f_lim = (⇑(u (ϕ 0)).toAEEqFun) - (⇑(u (ϕ 0)).toAEEqFun - f_lim) := by
      ext x; simp
    rw [hdecomp, sub_eq_add_neg]
    refine (eCentralMorreyNorm_add_le p (Fact.out : 1 ≤ r) _ _).trans_lt ?_
    rw [eCentralMorreyNorm_neg]
    exact ENNReal.add_lt_top.mpr ⟨(u (ϕ 0)).mem,
      (hlim_sub 0).trans_lt ENNReal.ofReal_lt_top⟩
  let u_lim : CentralMorreySpace p r α := ofFn f_lim hf_mem
  have hsub_tend : Tendsto (u ∘ ϕ) atTop (𝓝 u_lim) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    rw [Function.comp_apply, dist_eq_norm, norm_def]
    have hae : ⇑(u (ϕ n) - u_lim).toAEEqFun =ᵐ[padicHaar p]
        (⇑(u (ϕ n)).toAEEqFun - f_lim) := by
      filter_upwards [AEEqFun.coeFn_sub (u (ϕ n)).toAEEqFun u_lim.toAEEqFun,
        coeFn_ofFn f_lim hf_mem] with x hx1 hx2
      rw [toAEEqFun_sub, hx1, Pi.sub_apply, hx2]; rfl
    rw [eCentralMorreyNorm_congr_ae p hae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlim_sub n)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact ⟨u_lim, tendsto_nhds_of_cauchySeq_of_subseq hu hϕ_mono.tendsto_atTop hsub_tend⟩

end Normed

end CentralMorreySpace

/-- Banach-space linear isometric equivalence
$M_{r,0}(\mathbb{Q}_p) \simeq_{\mathrm{li}} L^r(\mathbb{Q}_p)$ for $1 \le r < \infty$. -/
@[expose]
noncomputable def centralMorreyZeroLinearIsometryEquivLp (r : ℝ) [Fact (1 ≤ r)] :
    CentralMorreySpace p r 0 ≃ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal r) (padicHaar p) where
  toFun u := ⟨u.toAEEqFun, by
    have hr_pos : 0 < r := zero_lt_one.trans_le Fact.out
    rw [Lp.mem_Lp_iff_eLpNorm_lt_top,
      ← eCentralMorreyNorm_zero_alpha p hr_pos u.toAEEqFun.aestronglyMeasurable]
    exact u.mem⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨g.1, by
    have hr_pos : 0 < r := zero_lt_one.trans_le Fact.out
    rw [eCentralMorreyNorm_zero_alpha p hr_pos g.1.aestronglyMeasurable]
    exact g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := by
    have hr_pos : 0 < r := zero_lt_one.trans_le Fact.out
    change ‖(⟨u.toAEEqFun, _⟩ : Lp ℂ (ENNReal.ofReal r) (padicHaar p))‖ = ‖u‖
    rw [Lp.norm_def, CentralMorreySpace.norm_def,
      eCentralMorreyNorm_zero_alpha p hr_pos u.toAEEqFun.aestronglyMeasurable]

@[simp, grind =]
theorem centralMorreyZeroLinearIsometryEquivLp_apply_ofFn {r : ℝ} [Fact (1 ≤ r)]
    (f : ℚ_[p] → ℂ) (hf : MemCentralMorrey p r 0 f) :
    centralMorreyZeroLinearIsometryEquivLp p r (CentralMorreySpace.ofFn f hf) =
      ((memCentralMorrey_zero_alpha_iff p (zero_lt_one.trans_le Fact.out)).mp hf).toLp f :=
  Subtype.ext rfl

@[simp, grind =]
theorem centralMorreyZeroLinearIsometryEquivLp_symm_apply_toLp {r : ℝ} [Fact (1 ≤ r)]
    (f : ℚ_[p] → ℂ) (hf : MemLp f (ENNReal.ofReal r) (padicHaar p)) :
    (centralMorreyZeroLinearIsometryEquivLp p r).symm (hf.toLp f) =
      CentralMorreySpace.ofFn f
        ((memCentralMorrey_zero_alpha_iff p (zero_lt_one.trans_le Fact.out)).mpr hf) :=
  CentralMorreySpace.ext rfl

end CentralMorrey

/-! ### Section 2.3: Non-Density of $S(\mathbb{Q}_p)$ and Zorko Subspace $\widetilde{M}_{r,\alpha}$
-/

section ZorkoSubspace

variable (p : ℕ) [Fact p.Prime]

/-- The literal power-law witness written in `arXiv:2303.11652`:
$f(x) = \|x\|_p^{(\alpha - 1)/r}$ for $0 < \|x\|_p \le 1$ and $0$ otherwise. -/
@[expose]
noncomputable def paperLiteralMorreyWitness (r α : ℝ) (x : ℚ_[p]) : ℂ :=
  by classical exact if x ≠ 0 ∧ ‖x‖ ≤ 1 then ((‖x‖ ^ ((α - 1) / r) : ℝ) : ℂ) else 0

theorem paperLiteralMorreyWitness_def (r α : ℝ) (x : ℚ_[p]) :
    paperLiteralMorreyWitness p r α x =
      by classical exact if x ≠ 0 ∧ ‖x‖ ≤ 1 then ((‖x‖ ^ ((α - 1) / r) : ℝ) : ℂ) else 0 := rfl

private lemma one_sub_prime_inv_pos : (0 : ℝ≥0∞) < 1 - (p : ℝ≥0∞)⁻¹ := by
  rw [tsub_pos_iff_lt]
  have hp1 : (1 : ℝ≥0∞) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simpa using ENNReal.inv_lt_inv.mpr hp1

private lemma nat_rpow_zpow_eq_ofReal (k : ℤ) :
    (p : ℝ≥0∞) ^ k = ENNReal.ofReal ((p : ℝ) ^ k) := by
  rw [← Real.rpow_intCast (p : ℝ) k,
    ← ENNReal.ofReal_rpow_of_pos (prime_pos p), ENNReal.ofReal_natCast, ENNReal.rpow_intCast]

/-- **Blowup of the literal power-law witness:** for every $1 < r < \infty$ and $\alpha > 0$,
the literal formula `paperLiteralMorreyWitness p r α` ($f(x) = \|x\|_p^{(\alpha-1)/r}$ on
$|x|_p \le 1$) has $L^r(B^{-n})$ contribution at least $(1 - p^{-1}) p^{n \alpha (r - 1)}$ from
the single shell $S^{-n} \subseteq B^{-n}$, so
$\|f\|_{M_{r,\alpha}(\mathbb{Q}_p)} = \sup_{k \in \mathbb{Z}} |B^k|^{-\alpha} \|f\|_{L^r(B^k)} =
\infty$ and hence `paperLiteralMorreyWitness p r α` does not belong to
$M_{r,\alpha}(\mathbb{Q}_p)$. -/
theorem eCentralMorreyNorm_paperLiteralMorreyWitness_eq_top
    {r α : ℝ} (hr : 1 < r) (hα : 0 < α) :
    eCentralMorreyNorm p r α (paperLiteralMorreyWitness p r α) = ⊤ := by
  classical
  have hr0_pos : 0 < r := zero_lt_one.trans hr
  have hmeas : AEStronglyMeasurable (paperLiteralMorreyWitness p r α) (padicHaar p) := by
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (isClosed_singleton (x := (0 : ℚ_[p]))).isOpen_compl.measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    · exact Complex.continuous_ofReal.measurable.comp
        (continuous_norm.measurable.pow_const ((α - 1) / r))
  rw [← top_le_iff, eCentralMorreyNorm_eq_iSup_lintegral_rpow p hr0_pos hmeas]
  suffices hsup : ⨆ k : ℤ, (padicHaar p (centralBall p k)) ^ (-α * r) *
      ∫⁻ x in centralBall p k, ‖paperLiteralMorreyWitness p r α x‖ₑ ^ r ∂(padicHaar p) = ⊤ by
    rw [hsup, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr0_pos)]
  rw [iSup_eq_top]
  intro b hb
  lift b to ℝ≥0 using hb.ne
  have hp1 : (1 : ℝ) < p := one_lt_prime_real p
  have hcoeff_pos : 0 < (1 - (p : ℝ)⁻¹) := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  have hexp_pos : 0 < α * (r - 1) := mul_pos hα (sub_pos.mpr hr)
  have htend : Tendsto (fun n : ℕ ↦ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((n : ℝ) * (α * (r - 1))))
      atTop atTop :=
    Tendsto.const_mul_atTop hcoeff_pos
      ((tendsto_rpow_atTop_of_base_gt_one p hp1).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hexp_pos))
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (b : ℝ)).exists
  refine ⟨-(n : ℤ), ?_⟩
  have hsub_sphere : centralSphere p (-(n : ℤ)) ⊆ centralBall p (-(n : ℤ)) := by
    rw [centralSphere_eq_sdiff]; exact Set.sdiff_subset
  have hshell_eq : ∀ x ∈ centralSphere p (-(n : ℤ)),
      ‖paperLiteralMorreyWitness p r α x‖ₑ ^ r =
        ENNReal.ofReal (((p : ℝ) ^ (-(n : ℤ))) ^ (α - 1)) := by
    intro x hx
    have hnx : ‖x‖ = (p : ℝ) ^ (-(n : ℤ)) := (mem_centralSphere_iff p).mp hx
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnx
      exact (zpow_pos (prime_pos p) _).ne hnx
    have hx1 : ‖x‖ ≤ 1 := by
      rw [hnx]; exact zpow_le_one_of_nonpos₀ hp1.le (by omega)
    have hw : paperLiteralMorreyWitness p r α x = ((‖x‖ ^ ((α - 1) / r) : ℝ) : ℂ) := by
      rw [paperLiteralMorreyWitness_def, ite_eq_left ⟨hx0, hx1⟩]
    have hpos_nx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [hw, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos_nx.le _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hpos_nx _),
      ← Real.rpow_mul hpos_nx.le, div_mul_cancel₀ _ hr0_pos.ne', hnx]
  have hlint_ge : ENNReal.ofReal (((p : ℝ) ^ (-(n : ℤ))) ^ (α - 1)) *
        ((p : ℝ≥0∞) ^ (-(n : ℤ)) * (1 - (p : ℝ≥0∞)⁻¹)) ≤
      ∫⁻ x in centralBall p (-(n : ℤ)),
        ‖paperLiteralMorreyWitness p r α x‖ₑ ^ r ∂(padicHaar p) := by
    calc ENNReal.ofReal (((p : ℝ) ^ (-(n : ℤ))) ^ (α - 1)) *
          ((p : ℝ≥0∞) ^ (-(n : ℤ)) * (1 - (p : ℝ≥0∞)⁻¹))
      _ = ∫⁻ x in centralSphere p (-(n : ℤ)),
            ‖paperLiteralMorreyWitness p r α x‖ₑ ^ r ∂(padicHaar p) := by
          rw [setLIntegral_congr_fun (measurableSet_centralSphere p (-(n : ℤ))) hshell_eq,
            setLIntegral_const, padicHaar_centralSphere]
      _ ≤ ∫⁻ x in centralBall p (-(n : ℤ)),
            ‖paperLiteralMorreyWitness p r α x‖ₑ ^ r ∂(padicHaar p) :=
          lintegral_mono_set hsub_sphere
  have hC_lt : (b : ℝ≥0∞) < ENNReal.ofReal ((1 - (p : ℝ)⁻¹) *
      (p : ℝ) ^ ((n : ℝ) * (α * (r - 1)))) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hn
  refine hC_lt.trans_le ?_
  have hprod_eq : ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((n : ℝ) * (α * (r - 1)))) =
      (padicHaar p (centralBall p (-(n : ℤ)))) ^ (-α * r) *
        (ENNReal.ofReal (((p : ℝ) ^ (-(n : ℤ))) ^ (α - 1)) *
          ((p : ℝ≥0∞) ^ (-(n : ℤ)) * (1 - (p : ℝ≥0∞)⁻¹))) := by
    have hp_pos : (0 : ℝ) < p := prime_pos p
    have hz_pos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos hp_pos _
    have h1_sub : (1 - (p : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 - (p : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_natCast]
    rw [padicHaar_centralBall, nat_rpow_zpow_eq_ofReal p (-(n : ℤ)),
      ENNReal.ofReal_rpow_of_pos hz_pos, h1_sub,
      ← ENNReal.ofReal_mul hz_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hz_pos.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hz_pos.le _)]
    congr 1
    set kn : ℤ := -(n : ℤ)
    have hpow_z : (p : ℝ) ^ kn = (p : ℝ) ^ (kn : ℝ) := (Real.rpow_intCast (p : ℝ) kn).symm
    rw [hpow_z, ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le]
    calc (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((n : ℝ) * (α * (r - 1)))
      _ = (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ ((kn : ℝ) * (-α * r)) *
            ((p : ℝ) ^ ((kn : ℝ) * (α - 1)) * (p : ℝ) ^ (kn : ℝ))) := by
          congr 1
          rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
          congr 1; push_cast [kn]; ring
      _ = (p : ℝ) ^ ((kn : ℝ) * (-α * r)) *
            ((p : ℝ) ^ ((kn : ℝ) * (α - 1)) *
              ((p : ℝ) ^ (kn : ℝ) * (1 - (p : ℝ)⁻¹))) := by ring
  rw [hprod_eq]
  exact mul_le_mul_of_nonneg_left hlint_ge (by positivity)

/-- Corollary: `paperLiteralMorreyWitness p r α` is not in $M_{r,\alpha}(\mathbb{Q}_p)$ for any
$1 < r < \infty$ and $\alpha > 0$. -/
theorem not_memCentralMorrey_paperLiteralMorreyWitness
    {r α : ℝ} (hr : 1 < r) (hα : 0 < α) :
    ¬ MemCentralMorrey p r α (paperLiteralMorreyWitness p r α) := by
  rw [memCentralMorrey_iff, eCentralMorreyNorm_paperLiteralMorreyWitness_eq_top p hr hα]
  simp

/-- Repaired lacunary-shell witness on $\mathbb{Q}_p$:
$f(x) = p^{n(\alpha - 1/r)}$ on $S^{2^n}$ for each $n \in \mathbb{N}$, and $0$ outside
$\bigcup_{n \in \mathbb{N}} S^{2^n}$. This single witness works uniformly for all $0 < r < \infty$
and all $\alpha > 0$ (including $\alpha = 1/r$). -/
@[expose]
noncomputable def morreyNonDensityWitness (r α : ℝ) (x : ℚ_[p]) : ℂ :=
  ∑' n : ℕ, (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
    (fun _ ↦ (((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α - 1 / r)) : ℝ) : ℂ)) x

theorem morreyNonDensityWitness_def (r α : ℝ) (x : ℚ_[p]) :
    morreyNonDensityWitness p r α x =
      ∑' n : ℕ, (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
        (fun _ ↦ (((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α - 1 / r)) : ℝ) : ℂ)) x := rfl

private lemma morreyNonDensityWitness_apply_of_mem_sphere
    (r α : ℝ) (n : ℕ) {x : ℚ_[p]} (hx : x ∈ centralSphere p ((2 ^ n : ℕ) : ℤ)) :
    morreyNonDensityWitness p r α x =
      (((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α - 1 / r)) : ℝ) : ℂ) := by
  rw [morreyNonDensityWitness_def, tsum_eq_single n]
  · exact Set.indicator_of_mem hx _
  · intro m hmn
    refine Set.indicator_of_notMem (fun hxm ↦ hmn ?_) _
    have hinj : ((2 ^ m : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_centralSphere p hne) hxm hx
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (Int.ofNat.inj hinj)

private lemma morreyNonDensityWitness_apply_of_notMem
    (r α : ℝ) {x : ℚ_[p]} (hx : ∀ n : ℕ, x ∉ centralSphere p ((2 ^ n : ℕ) : ℤ)) :
    morreyNonDensityWitness p r α x = 0 := by
  rw [morreyNonDensityWitness_def]
  have hzero : ∀ n : ℕ, (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
      (fun _ ↦ (((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α - 1 / r)) : ℝ) : ℂ)) x = 0 :=
    fun n ↦ Set.indicator_of_notMem (hx n) _
  simp_rw [hzero, tsum_zero]

/-- Measurability of `morreyNonDensityWitness p r α`. -/
theorem measurable_morreyNonDensityWitness (r α : ℝ) :
    Measurable (morreyNonDensityWitness p r α) := by
  let g : ℕ → ℚ_[p] → ℂ := fun N x ↦ ∑ n ∈ Finset.range N,
    (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
      (fun _ ↦ (((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α - 1 / r)) : ℝ) : ℂ)) x
  have hg_meas (N : ℕ) : Measurable (g N) :=
    Finset.measurable_sum _ fun n _ ↦
      measurable_const.indicator (measurableSet_centralSphere p ((2 ^ n : ℕ) : ℤ))
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : ∃ n : ℕ, x ∈ centralSphere p ((2 ^ n : ℕ) : ℤ)
  · rcases hx with ⟨n₀, hxn₀⟩
    rw [morreyNonDensityWitness_apply_of_mem_sphere p r α n₀ hxn₀]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n₀] with N hN
    dsimp only [g]
    rw [Finset.sum_eq_single n₀]
    · simp only [Set.indicator_of_mem hxn₀]
    · intro m _ hmn₀
      refine Set.indicator_of_notMem (fun hxm ↦ hmn₀ ?_) _
      have hinj : ((2 ^ m : ℕ) : ℤ) = ((2 ^ n₀ : ℕ) : ℤ) := by
        by_contra hne
        exact Set.disjoint_left.mp (pairwiseDisjoint_centralSphere p hne) hxm hxn₀
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (Int.ofNat.inj hinj)
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hN)).elim
  · push Not at hx
    rw [morreyNonDensityWitness_apply_of_notMem p r α hx]
    refine tendsto_const_nhds.congr fun N ↦ ?_
    dsimp only [g]
    exact (Finset.sum_eq_zero fun n _ ↦ Set.indicator_of_notMem (hx n) _).symm

/-- **Membership of the repaired witness in $M_{r,\alpha}(\mathbb{Q}_p)$:** for every
$0 < r < \infty$ and $\alpha > 0$, `morreyNonDensityWitness p r α` belongs to
$M_{r,\alpha}(\mathbb{Q}_p)$. -/
theorem memCentralMorrey_morreyNonDensityWitness
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    MemCentralMorrey p r α (morreyNonDensityWitness p r α) := by
  have hf_ae : AEStronglyMeasurable (morreyNonDensityWitness p r α) (padicHaar p) :=
    (measurable_morreyNonDensityWitness p r α).aestronglyMeasurable
  refine ⟨hf_ae, ?_⟩
  rw [eCentralMorreyNorm_eq_iSup_lintegral_rpow p hr hf_ae]
  have hp1 : (1 : ℝ) < p := one_lt_prime_real p
  have hq_lt : (p : ℝ) ^ (-α * r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (by nlinarith)
  have hq_nonneg : 0 ≤ (p : ℝ) ^ (-α * r) := by positivity
  set C_geom : ℝ := ∑' j : ℕ, ((p : ℝ) ^ (-α * r)) ^ j
  have hgeom_sum : Summable (fun j : ℕ ↦ ((p : ℝ) ^ (-α * r)) ^ j) :=
    summable_geometric_of_lt_one hq_nonneg hq_lt
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hr).le ?_
  refine (lt_of_le_of_lt (iSup_le fun k ↦ ?_) (ENNReal.ofReal_lt_top (r := C_geom))).ne
  by_cases hk : k < 1
  · have hzero_on_ball : ∀ x ∈ centralBall p k, morreyNonDensityWitness p r α x = 0 := by
      intro x hx
      refine morreyNonDensityWitness_apply_of_notMem p r α fun n hxn ↦ ?_
      have h1 := (mem_centralBall_iff p).mp hx
      rw [(mem_centralSphere_iff p).mp hxn] at h1
      have hpow_ge : (1 : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
      exact (zpow_lt_zpow_right₀ hp1 (by omega : k < ((2 ^ n : ℕ) : ℤ))).not_ge h1
    have hlint0 : ∫⁻ x in centralBall p k,
        ‖morreyNonDensityWitness p r α x‖ₑ ^ r ∂(padicHaar p) = 0 := by
      have hcongr : ∀ x ∈ centralBall p k,
          ‖morreyNonDensityWitness p r α x‖ₑ ^ r = 0 := fun x hx ↦ by
        rw [hzero_on_ball x hx, eNorm_zero, ENNReal.zero_rpow_of_pos hr]
      rw [setLIntegral_congr_fun (measurableSet_centralBall p k) hcongr, lintegral_zero]
    rw [hlint0, mul_zero]; exact (by positivity)
  · push Not at hk
    have hcov_ball : ∀ x ∈ centralBall p k,
        ‖morreyNonDensityWitness p r α x‖ₑ ^ r ≤
          ∑' n : ℕ, (if ((2 ^ n : ℕ) : ℤ) ≤ k then
            (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
              (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)))) x
          else 0) := by
      intro x hx
      by_cases hmem : ∃ n : ℕ, x ∈ centralSphere p ((2 ^ n : ℕ) : ℤ)
      · rcases hmem with ⟨n₀, hxn₀⟩
        have hn₀_le : ((2 ^ n₀ : ℕ) : ℤ) ≤ k := by
          have h1 := (mem_centralBall_iff p).mp hx
          rw [(mem_centralSphere_iff p).mp hxn₀] at h1
          exact (zpow_le_zpow_iff_right₀ hp1).mp h1
        rw [morreyNonDensityWitness_apply_of_mem_sphere p r α n₀ hxn₀,
          ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ENNReal.ofReal_rpow_of_pos (by positivity),
          ← Real.rpow_mul (prime_pos p).le,
          show (((2 ^ n₀ : ℕ) : ℝ) * (α - 1 / r)) * r =
            ((2 ^ n₀ : ℕ) : ℝ) * (α * r - 1) by field_simp [hr.ne']]
        refine le_trans ?_ (le_tsum _ n₀)
        rw [ite_eq_left hn₀_le, Set.indicator_of_mem hxn₀]
      · push Not at hmem
        rw [morreyNonDensityWitness_apply_of_notMem p r α hmem, eNorm_zero,
          ENNReal.zero_rpow_of_pos hr]
        exact (by positivity)
    have hlint_le : ∫⁻ x in centralBall p k,
          ‖morreyNonDensityWitness p r α x‖ₑ ^ r ∂(padicHaar p) ≤
        ∑' n : ℕ, if ((2 ^ n : ℕ) : ℤ) ≤ k then
          ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r)))
        else 0 := by
      calc ∫⁻ x in centralBall p k,
            ‖morreyNonDensityWitness p r α x‖ₑ ^ r ∂(padicHaar p)
        _ ≤ ∫⁻ x in centralBall p k,
              (∑' n : ℕ, if ((2 ^ n : ℕ) : ℤ) ≤ k then
                (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
                  (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)))) x
              else 0) ∂(padicHaar p) :=
            setLIntegral_mono' (measurableSet_centralBall p k) hcov_ball
        _ = ∑' n : ℕ, ∫⁻ x in centralBall p k,
              (if ((2 ^ n : ℕ) : ℤ) ≤ k then
                (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
                  (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)))) x
              else 0) ∂(padicHaar p) := by
            refine lintegral_tsum fun n ↦ ?_
            by_cases hnk : ((2 ^ n : ℕ) : ℤ) ≤ k
            · rw [show (fun x ↦ if ((2 ^ n : ℕ) : ℤ) ≤ k then
                  (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
                    (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)))) x
                  else 0) =
                  (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
                    (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)))) by
                ext x; exact ite_eq_left hnk]
              exact (measurable_const.indicator
                (measurableSet_centralSphere p _)).aemeasurable
            · rw [show (fun x ↦ if ((2 ^ n : ℕ) : ℤ) ≤ k then
                  (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
                    (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)))) x
                  else 0) = fun _ ↦ 0 by
                ext x; exact ite_eq_right hnk]
              exact measurable_const.aemeasurable
        _ ≤ ∑' n : ℕ, if ((2 ^ n : ℕ) : ℤ) ≤ k then
              ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r)))
            else 0 := by
            refine tsum_le_tsum fun n ↦ ?_
            by_cases hnk : ((2 ^ n : ℕ) : ℤ) ≤ k
            · rw [ite_eq_left hnk]
              rw [show (fun x ↦ if ((2 ^ n : ℕ) : ℤ) ≤ k then
                  (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
                    (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)))) x
                  else 0) =
                  (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
                    (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)))) by
                ext x; exact ite_eq_left hnk]
              calc ∫⁻ x in centralBall p k,
                    (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
                      (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)))) x
                      ∂(padicHaar p)
                _ ≤ ∫⁻ x, (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
                      (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)))) x
                      ∂(padicHaar p) := setLIntegral_le_lintegral _ _
                _ = ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1))) *
                      padicHaar p (centralSphere p ((2 ^ n : ℕ) : ℤ)) :=
                    lintegral_indicator_const (measurableSet_centralSphere p _) _
                _ ≤ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1))) *
                      (p : ℝ≥0∞) ^ ((2 ^ n : ℕ) : ℤ) := by
                    rw [padicHaar_centralSphere]
                    exact mul_le_mul_of_nonneg_left
                      (mul_le_of_le_one_right (by positivity) tsub_le_self) (by positivity)
                _ = ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r))) := by
                    rw [nat_rpow_zpow_eq_ofReal p ((2 ^ n : ℕ) : ℤ),
                      ← ENNReal.ofReal_mul (by positivity),
                      ← Real.rpow_intCast (p : ℝ) ((2 ^ n : ℕ) : ℤ),
                      ← Real.rpow_add (prime_pos p)]
                    congr 2; push_cast; ring
            · have hzero_fn : (fun x ↦ if ((2 ^ n : ℕ) : ℤ) ≤ k then
                  (centralSphere p ((2 ^ n : ℕ) : ℤ)).indicator
                    (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)))) x
                  else 0) = fun _ ↦ 0 := by ext x; exact ite_eq_right hnk
              rw [hzero_fn, lintegral_zero, ite_eq_right hnk]
    have hfactor : (padicHaar p (centralBall p k)) ^ (-α * r) =
        ENNReal.ofReal ((p : ℝ) ^ (-(k : ℝ) * (α * r))) := by
      rw [padicHaar_centralBall, nat_rpow_zpow_eq_ofReal p k,
        ← Real.rpow_intCast (p : ℝ) k,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (prime_pos p) _),
        ← Real.rpow_mul (prime_pos p).le]
      congr 2; ring
    calc (padicHaar p (centralBall p k)) ^ (-α * r) *
          ∫⁻ x in centralBall p k, ‖morreyNonDensityWitness p r α x‖ₑ ^ r ∂(padicHaar p)
      _ ≤ ENNReal.ofReal ((p : ℝ) ^ (-(k : ℝ) * (α * r))) *
            ∑' n : ℕ, (if ((2 ^ n : ℕ) : ℤ) ≤ k then
              ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r)))
            else 0) := by
          rw [hfactor]; exact mul_le_mul_of_nonneg_left hlint_le (by positivity)
      _ = ∑' n : ℕ, (if ((2 ^ n : ℕ) : ℤ) ≤ k then
            ENNReal.ofReal (((p : ℝ) ^ (-α * r)) ^ (k - ((2 ^ n : ℕ) : ℤ)).toNat)
          else 0) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          by_cases hnk : ((2 ^ n : ℕ) : ℤ) ≤ k
          · rw [ite_eq_left hnk, ite_eq_left hnk,
              ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (prime_pos p),
              ← Real.rpow_natCast, ← Real.rpow_mul (prime_pos p).le]
            congr 2
            have hsub : ((k - ((2 ^ n : ℕ) : ℤ)).toNat : ℝ) = (k : ℝ) - ((2 ^ n : ℕ) : ℝ) := by
              have hnn : 0 ≤ k - ((2 ^ n : ℕ) : ℤ) := sub_nonneg.mpr hnk
              exact_mod_cast Int.toNat_of_nonneg hnn
            rw [hsub]; ring
          · rw [ite_eq_right hnk, ite_eq_right hnk, mul_zero]
      _ ≤ ENNReal.ofReal C_geom := by
          let idx : ℕ → ℕ := fun n ↦ (k - ((2 ^ n : ℕ) : ℤ)).toNat
          let g_term : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (((p : ℝ) ^ (-α * r)) ^ j)
          have hsum_g : ∑' j : ℕ, g_term j = ENNReal.ofReal C_geom :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom_sum).symm
          rw [← hsum_g]
          let S_set : Set ℕ := {n : ℕ | ((2 ^ n : ℕ) : ℤ) ≤ k}
          have hinj : Set.InjOn idx S_set := by
            intro n₁ hn₁ n₂ hn₂ heq
            dsimp only [idx] at heq
            have h1 : 0 ≤ k - ((2 ^ n₁ : ℕ) : ℤ) := sub_nonneg.mpr hn₁
            have h2 : 0 ≤ k - ((2 ^ n₂ : ℕ) : ℤ) := sub_nonneg.mpr hn₂
            have hzeq : k - ((2 ^ n₁ : ℕ) : ℤ) = k - ((2 ^ n₂ : ℕ) : ℤ) := by
              calc k - ((2 ^ n₁ : ℕ) : ℤ) = ((idx n₁ : ℤ)) := (Int.toNat_of_nonneg h1).symm
                _ = ((idx n₂ : ℤ)) := congrArg Int.ofNat heq
                _ = k - ((2 ^ n₂ : ℕ) : ℤ) := Int.toNat_of_nonneg h2
            have hpow_eq : (2 ^ n₁ : ℕ) = 2 ^ n₂ := by omega
            exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow_eq
          have hite_eq : (fun n : ℕ ↦ if ((2 ^ n : ℕ) : ℤ) ≤ k then g_term (idx n) else 0) =
              S_set.indicator (fun n ↦ g_term (idx n)) := by
            ext n; simp [S_set, Set.indicator_apply]
          rw [hite_eq]
          calc ∑' n : ℕ, S_set.indicator (fun n ↦ g_term (idx n)) n
            _ = ∑' n : S_set, g_term (idx n.1) := (tsum_subtype S_set (fun n ↦ g_term (idx n))).symm
            _ ≤ ∑' j : ℕ, g_term j :=
                tsum_comp_le_tsum_of_injective (fun a b h ↦ Subtype.ext (hinj a.2 b.2 h)) g_term

/-- **Uniform positive distance from `morreyNonDensityWitness p r α` to $S(\mathbb{Q}_p)$:** for
every $0 < r < \infty$, there exists $c > 0$ (namely $(1 - p^{-1})^{1/r}$) such that
$\|f - \varphi\|_{M_{r,\alpha}(\mathbb{Q}_p)} \ge c$ for every $\varphi \in S(\mathbb{Q}_p)$. -/
theorem exists_pos_le_eCentralMorreyNorm_morreyNonDensityWitness_sub
    {r : ℝ} (hr : 0 < r) (α : ℝ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
      ∀ φ ∈ TauCeti.localSchwartz ℚ_[p],
        c ≤ eCentralMorreyNorm p r α (morreyNonDensityWitness p r α - φ) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  set c : ℝ≥0∞ := (1 - (p : ℝ≥0∞)⁻¹) ^ (1 / r)
  have hc_pos : 0 < c := ENNReal.rpow_pos (one_sub_prime_inv_pos p)
    (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  have hc_top : c < ⊤ := ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hr).le
    (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  refine ⟨c, hc_pos, hc_top, fun φ hφ ↦ ?_⟩
  obtain ⟨K, hK_supp⟩ := exists_support_subset_centralBall_of_mem_localSchwartz p hφ
  obtain ⟨n, hn_gt⟩ : ∃ n : ℕ, K < ((2 ^ n : ℕ) : ℤ) := by
    refine ⟨K.toNat + 1, ?_⟩
    have h1 : K ≤ (K.toNat : ℤ) := Int.self_le_toNat K
    have h2 : K.toNat + 1 ≤ 2 ^ (K.toNat + 1) := (K.toNat + 1).lt_two_pow_self.le
    omega
  set kn : ℤ := ((2 ^ n : ℕ) : ℤ)
  have hdiff_meas : AEStronglyMeasurable (morreyNonDensityWitness p r α - φ)
      ((padicHaar p).restrict (centralBall p kn)) :=
    ((measurable_morreyNonDensityWitness p r α).aestronglyMeasurable.sub
      (localSchwartz_continuous p hφ).aestronglyMeasurable).restrict
  refine le_trans ?_ (term_le_eCentralMorreyNorm p r α (morreyNonDensityWitness p r α - φ) kn)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hdiff_meas,
    ENNReal.toReal_ofReal hr.le]
  have hsub_sphere : centralSphere p kn ⊆ centralBall p kn := by
    rw [centralSphere_eq_sdiff]; exact Set.sdiff_subset
  have hshell_eq : ∀ x ∈ centralSphere p kn,
      ‖(morreyNonDensityWitness p r α - φ) x‖ₑ ^ r =
        ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1))) := by
    intro x hx
    have hφ0 : φ x = 0 := Function.notMem_support.mp fun hxs ↦ by
      have h1 := (mem_centralBall_iff p).mp (hK_supp hxs)
      rw [(mem_centralSphere_iff p).mp hx] at h1
      exact (zpow_lt_zpow_right₀ (one_lt_prime_real p) hn_gt).not_ge h1
    rw [Pi.sub_apply, hφ0, sub_zero, morreyNonDensityWitness_apply_of_mem_sphere p r α n hx,
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (prime_pos p) _),
      ← Real.rpow_mul (prime_pos p).le,
      show (((2 ^ n : ℕ) : ℝ) * (α - 1 / r)) * r =
        ((2 ^ n : ℕ) : ℝ) * (α * r - 1) by field_simp [hr.ne']]
  have hlint_ge : ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r))) *
        (1 - (p : ℝ≥0∞)⁻¹) ≤
      ∫⁻ x in centralBall p kn,
        ‖(morreyNonDensityWitness p r α - φ) x‖ₑ ^ r ∂(padicHaar p) := by
    calc ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r))) * (1 - (p : ℝ≥0∞)⁻¹)
      _ = ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1))) *
            ((p : ℝ≥0∞) ^ kn * (1 - (p : ℝ≥0∞)⁻¹)) := by
          suffices h : ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r))) =
              ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1))) *
                (p : ℝ≥0∞) ^ kn by
            rw [h, mul_assoc]
          have hkn_eq : (p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r)) =
              (p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r - 1)) * (p : ℝ) ^ kn := by
            rw [← Real.rpow_intCast (p : ℝ) kn, ← Real.rpow_add (prime_pos p)]
            congr 1; push_cast [kn]; ring
          rw [hkn_eq, ENNReal.ofReal_mul (Real.rpow_nonneg (prime_pos p).le _),
            nat_rpow_zpow_eq_ofReal p kn]
      _ = ∫⁻ x in centralSphere p kn,
            ‖(morreyNonDensityWitness p r α - φ) x‖ₑ ^ r ∂(padicHaar p) := by
          rw [setLIntegral_congr_fun (measurableSet_centralSphere p kn) hshell_eq,
            setLIntegral_const, padicHaar_centralSphere]
      _ ≤ ∫⁻ x in centralBall p kn,
            ‖(morreyNonDensityWitness p r α - φ) x‖ₑ ^ r ∂(padicHaar p) :=
          lintegral_mono_set hsub_sphere
  have hcancel : (padicHaar p (centralBall p kn)) ^ (-α) *
      (ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r))) *
        (1 - (p : ℝ≥0∞)⁻¹)) ^ (1 / r) = c := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr).le, ← mul_assoc]
    suffices h1 : (padicHaar p (centralBall p kn)) ^ (-α) *
        (ENNReal.ofReal ((p : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * (α * r)))) ^ (1 / r) = 1 by
      rw [h1, one_mul]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (prime_pos p) _),
      ← Real.rpow_mul (prime_pos p).le,
      show (((2 ^ n : ℕ) : ℝ) * (α * r)) * (1 / r) = ((2 ^ n : ℕ) : ℝ) * α by
        field_simp [hr.ne'],
      padicHaar_centralBall, nat_rpow_zpow_eq_ofReal p kn,
      ← Real.rpow_intCast (p : ℝ) kn,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (prime_pos p) _),
      ← Real.rpow_mul (prime_pos p).le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (prime_pos p).le _),
      ← Real.rpow_add (prime_pos p)]
    have hexp : (kn : ℝ) * (-α) + ((2 ^ n : ℕ) : ℝ) * α = 0 := by push_cast [kn]; ring
    rw [hexp, Real.rpow_zero, ENNReal.ofReal_one]
  rw [← hcancel]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow hlint_ge (one_div_pos.mpr hr).le) (by positivity)

/-- Unclosed linear span of $(S(\mathbb{Q}_p) \cap M_{r,\alpha}(\mathbb{Q}_p))$ inside
`CentralMorreySpace p r α`. (Intersecting with `MemCentralMorrey` handles all $\alpha > 0$,
including $\alpha > 1/r$ where Schwartz functions nonzero at $0$ leave $M_{r,\alpha}$.) -/
@[expose]
noncomputable def schwartzMorreySubmodule (r α : ℝ) :
    Submodule ℂ (CentralMorreySpace p r α) where
  carrier := {u | ∃ (φ : ℚ_[p] → ℂ) (_ : φ ∈ TauCeti.localSchwartz ℚ_[p])
    (hφM : MemCentralMorrey p r α φ), u = CentralMorreySpace.ofFn φ hφM}
  zero_mem' := ⟨0, Submodule.zero_mem _, ⟨aestronglyMeasurable_zero, by simp⟩,
    CentralMorreySpace.ext (AEEqFun.ext (AEEqFun.coeFn_zero.trans
      (CentralMorreySpace.coeFn_ofFn 0 _).symm))⟩
  add_mem' := by
    rintro _ _ ⟨φ₁, hφ₁S, hφ₁M, rfl⟩ ⟨φ₂, hφ₂S, hφ₂M, rfl⟩
    have hsumM : MemCentralMorrey p r α (φ₁ + φ₂) := by
      refine ⟨hφ₁M.1.add hφ₂M.1, ?_⟩
      have hu := (CentralMorreySpace.ofFn φ₁ hφ₁M + CentralMorreySpace.ofFn φ₂ hφ₂M).mem
      have hae : ⇑(CentralMorreySpace.ofFn φ₁ hφ₁M + CentralMorreySpace.ofFn φ₂ hφ₂M).toAEEqFun =ᵐ[
          padicHaar p] φ₁ + φ₂ := by
        filter_upwards [AEEqFun.coeFn_add (CentralMorreySpace.ofFn φ₁ hφ₁M).toAEEqFun
            (CentralMorreySpace.ofFn φ₂ hφ₂M).toAEEqFun,
          CentralMorreySpace.coeFn_ofFn φ₁ hφ₁M,
          CentralMorreySpace.coeFn_ofFn φ₂ hφ₂M] with x hx h1 h2
        rw [CentralMorreySpace.toAEEqFun_add, hx, Pi.add_apply, h1, h2]; rfl
      rwa [eCentralMorreyNorm_congr_ae p hae] at hu
    refine ⟨φ₁ + φ₂, Submodule.add_mem _ hφ₁S hφ₂S, hsumM, CentralMorreySpace.ext (AEEqFun.ext ?_)⟩
    filter_upwards [AEEqFun.coeFn_add (CentralMorreySpace.ofFn φ₁ hφ₁M).toAEEqFun
        (CentralMorreySpace.ofFn φ₂ hφ₂M).toAEEqFun,
      CentralMorreySpace.coeFn_ofFn φ₁ hφ₁M,
      CentralMorreySpace.coeFn_ofFn φ₂ hφ₂M,
      CentralMorreySpace.coeFn_ofFn (φ₁ + φ₂) hsumM] with x hx h1 h2 h12
    rw [CentralMorreySpace.toAEEqFun_add, hx, Pi.add_apply, h1, h2, h12]; rfl
  smul_mem' := by
    rintro c _ ⟨φ, hφS, hφM, rfl⟩
    have hsmulM : MemCentralMorrey p r α (c • φ) := by
      refine ⟨hφM.1.const_smul c, ?_⟩
      rw [eCentralMorreyNorm_smul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hφM.2
    refine ⟨c • φ, Submodule.smul_mem _ c hφS, hsmulM, CentralMorreySpace.ext (AEEqFun.ext ?_)⟩
    filter_upwards [AEEqFun.coeFn_smul c (CentralMorreySpace.ofFn φ hφM).toAEEqFun,
      CentralMorreySpace.coeFn_ofFn φ hφM,
      CentralMorreySpace.coeFn_ofFn (c • φ) hsmulM] with x hx h1 hc1
    rw [CentralMorreySpace.toAEEqFun_smul, hx, Pi.smul_apply, h1, hc1]; rfl

/-- The Zorko-type closed subspace $\widetilde{M}_{r,\alpha}(\mathbb{Q}_p)$, defined as the
closure in $M_{r,\alpha}(\mathbb{Q}_p)$ of $S(\mathbb{Q}_p) \cap M_{r,\alpha}(\mathbb{Q}_p)$. -/
@[expose]
noncomputable def zorkoCentralMorreySubspace (r α : ℝ) [Fact (1 ≤ r)] :
    Submodule ℂ (CentralMorreySpace p r α) :=
  (schwartzMorreySubmodule p r α).topologicalClosure

theorem zorkoCentralMorreySubspace_def (r α : ℝ) [Fact (1 ≤ r)] :
    zorkoCentralMorreySubspace p r α = (schwartzMorreySubmodule p r α).topologicalClosure := rfl

/-- **Non-density of $S(\mathbb{Q}_p)$ in $M_{r,\alpha}(\mathbb{Q}_p)$ and properness of
$\widetilde{M}_{r,\alpha}(\mathbb{Q}_p)$:** for every $1 \le r < \infty$ and $\alpha > 0$,
`morreyNonDensityWitness p r α` defines an element of $M_{r,\alpha}(\mathbb{Q}_p)$ outside
$\widetilde{M}_{r,\alpha}(\mathbb{Q}_p)$, so $\widetilde{M}_{r,\alpha}(\mathbb{Q}_p) < \top$. -/
theorem notMem_zorkoCentralMorreySubspace_morreyNonDensityWitness
    {r α : ℝ} [Fact (1 ≤ r)] (hα : 0 < α) :
    CentralMorreySpace.ofFn (morreyNonDensityWitness p r α)
      (memCentralMorrey_morreyNonDensityWitness p (zero_lt_one.trans_le Fact.out) hα) ∉
      zorkoCentralMorreySubspace p r α := by
  have hr_pos : 0 < r := zero_lt_one.trans_le Fact.out
  set hf := memCentralMorrey_morreyNonDensityWitness p hr_pos hα
  set w := CentralMorreySpace.ofFn (morreyNonDensityWitness p r α) hf
  obtain ⟨c, hc_pos, hc_top, hc_le⟩ :=
    exists_pos_le_eCentralMorreyNorm_morreyNonDensityWitness_sub p hr_pos α
  have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_top.ne
  intro hw_cl
  change w ∈ (schwartzMorreySubmodule p r α).topologicalClosure at hw_cl
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hw_cl
  obtain ⟨u, ⟨φ, hφS, hφM, rfl⟩, hdist⟩ := hw_cl c.toReal hc_real_pos
  have hae : ⇑(w - CentralMorreySpace.ofFn φ hφM).toAEEqFun =ᵐ[padicHaar p]
      morreyNonDensityWitness p r α - φ := by
    filter_upwards [AEEqFun.coeFn_sub w.toAEEqFun (CentralMorreySpace.ofFn φ hφM).toAEEqFun,
      CentralMorreySpace.coeFn_ofFn _ hf, CentralMorreySpace.coeFn_ofFn φ hφM] with x hx hw_x hφ_x
    rw [CentralMorreySpace.toAEEqFun_sub, hx, Pi.sub_apply, hw_x, hφ_x]; rfl
  have hle_norm : c.toReal ≤ dist w (CentralMorreySpace.ofFn φ hφM) := by
    rw [dist_eq_norm, CentralMorreySpace.norm_def]
    have hfin := (w - CentralMorreySpace.ofFn φ hφM).mem.ne
    rw [eCentralMorreyNorm_congr_ae p hae] at hfin ⊢
    exact ENNReal.toReal_mono hfin (hc_le φ hφS)
  exact hdist.not_ge hle_norm

/-- Properness $\widetilde{M}_{r,\alpha}(\mathbb{Q}_p) < \top$ in $M_{r,\alpha}(\mathbb{Q}_p)$ for
every $1 \le r < \infty$ and $\alpha > 0$. -/
theorem zorkoCentralMorreySubspace_lt_top {r α : ℝ} [Fact (1 ≤ r)] (hα : 0 < α) :
    zorkoCentralMorreySubspace p r α < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  refine notMem_zorkoCentralMorreySubspace_morreyNonDensityWitness (p := p) (r := r) hα ?_
  rw [htop]; exact Submodule.mem_top

end ZorkoSubspace

end Papers.arxiv_2303_11652
