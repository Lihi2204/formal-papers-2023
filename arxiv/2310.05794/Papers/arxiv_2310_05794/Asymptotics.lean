module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saulo Queiroz, João P. Vilela, Edmundo
   Monteiro, "Computation-Limited Signals: A Channel Capacity Regime Constrained by
   Computational Complexity", arXiv:2310.05794 (v3), https://arxiv.org/abs/2310.05794v3, DOI:
   https://doi.org/10.1109/LCOMM.2024.3417711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Asymptotic Notation and Shannon AWGN Capacity Regimes

This module formalizes Section II of `arXiv:2310.05794v3`, covering:

1. **Section II-A**: Limit-based asymptotic growth relations
   ($\Theta$, $o$, $\omega$, $O$, $\Omega$), algebraic closure (reflexivity, symmetry,
   transitivity), mutual exclusivity, trichotomy under ratio-limit existence, and full equivalence
   bridges to Mathlib's `Asymptotics` predicates (`IsLittleO`, `IsBigO`, `IsTheta`).
2. **Section II-B**: Classical Shannon AWGN capacity
   $C = W \log_2(1 + \mathsf{SNR})$ with $\mathsf{SNR} = \mathcal{P}/(W N_0)$, exact bridge to
   `PaperLib.InformationTheory.GaussianChannel` (`complexAWGNCapacityBits`, mutual-information
   converse, and Gaussian attainment), classic data rate $R = B(W)/T_{\mathrm{sym}}$ and spectral
   efficiency $SE = R/W$, Power-Limited Regime (PLR) and Bandwidth-Limited Regime (BLR) asymptotics
   (including the BLR-to-PLR transition as bandwidth $W$ widens at fixed power $\mathcal{P}$), the
   fixed-SNR regime $C(W) = \Theta(W) \to \infty$, and the time-complexity-constrained data rate
   $R_{\mathrm{comp}}(W) = B(W)/(t \cdot T(W) + T_{\mathrm{sym}}(W))$ with bounded or constant
   symbol duration $T_{\mathrm{sym}}$.

## Main declarations

* `Papers.arxiv_2310_05794.IsLimitTheta`, `Papers.arxiv_2310_05794.IsLimitLittleO`,
  `Papers.arxiv_2310_05794.IsLimitLittleOmega`, `Papers.arxiv_2310_05794.IsLimitBigO`,
  `Papers.arxiv_2310_05794.IsLimitBigOmega`,
  `Papers.arxiv_2310_05794.HasAsymptoticRatioLimit`: limit-based asymptotic growth predicates,
  trichotomy, and full `↔` equivalences with Mathlib's `=o[l]`, `=O[l]`, and `=Θ[l]`.
* `Papers.arxiv_2310_05794.awgnCapacity`, `Papers.arxiv_2310_05794.awgnSnr`,
  `Papers.arxiv_2310_05794.awgnChannelCapacity`, `Papers.arxiv_2310_05794.classicDataRate`,
  `Papers.arxiv_2310_05794.spectralEfficiency`: Shannon AWGN capacity, SNR, classic data rate,
  spectral efficiency, and `InformationTheory.complexAWGNCapacityBits` / mutual-information bridges.
* `Papers.arxiv_2310_05794.compDataRate`, `Papers.arxiv_2310_05794.compDataRateFun`:
  time-complexity-constrained data rate for constant and bounded-function symbol duration
  $T_{\mathrm{sym}}$, together with $\Theta(B/T)$, $\omega$, and $o$ asymptotic limits.

## Source correspondence

* `\label{sec:rationale}` / `\label{subsec:asymptotic}` (Section II-A):
  `Papers.arxiv_2310_05794.IsLimitTheta`, `Papers.arxiv_2310_05794.IsLimitLittleO`,
  `Papers.arxiv_2310_05794.IsLimitLittleOmega`,
  `Papers.arxiv_2310_05794.HasAsymptoticRatioLimit`,
  and `Papers.arxiv_2310_05794.hasAsymptoticRatioLimit_iff_trichotomy`.
* `\eqref{eq:o}`: `Papers.arxiv_2310_05794.IsLimitBigO`,
  `Papers.arxiv_2310_05794.isBigO_iff_isLimitBigO`.
* `\eqref{eq:omega}`: `Papers.arxiv_2310_05794.IsLimitBigOmega`,
  `Papers.arxiv_2310_05794.isBigO_symm_iff_isLimitBigOmega`,
  `Papers.arxiv_2310_05794.isLimitBigOmega_iff_isLimitBigO_symm`.
* `\eqref{eq:asymptoticnotation}` / `\eqref{eq:prop1}` / `\eqref{eq:prop2}` / `\eqref{eq:prop3}`:
  `Papers.arxiv_2310_05794.isTheta_iff_isLimitTheta`,
  `Papers.arxiv_2310_05794.isLittleO_iff_isLimitLittleO`,
  `Papers.arxiv_2310_05794.isLimitLittleOmega_iff_isLimitLittleO_symm`.
* `\label{subsec:rationale}` / `\label{subsec:shannonregimes}` / `\eqref{eqn:shannon}` /
  `\eqref{eqn:snr}` / `\eqref{eq:datarate}` / `\eqref{eq:se}`:
  `Papers.arxiv_2310_05794.awgnCapacity`, `Papers.arxiv_2310_05794.awgnSnr`,
  `Papers.arxiv_2310_05794.awgnChannelCapacity`, `Papers.arxiv_2310_05794.classicDataRate`,
  `Papers.arxiv_2310_05794.spectralEfficiency`,
  `Papers.arxiv_2310_05794.awgnChannelCapacity_eq_complexAWGNCapacityBits`,
  `Papers.arxiv_2310_05794.isEquivalent_logb_one_add_nhds_zero`,
  `Papers.arxiv_2310_05794.tendsto_awgnChannelCapacity_atTop`,
  `Papers.arxiv_2310_05794.isEquivalent_logb_one_add_atTop`,
  `Papers.arxiv_2310_05794.isEquivalent_awgnChannelCapacity_blr_nhdsWithin_zero`.
* `\label{subsubsec:snrregime}` / `\eqref{eq:dataratecomp}`:
  `Papers.arxiv_2310_05794.awgnSnr_fixed`,
  `Papers.arxiv_2310_05794.isLimitTheta_awgnCapacity_fixed_snr`,
  `Papers.arxiv_2310_05794.tendsto_awgnCapacity_fixed_snr_atTop`,
  `Papers.arxiv_2310_05794.compDataRate`, `Papers.arxiv_2310_05794.compDataRateFun`,
  `Papers.arxiv_2310_05794.compDataRate_lt_awgnCapacity`,
  `Papers.arxiv_2310_05794.isLimitTheta_compDataRateFun_div`,
  `Papers.arxiv_2310_05794.tendsto_compDataRateFun_atTop_of_isLimitLittleOmega`,
  `Papers.arxiv_2310_05794.tendsto_compDataRateFun_zero_of_isLimitLittleO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05794

open Filter Asymptotics
open scoped Topology

/-! ### Section II-A: Limit-Based Asymptotic Notation -/

section AsymptoticNotation

variable {α : Type*} {l : Filter α} {f g h : α → ℝ}

/-- Limit-based asymptotic tight growth $f = \Theta(g)$ along a filter $l$, defined by
$\lim_{x \to l} f(x)/g(x) = c$ for some real constant $c > 0$. -/
def IsLimitTheta (l : Filter α) (f g : α → ℝ) : Prop :=
  ∃ c > 0, Filter.Tendsto (fun x ↦ f x / g x) l (nhds c)

/-- Definitional unfolding of `IsLimitTheta`. -/
theorem isLimitTheta_def (l : Filter α) (f g : α → ℝ) :
    IsLimitTheta l f g = (∃ c > 0, Filter.Tendsto (fun x ↦ f x / g x) l (nhds c)) := by
  rfl

@[simp, grind =]
theorem isLimitTheta_iff (l : Filter α) (f g : α → ℝ) :
    IsLimitTheta l f g ↔ ∃ c > 0, Filter.Tendsto (fun x ↦ f x / g x) l (nhds c) := by
  rfl

/-- Symmetry of limit-based asymptotic tight growth: if $f = \Theta(g)$, then $g = \Theta(f)$
with reciprocal limit constant $c^{-1} > 0$. -/
theorem IsLimitTheta.symm (h : IsLimitTheta l f g) : IsLimitTheta l g f := by
  rw [isLimitTheta_iff] at h ⊢
  rcases h with ⟨c, hc, hlim⟩
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  have hinv := hlim.inv₀ hc.ne'
  simpa only [inv_div] using hinv

/-- Reflexivity of limit-based asymptotic tight growth for eventually nonzero functions. -/
theorem IsLimitTheta.refl (hg : ∀ᶠ x in l, g x ≠ 0) : IsLimitTheta l g g := by
  rw [isLimitTheta_iff]
  refine ⟨1, one_pos, ?_⟩
  have heq : (fun _ : α ↦ (1 : ℝ)) =ᶠ[l] fun x ↦ g x / g x :=
    hg.mono fun x hx ↦ (div_self hx).symm
  exact tendsto_const_nhds.congr' heq

/-- Transitivity of limit-based asymptotic tight growth along functions that are eventually
nonzero. -/
theorem IsLimitTheta.trans (hfg : IsLimitTheta l f g) (hgh : IsLimitTheta l g h)
    (hg : ∀ᶠ x in l, g x ≠ 0) : IsLimitTheta l f h := by
  rw [isLimitTheta_iff] at hfg hgh ⊢
  rcases hfg with ⟨c₁, hc₁, hlim₁⟩
  rcases hgh with ⟨c₂, hc₂, hlim₂⟩
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
  have heq : (fun x ↦ (f x / g x) * (g x / h x)) =ᶠ[l] fun x ↦ f x / h x :=
    hg.mono fun x hx ↦ div_mul_div_cancel₀ hx
  exact (hlim₁.mul hlim₂).congr' heq

/-- If $f = \Theta(g)$ in the limit sense and $g$ is eventually nonzero, then $f = O(g)$ in
Mathlib's `Asymptotics.IsBigO` sense. -/
theorem IsLimitTheta.isBigO (h : IsLimitTheta l f g) (hg : ∀ᶠ x in l, g x ≠ 0) :
    f =O[l] g := by
  rw [isLimitTheta_iff] at h
  rcases h with ⟨c, _, hlim⟩
  have hbound : ∀ᶠ x in l, ‖f x / g x‖ ≤ ‖c‖ + 1 := by
    have hnhds : {y : ℝ | ‖y‖ ≤ ‖c‖ + 1} ∈ nhds c := by
      refine Filter.mem_of_superset (Metric.ball_mem_nhds c zero_lt_one) ?_
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [Set.mem_ofPred_eq]
      have := norm_sub_norm_le y c
      linarith
    exact hlim.eventually hnhds
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖c‖ + 1, (hbound.and hg).mono ?_⟩
  rintro x ⟨hbx, hgx⟩
  have hmul : ‖f x / g x‖ * ‖g x‖ ≤ (‖c‖ + 1) * ‖g x‖ :=
    mul_le_mul_of_nonneg_right hbx (norm_nonneg _)
  rwa [← norm_mul, div_mul_cancel₀ _ hgx] at hmul

/-- If $f = \Theta(g)$ in the limit sense and $g$ is eventually nonzero, then $g = O(f)$ in
Mathlib's `Asymptotics.IsBigO` sense. -/
theorem IsLimitTheta.isBigO_symm (h : IsLimitTheta l f g) (hg : ∀ᶠ x in l, g x ≠ 0) :
    g =O[l] f := by
  have hf : ∀ᶠ x in l, f x ≠ 0 := by
    rw [isLimitTheta_iff] at h
    rcases h with ⟨c, hc, hlim⟩
    have hne : ∀ᶠ x in l, f x / g x ≠ 0 :=
      hlim.eventually (eventually_ne_nhds hc.ne')
    exact (hne.and hg).mono fun x ⟨hdiv, _⟩ hfx ↦ hdiv (by simp [hfx])
  exact h.symm.isBigO hf

/-- If $f = \Theta(g)$ in the limit sense and $g$ is eventually nonzero, then $f = \Theta(g)$ in
Mathlib's `Asymptotics.IsTheta` sense. -/
theorem IsLimitTheta.isTheta (h : IsLimitTheta l f g) (hg : ∀ᶠ x in l, g x ≠ 0) :
    f =Θ[l] g :=
  ⟨h.isBigO hg, h.isBigO_symm hg⟩

/-- Limit-based strictly lower asymptotic growth $f = o(g)$ along a filter $l$, defined by
$\lim_{x \to l} f(x)/g(x) = 0$. -/
def IsLimitLittleO (l : Filter α) (f g : α → ℝ) : Prop :=
  Filter.Tendsto (fun x ↦ f x / g x) l (nhds 0)

/-- Definitional unfolding of `IsLimitLittleO`. -/
theorem isLimitLittleO_def (l : Filter α) (f g : α → ℝ) :
    IsLimitLittleO l f g = Filter.Tendsto (fun x ↦ f x / g x) l (nhds 0) := by
  rfl

@[simp, grind =]
theorem isLimitLittleO_iff (l : Filter α) (f g : α → ℝ) :
    IsLimitLittleO l f g ↔ Filter.Tendsto (fun x ↦ f x / g x) l (nhds 0) := by
  rfl

/-- Equivalence between Mathlib's `f =o[l] g` and limit-based `IsLimitLittleO l f g` when $g$ is
eventually nonzero. -/
theorem isLittleO_iff_isLimitLittleO (hg : ∀ᶠ x in l, g x ≠ 0) :
    f =o[l] g ↔ IsLimitLittleO l f g := by
  rw [isLimitLittleO_iff]
  exact Asymptotics.isLittleO_iff_tendsto' (hg.mono fun _ hgx h0 ↦ absurd h0 hgx)

/-- If $f = o(g)$ in the limit sense and $g$ is eventually nonzero, then $f = o(g)$ in Mathlib's
`Asymptotics.IsLittleO` sense. -/
theorem IsLimitLittleO.isLittleO (h : IsLimitLittleO l f g) (hg : ∀ᶠ x in l, g x ≠ 0) :
    f =o[l] g :=
  (isLittleO_iff_isLimitLittleO hg).mpr h

/-- Limit-based strictly higher asymptotic growth $f = \omega(g)$ along a filter $l$, defined by
$\lim_{x \to l} f(x)/g(x) = \infty$. -/
def IsLimitLittleOmega (l : Filter α) (f g : α → ℝ) : Prop :=
  Filter.Tendsto (fun x ↦ f x / g x) l Filter.atTop

/-- Definitional unfolding of `IsLimitLittleOmega`. -/
theorem isLimitLittleOmega_def (l : Filter α) (f g : α → ℝ) :
    IsLimitLittleOmega l f g = Filter.Tendsto (fun x ↦ f x / g x) l Filter.atTop := by
  rfl

@[simp, grind =]
theorem isLimitLittleOmega_iff (l : Filter α) (f g : α → ℝ) :
    IsLimitLittleOmega l f g ↔ Filter.Tendsto (fun x ↦ f x / g x) l Filter.atTop := by
  rfl

/-- Duality from $\omega$ to $o$: if $f = \omega(g)$, then $g = o(f)$. -/
theorem IsLimitLittleOmega.isLimitLittleO_symm (h : IsLimitLittleOmega l f g) :
    IsLimitLittleO l g f := by
  rw [isLimitLittleOmega_iff] at h
  rw [isLimitLittleO_iff]
  have hinv := tendsto_inv_atTop_zero.comp h
  simpa only [Function.comp_def, inv_div] using hinv

/-- Duality from $o$ to $\omega$ for eventually positive ratios: if $g = o(f)$ and $f(x)/g(x) > 0$
eventually along $l$, then $f = \omega(g)$. -/
theorem isLimitLittleOmega_of_isLimitLittleO_symm (h : IsLimitLittleO l g f)
    (hpos : ∀ᶠ x in l, 0 < f x / g x) : IsLimitLittleOmega l f g := by
  rw [isLimitLittleO_iff] at h
  rw [isLimitLittleOmega_iff]
  have hpos' : ∀ᶠ x in l, g x / f x ∈ Set.Ioi (0 : ℝ) :=
    hpos.mono fun x hx ↦ by
      rw [Set.mem_Ioi, ← inv_div]
      exact inv_pos.mpr hx
  have hnhds : Filter.Tendsto (fun x ↦ g x / f x) l (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h hpos'
  have hinv := tendsto_inv_nhdsGT_zero.comp hnhds
  simpa only [Function.comp_def, inv_div] using hinv

/-- Equivalence between $f = \omega(g)$ and $g = o(f)$ when $f(x)/g(x) > 0$ eventually. -/
theorem isLimitLittleOmega_iff_isLimitLittleO_symm (hpos : ∀ᶠ x in l, 0 < f x / g x) :
    IsLimitLittleOmega l f g ↔ IsLimitLittleO l g f :=
  ⟨IsLimitLittleOmega.isLimitLittleO_symm,
    fun h ↦ isLimitLittleOmega_of_isLimitLittleO_symm h hpos⟩

/-- Limit-based asymptotic upper bound $f = O(g)$, defined as $f = o(g)$ or $f = \Theta(g)$. -/
def IsLimitBigO (l : Filter α) (f g : α → ℝ) : Prop :=
  IsLimitLittleO l f g ∨ IsLimitTheta l f g

/-- Definitional unfolding of `IsLimitBigO`. -/
theorem isLimitBigO_def (l : Filter α) (f g : α → ℝ) :
    IsLimitBigO l f g = (IsLimitLittleO l f g ∨ IsLimitTheta l f g) := by
  rfl

@[simp, grind =]
theorem isLimitBigO_iff (l : Filter α) (f g : α → ℝ) :
    IsLimitBigO l f g ↔ IsLimitLittleO l f g ∨ IsLimitTheta l f g := by
  rfl

/-- Characterization of `IsLimitBigO l f g` as existence of a nonnegative limit for $f(x)/g(x)$
along $l$. -/
theorem isLimitBigO_iff_exists_nonneg :
    IsLimitBigO l f g ↔ ∃ c ≥ 0, Filter.Tendsto (fun x ↦ f x / g x) l (nhds c) := by
  rw [isLimitBigO_iff, isLimitLittleO_iff, isLimitTheta_iff]
  constructor
  · rintro (h0 | ⟨c, hc, hlim⟩)
    · exact ⟨0, le_rfl, h0⟩
    · exact ⟨c, hc.le, hlim⟩
  · rintro ⟨c, hc, hlim⟩
    rcases hc.eq_or_lt with rfl | hpos
    · exact Or.inl hlim
    · exact Or.inr ⟨c, hpos, hlim⟩

/-- Reflexivity of limit-based `IsLimitBigO` for eventually nonzero functions. -/
theorem IsLimitBigO.refl (hg : ∀ᶠ x in l, g x ≠ 0) : IsLimitBigO l g g :=
  Or.inr (IsLimitTheta.refl hg)

/-- Transitivity of limit-based `IsLimitBigO` across an eventually nonzero intermediate
function. -/
theorem IsLimitBigO.trans (hfg : IsLimitBigO l f g) (hgh : IsLimitBigO l g h)
    (hg : ∀ᶠ x in l, g x ≠ 0) : IsLimitBigO l f h := by
  rcases isLimitBigO_iff_exists_nonneg.mp hfg with ⟨c₁, hc₁, hlim₁⟩
  rcases isLimitBigO_iff_exists_nonneg.mp hgh with ⟨c₂, hc₂, hlim₂⟩
  refine isLimitBigO_iff_exists_nonneg.mpr ⟨c₁ * c₂, mul_nonneg hc₁ hc₂, ?_⟩
  have heq : (fun x ↦ (f x / g x) * (g x / h x)) =ᶠ[l] fun x ↦ f x / h x :=
    hg.mono fun x hx ↦ div_mul_div_cancel₀ hx
  exact (hlim₁.mul hlim₂).congr' heq

/-- If $f = O(g)$ in the limit sense and $g$ is eventually nonzero, then $f = O(g)$ in Mathlib's
`Asymptotics.IsBigO` sense. -/
theorem IsLimitBigO.isBigO (h : IsLimitBigO l f g) (hg : ∀ᶠ x in l, g x ≠ 0) :
    f =O[l] g := by
  rw [isLimitBigO_iff] at h
  rcases h with ho | htheta
  · exact (ho.isLittleO hg).isBigO
  · exact htheta.isBigO hg

/-- If $\lim_{x \to l} f(x)/g(x) = c$ with $c \ge 0$, then $f = O(g)$ in the limit sense. -/
theorem isLimitBigO_of_tendsto_div {c : ℝ} (hc : 0 ≤ c)
    (h : Filter.Tendsto (fun x ↦ f x / g x) l (nhds c)) : IsLimitBigO l f g :=
  isLimitBigO_iff_exists_nonneg.mpr ⟨c, hc, h⟩

/-- Limit-based asymptotic lower bound $f = \Omega(g)$, defined as $f = \omega(g)$ or
$f = \Theta(g)$. -/
def IsLimitBigOmega (l : Filter α) (f g : α → ℝ) : Prop :=
  IsLimitLittleOmega l f g ∨ IsLimitTheta l f g

/-- Definitional unfolding of `IsLimitBigOmega`. -/
theorem isLimitBigOmega_def (l : Filter α) (f g : α → ℝ) :
    IsLimitBigOmega l f g = (IsLimitLittleOmega l f g ∨ IsLimitTheta l f g) := by
  rfl

@[simp, grind =]
theorem isLimitBigOmega_iff (l : Filter α) (f g : α → ℝ) :
    IsLimitBigOmega l f g ↔ IsLimitLittleOmega l f g ∨ IsLimitTheta l f g := by
  rfl

/-- Reflexivity of limit-based `IsLimitBigOmega` for eventually nonzero functions. -/
theorem IsLimitBigOmega.refl (hg : ∀ᶠ x in l, g x ≠ 0) : IsLimitBigOmega l g g :=
  Or.inr (IsLimitTheta.refl hg)

/-- Transitivity of limit-based `IsLimitBigOmega` across an eventually nonzero intermediate
function. -/
theorem IsLimitBigOmega.trans (hfg : IsLimitBigOmega l f g) (hgh : IsLimitBigOmega l g h)
    (hg : ∀ᶠ x in l, g x ≠ 0) : IsLimitBigOmega l f h := by
  have hmul_eq : (fun x ↦ (f x / g x) * (g x / h x)) =ᶠ[l] fun x ↦ f x / h x :=
    hg.mono fun x hx ↦ div_mul_div_cancel₀ hx
  rw [isLimitBigOmega_iff] at hfg hgh
  rcases hfg with hω₁ | hΘ₁
  · rcases hgh with hω₂ | hΘ₂
    · refine Or.inl ?_
      exact (Filter.Tendsto.atTop_mul_atTop₀ hω₁ hω₂).congr' hmul_eq
    · rcases (isLimitTheta_iff l g h).mp hΘ₂ with ⟨c₂, hc₂, hlim₂⟩
      refine Or.inl ?_
      exact (Filter.Tendsto.atTop_mul_pos hc₂ hω₁ hlim₂).congr' hmul_eq
  · rcases hgh with hω₂ | hΘ₂
    · rcases (isLimitTheta_iff l f g).mp hΘ₁ with ⟨c₁, hc₁, hlim₁⟩
      refine Or.inl ?_
      exact (Filter.Tendsto.pos_mul_atTop hc₁ hlim₁ hω₂).congr' hmul_eq
    · exact Or.inr (hΘ₁.trans hΘ₂ hg)

/-- Duality between $\Omega$ and $O$: if $f = \Omega(g)$, then $g = O(f)$. -/
theorem IsLimitBigOmega.isLimitBigO_symm (h : IsLimitBigOmega l f g) :
    IsLimitBigO l g f := by
  rw [isLimitBigOmega_iff] at h
  rcases h with homega | htheta
  · exact Or.inl homega.isLimitLittleO_symm
  · exact Or.inr htheta.symm

/-- If $f = \Omega(g)$ in the limit sense and $f$ is eventually nonzero, then $g = O(f)$ in
Mathlib's `Asymptotics.IsBigO` sense. -/
theorem IsLimitBigOmega.isBigO_symm (h : IsLimitBigOmega l f g) (hf : ∀ᶠ x in l, f x ≠ 0) :
    g =O[l] f :=
  h.isLimitBigO_symm.isBigO hf

/-- Equivalence between $f = \Omega(g)$ and $g = O(f)$ when $f(x)/g(x) > 0$ eventually. -/
theorem isLimitBigOmega_iff_isLimitBigO_symm (hpos : ∀ᶠ x in l, 0 < f x / g x) :
    IsLimitBigOmega l f g ↔ IsLimitBigO l g f := by
  simp only [isLimitBigOmega_iff, isLimitBigO_iff,
    isLimitLittleOmega_iff_isLimitLittleO_symm hpos]
  exact or_congr_right ⟨IsLimitTheta.symm, IsLimitTheta.symm⟩

/-- Mutual exclusivity of $o$ and $\Theta$ along a non-trivial filter. -/
theorem not_isLimitTheta_of_isLimitLittleO [l.NeBot] (h : IsLimitLittleO l f g) :
    ¬ IsLimitTheta l f g := by
  rw [isLimitLittleO_iff] at h
  rw [isLimitTheta_iff]
  rintro ⟨c, hc, hlim⟩
  have heq : (0 : ℝ) = c := tendsto_nhds_unique h hlim
  exact hc.ne heq

/-- Mutual exclusivity of $o$ and $\omega$ along a non-trivial filter. -/
theorem not_isLimitLittleOmega_of_isLimitLittleO [l.NeBot] (h : IsLimitLittleO l f g) :
    ¬ IsLimitLittleOmega l f g := by
  rw [isLimitLittleO_iff] at h
  rw [isLimitLittleOmega_iff]
  exact not_tendsto_atTop_of_tendsto_nhds h

/-- Mutual exclusivity of $\Theta$ and $\omega$ along a non-trivial filter. -/
theorem not_isLimitLittleOmega_of_isLimitTheta [l.NeBot] (h : IsLimitTheta l f g) :
    ¬ IsLimitLittleOmega l f g := by
  rw [isLimitTheta_iff] at h
  rw [isLimitLittleOmega_iff]
  rcases h with ⟨_, _, hlim⟩
  exact not_tendsto_atTop_of_tendsto_nhds hlim

/-- Mutual exclusivity of $o$ and $\Omega$ along a non-trivial filter: if $f = o(g)$, then
$f \neq \Omega(g)$. -/
theorem not_isLimitBigOmega_of_isLimitLittleO [l.NeBot] (h : IsLimitLittleO l f g) :
    ¬ IsLimitBigOmega l f g := by
  rw [isLimitBigOmega_iff]
  rintro (homega | htheta)
  · exact not_isLimitLittleOmega_of_isLimitLittleO h homega
  · exact not_isLimitTheta_of_isLimitLittleO h htheta

/-- Existence of a non-negative finite or infinite asymptotic ratio limit for $f(x)/g(x)$ along
a filter $l$. -/
def HasAsymptoticRatioLimit (l : Filter α) (f g : α → ℝ) : Prop :=
  (∃ c ≥ 0, Filter.Tendsto (fun x ↦ f x / g x) l (nhds c)) ∨
    Filter.Tendsto (fun x ↦ f x / g x) l Filter.atTop

/-- Definitional unfolding of `HasAsymptoticRatioLimit`. -/
theorem hasAsymptoticRatioLimit_def (l : Filter α) (f g : α → ℝ) :
    HasAsymptoticRatioLimit l f g =
      ((∃ c ≥ 0, Filter.Tendsto (fun x ↦ f x / g x) l (nhds c)) ∨
        Filter.Tendsto (fun x ↦ f x / g x) l Filter.atTop) := by
  rfl

@[simp, grind =]
theorem hasAsymptoticRatioLimit_iff (l : Filter α) (f g : α → ℝ) :
    HasAsymptoticRatioLimit l f g ↔
      (∃ c ≥ 0, Filter.Tendsto (fun x ↦ f x / g x) l (nhds c)) ∨
        Filter.Tendsto (fun x ↦ f x / g x) l Filter.atTop := by
  rfl

/-- Trichotomy of limit-based asymptotic growth: a non-negative ratio limit exists if and only if
$f = o(g)$, $f = \Theta(g)$, or $f = \omega(g)$. -/
theorem hasAsymptoticRatioLimit_iff_trichotomy :
    HasAsymptoticRatioLimit l f g ↔
      IsLimitLittleO l f g ∨ IsLimitTheta l f g ∨ IsLimitLittleOmega l f g := by
  rw [hasAsymptoticRatioLimit_iff, isLimitLittleO_iff, isLimitTheta_iff, isLimitLittleOmega_iff]
  constructor
  · rintro (⟨c, hc, hlim⟩ | hatTop)
    · rcases hc.eq_or_lt with rfl | hpos
      · exact Or.inl hlim
      · exact Or.inr (Or.inl ⟨c, hpos, hlim⟩)
    · exact Or.inr (Or.inr hatTop)
  · rintro (ho | ⟨c, hc, hlim⟩ | homega)
    · exact Or.inl ⟨0, le_rfl, ho⟩
    · exact Or.inl ⟨c, hc.le, hlim⟩
    · exact Or.inr homega

/-- Under the standing assumption that $f(x)/g(x)$ has a non-negative limit in $[0, \infty]$
along a non-trivial filter $l$, $f = o(g)$ holds if and only if $f \neq \Omega(g)$. -/
theorem isLimitLittleO_iff_not_isLimitBigOmega [l.NeBot]
    (hlim : HasAsymptoticRatioLimit l f g) :
    IsLimitLittleO l f g ↔ ¬ IsLimitBigOmega l f g := by
  refine ⟨not_isLimitBigOmega_of_isLimitLittleO, fun hnot ↦ ?_⟩
  rcases hasAsymptoticRatioLimit_iff_trichotomy.mp hlim with ho | htheta | homega
  · exact ho
  · exact False.elim (hnot (Or.inr htheta))
  · exact False.elim (hnot (Or.inl homega))

/-- If $f = O(g)$ in Mathlib's sense and $g$ is eventually nonzero along a non-trivial filter $l$,
then $f \neq \omega(g)$ in the limit sense. -/
theorem not_isLimitLittleOmega_of_isBigO [l.NeBot] (h : f =O[l] g)
    (hg : ∀ᶠ x in l, g x ≠ 0) : ¬ IsLimitLittleOmega l f g := by
  intro homega
  rw [isLimitLittleOmega_iff] at homega
  rcases h.exists_pos with ⟨C, _, hC⟩
  rw [Asymptotics.isBigOWith_iff] at hC
  have hle : ∀ᶠ x in l, f x / g x ≤ C :=
    (hC.and hg).mono fun x ⟨hCx, hgx⟩ ↦ by
      have hgpos : 0 < ‖g x‖ := norm_pos_iff.mpr hgx
      have hdiv : |f x / g x| ≤ C := by
        rw [← Real.norm_eq_abs, norm_div]
        exact (div_le_iff₀ hgpos).mpr hCx
      exact (le_abs_self _).trans hdiv
  have hgt : ∀ᶠ x in l, C + 1 ≤ f x / g x := homega.eventually (eventually_ge_atTop (C + 1))
  rcases (hle.and hgt).exists with ⟨x, hx1, hx2⟩
  linarith

/-- Equivalence between Mathlib's `f =O[l] g` and limit-based `IsLimitBigO l f g` under the
existence of a non-negative ratio limit and eventually nonzero denominator $g$ along a
non-trivial filter $l$. -/
theorem isBigO_iff_isLimitBigO [l.NeBot] (hlim : HasAsymptoticRatioLimit l f g)
    (hg : ∀ᶠ x in l, g x ≠ 0) :
    f =O[l] g ↔ IsLimitBigO l f g := by
  refine ⟨fun hO ↦ ?_, fun h ↦ h.isBigO hg⟩
  rcases hasAsymptoticRatioLimit_iff_trichotomy.mp hlim with ho | htheta | homega
  · exact Or.inl ho
  · exact Or.inr htheta
  · exact False.elim (not_isLimitLittleOmega_of_isBigO hO hg homega)

/-- If $g = O(f)$ in Mathlib's sense and both $f$ and $g$ are eventually nonzero along a
non-trivial filter $l$, then $f \neq o(g)$ in the limit sense. -/
theorem not_isLimitLittleO_of_isBigO_symm [l.NeBot] (h : g =O[l] f)
    (hf : ∀ᶠ x in l, f x ≠ 0) (hg : ∀ᶠ x in l, g x ≠ 0) : ¬ IsLimitLittleO l f g := by
  intro ho
  rw [isLimitLittleO_iff] at ho
  rcases h.exists_pos with ⟨C, hCpos, hC⟩
  rw [Asymptotics.isBigOWith_iff] at hC
  have hge : ∀ᶠ x in l, C⁻¹ ≤ |f x / g x| :=
    ((hC.and hf).and hg).mono fun x ⟨⟨hCx, _⟩, hgx⟩ ↦ by
      have hgpos : 0 < ‖g x‖ := norm_pos_iff.mpr hgx
      have h1 : C⁻¹ * ‖g x‖ ≤ C⁻¹ * (C * ‖f x‖) :=
        mul_le_mul_of_nonneg_left hCx (inv_pos.mpr hCpos).le
      rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul] at h1
      rw [← Real.norm_eq_abs, norm_div, le_div_iff₀ hgpos]
      exact h1
  have hlt : ∀ᶠ x in l, |f x / g x| < C⁻¹ := by
    have hball := Metric.tendsto_nhds.mp ho C⁻¹ (inv_pos.mpr hCpos)
    exact hball.mono fun x hx ↦ by simpa only [Real.dist_eq, sub_zero] using hx
  rcases (hge.and hlt).exists with ⟨x, hx1, hx2⟩
  linarith

/-- Equivalence between Mathlib's `g =O[l] f` and limit-based `IsLimitBigOmega l f g` under the
existence of a non-negative ratio limit and eventually nonzero $f, g$ along a non-trivial filter
$l$. -/
theorem isBigO_symm_iff_isLimitBigOmega [l.NeBot] (hlim : HasAsymptoticRatioLimit l f g)
    (hf : ∀ᶠ x in l, f x ≠ 0) (hg : ∀ᶠ x in l, g x ≠ 0) :
    g =O[l] f ↔ IsLimitBigOmega l f g := by
  refine ⟨fun hO ↦ ?_, fun h ↦ h.isBigO_symm hf⟩
  rcases hasAsymptoticRatioLimit_iff_trichotomy.mp hlim with ho | htheta | homega
  · exact False.elim (not_isLimitLittleO_of_isBigO_symm hO hf hg ho)
  · exact Or.inr htheta
  · exact Or.inl homega

/-- Equivalence between Mathlib's `f =Θ[l] g` and limit-based `IsLimitTheta l f g` under the
existence of a non-negative ratio limit and eventually nonzero $f, g$ along a non-trivial filter
$l$. -/
theorem isTheta_iff_isLimitTheta [l.NeBot] (hlim : HasAsymptoticRatioLimit l f g)
    (hf : ∀ᶠ x in l, f x ≠ 0) (hg : ∀ᶠ x in l, g x ≠ 0) :
    f =Θ[l] g ↔ IsLimitTheta l f g := by
  refine ⟨fun hΘ ↦ ?_, fun h ↦ h.isTheta hg⟩
  have hbigO : IsLimitBigO l f g := (isBigO_iff_isLimitBigO hlim hg).mp hΘ.1
  have hbigOmega : IsLimitBigOmega l f g := (isBigO_symm_iff_isLimitBigOmega hlim hf hg).mp hΘ.2
  rw [isLimitBigO_iff] at hbigO
  rcases hbigO with ho | htheta
  · exact False.elim (not_isLimitBigOmega_of_isLimitLittleO ho hbigOmega)
  · exact htheta

end AsymptoticNotation

/-! ### Section II-B: Shannon AWGN Capacity Regimes -/

section ShannonRegimes

/-- Classical Shannon AWGN channel capacity $C(W, \mathsf{SNR}) = W \log_2(1 + \mathsf{SNR})$ in
bits/second, for bandwidth $W$ and signal-to-noise ratio $\mathsf{SNR}$. -/
noncomputable def awgnCapacity (W snr : ℝ) : ℝ :=
  W * Real.logb 2 (1 + snr)

/-- Definitional unfolding of `awgnCapacity`. -/
theorem awgnCapacity_def (W snr : ℝ) :
    awgnCapacity W snr = W * Real.logb 2 (1 + snr) := by
  rfl

@[simp, grind =]
theorem awgnCapacity_zero_left (snr : ℝ) : awgnCapacity 0 snr = 0 := by
  rw [awgnCapacity_def, zero_mul]

@[simp, grind =]
theorem awgnCapacity_zero_right (W : ℝ) : awgnCapacity W 0 = 0 := by
  rw [awgnCapacity_def, add_zero, Real.logb_one, mul_zero]

/-- The AWGN channel capacity is strictly positive for positive bandwidth $W > 0$ and positive
signal-to-noise ratio $\mathsf{SNR} > 0$. -/
theorem awgnCapacity_pos {W snr : ℝ} (hW : 0 < W) (hsnr : 0 < snr) :
    0 < awgnCapacity W snr := by
  rw [awgnCapacity_def]
  exact mul_pos hW (Real.logb_pos one_lt_two (by linarith))

/-- Signal-to-noise ratio $\mathsf{SNR} = \mathcal{P} / (W N_0)$ of an AWGN channel with received
power $\mathcal{P}$, bandwidth $W$, and noise power spectral density $N_0$. -/
noncomputable def awgnSnr (P W N₀ : ℝ) : ℝ :=
  P / (W * N₀)

/-- Definitional unfolding of `awgnSnr`. -/
theorem awgnSnr_def (P W N₀ : ℝ) : awgnSnr P W N₀ = P / (W * N₀) := by
  rfl

/-- The AWGN signal-to-noise ratio is strictly positive when power $\mathcal{P} > 0$, bandwidth
$W > 0$, and noise spectral density $N_0 > 0$. -/
theorem awgnSnr_pos {P W N₀ : ℝ} (hP : 0 < P) (hW : 0 < W) (hN₀ : 0 < N₀) :
    0 < awgnSnr P W N₀ := by
  rw [awgnSnr_def]
  exact div_pos hP (mul_pos hW hN₀)

/-- For fixed positive power $\mathcal{P} > 0$ and noise spectral density $N_0 > 0$, widening the
bandwidth $W > 0$ strictly lowers the signal-to-noise ratio $\mathsf{SNR} = \mathcal{P}/(W N_0)$.
-/
theorem awgnSnr_strictAntiOn {P N₀ : ℝ} (hP : 0 < P) (hN₀ : 0 < N₀) :
    StrictAntiOn (fun W ↦ awgnSnr P W N₀) (Set.Ioi 0) := by
  intro W₁ hW₁ W₂ _ hlt
  dsimp only
  rw [awgnSnr_def, awgnSnr_def]
  exact div_lt_div_of_pos_left hP (mul_pos hW₁ hN₀) (mul_lt_mul_of_pos_right hlt hN₀)

/-- Classical Shannon AWGN channel capacity $C(\mathcal{P}, W, N_0) = W \log_2(1 +
\mathcal{P}/(W N_0))$ expressed as a function of power $\mathcal{P}$, bandwidth $W$, and noise
power spectral density $N_0$. -/
noncomputable def awgnChannelCapacity (P W N₀ : ℝ) : ℝ :=
  awgnCapacity W (awgnSnr P W N₀)

/-- Definitional unfolding of `awgnChannelCapacity`. -/
theorem awgnChannelCapacity_def (P W N₀ : ℝ) :
    awgnChannelCapacity P W N₀ = W * Real.logb 2 (1 + P / (W * N₀)) := by
  rfl

/-- Expansion of `awgnChannelCapacity` in terms of `awgnCapacity` and `awgnSnr`. -/
theorem awgnChannelCapacity_eq (P W N₀ : ℝ) :
    awgnChannelCapacity P W N₀ = awgnCapacity W (awgnSnr P W N₀) := by
  rfl

/-- Bridge to `InformationTheory.complexAWGNCapacityBits`: `awgnCapacity W (P / σSq)` equals
`W * InformationTheory.complexAWGNCapacityBits 1 P σSq`. -/
theorem awgnCapacity_eq_complexAWGNCapacityBits (W P σSq : ℝ) :
    awgnCapacity W (P / σSq) = W * InformationTheory.complexAWGNCapacityBits 1 P σSq := by
  rw [awgnCapacity_def, InformationTheory.complexAWGNCapacityBits_def]
  simp only [norm_one, one_pow, mul_one]

/-- Bridge to `InformationTheory.complexAWGNCapacityBits`: the AWGN channel capacity
$C(\mathcal{P}, W, N_0)$ equals $W$ times the canonical unit-gain complex AWGN bit capacity with
noise variance $\sigma^2 = W N_0$. -/
theorem awgnChannelCapacity_eq_complexAWGNCapacityBits (P W N₀ : ℝ) :
    awgnChannelCapacity P W N₀ = W * InformationTheory.complexAWGNCapacityBits 1 P (W * N₀) := by
  rw [awgnChannelCapacity_eq, awgnSnr_def, awgnCapacity_eq_complexAWGNCapacityBits]

/-- Shannon AWGN converse bridge: for any input probability measure $\mu$ on $\mathbb{C}$ with
finite second moment $\int \|x\|^2\,d\mu \le \mathcal{P}$, bandwidth $W > 0$, and noise density
$N_0 > 0$, the mutual information rate in bits/second across `complexAWGNKernel 1 (W * N₀)` is
bounded above by `awgnChannelCapacity P W N₀`. -/
theorem mul_toReal_channelMutualInfo_le_awgnChannelCapacity (μ : MeasureTheory.Measure ℂ)
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : MeasureTheory.Integrable (fun x ↦ ‖x‖ ^ 2) μ)
    {P W N₀ : ℝ} (hP : 0 ≤ P) (hW : 0 < W) (hN₀ : 0 < N₀)
    (hpow : ∫ x, ‖x‖ ^ 2 ∂μ ≤ P) :
    W * ((InformationTheory.channelMutualInfo μ
      (InformationTheory.complexAWGNKernel 1 (W * N₀))).toReal / Real.log 2) ≤
      awgnChannelCapacity P W N₀ := by
  rw [awgnChannelCapacity_eq_complexAWGNCapacityBits]
  exact mul_le_mul_of_nonneg_left
    (InformationTheory.toReal_channelMutualInfo_complexAWGNKernel_div_log_two_le μ hμ 1 hP
      (mul_pos hW hN₀) hpow)
    hW.le

/-- Shannon AWGN capacity attainment bridge: the centered proper complex Gaussian input
$\mathcal{CN}(0, \mathcal{P})$ achieves `awgnChannelCapacity P W N₀` bits/second over
`complexAWGNKernel 1 (W * N₀)`. -/
theorem mul_toReal_channelMutualInfo_complexGaussian1D_eq_awgnChannelCapacity
    {P W N₀ : ℝ} (hP : 0 ≤ P) (hW : 0 < W) (hN₀ : 0 < N₀) :
    W * ((InformationTheory.channelMutualInfo (InformationTheory.complexGaussian1D 0 P)
      (InformationTheory.complexAWGNKernel 1 (W * N₀))).toReal / Real.log 2) =
      awgnChannelCapacity P W N₀ := by
  rw [awgnChannelCapacity_eq_complexAWGNCapacityBits,
    InformationTheory.toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two
      1 hP (mul_pos hW hN₀)]

/-- Classic data rate $R(W) = B(W) / T_{\mathrm{sym}}$ in bits/second for a $B(W)$-bit message
transmitted over a symbol period $T_{\mathrm{sym}}$. -/
noncomputable def classicDataRate (B : ℝ → ℝ) (T_sym W : ℝ) : ℝ :=
  B W / T_sym

/-- Definitional unfolding of `classicDataRate`. -/
theorem classicDataRate_def (B : ℝ → ℝ) (T_sym W : ℝ) :
    classicDataRate B T_sym W = B W / T_sym := by
  rfl

/-- The classic data rate is strictly positive when the message bit count $B(W) > 0$ and the
symbol period $T_{\mathrm{sym}} > 0$. -/
theorem classicDataRate_pos {B : ℝ → ℝ} {T_sym W : ℝ} (hB : 0 < B W) (hT : 0 < T_sym) :
    0 < classicDataRate B T_sym W := by
  rw [classicDataRate_def]
  exact div_pos hB hT

/-- Spectral efficiency $SE = R / W$ in bits/second/Hertz for data rate $R$ and bandwidth $W$. -/
noncomputable def spectralEfficiency (R W : ℝ) : ℝ :=
  R / W

/-- Definitional unfolding of `spectralEfficiency`. -/
theorem spectralEfficiency_def (R W : ℝ) : spectralEfficiency R W = R / W := by
  rfl

/-- Spectral efficiency of the classic data rate equals $B(W) / (T_{\mathrm{sym}} W)$. -/
theorem spectralEfficiency_classicDataRate (B : ℝ → ℝ) (T_sym W : ℝ) :
    spectralEfficiency (classicDataRate B T_sym W) W = B W / (T_sym * W) := by
  rw [spectralEfficiency_def, classicDataRate_def]
  exact div_div (B W) T_sym W

/-- First-order logarithmic upper bound $\log_2(1 + \mathsf{SNR}) \le \mathsf{SNR} \log_2 e$
underlying the Power-Limited Regime (PLR) approximation. -/
theorem logb_two_one_add_le {snr : ℝ} (hsnr : -1 < snr) :
    Real.logb 2 (1 + snr) ≤ snr * Real.logb 2 (Real.exp 1) := by
  rw [Real.logb, Real.logb, Real.log_exp, mul_one_div]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  have hpos : 0 < 1 + snr := by linarith
  have hle := Real.log_le_sub_one_of_pos hpos
  linarith

/-- Small-SNR PLR slope limit: $\lim_{\mathsf{SNR} \to 0, \mathsf{SNR} \ne 0}
\log_2(1 + \mathsf{SNR}) / \mathsf{SNR} = \log_2 e$. -/
theorem tendsto_logb_one_add_div_nhdsWithin_zero :
    Filter.Tendsto (fun s : ℝ ↦ Real.logb 2 (1 + s) / s) (nhdsWithin 0 ({0}ᶜ))
      (nhds (Real.logb 2 (Real.exp 1))) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using h1.log (by norm_num)
  have hslope : Filter.Tendsto (fun s : ℝ ↦ Real.log (1 + s) / s)
      (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have hs := hderiv.tendsto_slope_zero
    simpa [smul_eq_mul, inv_mul_eq_div] using hs
  have hdiv : Filter.Tendsto (fun s : ℝ ↦ (Real.log (1 + s) / s) / Real.log 2)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (1 / Real.log 2)) :=
    hslope.div_const (Real.log 2)
  have htarget : 1 / Real.log 2 = Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp]
  rw [← htarget]
  refine hdiv.congr (fun s ↦ ?_)
  rw [Real.logb, div_right_comm]

/-- Power-Limited Regime (PLR) asymptotic equivalence at small SNR:
$\log_2(1 + \mathsf{SNR}) \sim \mathsf{SNR} \log_2 e$ as $\mathsf{SNR} \to 0$. -/
theorem isEquivalent_logb_one_add_nhds_zero :
    (fun s : ℝ ↦ Real.logb 2 (1 + s)) ~[nhds 0] fun s ↦ s * Real.logb 2 (Real.exp 1) := by
  have hlog2 : Real.logb 2 (Real.exp 1) ≠ 0 := by
    rw [Real.logb, Real.log_exp]
    exact one_div_ne_zero (Real.log_pos one_lt_two).ne'
  have h1 : Filter.Tendsto (fun s : ℝ ↦ Real.logb 2 (1 + s) / (s * Real.logb 2 (Real.exp 1)))
      (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have hdiv := tendsto_logb_one_add_div_nhdsWithin_zero.div_const (Real.logb 2 (Real.exp 1))
    rw [div_self hlog2] at hdiv
    exact hdiv.congr (fun s ↦ (div_mul_eq_div_div (Real.logb 2 (1 + s)) s _).symm)
  have heqWithin : (fun s : ℝ ↦ Real.logb 2 (1 + s)) ~[nhdsWithin 0 ({0}ᶜ)]
      fun s ↦ s * Real.logb 2 (Real.exp 1) :=
    Asymptotics.isEquivalent_of_tendsto_one h1
  rw [Asymptotics.IsEquivalent] at heqWithin ⊢
  rw [Asymptotics.isLittleO_iff] at heqWithin ⊢
  intro c hc
  have hnhds := eventually_nhdsWithin_iff.mp (heqWithin hc)
  refine hnhds.mono fun s hs ↦ ?_
  by_cases hs0 : s = 0
  · subst hs0
    simp only [Pi.sub_apply, add_zero, Real.logb_one, zero_mul, sub_self, norm_zero, mul_zero,
      le_refl]
  · exact hs hs0

/-- Upper bound on AWGN capacity by the linear Power-Limited Regime approximation
$W \cdot \mathsf{SNR} \log_2 e$. -/
theorem awgnCapacity_le_plr_bound {W snr : ℝ} (hW : 0 ≤ W) (hsnr : -1 < snr) :
    awgnCapacity W snr ≤ W * snr * Real.logb 2 (Real.exp 1) := by
  rw [awgnCapacity_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left (logb_two_one_add_le hsnr) hW

/-- For positive power $\mathcal{P}$, bandwidth $W$, and noise spectral density $N_0$, the AWGN
channel capacity is bounded above by the infinite-bandwidth Power-Limited Regime limit
$(\mathcal{P} / N_0) \log_2 e$. -/
theorem awgnChannelCapacity_le_plr_limit {P W N₀ : ℝ} (hP : 0 < P) (hW : 0 < W) (hN₀ : 0 < N₀) :
    awgnChannelCapacity P W N₀ ≤ (P / N₀) * Real.logb 2 (Real.exp 1) := by
  have hsnr : -1 < awgnSnr P W N₀ := by
    have := awgnSnr_pos hP hW hN₀
    linarith
  have hle := awgnCapacity_le_plr_bound hW.le hsnr
  have hmul : W * awgnSnr P W N₀ = P / N₀ := by
    rw [awgnSnr_def, ← mul_div_assoc, mul_div_mul_left P N₀ hW.ne']
  rw [hmul] at hle
  rwa [awgnChannelCapacity_eq]

/-- For fixed power $\mathcal{P}$ and noise spectral density $N_0 > 0$, widening the bandwidth
$W \to \infty$ drives $\mathsf{SNR}(\mathcal{P}, W, N_0) \to 0$. -/
theorem tendsto_awgnSnr_atTop_zero (P : ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀) :
    Filter.Tendsto (fun W ↦ awgnSnr P W N₀) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun W : ℝ ↦ W * N₀) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hN₀ tendsto_id
  have hinv : Filter.Tendsto (fun W : ℝ ↦ (W * N₀)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlin
  have hmul := tendsto_const_nhds (x := P).mul hinv
  simpa only [awgnSnr_def, div_eq_mul_inv, mul_zero] using hmul

/-- As bandwidth $W \to \infty$ for fixed power $\mathcal{P} > 0$ and noise spectral density
$N_0 > 0$, the AWGN channel capacity transitions to the Power-Limited Regime limit
$(\mathcal{P} / N_0) \log_2 e$, which is linear in $\mathcal{P}$ and independent of $W$. -/
theorem tendsto_awgnChannelCapacity_atTop {P N₀ : ℝ} (hP : 0 < P) (hN₀ : 0 < N₀) :
    Filter.Tendsto (fun W ↦ awgnChannelCapacity P W N₀) Filter.atTop
      (nhds ((P / N₀) * Real.logb 2 (Real.exp 1))) := by
  have hu_zero : Filter.Tendsto (fun W ↦ awgnSnr P W N₀) Filter.atTop (nhds 0) :=
    tendsto_awgnSnr_atTop_zero P hN₀
  have hu_ne : ∀ᶠ W in Filter.atTop, awgnSnr P W N₀ ∈ ({0}ᶜ : Set ℝ) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun W hW ↦ (awgnSnr_pos hP hW hN₀).ne'
  have hu_nhds : Filter.Tendsto (fun W ↦ awgnSnr P W N₀) Filter.atTop (nhdsWithin 0 ({0}ᶜ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_zero hu_ne
  have hlog_div : Filter.Tendsto
      (fun W ↦ Real.logb 2 (1 + awgnSnr P W N₀) / awgnSnr P W N₀) Filter.atTop
      (nhds (Real.logb 2 (Real.exp 1))) :=
    tendsto_logb_one_add_div_nhdsWithin_zero.comp hu_nhds
  have hmul : Filter.Tendsto
      (fun W ↦ (P / N₀) * (Real.logb 2 (1 + awgnSnr P W N₀) / awgnSnr P W N₀))
      Filter.atTop (nhds ((P / N₀) * Real.logb 2 (Real.exp 1))) :=
    hlog_div.const_mul (P / N₀)
  have heq :
      (fun W ↦ (P / N₀) * (Real.logb 2 (1 + awgnSnr P W N₀) / awgnSnr P W N₀))
        =ᶠ[Filter.atTop] fun W ↦ awgnChannelCapacity P W N₀ := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun W hW ↦ ?_
    dsimp only
    have hWne : W ≠ 0 := hW.ne'
    have hNne : N₀ ≠ 0 := hN₀.ne'
    rw [awgnChannelCapacity_def, awgnSnr_def]
    field_simp
  exact hmul.congr' heq

/-- High-SNR Bandwidth-Limited Regime (BLR) asymptotic equivalence:
$\log_2(1 + \mathsf{SNR}) \sim \log_2(\mathsf{SNR})$ as $\mathsf{SNR} \to \infty$. -/
theorem isEquivalent_logb_one_add_atTop :
    (fun s : ℝ ↦ Real.logb 2 (1 + s)) ~[Filter.atTop] Real.logb 2 := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlog_top : Filter.Tendsto (Real.logb 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (Real.log_pos one_lt_two) Real.tendsto_log_atTop
  have hdiv_zero : Filter.Tendsto (fun s : ℝ ↦ 1 / s) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.congr fun s ↦ (one_div s).symm
  have harg : Filter.Tendsto (fun s : ℝ ↦ 1 + 1 / s) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv_zero
  have hnum : Filter.Tendsto (fun s : ℝ ↦ Real.logb 2 (1 + 1 / s)) Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (Real.logb 2) 1 :=
      (Real.continuousAt_log one_ne_zero).div_const (Real.log 2)
    simpa only [Real.logb_one, Function.comp_def] using hcont.tendsto.comp harg
  have hquot : Filter.Tendsto (fun s : ℝ ↦ Real.logb 2 (1 + 1 / s) / Real.logb 2 s)
      Filter.atTop (nhds 0) :=
    hnum.div_atTop hlog_top
  have hsum : Filter.Tendsto (fun s : ℝ ↦ 1 + Real.logb 2 (1 + 1 / s) / Real.logb 2 s)
      Filter.atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hquot
  refine hsum.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs1 : 0 < 1 + 1 / s := by positivity
  have hmul : s * (1 + 1 / s) = 1 + s := by
    field_simp [hs0.ne']
    ring
  have hlog_ne : Real.logb 2 s ≠ 0 := (Real.logb_pos one_lt_two hs).ne'
  have hlog_mul : Real.logb 2 (1 + s) = Real.logb 2 s + Real.logb 2 (1 + 1 / s) := by
    rw [← hmul, Real.logb_mul hs0.ne' hs1.ne']
  rw [Pi.div_apply, hlog_mul, add_div, div_self hlog_ne]

/-- At fixed nonzero bandwidth $W \ne 0$ and large $\mathsf{SNR} \to \infty$, the AWGN capacity
ratio $C(W, \mathsf{SNR}) / (W \log_2 \mathsf{SNR})$ converges to $1$. -/
theorem tendsto_awgnCapacity_div_mul_logb_atTop {W : ℝ} (hW : W ≠ 0) :
    Filter.Tendsto (fun s ↦ awgnCapacity W s / (W * Real.logb 2 s)) Filter.atTop (nhds 1) := by
  have heq : Filter.Tendsto (fun s ↦ Real.logb 2 (1 + s) / Real.logb 2 s) Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ (Real.logb_pos one_lt_two hs).ne')).mp
      isEquivalent_logb_one_add_atTop
  refine heq.congr (fun s ↦ ?_)
  rw [awgnCapacity_def, mul_div_mul_left _ _ hW]

/-- As bandwidth $W \to 0^+$ at fixed power $\mathcal{P} > 0$ and noise density $N_0 > 0$,
$\mathsf{SNR}(\mathcal{P}, W, N_0)$ diverges to $\infty$ (entering the high-SNR BLR regime). -/
theorem tendsto_awgnSnr_nhdsWithin_zero_atTop {P N₀ : ℝ} (hP : 0 < P) (hN₀ : 0 < N₀) :
    Filter.Tendsto (fun W ↦ awgnSnr P W N₀) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hmul : Filter.Tendsto (fun W : ℝ ↦ W * N₀) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Filter.Tendsto (fun W : ℝ ↦ W * N₀) (nhds 0) (nhds (0 * N₀)) :=
        tendsto_id.mul_const N₀
      rw [zero_mul] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun W hW ↦ mul_pos hW hN₀
  have hinv := tendsto_inv_nhdsGT_zero.comp hmul
  have hconst := Filter.Tendsto.const_mul_atTop hP hinv
  exact hconst.congr fun W ↦ by rw [awgnSnr_def, div_eq_mul_inv, Function.comp_def]

/-- BLR-to-PLR transition near high SNR ($W \to 0^+$ at fixed $\mathcal{P} > 0, N_0 > 0$):
in the high-SNR limit, $C(\mathcal{P}, W, N_0) \sim W \log_2(\mathcal{P}/(W N_0))$, whereas
widening $W \to \infty$ drives $\mathsf{SNR} \to 0$ and transitions to the PLR ceiling
$(\mathcal{P}/N_0) \log_2 e$ (`tendsto_awgnChannelCapacity_atTop`). -/
theorem isEquivalent_awgnChannelCapacity_blr_nhdsWithin_zero {P N₀ : ℝ} (hP : 0 < P)
    (hN₀ : 0 < N₀) :
    (fun W ↦ awgnChannelCapacity P W N₀) ~[nhdsWithin 0 (Set.Ioi 0)]
      fun W ↦ W * Real.logb 2 (awgnSnr P W N₀) := by
  have hsnr := tendsto_awgnSnr_nhdsWithin_zero_atTop hP hN₀
  have heq : Filter.Tendsto (fun s ↦ Real.logb 2 (1 + s) / Real.logb 2 s) Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ (Real.logb_pos one_lt_two hs).ne')).mp
      isEquivalent_logb_one_add_atTop
  have hcomp := heq.comp hsnr
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hev : ∀ᶠ W in nhdsWithin (0 : ℝ) (Set.Ioi 0), W ≠ 0 :=
    eventually_nhdsWithin_of_forall fun W hW ↦ ne_of_gt hW
  refine hcomp.congr' (hev.mono fun W hW ↦ ?_)
  dsimp only [Function.comp_def, Pi.div_apply]
  rw [awgnChannelCapacity_eq, awgnCapacity_def, mul_div_mul_left _ _ hW]

/-- In the fixed-SNR regime with $\mathcal{P}(W) = c_0 W N_0$, the signal-to-noise ratio equals
the constant $c_0$ for all $W \neq 0$ and $N_0 \neq 0$. -/
theorem awgnSnr_fixed (c₀ W N₀ : ℝ) (hW : W ≠ 0) (hN₀ : N₀ ≠ 0) :
    awgnSnr (c₀ * W * N₀) W N₀ = c₀ := by
  rw [awgnSnr_def, mul_assoc]
  exact mul_div_cancel_right₀ c₀ (mul_ne_zero hW hN₀)

/-- In the fixed-SNR regime with constant $c_0 > 0$ and noise spectral density $N_0 > 0$, the
required signal power $\mathcal{P}(W) = c_0 W N_0$ grows to $\infty$ as $W \to \infty$. -/
theorem tendsto_power_fixed_snr_atTop {c₀ N₀ : ℝ} (hc₀ : 0 < c₀) (hN₀ : 0 < N₀) :
    Filter.Tendsto (fun W ↦ c₀ * W * N₀) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun W : ℝ ↦ c₀ * W) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc₀ tendsto_id
  exact Filter.Tendsto.atTop_mul_const hN₀ h1

/-- In the fixed-SNR regime with $\mathsf{SNR} = c_0 > 0$, the AWGN capacity satisfies
$C(W, c_0) = \Theta(W)$ in the limit sense as $W \to \infty$. -/
theorem isLimitTheta_awgnCapacity_fixed_snr {c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsLimitTheta Filter.atTop (fun W ↦ awgnCapacity W c₀) id := by
  rw [isLimitTheta_iff]
  refine ⟨Real.logb 2 (1 + c₀), Real.logb_pos one_lt_two (by linarith), ?_⟩
  have heq : (fun _ : ℝ ↦ Real.logb 2 (1 + c₀)) =ᶠ[Filter.atTop]
      fun W ↦ awgnCapacity W c₀ / id W := by
    refine (eventually_ne_atTop (0 : ℝ)).mono fun W hW ↦ ?_
    dsimp only
    rw [awgnCapacity_def, id, mul_div_cancel_left₀ (Real.logb 2 (1 + c₀)) hW]
  exact tendsto_const_nhds.congr' heq

/-- In the fixed-SNR regime with $\mathsf{SNR} = c_0 > 0$, the AWGN capacity satisfies
$C(W, c_0) = \Theta(W)$ in Mathlib's `Asymptotics.IsTheta` sense as $W \to \infty$. -/
theorem isTheta_awgnCapacity_fixed_snr {c₀ : ℝ} (hc₀ : 0 < c₀) :
    (fun W ↦ awgnCapacity W c₀) =Θ[Filter.atTop] id :=
  (isLimitTheta_awgnCapacity_fixed_snr hc₀).isTheta (eventually_ne_atTop 0)

/-- In the fixed-SNR regime with $\mathsf{SNR} = c_0 > 0$, the AWGN channel capacity grows without
bound as $W \to \infty$: $\lim_{W \to \infty} C(W, c_0) = \infty$. -/
theorem tendsto_awgnCapacity_fixed_snr_atTop {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Filter.Tendsto (fun W ↦ awgnCapacity W c₀) Filter.atTop Filter.atTop := by
  have hlog : 0 < Real.logb 2 (1 + c₀) := Real.logb_pos one_lt_two (by linarith)
  exact (Filter.Tendsto.atTop_mul_const hlog tendsto_id).congr fun W ↦ (awgnCapacity_def W c₀).symm

/-- In the fixed-SNR regime with $\mathcal{P}(W) = c_0 W N_0$ ($c_0 > 0$, $N_0 > 0$), the AWGN
channel capacity $C(\mathcal{P}(W), W, N_0)$ diverges to $\infty$ as $W \to \infty$. -/
theorem tendsto_awgnChannelCapacity_fixed_snr_atTop {c₀ N₀ : ℝ} (hc₀ : 0 < c₀) (hN₀ : 0 < N₀) :
    Filter.Tendsto (fun W ↦ awgnChannelCapacity (c₀ * W * N₀) W N₀) Filter.atTop Filter.atTop := by
  have heq : (fun W ↦ awgnCapacity W c₀) =ᶠ[Filter.atTop]
      fun W ↦ awgnChannelCapacity (c₀ * W * N₀) W N₀ :=
    (eventually_ne_atTop (0 : ℝ)).mono fun W hW ↦ by
      dsimp only
      rw [awgnChannelCapacity_eq, awgnSnr_fixed c₀ W N₀ hW hN₀.ne']
  exact (tendsto_awgnCapacity_fixed_snr_atTop hc₀).congr' heq

/-- Time-complexity-constrained data rate
$R_{\mathrm{comp}}(W) = B(W) / (t \cdot T(W) + T_{\mathrm{sym}})$ in bits/second for constant
symbol duration $T_{\mathrm{sym}}$, per-instruction runtime $t$, message size $B(W)$, and
instruction count $T(W)$. -/
noncomputable def compDataRate (B T : ℝ → ℝ) (t T_sym W : ℝ) : ℝ :=
  B W / (t * T W + T_sym)

/-- Definitional unfolding of `compDataRate`. -/
theorem compDataRate_def (B T : ℝ → ℝ) (t T_sym W : ℝ) :
    compDataRate B T t T_sym W = B W / (t * T W + T_sym) := by
  rfl

/-- General time-complexity-constrained data rate
$R_{\mathrm{comp}}(W) = B(W) / (t \cdot T(W) + T_{\mathrm{sym}}(W))$ allowing a
bandwidth-dependent (typically bounded) symbol duration function $T_{\mathrm{sym}}(W)$. -/
noncomputable def compDataRateFun (B T : ℝ → ℝ) (t : ℝ) (T_sym : ℝ → ℝ) (W : ℝ) : ℝ :=
  B W / (t * T W + T_sym W)

/-- Definitional unfolding of `compDataRateFun`. -/
theorem compDataRateFun_def (B T : ℝ → ℝ) (t : ℝ) (T_sym : ℝ → ℝ) (W : ℝ) :
    compDataRateFun B T t T_sym W = B W / (t * T W + T_sym W) := by
  rfl

/-- Constant-symbol-period specialization relating `compDataRate` and `compDataRateFun`. -/
theorem compDataRate_eq_compDataRateFun (B T : ℝ → ℝ) (t T_sym W : ℝ) :
    compDataRate B T t T_sym W = compDataRateFun B T t (fun _ ↦ T_sym) W := by
  rfl

/-- For positive message size $B(W) > 0$, positive per-instruction time $t > 0$, positive
instruction count $T(W) > 0$, and positive symbol duration $T_{\mathrm{sym}} > 0$, the
complexity-constrained rate satisfies $R_{\mathrm{comp}}(W) < R(W)$. -/
theorem compDataRate_lt_classicDataRate {B T : ℝ → ℝ} {t T_sym W : ℝ}
    (hB : 0 < B W) (ht : 0 < t) (hT : 0 < T W) (hTsym : 0 < T_sym) :
    compDataRate B T t T_sym W < classicDataRate B T_sym W := by
  rw [compDataRate_def, classicDataRate_def]
  exact div_lt_div_of_pos_left hB hTsym (lt_add_of_pos_left T_sym (mul_pos ht hT))

/-- If the classic symbol data rate respects the Shannon AWGN capacity
($R(W) \le C(W, \mathsf{SNR})$), then under positive computational overhead $t T(W) > 0$, the
complexity-constrained data rate strictly satisfies $R_{\mathrm{comp}}(W) < C(W, \mathsf{SNR})$.
-/
theorem compDataRate_lt_awgnCapacity {B T : ℝ → ℝ} {t T_sym W snr : ℝ}
    (hB : 0 < B W) (ht : 0 < t) (hT : 0 < T W) (hTsym : 0 < T_sym)
    (hR : classicDataRate B T_sym W ≤ awgnCapacity W snr) :
    compDataRate B T t T_sym W < awgnCapacity W snr :=
  (compDataRate_lt_classicDataRate hB ht hT hTsym).trans_le hR

private lemma tendsto_inv_time_factor_fun {T T_sym : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hTsym : T_sym =o[Filter.atTop] T) :
    Filter.Tendsto (fun W ↦ (t + T_sym W / T W)⁻¹) Filter.atTop (nhds t⁻¹) := by
  have hdiv : Filter.Tendsto (fun W ↦ T_sym W / T W) Filter.atTop (nhds 0) :=
    hTsym.tendsto_div_nhds_zero
  have hadd : Filter.Tendsto (fun W ↦ t + T_sym W / T W) Filter.atTop (nhds t) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  exact hadd.inv₀ ht.ne'

private lemma isLittleO_of_isBigO_one_of_tendsto_atTop {T T_sym : ℝ → ℝ}
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =O[Filter.atTop] (fun _ ↦ (1 : ℝ))) :
    T_sym =o[Filter.atTop] T := by
  have hnorm : Filter.Tendsto (fun W ↦ ‖T W‖) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun W ↦ Real.norm_eq_abs (T W) ▸ le_abs_self (T W)) hT
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =o[Filter.atTop] T :=
    Asymptotics.isLittleO_const_left.mpr (Or.inr hnorm)
  exact hTsym.trans_isLittleO h1

private lemma compDataRateFun_eq_ratio_mul {B T : ℝ → ℝ} {t : ℝ} {T_sym : ℝ → ℝ} {W : ℝ}
    (hTW : T W ≠ 0) :
    compDataRateFun B T t T_sym W = (B W / T W) * (t + T_sym W / T W)⁻¹ := by
  rw [compDataRateFun_def]
  have hdenom : t * T W + T_sym W = T W * (t + T_sym W / T W) := by
    rw [mul_add, mul_comm (T W) t, mul_div_cancel₀ (T_sym W) hTW]
  rw [hdenom, div_mul_eq_div_div, div_eq_mul_inv]

/-- When instruction runtime $t > 0$, time complexity $T(W) \to \infty$, $T_{\mathrm{sym}} = o(T)$
(for instance when $T_{\mathrm{sym}}$ is bounded by a constant), and $B(W)$ is eventually nonzero,
$R_{\mathrm{comp}}(W)$ has the same order of growth as $B(W)/T(W)$, with limit $t^{-1} > 0$. -/
theorem isLimitTheta_compDataRateFun_div {B T T_sym : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =o[Filter.atTop] T)
    (hB : ∀ᶠ W in Filter.atTop, B W ≠ 0) :
    IsLimitTheta Filter.atTop (fun W ↦ compDataRateFun B T t T_sym W) (fun W ↦ B W / T W) := by
  rw [isLimitTheta_iff]
  refine ⟨t⁻¹, inv_pos.mpr ht, ?_⟩
  have hTne : ∀ᶠ W in Filter.atTop, T W ≠ 0 :=
    hT.eventually (eventually_ne_atTop 0)
  have heq : (fun W ↦ (t + T_sym W / T W)⁻¹) =ᶠ[Filter.atTop]
      fun W ↦ compDataRateFun B T t T_sym W / (B W / T W) := by
    refine (hB.and hTne).mono fun W ⟨hBW, hTW⟩ ↦ ?_
    dsimp only
    rw [compDataRateFun_eq_ratio_mul hTW]
    have hratio : B W / T W ≠ 0 := div_ne_zero hBW hTW
    exact (mul_div_cancel_left₀ _ hratio).symm
  exact (tendsto_inv_time_factor_fun ht hTsym).congr' heq

/-- Specialization of `isLimitTheta_compDataRateFun_div` when symbol duration $T_{\mathrm{sym}}(W)$
is bounded by a constant ($T_{\mathrm{sym}} = O(1)$). -/
theorem isLimitTheta_compDataRateFun_div_of_isBigO_one {B T T_sym : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =O[Filter.atTop] (fun _ ↦ (1 : ℝ)))
    (hB : ∀ᶠ W in Filter.atTop, B W ≠ 0) :
    IsLimitTheta Filter.atTop (fun W ↦ compDataRateFun B T t T_sym W) (fun W ↦ B W / T W) :=
  isLimitTheta_compDataRateFun_div ht hT (isLittleO_of_isBigO_one_of_tendsto_atTop hT hTsym) hB

/-- Specialization of `isLimitTheta_compDataRateFun_div` for constant symbol duration
$T_{\mathrm{sym}}$. -/
theorem isLimitTheta_compDataRate_div {B T : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hB : ∀ᶠ W in Filter.atTop, B W ≠ 0) (T_sym : ℝ) :
    IsLimitTheta Filter.atTop (fun W ↦ compDataRate B T t T_sym W) (fun W ↦ B W / T W) := by
  have hconst : (fun _ : ℝ ↦ T_sym) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    exact ⟨|T_sym|, Eventually.of_forall fun _ ↦ by simp⟩
  exact isLimitTheta_compDataRateFun_div_of_isBigO_one ht hT hconst hB

/-- If $B(W) = \omega(T(W))$ as $W \to \infty$, with $t > 0$, $T(W) \to \infty$, and
$T_{\mathrm{sym}} = o(T)$, then $\lim_{W \to \infty} R_{\mathrm{comp}}(W) = \infty$. -/
theorem tendsto_compDataRateFun_atTop_of_isLimitLittleOmega {B T T_sym : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =o[Filter.atTop] T)
    (hBT : IsLimitLittleOmega Filter.atTop B T) :
    Filter.Tendsto (fun W ↦ compDataRateFun B T t T_sym W) Filter.atTop Filter.atTop := by
  rw [isLimitLittleOmega_iff] at hBT
  have hTne : ∀ᶠ W in Filter.atTop, T W ≠ 0 :=
    hT.eventually (eventually_ne_atTop 0)
  have heq : (fun W ↦ (B W / T W) * (t + T_sym W / T W)⁻¹) =ᶠ[Filter.atTop]
      fun W ↦ compDataRateFun B T t T_sym W :=
    hTne.mono fun W hTW ↦ (compDataRateFun_eq_ratio_mul hTW).symm
  have hprod : Filter.Tendsto (fun W ↦ (B W / T W) * (t + T_sym W / T W)⁻¹)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_pos (inv_pos.mpr ht) hBT (tendsto_inv_time_factor_fun ht hTsym)
  exact hprod.congr' heq

/-- If $B(W) = \omega(T(W))$ as $W \to \infty$, with $t > 0$, $T(W) \to \infty$, and constant
symbol duration $T_{\mathrm{sym}}$, then $\lim_{W \to \infty} R_{\mathrm{comp}}(W) = \infty$. -/
theorem tendsto_compDataRate_atTop_of_isLimitLittleOmega {B T : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hBT : IsLimitLittleOmega Filter.atTop B T) (T_sym : ℝ) :
    Filter.Tendsto (fun W ↦ compDataRate B T t T_sym W) Filter.atTop Filter.atTop := by
  have hconst : (fun _ : ℝ ↦ T_sym) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    exact ⟨|T_sym|, Eventually.of_forall fun _ ↦ by simp⟩
  exact tendsto_compDataRateFun_atTop_of_isLimitLittleOmega ht hT
    (isLittleO_of_isBigO_one_of_tendsto_atTop hT hconst) hBT

/-- If $B(W) = o(T(W))$ as $W \to \infty$, with $t > 0$, $T(W) \to \infty$, and
$T_{\mathrm{sym}} = o(T)$, then $\lim_{W \to \infty} R_{\mathrm{comp}}(W) = 0$. -/
theorem tendsto_compDataRateFun_zero_of_isLimitLittleO {B T T_sym : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =o[Filter.atTop] T)
    (hBT : IsLimitLittleO Filter.atTop B T) :
    Filter.Tendsto (fun W ↦ compDataRateFun B T t T_sym W) Filter.atTop (nhds 0) := by
  rw [isLimitLittleO_iff] at hBT
  have hTne : ∀ᶠ W in Filter.atTop, T W ≠ 0 :=
    hT.eventually (eventually_ne_atTop 0)
  have heq : (fun W ↦ (B W / T W) * (t + T_sym W / T W)⁻¹) =ᶠ[Filter.atTop]
      fun W ↦ compDataRateFun B T t T_sym W :=
    hTne.mono fun W hTW ↦ (compDataRateFun_eq_ratio_mul hTW).symm
  have hprod : Filter.Tendsto (fun W ↦ (B W / T W) * (t + T_sym W / T W)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using hBT.mul (tendsto_inv_time_factor_fun ht hTsym)
  exact hprod.congr' heq

/-- If $B(W) = o(T(W))$ as $W \to \infty$, with $t > 0$, $T(W) \to \infty$, and constant symbol
duration $T_{\mathrm{sym}}$, then $\lim_{W \to \infty} R_{\mathrm{comp}}(W) = 0$. -/
theorem tendsto_compDataRate_zero_of_isLimitLittleO {B T : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hBT : IsLimitLittleO Filter.atTop B T) (T_sym : ℝ) :
    Filter.Tendsto (fun W ↦ compDataRate B T t T_sym W) Filter.atTop (nhds 0) := by
  have hconst : (fun _ : ℝ ↦ T_sym) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    exact ⟨|T_sym|, Eventually.of_forall fun _ ↦ by simp⟩
  exact tendsto_compDataRateFun_zero_of_isLimitLittleO ht hT
    (isLittleO_of_isBigO_one_of_tendsto_atTop hT hconst) hBT

end ShannonRegimes

end Papers.arxiv_2310_05794
