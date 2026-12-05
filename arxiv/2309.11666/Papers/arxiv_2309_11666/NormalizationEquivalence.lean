module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiichi Morikuni, Koya Sakakibara, Asuka
   Takatsu, "Error estimate for regularized optimal transport problems via Bregman divergence",
   arXiv:2309.11666, https://arxiv.org/abs/2309.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2309_11666.ErrorEstimate

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Affine Normalization and Equivalence of Bregman Generators

This module formalizes under standard Lean axioms the affine normalization of scalar Bregman
generators, the four-way equivalence between affine equivalence, derivative affinity, second-
derivative proportionality, concavity-index equality, and vector Bregman divergence proportionality
for $K \ge 3$, together with the cost-scaling counterexample for Remark 4.3 of Morikuni, Sakakibara,
and Takatsu (`arXiv:2309.11666`).

## Main declarations

* `Papers.arxiv_2309_11666.existsUnique_normalized_affineGen`: existence and uniqueness of the
  normalized affine transformation $U_{l, \mu_0, \mu_1}$ with $U_{l, \mu_0, \mu_1}(0) =
  U_{l, \mu_0, \mu_1}(1) = 0$ and $U_{l, \mu_0, \mu_1}'(1) = 1$.
* `Papers.arxiv_2309_11666.IsC2PosGen`,
  `Papers.arxiv_2309_11666.tfae_affineGen_vecBregman`, and
  `Papers.arxiv_2309_11666.eqOn_concavityIndex_iff_iteratedDeriv_two`: four-way equivalence
  between `(C0)`, `(C1)`, `(C2)`, and `(D)` for $K \ge 3$, together with equivalence to
  concavity-index equality `(C)` for $C^3$ generators.
* `Papers.arxiv_2309_11666.regPlan_smul_cost_inv_ne`: counterexample satisfying all standing
  assumptions showing $\Pi^U(C, x, y, \varepsilon) \neq \Pi^U(\lambda C, x, y,
  \lambda^{-1} \varepsilon)$.

## Source correspondence

* Section 4, Subsection 4.1 (Normalization, `main.tex` lines 908–1014): normalization, four-way
  equivalence `(C0)`–`(D)`, and concavity-index equivalence `(C)`.
* Section 4, Remark 4.3 (`main.tex` lines 1091–1098): cost-scaling trade-off counterexample.

## Formalization notes

* Section 4, Remark 4.3 (`arXiv:2309.11666`, `main.tex` lines 1091–1098) writes
  $\Pi^U(C, x, y, \varepsilon) = \Pi^U(\lambda C, x, y, \lambda^{-1} \varepsilon)$ for
  $\lambda > 0$. The actual covariance identity is
  $\Pi^U(\lambda C, x, y, \lambda \varepsilon) = \Pi^U(C, x, y, \varepsilon)$
  (`regPlan_smul_cost`), whereas the inverse-scaled parameter $\lambda^{-1} \varepsilon$ fails on
  the 2-by-2 uniform marginal problem with cost matrix $C = I_2$ for every regular generator
  (`regPlan_smul_cost_inv_ne`).
-/

@[expose] public section

open Filter Function Set
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2309_11666

/-! ### 1. Affine Normalization -/

/-- For any scalar Bregman generator $U$ on $[0, 1]$, we have $U'(1) - (U(1) - U(0)) > 0$, and
there exists a unique triple $(l, \mu_0, \mu_1)$ with $l > 0$ such that `affineGen U l μ₀ μ₁`
vanishes at $0$ and $1$ and has unit derivative at $1$. -/
theorem existsUnique_normalized_affineGen {U : ℝ → ℝ} (hU : IsBregmanGen U) :
    0 < unitDeriv U 1 - (U 1 - U 0) ∧
      ∃! p : ℝ × ℝ × ℝ, 0 < p.1 ∧
        affineGen U p.1 p.2.1 p.2.2 0 = 0 ∧
        affineGen U p.1 p.2.1 p.2.2 1 = 0 ∧
        unitDeriv (affineGen U p.1 p.2.1 p.2.2) 1 = 1 := by
  have hd_pos : 0 < unitDeriv U 1 - (U 1 - U 0) := by
    have hlt := hU.sub_lt_mul_unitDeriv ⟨le_rfl, zero_le_one⟩ ⟨zero_lt_one, le_rfl⟩ zero_ne_one
    linarith
  refine ⟨hd_pos, ?_⟩
  let d := unitDeriv U 1 - (U 1 - U 0)
  let l₀ := d⁻¹
  let μ₀ := -(l₀ * U 0)
  let μ₁ := l₀ * (U 0 - U 1)
  have hl₀_pos : 0 < l₀ := inv_pos.mpr hd_pos
  have h1 : affineGen U l₀ μ₀ μ₁ 0 = 0 := by simp [affineGen_def, μ₀]
  have h2 : affineGen U l₀ μ₀ μ₁ 1 = 0 := by simp only [affineGen_def, mul_one, μ₀, μ₁]; ring
  have h3 : unitDeriv (affineGen U l₀ μ₀ μ₁) 1 = 1 := by
    rw [unitDeriv_affineGen hU.2.2 l₀ μ₀ μ₁ ⟨zero_lt_one, le_rfl⟩]
    dsimp only [l₀, μ₁, d]
    field_simp [hd_pos.ne']
    ring
  refine ⟨(l₀, μ₀, μ₁), ⟨hl₀_pos, h1, h2, h3⟩, ?_⟩
  rintro ⟨l, a, b⟩ ⟨hl, ha, hb, hc⟩
  have ha' : l * U 0 + a = 0 := by simpa [affineGen_def] using ha
  have hb' : l * U 1 + b + a = 0 := by simpa [affineGen_def] using hb
  rw [unitDeriv_affineGen hU.2.2 l a b ⟨zero_lt_one, le_rfl⟩] at hc
  have hl_d : l * d = 1 := by dsimp only [d]; linarith
  have hl_eq : l = l₀ := by dsimp only [l₀]; exact eq_inv_of_mul_eq_one_left hl_d
  have ha_eq : a = μ₀ := by dsimp only [μ₀]; rw [← hl_eq]; linarith
  have hb_eq : b = μ₁ := by dsimp only [μ₁]; rw [← hl_eq]; linarith
  exact Prod.ext hl_eq (Prod.ext ha_eq hb_eq)

/-! ### 2. $C^2$ Strictly Convex Generators and Four-Way Equivalence `(C0)`–`(D)` -/

/-- A $C^2$ strictly convex generator on $[0, 1]$: continuous on $[0, 1]$, continuously
differentiable on $(0, 1]$, twice continuously differentiable on $(0, 1)$, and strictly positive
second derivative on $(0, 1)$. -/
def IsC2PosGen (U : ℝ → ℝ) : Prop :=
  ContinuousOn U (Icc 0 1) ∧ ContDiffOn ℝ 1 U (Ioc 0 1) ∧ ContDiffOn ℝ 2 U (Ioo 0 1) ∧
    ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r

/-- Definitional equality for `IsC2PosGen`. -/
theorem isC2PosGen_def (U : ℝ → ℝ) :
    IsC2PosGen U =
      (ContinuousOn U (Icc 0 1) ∧ ContDiffOn ℝ 1 U (Ioc 0 1) ∧ ContDiffOn ℝ 2 U (Ioo 0 1) ∧
        ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r) := rfl

/-- Logical characterization of `IsC2PosGen`. -/
@[simp, grind =]
theorem isC2PosGen_iff {U : ℝ → ℝ} :
    IsC2PosGen U ↔
      ContinuousOn U (Icc 0 1) ∧ ContDiffOn ℝ 1 U (Ioc 0 1) ∧ ContDiffOn ℝ 2 U (Ioo 0 1) ∧
        ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r := Iff.rfl

/-- Every `IsC2PosGen` function is a `IsBregmanGen`. -/
theorem IsC2PosGen.isBregmanGen {U : ℝ → ℝ} (hU : IsC2PosGen U) : IsBregmanGen U :=
  ⟨hU.1, strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hU.1
    (by rw [interior_Icc, ← iteratedDeriv_eq_iterate]; exact hU.2.2.2), hU.2.1⟩

/-- Every `IsRegularBregmanGen` function satisfies `IsC2PosGen`. -/
theorem IsRegularBregmanGen.isC2PosGen {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    IsC2PosGen U :=
  ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1⟩

private lemma hasDerivAt_iteratedDeriv_Ioo_ne {U : ℝ → ℝ} {n m : ℕ}
    (hU : ContDiffOn ℝ n U (Ioo 0 1)) (hmn : m < n) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (iteratedDeriv m U) (iteratedDeriv (m + 1) U r) r := by
  have hd_at := (hU.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hmn)
    isOpen_Ioo.uniqueDiffOn r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
  rw [iteratedDeriv_succ]
  exact (hd_at.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hr)
    fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm)).hasDerivAt

private lemma hasDerivAt_self_Ioo_ne {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) {r : ℝ}
    (hr : r ∈ Ioo 0 1) : HasDerivAt U (deriv U r) r := by
  simpa [iteratedDeriv_zero, iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv_Ioo_ne (n := 2) (m := 0) hU (by omega) hr

private lemma hasDerivAt_deriv_Ioo_ne {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) {r : ℝ}
    (hr : r ∈ Ioo 0 1) : HasDerivAt (deriv U) (iteratedDeriv 2 U r) r := by
  simpa [iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv_Ioo_ne (n := 2) (m := 1) hU (by omega) hr

/-- For continuous functions on $[0, 1]$, agreement with an affine transform of $U$ on $(0, 1)$
is equivalent to agreement on $[0, 1]$. -/
theorem eqOn_affineGen_Ioo_iff_Icc {U W : ℝ → ℝ} (hU : ContinuousOn U (Icc 0 1))
    (hW : ContinuousOn W (Icc 0 1)) (l μ₀ μ₁ : ℝ) :
    EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1) ↔ EqOn W (affineGen U l μ₀ μ₁) (Icc 0 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono Ioo_subset_Icc_self⟩
  have hG : ContinuousOn (affineGen U l μ₀ μ₁) (Icc 0 1) :=
    ((continuousOn_const.mul hU).add (continuousOn_const.mul continuousOn_id)).add
      continuousOn_const
  have hsub : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
  have hcl : IsClosed {x ∈ Icc (0 : ℝ) 1 | W x = affineGen U l μ₀ μ₁ x} :=
    (hW.prodMk hG).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_eq continuous_fst continuous_snd)
  have hinc : Ioo (0 : ℝ) 1 ⊆ {x ∈ Icc (0 : ℝ) 1 | W x = affineGen U l μ₀ μ₁ x} :=
    fun x hx ↦ ⟨Ioo_subset_Icc_self hx, h hx⟩
  exact fun x hx ↦ (hcl.closure_subset_iff.mpr hinc (hsub hx)).2

private lemma eqOn_deriv_affineGen_of_eqOn {U W : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1))
    (l μ₀ μ₁ : ℝ) (h : EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) :
    EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1) := by
  intro r hr
  have hev : W =ᶠ[𝓝 r] affineGen U l μ₀ μ₁ :=
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun x hx ↦ h hx
  rw [hev.deriv_eq]
  have hd : HasDerivAt (affineGen U l μ₀ μ₁) (l * deriv U r + μ₁) r := by
    have h1 := (hasDerivAt_self_Ioo_ne hU hr).const_mul l
    have h2 : HasDerivAt (fun x ↦ μ₁ * x + μ₀) μ₁ r := by
      simpa using ((hasDerivAt_id r).const_mul μ₁).add_const μ₀
    exact (h1.fun_add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [affineGen_def, add_assoc])
  exact hd.deriv

private lemma eqOn_iteratedDeriv_two_of_eqOn_deriv {U W : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) (l μ₁ : ℝ)
    (h : EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) :
    EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1) := by
  intro r hr
  have hev : deriv W =ᶠ[𝓝 r] fun x ↦ l * deriv U x + μ₁ :=
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun x hx ↦ h hx
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  simpa using (((hasDerivAt_deriv_Ioo_ne hU hr).const_mul l).add_const μ₁).deriv

private lemma exists_const_deriv_of_eqOn_iteratedDeriv_two {U W : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) (hW : ContDiffOn ℝ 2 W (Ioo 0 1)) (l : ℝ)
    (h : EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) :
    ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1) := by
  have hd : DifferentiableOn ℝ (fun r ↦ deriv W r - l * deriv U r) (Ioo 0 1) := fun r hr ↦
    ((hasDerivAt_deriv_Ioo_ne hW hr).fun_sub
      ((hasDerivAt_deriv_Ioo_ne hU hr).const_mul l)).differentiableAt.differentiableWithinAt
  have hd0 : (Ioo (0 : ℝ) 1).EqOn (deriv fun r ↦ deriv W r - l * deriv U r) 0 := fun r hr ↦ by
    have hdr := (hasDerivAt_deriv_Ioo_ne hW hr).fun_sub
      ((hasDerivAt_deriv_Ioo_ne hU hr).const_mul l)
    rw [hdr.deriv, Pi.zero_apply, h hr, sub_self]
  obtain ⟨μ₁, hμ₁⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
    hd hd0
  refine ⟨μ₁, fun r hr ↦ ?_⟩
  linarith [hμ₁ r hr]

private lemma exists_const_affine_of_eqOn_deriv {U W : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) (hW : ContDiffOn ℝ 2 W (Ioo 0 1)) (l μ₁ : ℝ)
    (h : EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) :
    ∃ μ₀ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1) := by
  have hd : DifferentiableOn ℝ (fun r ↦ W r - (l * U r + μ₁ * r)) (Ioo 0 1) := fun r hr ↦ by
    have h2 : HasDerivAt (fun x ↦ μ₁ * x) μ₁ r := by simpa using (hasDerivAt_id r).const_mul μ₁
    exact ((hasDerivAt_self_Ioo_ne hW hr).fun_sub
      (((hasDerivAt_self_Ioo_ne hU hr).const_mul l).fun_add
        h2)).differentiableAt.differentiableWithinAt
  have hd0 : (Ioo (0 : ℝ) 1).EqOn (deriv fun r ↦ W r - (l * U r + μ₁ * r)) 0 := fun r hr ↦ by
    have h2 : HasDerivAt (fun x ↦ μ₁ * x) μ₁ r := by simpa using (hasDerivAt_id r).const_mul μ₁
    have hdr := (hasDerivAt_self_Ioo_ne hW hr).fun_sub
      (((hasDerivAt_self_Ioo_ne hU hr).const_mul l).fun_add h2)
    rw [hdr.deriv, Pi.zero_apply, h hr]
    ring
  obtain ⟨μ₀, hμ₀⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
    hd hd0
  refine ⟨μ₀, fun r hr ↦ ?_⟩
  simp only [affineGen_def]
  linarith [hμ₀ r hr]

private lemma vecBregman_affineGen_of_eqOn {U W : ℝ → ℝ} (hU : IsC2PosGen U) (hW : IsC2PosGen W)
    {l : ℝ} (hl : 0 < l) (μ₀ μ₁ : ℝ) (h : EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) :
    ∀ {K : ℕ}, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
      vecBregman W z w = ENNReal.ofReal l * vecBregman U z w := by
  have hIcc : EqOn W (affineGen U l μ₀ μ₁) (Icc 0 1) :=
    (eqOn_affineGen_Ioo_iff_Icc hU.1 hW.1 l μ₀ μ₁).mp h
  have hB := hU.isBregmanGen
  have hG := hB.affineGen hl μ₀ μ₁
  have hW_eq : ∀ {r r₀ : ℝ}, r ∈ Icc 0 1 → r₀ ∈ Icc 0 1 →
      scalarBregman W r r₀ = scalarBregman (affineGen U l μ₀ μ₁) r r₀ := by
    intro r r₀ hr hr₀
    have hd_eq : ∀ s ∈ Ioc (0 : ℝ) 1, unitDeriv W s = unitDeriv (affineGen U l μ₀ μ₁) s :=
      fun s hs ↦ derivWithin_congr (fun _ ht ↦ hIcc (Ioc_subset_Icc_self ht))
        (hIcc (Ioc_subset_Icc_self hs))
    by_cases hr₀_pos : 0 < r₀
    · rw [scalarBregman_of_pos hr₀_pos, scalarBregman_of_pos hr₀_pos]
      congr 1
      simp only [scalarBregmanReal_def]
      rw [hIcc hr, hIcc hr₀, hd_eq r₀ ⟨hr₀_pos, hr₀.2⟩]
    · have hev : unitDeriv W =ᶠ[𝓝[>] 0] unitDeriv (affineGen U l μ₀ μ₁) :=
        Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun s hs ↦ hd_eq s hs
      have hbot_iff : unitDerivZero W = ⊥ ↔ unitDerivZero (affineGen U l μ₀ μ₁) = ⊥ := by
        rw [unitDerivZero_eq_bot_iff hW.isBregmanGen, unitDerivZero_eq_bot_iff hG,
          tendsto_congr' hev]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp [scalarBregman_def, hr₀_pos]
      · by_cases hbot : unitDerivZero (affineGen U l μ₀ μ₁) = ⊥
        · simp [scalarBregman_def, hr₀_pos, hr0, hbot, hbot_iff.mpr hbot]
        · have hbotW : unitDerivZero W ≠ ⊥ := mt hbot_iff.mp hbot
          have hlimW := (tendsto_congr' hev).mpr (by
            have ht := tendsto_unitDeriv_nhdsGT_zero hG
            rw [← EReal.coe_toReal (unitDerivZero_lt_top _).ne hbot] at ht
            exact EReal.tendsto_coe.mp ht)
          have hlimW0 : Tendsto (unitDeriv W) (𝓝[>] 0) (𝓝 (unitDerivZero W).toReal) := by
            have ht := tendsto_unitDeriv_nhdsGT_zero hW.isBregmanGen
            rw [← EReal.coe_toReal (unitDerivZero_lt_top _).ne hbotW] at ht
            exact EReal.tendsto_coe.mp ht
          have htoReal := tendsto_nhds_unique hlimW0 hlimW
          simp only [scalarBregman_def, hr₀_pos, ↓reduceIte, hr0, hbot, hbotW]
          congr 1
          rw [hIcc hr, hIcc ⟨le_rfl, zero_le_one⟩, htoReal]
  intro K z hz w hw
  simp only [vecBregman_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hW_eq (mem_Icc_of_mem_probSimplex hz k) (mem_Icc_of_mem_probSimplex hw k)]
  exact scalarBregman_affineGen hB hl μ₀ μ₁ (z k) (mem_Icc_of_mem_probSimplex hw k)

private lemma sum_fin_two_add_const {K : ℕ} (hK : 2 ≤ K) (f : Fin K → ℝ) (c : ℝ)
    (hc : ∀ k : Fin K, k.1 ≠ 0 → k.1 ≠ 1 → f k = c) :
    ∑ k : Fin K, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ((K : ℝ) - 2) * c := by
  let k₀ : Fin K := ⟨0, by omega⟩
  let k₁ : Fin K := ⟨1, by omega⟩
  have hne : k₀ ≠ k₁ := Fin.ext_iff.not.mpr (by simp)
  have hk₁_mem : k₁ ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩
  have hcard : ((Finset.univ.erase k₀).erase k₁).card = K - 2 := by
    rw [Finset.card_erase_of_mem hk₁_mem, Finset.card_erase_of_mem (Finset.mem_univ k₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hcast : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by
    rw [Nat.cast_sub hK, Nat.cast_ofNat]
  have hcongr : ∑ k ∈ (Finset.univ.erase k₀).erase k₁, f k =
      ∑ _ ∈ (Finset.univ.erase k₀).erase k₁, c := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : k ≠ k₁ := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact hc k (fun h ↦ hk0 (Fin.ext h)) (fun h ↦ hk1 (Fin.ext h))
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ f hk₁_mem, hcongr, Finset.sum_const, hcard, nsmul_eq_mul, hcast]
  ring

private noncomputable def zStarVec (K : ℕ) : Fin K → ℝ := fun _ ↦ (K : ℝ)⁻¹

private lemma zStarVec_mem {K : ℕ} (hK : 0 < K) : zStarVec K ∈ probSimplex K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  exact ⟨fun _ ↦ inv_nonneg.mpr hKpos.le, by simp [zStarVec, hKpos.ne']⟩

private noncomputable def zParamVec (K : ℕ) (r : ℝ) (k : Fin K) : ℝ :=
  if k.1 = 0 then r else if k.1 = 1 then 1 - r else 0

private lemma zParamVec_mem {K : ℕ} (hK : 2 ≤ K) {r : ℝ} (hr : r ∈ Icc 0 1) :
    zParamVec K r ∈ probSimplex K := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · dsimp only [zParamVec]; split_ifs <;> linarith [hr.1, hr.2]
  · rw [sum_fin_two_add_const hK (zParamVec K r) 0 fun k h0 h1 ↦ by simp [zParamVec, h0, h1]]
    simp [zParamVec]

private noncomputable def zTwoVec (K : ℕ) (r s : ℝ) (k : Fin K) : ℝ :=
  if k.1 = 0 then 1 - (r + s)
  else if k.1 = 1 then r
  else ((K : ℝ) - 2)⁻¹ * s

private lemma zTwoVec_mem {K : ℕ} (hK : 3 ≤ K) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r + s < 1) : zTwoVec K r s ∈ probSimplex K := by
  have hKm2 : (0 : ℝ) < (K : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < K))
  refine ⟨fun k ↦ ?_, ?_⟩
  · dsimp only [zTwoVec]; split_ifs
    · linarith
    · exact hr.le
    · exact mul_nonneg (inv_nonneg.mpr hKm2.le) hs.le
  · rw [sum_fin_two_add_const (by omega) (zTwoVec K r s) (((K : ℝ) - 2)⁻¹ * s)
      fun k h0 h1 ↦ by simp [zTwoVec, h0, h1]]
    simp only [zTwoVec, ↓reduceIte, Nat.one_ne_zero]
    field_simp [hKm2.ne']
    ring

private lemma vecBregman_zParam_eq_ofReal {V : ℝ → ℝ} (hV : IsC2PosGen V) {K : ℕ} (hK : 2 ≤ K)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    vecBregman V (zParamVec K r) (zStarVec K) =
      ENNReal.ofReal (vecBregmanReal V (zParamVec K r) (zStarVec K)) :=
  vecBregman_eq_ofReal_vecBregmanReal hV.isBregmanGen
    (fun k ↦ mem_Icc_of_mem_probSimplex (zParamVec_mem hK hr) k)
    (fun k ↦ mem_Icc_of_mem_probSimplex (zStarVec_mem (by omega)) k)
    (fun _ hk0 ↦ absurd hk0 (inv_pos.mpr (Nat.cast_pos.mpr (by omega))).ne')

private lemma vecBregman_zTwo_eq_ofReal {V : ℝ → ℝ} (hV : IsC2PosGen V) {K : ℕ} (hK : 3 ≤ K)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s < 1) :
    vecBregman V (zParamVec K 1) (zTwoVec K r s) =
      ENNReal.ofReal (vecBregmanReal V (zParamVec K 1) (zTwoVec K r s)) := by
  have hz1 : zParamVec K 1 ∈ probSimplex K := zParamVec_mem (by omega) ⟨zero_le_one, le_rfl⟩
  have hz2 : zTwoVec K r s ∈ probSimplex K := zTwoVec_mem hK hr hs hrs
  refine vecBregman_eq_ofReal_vecBregmanReal hV.isBregmanGen
    (fun k ↦ mem_Icc_of_mem_probSimplex hz1 k) (fun k ↦ mem_Icc_of_mem_probSimplex hz2 k)
    fun k hk0 ↦ ?_
  exfalso
  have hKm2 : (0 : ℝ) < (K : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < K))
  dsimp only [zTwoVec] at hk0
  split_ifs at hk0 <;> [linarith; linarith; exact (mul_pos (inv_pos.mpr hKm2) hs).ne' hk0]

private lemma vecBregmanReal_zParam_eq {V : ℝ → ℝ} {K : ℕ} (hK : 2 ≤ K) (r : ℝ) :
    vecBregmanReal V (zParamVec K r) (zStarVec K) =
      V r + V (1 - r) + ((K : ℝ) - 2) * V 0 - (K : ℝ) * V (K : ℝ)⁻¹ -
        (1 - (K : ℝ) * (K : ℝ)⁻¹) * unitDeriv V (K : ℝ)⁻¹ := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hstar_ne : (K : ℝ)⁻¹ ≠ 0 := (inv_pos.mpr hKpos).ne'
  rw [vecBregmanReal_def,
    sum_fin_two_add_const hK _ (scalarBregmanReal V 0 (K : ℝ)⁻¹) fun k h0 h1 ↦ by
      simp [zParamVec, zStarVec, hstar_ne, h0, h1]]
  simp [zParamVec, zStarVec, hstar_ne, scalarBregmanReal_def]
  ring

private lemma vecBregmanReal_zTwo_eq {V : ℝ → ℝ} {K : ℕ} (hK : 3 ≤ K) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r + s < 1) :
    vecBregmanReal V (zParamVec K 1) (zTwoVec K r s) =
      scalarBregmanReal V 1 (1 - (r + s)) + scalarBregmanReal V 0 r +
        ((K : ℝ) - 2) * scalarBregmanReal V 0 (((K : ℝ) - 2)⁻¹ * s) := by
  have hKm2 : (0 : ℝ) < (K : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < K))
  have hk_ne : ((K : ℝ) - 2)⁻¹ * s ≠ 0 := (mul_pos (inv_pos.mpr hKm2) hs).ne'
  rw [vecBregmanReal_def,
    sum_fin_two_add_const (by omega) _ (scalarBregmanReal V 0 (((K : ℝ) - 2)⁻¹ * s))
      fun k h0 h1 ↦ by simp [zTwoVec, zParamVec, h0, h1, hk_ne]]
  simp [zTwoVec, zParamVec, show 1 - (r + s) ≠ 0 by linarith, hr.ne']

private lemma hasDerivAt_vecBregmanReal_zParam {V : ℝ → ℝ} (hV : IsC2PosGen V) {K : ℕ}
    (hK : 2 ≤ K) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ vecBregmanReal V (zParamVec K t) (zStarVec K))
      (deriv V r - deriv V (1 - r)) r := by
  have heq : (fun t ↦ vecBregmanReal V (zParamVec K t) (zStarVec K)) =
      fun t ↦ V t + V (1 - t) + (((K : ℝ) - 2) * V 0 - (K : ℝ) * V (K : ℝ)⁻¹ -
        (1 - (K : ℝ) * (K : ℝ)⁻¹) * unitDeriv V (K : ℝ)⁻¹) := by
    ext t; rw [vecBregmanReal_zParam_eq hK t]; ring
  rw [heq]
  have h1r : 1 - r ∈ Ioo 0 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hd1 := hasDerivAt_self_Ioo_ne hV.2.2.1 hr
  have hd2 : HasDerivAt (fun t ↦ V (1 - t)) (-deriv V (1 - r)) r := by
    have hcomp := (hasDerivAt_self_Ioo_ne hV.2.2.1 h1r).comp r
      (by simpa using (hasDerivAt_id r).const_sub 1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r)
    simpa [Function.comp_def] using hcomp
  convert (hd1.fun_add hd2).add_const _ using 1

private lemma hasDerivAt_scalarBregmanReal_one_sub {V : ℝ → ℝ} (hV : IsC2PosGen V) (s : ℝ)
    {r : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s < 1) :
    HasDerivAt (fun t ↦ scalarBregmanReal V 1 (1 - (t + s)))
      ((r + s) * iteratedDeriv 2 V (1 - (r + s))) r := by
  have h1rs : 1 - (r + s) ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hev : (fun t ↦ V 1 - V (1 - (t + s)) - (t + s) * deriv V (1 - (t + s))) =ᶠ[𝓝 r]
      fun t ↦ scalarBregmanReal V 1 (1 - (t + s)) := by
    have hopen : IsOpen {t : ℝ | 1 - (t + s) ∈ Ioo 0 1} :=
      isOpen_Ioo.preimage (continuous_const.sub (continuous_id.add continuous_const))
    filter_upwards [hopen.mem_nhds h1rs] with t ht
    simp only [scalarBregmanReal_def]
    rw [unitDeriv_eq_deriv_of_mem_Ioo ht]
    ring_nf
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - (t + s)) (-1) r := by
    simpa using ((hasDerivAt_id r).add_const s).const_sub 1
  have hV_comp : HasDerivAt (fun t ↦ V (1 - (t + s))) (-deriv V (1 - (r + s))) r := by
    simpa [Function.comp_def] using (hasDerivAt_self_Ioo_ne hV.2.2.1 h1rs).comp r hsub
  have hdV_comp : HasDerivAt (fun t ↦ deriv V (1 - (t + s)))
      (-iteratedDeriv 2 V (1 - (r + s))) r := by
    simpa [Function.comp_def] using (hasDerivAt_deriv_Ioo_ne hV.2.2.1 h1rs).comp r hsub
  have hprod := ((hasDerivAt_id r).add_const s).fun_mul hdV_comp
  have htot := (((hasDerivAt_const r (V 1)).fun_sub hV_comp).fun_sub hprod).congr_of_eventuallyEq
    hev.symm
  convert htot using 1
  dsimp only [id]
  ring

private lemma hasDerivAt_scalarBregmanReal_zero_right {V : ℝ → ℝ} (hV : IsC2PosGen V)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ scalarBregmanReal V 0 t) (r * iteratedDeriv 2 V r) r := by
  have hev : (fun t ↦ V 0 - V t + t * deriv V t) =ᶠ[𝓝 r]
      fun t ↦ scalarBregmanReal V 0 t := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    simp only [scalarBregmanReal_def, unitDeriv_eq_deriv_of_mem_Ioo ht]; ring
  have h1 := (hasDerivAt_const r (V 0)).fun_sub (hasDerivAt_self_Ioo_ne hV.2.2.1 hr)
  have h2 := (hasDerivAt_id r).fun_mul (hasDerivAt_deriv_Ioo_ne hV.2.2.1 hr)
  have htot := (h1.fun_add h2).congr_of_eventuallyEq hev.symm
  convert htot using 1
  dsimp only [id]
  ring

private lemma hasDerivAt_vecBregmanReal_zTwo {V : ℝ → ℝ} (hV : IsC2PosGen V) {K : ℕ}
    (hK : 3 ≤ K) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s < 1) :
    HasDerivAt (fun t ↦ vecBregmanReal V (zParamVec K 1) (zTwoVec K t s))
      ((r + s) * iteratedDeriv 2 V (1 - (r + s)) + r * iteratedDeriv 2 V r) r := by
  have hopen : IsOpen {t : ℝ | 0 < t ∧ t + s < 1} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt (continuous_id.add continuous_const) continuous_const)
  have hev : (fun t ↦ scalarBregmanReal V 1 (1 - (t + s)) + scalarBregmanReal V 0 t +
        ((K : ℝ) - 2) * scalarBregmanReal V 0 (((K : ℝ) - 2)⁻¹ * s)) =ᶠ[𝓝 r]
      fun t ↦ vecBregmanReal V (zParamVec K 1) (zTwoVec K t s) :=
    Eventually.mono (hopen.mem_nhds ⟨hr, hrs⟩) fun t ht ↦
      (vecBregmanReal_zTwo_eq hK ht.1 hs ht.2).symm
  have hd1 := hasDerivAt_scalarBregmanReal_one_sub hV s hr hs hrs
  have hd2 := hasDerivAt_scalarBregmanReal_zero_right hV ⟨hr, by linarith⟩
  simpa using ((hd1.fun_add hd2).add_const _).congr_of_eventuallyEq hev.symm

private lemma vecBregmanReal_nonneg_of_mem_Icc {V : ℝ → ℝ} (hV : IsBregmanGen V) {K : ℕ}
    {z w : Fin K → ℝ} (hz : z ∈ probSimplex K) (hw : w ∈ probSimplex K) :
    0 ≤ vecBregmanReal V z w :=
  Finset.sum_nonneg fun k _ ↦ by
    split_ifs with hwk
    · exact le_rfl
    · exact scalarBregmanReal_nonneg hV (mem_Icc_of_mem_probSimplex hz k)
        ⟨(mem_Icc_of_mem_probSimplex hw k).1.lt_of_ne (Ne.symm hwk),
          (mem_Icc_of_mem_probSimplex hw k).2⟩

/-- For $C^2$ strictly convex generators on $[0, 1]$ and $K \ge 3$, vector Bregman divergence
proportionality $D_W = l D_U$ with a fixed constant $l > 0$ implies second-derivative
proportionality $W'' = l U''$ with the same constant $l$ on $(0, 1)$. -/
theorem eqOn_iteratedDeriv_two_of_vecBregman_eq_mul {U W : ℝ → ℝ} (hU : IsC2PosGen U)
    (hW : IsC2PosGen W) {K : ℕ} (hK : 3 ≤ K) {l : ℝ} (hl : 0 < l)
    (hD : ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
      vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) :
    EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1) := by
  have hzParam_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
      vecBregmanReal W (zParamVec K r) (zStarVec K) =
        l * vecBregmanReal U (zParamVec K r) (zStarVec K) := fun r hr ↦ by
    have hr_Icc : r ∈ Icc 0 1 := Ioo_subset_Icc_self hr
    have h1 := hD (zParamVec K r) (zParamVec_mem (by omega) hr_Icc) (zStarVec K)
      (zStarVec_mem (by omega))
    rw [vecBregman_zParam_eq_ofReal hW (by omega) hr_Icc,
      vecBregman_zParam_eq_ofReal hU (by omega) hr_Icc, ← ENNReal.ofReal_mul hl.le] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (vecBregmanReal_nonneg_of_mem_Icc hW.isBregmanGen (zParamVec_mem (by omega) hr_Icc)
        (zStarVec_mem (by omega)))
      (mul_nonneg hl.le (vecBregmanReal_nonneg_of_mem_Icc hU.isBregmanGen
        (zParamVec_mem (by omega) hr_Icc) (zStarVec_mem (by omega))))).mp h1
  have hdiff1 : ∀ r ∈ Ioo (0 : ℝ) 1,
      deriv W r - deriv W (1 - r) = l * (deriv U r - deriv U (1 - r)) := fun r hr ↦ by
    have hev : (fun t ↦ vecBregmanReal W (zParamVec K t) (zStarVec K)) =ᶠ[𝓝 r]
        fun t ↦ l * vecBregmanReal U (zParamVec K t) (zStarVec K) :=
      Eventually.mono (isOpen_Ioo.mem_nhds hr) fun t ht ↦ hzParam_eq t ht
    have hW1 := (hasDerivAt_vecBregmanReal_zParam hW (by omega : 2 ≤ K) hr).congr_of_eventuallyEq
      hev.symm
    have hU1 := (hasDerivAt_vecBregmanReal_zParam hU (by omega : 2 ≤ K) hr).const_mul l
    exact (hU1.unique hW1).symm
  have hsymm : ∀ r ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 2 W r - l * iteratedDeriv 2 U r =
        -(iteratedDeriv 2 W (1 - r) - l * iteratedDeriv 2 U (1 - r)) := fun r hr ↦ by
    have hev : (fun t ↦ deriv W t - deriv W (1 - t)) =ᶠ[𝓝 r]
        fun t ↦ l * (deriv U t - deriv U (1 - t)) :=
      Eventually.mono (isOpen_Ioo.mem_nhds hr) fun t ht ↦ hdiff1 t ht
    have h1r : 1 - r ∈ Ioo 0 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub 1
    have hdW_comp : HasDerivAt (fun t ↦ deriv W (1 - t)) (-iteratedDeriv 2 W (1 - r)) r := by
      simpa [Function.comp_def] using (hasDerivAt_deriv_Ioo_ne hW.2.2.1 h1r).comp r hd_sub
    have hdU_comp : HasDerivAt (fun t ↦ deriv U (1 - t)) (-iteratedDeriv 2 U (1 - r)) r := by
      simpa [Function.comp_def] using (hasDerivAt_deriv_Ioo_ne hU.2.2.1 h1r).comp r hd_sub
    have hW2 := (hasDerivAt_deriv_Ioo_ne hW.2.2.1 hr).fun_sub hdW_comp
    have hU2 := ((hasDerivAt_deriv_Ioo_ne hU.2.2.1 hr).fun_sub hdU_comp).const_mul l
    have heq := (hU2.unique (hW2.congr_of_eventuallyEq hev.symm)).symm
    linarith
  have hzTwo_eq : ∀ {r s : ℝ}, 0 < r → 0 < s → r + s < 1 →
      vecBregmanReal W (zParamVec K 1) (zTwoVec K r s) =
        l * vecBregmanReal U (zParamVec K 1) (zTwoVec K r s) := by
    intro r s hr hs hrs
    have hz1 := zParamVec_mem (by omega : 2 ≤ K) ⟨zero_le_one, le_rfl⟩
    have hz2 := zTwoVec_mem hK hr hs hrs
    have h1 := hD (zParamVec K 1) hz1 (zTwoVec K r s) hz2
    rw [vecBregman_zTwo_eq_ofReal hW hK hr hs hrs,
      vecBregman_zTwo_eq_ofReal hU hK hr hs hrs, ← ENNReal.ofReal_mul hl.le] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (vecBregmanReal_nonneg_of_mem_Icc hW.isBregmanGen hz1 hz2)
      (mul_nonneg hl.le (vecBregmanReal_nonneg_of_mem_Icc hU.isBregmanGen hz1 hz2))).mp h1
  have htwo_deriv : ∀ {r s : ℝ}, 0 < r → 0 < s → r + s < 1 →
      (r + s) * iteratedDeriv 2 W (1 - (r + s)) + r * iteratedDeriv 2 W r =
        l * ((r + s) * iteratedDeriv 2 U (1 - (r + s)) + r * iteratedDeriv 2 U r) := by
    intro r s hr hs hrs
    have hopen : IsOpen {t : ℝ | 0 < t ∧ t + s < 1} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt (continuous_id.add continuous_const) continuous_const)
    have hev : (fun t ↦ vecBregmanReal W (zParamVec K 1) (zTwoVec K t s)) =ᶠ[𝓝 r]
        fun t ↦ l * vecBregmanReal U (zParamVec K 1) (zTwoVec K t s) :=
      Eventually.mono (hopen.mem_nhds ⟨hr, hrs⟩) fun t ht ↦ hzTwo_eq ht.1 hs ht.2
    have hW2 := (hasDerivAt_vecBregmanReal_zTwo hW hK hr hs hrs).congr_of_eventuallyEq hev.symm
    have hU2 := (hasDerivAt_vecBregmanReal_zTwo hU hK hr hs hrs).const_mul l
    exact (hU2.unique hW2).symm
  have hhalf : iteratedDeriv 2 W (1 / 2) - l * iteratedDeriv 2 U (1 / 2) = 0 := by
    have h1 := hsymm (1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at h1; linarith
  have hlower : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      iteratedDeriv 2 W (1 / 2 - s) - l * iteratedDeriv 2 U (1 / 2 - s) = 0 := by
    intro s hs
    have h2 := htwo_deriv (by norm_num : (0 : ℝ) < 1 / 2) hs.1 (by linarith [hs.2])
    have hrel : (1 / 2 + s) *
        (iteratedDeriv 2 W (1 - (1 / 2 + s)) - l * iteratedDeriv 2 U (1 - (1 / 2 + s))) =
        -(1 / 2 * (iteratedDeriv 2 W (1 / 2) - l * iteratedDeriv 2 U (1 / 2))) := by linarith
    rw [hhalf, mul_zero, neg_zero, mul_eq_zero] at hrel
    rcases hrel with hzero | hdiff
    · linarith [hs.1]
    · rwa [show 1 - (1 / 2 + s) = 1 / 2 - s by ring] at hdiff
  intro r hr
  rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
  · have h0 := hlower (1 / 2 - r) ⟨by linarith, by linarith [hr.1]⟩
    rw [show 1 / 2 - (1 / 2 - r) = r by ring] at h0; linarith
  · linarith
  · have h0 := hlower (r - 1 / 2) ⟨by linarith, by linarith [hr.2]⟩
    rw [show 1 / 2 - (r - 1 / 2) = 1 - r by ring] at h0
    have h1 := hsymm r hr; linarith

/-- Four-way equivalence between `(C0)` affine equivalence on $(0, 1)$, `(C1)` derivative
affinity on $(0, 1)$, `(C2)` second-derivative proportionality on $(0, 1)$, and `(D)` vector
Bregman divergence proportionality on $\mathcal{P}_K \times \mathcal{P}_K$ for $K \ge 3$. -/
theorem tfae_affineGen_vecBregman {U W : ℝ → ℝ} (hU : IsC2PosGen U) (hW : IsC2PosGen W)
    {K : ℕ} (hK : 3 ≤ K) :
    List.TFAE
      [ ∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1),
        ∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1),
        ∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1),
        ∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
          vecBregman W z w = ENNReal.ofReal l * vecBregman U z w ] := by
  have h01 : (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) →
      (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) := by
    rintro ⟨l, hl, μ₀, μ₁, h⟩
    exact ⟨l, hl, μ₁, eqOn_deriv_affineGen_of_eqOn hU.2.2.1 l μ₀ μ₁ h⟩
  have h12 : (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) →
      (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) := by
    rintro ⟨l, hl, μ₁, h⟩
    exact ⟨l, hl, eqOn_iteratedDeriv_two_of_eqOn_deriv hU.2.2.1 l μ₁ h⟩
  have h21 : (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) →
      (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) := by
    rintro ⟨l, hl, h⟩
    obtain ⟨μ₁, hμ₁⟩ := exists_const_deriv_of_eqOn_iteratedDeriv_two hU.2.2.1 hW.2.2.1 l h
    exact ⟨l, hl, μ₁, hμ₁⟩
  have h10 : (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) →
      (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) := by
    rintro ⟨l, hl, μ₁, h⟩
    obtain ⟨μ₀, hμ₀⟩ := exists_const_affine_of_eqOn_deriv hU.2.2.1 hW.2.2.1 l μ₁ h
    exact ⟨l, hl, μ₀, μ₁, hμ₀⟩
  have h03 : (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) →
      (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) := by
    rintro ⟨l, hl, μ₀, μ₁, h⟩
    exact ⟨l, hl, vecBregman_affineGen_of_eqOn hU hW hl μ₀ μ₁ h⟩
  have h32 : (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) →
      (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) := by
    rintro ⟨l, hl, h⟩
    exact ⟨l, hl, eqOn_iteratedDeriv_two_of_vecBregman_eq_mul hU hW hK hl h⟩
  have h02 : (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) :=
    ⟨fun h ↦ h12 (h01 h), fun h ↦ h10 (h21 h)⟩
  have h23 : (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) ↔
      (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) :=
    ⟨fun h ↦ h03 (h02.mpr h), h32⟩
  refine List.tfae_of_forall (b :=
      ∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact h02
  · exact ⟨h12, h21⟩
  · exact Iff.rfl
  · exact h23.symm

/-- Pairwise equivalence between `(C0)` and `(C1)` for $C^2$ strictly convex generators. -/
theorem exists_affineGen_eqOn_iff_deriv {U W : ℝ → ℝ} (hU : IsC2PosGen U) (hW : IsC2PosGen W) :
    (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) :=
  (tfae_affineGen_vecBregman hU hW (by omega : 3 ≤ 3)).out 1 2

/-- Pairwise equivalence between `(C0)` and `(C2)` for $C^2$ strictly convex generators. -/
theorem exists_affineGen_eqOn_iff_iteratedDeriv_two {U W : ℝ → ℝ} (hU : IsC2PosGen U)
    (hW : IsC2PosGen W) :
    (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) :=
  (tfae_affineGen_vecBregman hU hW (by omega : 3 ≤ 3)).out 1 3

/-- Pairwise equivalence between `(C0)` and `(D)` for $C^2$ strictly convex generators and
$K \ge 3$. -/
theorem exists_affineGen_eqOn_iff_vecBregman {U W : ℝ → ℝ} (hU : IsC2PosGen U) (hW : IsC2PosGen W)
    {K : ℕ} (hK : 3 ≤ K) :
    (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) :=
  (tfae_affineGen_vecBregman hU hW hK).out 1 4

/-- Pairwise equivalence between `(C1)` and `(C2)` for $C^2$ strictly convex generators. -/
theorem exists_deriv_eqOn_iff_iteratedDeriv_two {U W : ℝ → ℝ} (hU : IsC2PosGen U)
    (hW : IsC2PosGen W) :
    (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) :=
  (tfae_affineGen_vecBregman hU hW (by omega : 3 ≤ 3)).out 2 3

/-- Pairwise equivalence between `(C1)` and `(D)` for $C^2$ strictly convex generators and
$K \ge 3$. -/
theorem exists_deriv_eqOn_iff_vecBregman {U W : ℝ → ℝ} (hU : IsC2PosGen U) (hW : IsC2PosGen W)
    {K : ℕ} (hK : 3 ≤ K) :
    (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) :=
  (tfae_affineGen_vecBregman hU hW hK).out 2 4

/-- Pairwise equivalence between `(C2)` and `(D)` for $C^2$ strictly convex generators and
$K \ge 3$. -/
theorem exists_iteratedDeriv_two_eqOn_iff_vecBregman {U W : ℝ → ℝ} (hU : IsC2PosGen U)
    (hW : IsC2PosGen W) {K : ℕ} (hK : 3 ≤ K) :
    (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) ↔
      (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) :=
  (tfae_affineGen_vecBregman hU hW hK).out 3 4

/-- Condition `(C2)` implies equality of concavity indices `(C)` on $(0, 1)$. -/
theorem eqOn_concavityIndex_of_eqOn_iteratedDeriv_two {U W : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (h : EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) :
    EqOn (concavityIndex U) (concavityIndex W) (Ioo 0 1) := by
  intro r hr
  have h1 : (fun h ↦ (((1 / iteratedDeriv 2 W (r + h) - 1 / iteratedDeriv 2 W r) / h : ℝ) :
        EReal)) =ᶠ[𝓝[>] 0]
      fun h ↦ ((l⁻¹ * ((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h) : ℝ) :
        EReal) :=
    Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hr.2)) fun x hx ↦ by
      have hrx : r + x ∈ Ioo 0 1 := ⟨by linarith [hr.1, hx.1], by linarith [hx.2]⟩
      dsimp only; rw [h hrx, h hr]; congr 1; field_simp [hl.ne']
  have hc_pos : (0 : EReal) < (l⁻¹ : ℝ) := EReal.coe_pos.mpr (inv_pos.mpr hl)
  have hmul :
      limsup (fun h ↦ ((l⁻¹ *
          ((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h) : ℝ) : EReal))
        (𝓝[>] 0) =
      (l⁻¹ : ℝ) *
        limsup (fun h ↦ (((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h : ℝ) :
          EReal)) (𝓝[>] 0) := by
    let e : EReal ≃o EReal :=
      { toFun := fun x ↦ (l⁻¹ : ℝ) * x
        invFun := fun x ↦ (l : ℝ) * x
        left_inv := fun x ↦ by
          induction x with
          | bot => dsimp only; rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hl),
              EReal.coe_mul_bot_of_pos hl]
          | top => dsimp only; rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hl),
              EReal.coe_mul_top_of_pos hl]
          | coe y => dsimp only; rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hl.ne']
        right_inv := fun x ↦ by
          induction x with
          | bot => dsimp only; rw [EReal.coe_mul_bot_of_pos hl,
              EReal.coe_mul_bot_of_pos (inv_pos.mpr hl)]
          | top => dsimp only; rw [EReal.coe_mul_top_of_pos hl,
              EReal.coe_mul_top_of_pos (inv_pos.mpr hl)]
          | coe y => dsimp only; rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hl.ne']
        map_rel_iff' := fun {a b} ↦ ⟨fun hab ↦ by
          have h' := mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hl.le)
          have hl1 : ∀ x : EReal, (l : EReal) * ((l⁻¹ : ℝ) * x) = x := fun x ↦ by
            induction x with
            | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hl), EReal.coe_mul_bot_of_pos hl]
            | top => rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hl), EReal.coe_mul_top_of_pos hl]
            | coe y => rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hl.ne']
          change (l : EReal) * ((l⁻¹ : ℝ) * a) ≤ (l : EReal) * ((l⁻¹ : ℝ) * b) at h'
          rwa [hl1 a, hl1 b] at h',
          fun hab ↦ mul_le_mul_of_nonneg_left hab hc_pos.le⟩ }
    simpa [e, EReal.coe_mul] using
      (e.limsup_apply
        (u := fun h ↦ (((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h : ℝ) :
          EReal))
        (f := 𝓝[>] 0)).symm
  rw [concavityIndex_def, concavityIndex_def, limsup_congr h1, hmul, h hr, ← mul_assoc,
    ← EReal.coe_mul, ← EReal.coe_mul]
  congr 1
  rw [← EReal.coe_mul, show r * (l * iteratedDeriv 2 U r) * l⁻¹ = r * iteratedDeriv 2 U r by
    field_simp [hl.ne']]

/-- For $C^3$ generators with strictly positive second derivative on $(0, 1)$, equality of
concavity indices $q_U = q_W$ on $(0, 1)$ is equivalent to second-derivative proportionality
`(C2)`. -/
theorem eqOn_concavityIndex_iff_iteratedDeriv_two {U W : ℝ → ℝ}
    (hU : ContDiffOn ℝ 3 U (Ioo 0 1)) (hW : ContDiffOn ℝ 3 W (Ioo 0 1))
    (hUpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r)
    (hWpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 W r) :
    EqOn (concavityIndex U) (concavityIndex W) (Ioo 0 1) ↔
      ∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1) := by
  refine ⟨fun hq ↦ ?_, fun ⟨l, hl, h⟩ ↦ eqOn_concavityIndex_of_eqOn_iteratedDeriv_two hl h⟩
  have hd_ratio : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x ↦ iteratedDeriv 2 W x / iteratedDeriv 2 U x) 0 r := fun r hr ↦ by
    have hq_r := hq hr
    rw [concavityIndex_of_contDiffOn_three hU hr (hUpos r hr),
      concavityIndex_of_contDiffOn_three hW hr (hWpos r hr), EReal.coe_eq_coe_iff] at hq_r
    have hdiv := (hasDerivAt_iteratedDeriv_Ioo_ne hW (by omega : 2 < 3) hr).fun_div
      (hasDerivAt_iteratedDeriv_Ioo_ne hU (by omega : 2 < 3) hr) (hUpos r hr).ne'
    have hnum : iteratedDeriv 3 W r * iteratedDeriv 2 U r -
        iteratedDeriv 2 W r * iteratedDeriv 3 U r = 0 := by
      have hr_ne : r ≠ 0 := hr.1.ne'
      have hU_ne : iteratedDeriv 2 U r ≠ 0 := (hUpos r hr).ne'
      have hW_ne : iteratedDeriv 2 W r ≠ 0 := (hWpos r hr).ne'
      field_simp at hq_r; linarith
    rwa [hnum, zero_div] at hdiv
  have hdiff : DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 W x / iteratedDeriv 2 U x) (Ioo 0 1) :=
    fun r hr ↦ (hd_ratio r hr).differentiableAt.differentiableWithinAt
  have hd0 : (Ioo (0 : ℝ) 1).EqOn (deriv fun x ↦ iteratedDeriv 2 W x / iteratedDeriv 2 U x) 0 :=
    fun r hr ↦ (hd_ratio r hr).deriv
  obtain ⟨l, hl⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
    hdiff hd0
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hl_pos : 0 < l := by
    rw [← hl _ hhalf]; exact div_pos (hWpos _ hhalf) (hUpos _ hhalf)
  refine ⟨l, hl_pos, fun r hr ↦ ?_⟩
  have hr_eq := hl r hr
  rwa [div_eq_iff (hUpos r hr).ne'] at hr_eq

/-! ### 3. Cost-Scaling Counterexample (Remark 4.3) -/

/-- Standing-assumption-compliant counterexample to the inverse-scaled cost-parameter trade-off
remark: for every regular Bregman generator $U$, on $I = J = 2$ with uniform marginals
$x = y = (1/2, 1/2)$ and cost matrix $C = I_2$, $\Pi^U(C, x, y, 1) \neq
\Pi^U(2 C, x, y, 2^{-1})$. -/
theorem regPlan_smul_cost_inv_ne {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let y : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    x ∈ probSimplex 2 ∧ y ∈ probSimplex 2 ∧ IsNontrivialTransport C x y ∧
      regPlan U C x y 1 ≠ regPlan U ((2 : ℝ) • C) x y (2⁻¹ * 1) := by
  dsimp only
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let y : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hx : x ∈ probSimplex 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [Fin.sum_univ_two, x]; norm_num⟩
  have hy : y ∈ probSimplex 2 :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [y], by simp [Fin.sum_univ_two, y]; norm_num⟩
  let P_anti : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1 / 2
  let P_diag : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 0
  have hP_anti : P_anti ∈ transportPlans x y := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P_anti], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [P_anti, x]
    · intro j; fin_cases j <;> simp [P_anti, y]
  have hP_diag : P_diag ∈ transportPlans x y := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P_diag], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [P_diag, x]
    · intro j; fin_cases j <;> simp [P_diag, y]
  have hcost_anti : transportCost C P_anti = 0 := by simp [transportCost_def, C, P_anti]
  have hcost_diag : transportCost C P_diag = 1 := by simp [transportCost_def, C, P_diag]
  have hnt : IsNontrivialTransport C x y := by
    intro heq
    have hopt : P_diag ∈ optimalPlans C x y := heq ▸ hP_diag
    have hle := isMinOn_iff.mp hopt.2 P_anti hP_anti
    linarith
  refine ⟨hx, hy, hnt, ?_⟩
  have hB := hU.isBregmanGen
  have hbot : unitDerivZero U = ⊥ := hU.unitDerivZero_eq_bot
  have hxy_val : ∀ i j : Fin 2, prodPlan x y i j = 1 / 4 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [prodPlan_apply, x, y] <;> norm_num
  have hinterior : ∀ {c ε : ℝ}, 0 < ε →
      0 < regPlan U (c • C) x y ε 0 0 ∧ regPlan U (c • C) x y ε 0 0 < 1 / 2 := by
    intro c ε hε
    have hint := (regPlan_mem_intrinsicInterior_iff_unitDerivZero_eq_bot hB).mpr hbot
      (c • C) x y ε hx hy hε
    have hmem := regPlan_mem_transportPlans hB (c • C) hx hy hε
    have hpos := (mem_intrinsicInterior_transportPlans_iff hx hy hmem).mp hint
    have h00 : 0 < regPlan U (c • C) x y ε 0 0 := hpos 0 0 (by rw [hxy_val]; norm_num)
    have hrow : regPlan U (c • C) x y ε 0 0 + regPlan U (c • C) x y ε 0 1 = 1 / 2 := by
      simpa [Fin.sum_univ_two, x] using hmem.2.1 0
    exact ⟨h00, by linarith [hpos 0 1 (by rw [hxy_val]; norm_num)]⟩
  have hparam_mem : ∀ q ∈ Ioo (0 : ℝ) (1 / 2),
      (Matrix.of fun i j : Fin 2 ↦ if i = j then q else 1 / 2 - q) ∈ transportPlans x y :=
    fun q hq ↦ ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> linarith [hq.1, hq.2],
      fun i ↦ by fin_cases i <;> simp [x], fun j ↦ by fin_cases j <;> simp [y]⟩
  have hobj_val : ∀ {c ε q : ℝ}, q ∈ Ioo (0 : ℝ) (1 / 2) →
      regObjective U (c • C) x y ε (Matrix.of fun i j : Fin 2 ↦ if i = j then q else 1 / 2 - q) =
        2 * c * q + 2 * ε * (U q + U (1 / 2 - q) - 2 * U (1 / 4) -
          (1 / 2 - 2 * (1 / 4)) * unitDeriv U (1 / 4)) := fun _ ↦ by
    simp only [regObjective_def, transportCost_def, planBregmanReal_def, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, C, Matrix.one_apply, Matrix.of_apply, hxy_val,
      scalarBregmanReal_def]
    norm_num; ring
  have hfoc : ∀ {c ε : ℝ}, 0 < ε →
      let q := regPlan U (c • C) x y ε 0 0
      2 * c + 2 * ε * (unitDeriv U q - unitDeriv U (1 / 2 - q)) = 0 := by
    intro c ε hε q
    have hq_mem : q ∈ Ioo (0 : ℝ) (1 / 2) := hinterior hε
    have hmin_plan := isMinOn_regPlan hB (c • C) hx hy hε
    let g : ℝ → ℝ := fun t ↦
      2 * c * t + 2 * ε * (U t + U (1 / 2 - t) - 2 * U (1 / 4) -
        (1 / 2 - 2 * (1 / 4)) * unitDeriv U (1 / 4))
    have hq_plan : regPlan U (c • C) x y ε =
        Matrix.of fun i j : Fin 2 ↦ if i = j then q else 1 / 2 - q := by
      have hmem := regPlan_mem_transportPlans hB (c • C) hx hy hε
      have hr0 := hmem.2.1 0; have hr1 := hmem.2.1 1; have hc0 := hmem.2.2 0
      simp only [Fin.sum_univ_two, x, y, Matrix.cons_val_zero, Matrix.cons_val_one]
        at hr0 hr1 hc0
      ext i j
      fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply] <;> simp <;> linarith
    have hmin_g : IsLocalMin g q := by
      rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
      refine ⟨Ioo 0 (1 / 2), isOpen_Ioo.mem_nhds hq_mem, fun t ht ↦ ?_⟩
      change g q ≤ g t
      dsimp only [g]
      rw [← hobj_val hq_mem, ← hobj_val ht, ← hq_plan]
      exact isMinOn_iff.mp hmin_plan _ (hparam_mem t ht)
    have hq_Ioo : q ∈ Ioo (0 : ℝ) 1 := ⟨hq_mem.1, hq_mem.2.trans (by norm_num)⟩
    have hsub_Ioo : 1 / 2 - q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq_mem.2], by linarith [hq_mem.1]⟩
    have hdg : HasDerivAt g (2 * c + 2 * ε * (deriv U q - deriv U (1 / 2 - q))) q := by
      have hd1 := hasDerivAt_self_Ioo_ne hU.2.2.1 hq_Ioo
      have hd2 : HasDerivAt (fun t : ℝ ↦ U (1 / 2 - t)) (-deriv U (1 / 2 - q)) q := by
        simpa [Function.comp_def] using (hasDerivAt_self_Ioo_ne hU.2.2.1 hsub_Ioo).comp q
          (by simpa using (hasDerivAt_id q).const_sub (1 / 2 : ℝ) :
            HasDerivAt (fun t : ℝ ↦ 1 / 2 - t) (-1) q)
      have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * c * t) (2 * c) q := by
        simpa using (hasDerivAt_id q).const_mul (2 * c)
      have hd_all := hd_lin.fun_add (((hd1.fun_add hd2).sub_const
        (2 * U (1 / 4) + (1 / 2 - 2 * (1 / 4)) * unitDeriv U (1 / 4))).const_mul (2 * ε))
      rw [← sub_eq_add_neg] at hd_all
      exact hd_all.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp only [g]; ring)
    have heq0 := hmin_g.hasDerivAt_eq_zero hdg
    rwa [← unitDeriv_eq_deriv_of_mem_Ioo hq_Ioo, ← unitDeriv_eq_deriv_of_mem_Ioo hsub_Ioo] at heq0
  intro heq
  have h1 := hfoc (c := 1) (ε := 1) zero_lt_one
  have h2 := hfoc (c := 2) (ε := 2⁻¹ * 1) (by norm_num)
  rw [one_smul] at h1
  change 2 * 1 + 2 * 1 * (unitDeriv U (regPlan U C x y 1 0 0) -
      unitDeriv U (1 / 2 - regPlan U C x y 1 0 0)) = 0 at h1
  change 2 * 2 + 2 * (2⁻¹ * 1) * (unitDeriv U (regPlan U ((2 : ℝ) • C) x y (2⁻¹ * 1) 0 0) -
      unitDeriv U (1 / 2 - regPlan U ((2 : ℝ) • C) x y (2⁻¹ * 1) 0 0)) = 0 at h2
  rw [heq] at h1
  linarith

end Papers.arxiv_2309_11666
