module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, "Normed spaces using
   intrinsically Lipschitz sections and Extension Theorem for the intrinsically H\"older
   sections", arXiv:2301.01735 (v1), https://arxiv.org/abs/2301.01735. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01735.IntrinsicHolder
public import TauCeti.Topology.MetricSpace.Length
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.Order.Compact

/-!
# Level-Set Extensions of Intrinsically Lipschitz Sections

This module formalizes Section 4 ("Level sets and extensions") of Daniela Di Donato, *Normed
spaces using intrinsically Lipschitz sections and Extension Theorem for the intrinsically
H\"older sections* (`arXiv:2301.01735v1`), verified under standard Lean axioms.

## Main declarations

* `lipschitzWith_of_finite_closed_cover_isGeodesicSpace`: gluing a continuous real-valued map
  that is `K`-Lipschitz on each piece of a finite closed cover of a geodesic space into a
  globally `K`-Lipschitz map.
* `fiberStepMap`: three-branch piecewise linear step map used to build each coordinate extension
  along a level set, together with branch evaluations (`fiberStepMap_of_abs_le`,
  `fiberStepMap_of_gt`, `fiberStepMap_of_lt`), uniform upper bound
  (`fiberStepMap_le_three_mul_abs`), three-term minimum representation, continuity, fiberwise
  lower-slope bound, and global Lipschitz bound on geodesic spaces.
* `continuous_rho_comp_section`: automatic global continuity of `x ↦ ρ(x₀, ψ₀(π x))` derived from
  `IsOpenQuotientMap π`, `IsIntrinsicLipschitzSection π k ψ₀`, and strip `k`-Lipschitzness.
* `dist_le_of_zero_set`, `isIntrinsicLipschitzSection_of_zero_set`, and
  `isIntrinsicLipschitzSection_of_zero_set_restrict`: direct proofs under standard Lean axioms
  that the zero set `f ⁻¹' {0}` of a Lipschitz map that is antilipschitz on the fibers of `π` is
  an intrinsically Lipschitz graph.
* `exists_extension_levelSet_codimOne`, `exists_extension_levelSet_pi`,
  `exists_extension_levelSet_general`, and `exists_extension_levelSet_euclidean_prod`:
  codimension-`1` and general codimension-`s` level-set extension theorems achieving the exact
  constant `K = 2 * k * (L * k + 2)` in codimension `1` and on `Fin s → ℝ` (and `Real.sqrt s * K`
  on `EuclideanSpace ℝ (Fin s)`), without auxiliary continuity or nonemptiness hypotheses.
* `witness_codimOne_extension`, `witness_codimTwo_extension`, and
  `witness_codimTwo_pi_extension`: joint non-vacuity witnesses on `ℝ × ℝ`,
  `ℝ × EuclideanSpace ℝ (Fin 2)`, and `(ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ)`.

## Source correspondence

* Theorem 4.1(i) (`arXiv:2301.01735v1`, `Normed.tex`, lines 588, 595–597, citing `[DDLD21]`):
  `dist_le_of_zero_set`, `isIntrinsicLipschitzSection_of_zero_set`, and
  `isIntrinsicLipschitzSection_of_zero_set_restrict`.
* Theorem 4.1(ii), Step 1 (`arXiv:2301.01735v1`, `Normed.tex`, lines 607–645, eq. (11)):
  `lipschitzWith_of_finite_closed_cover_isGeodesicSpace`, `fiberStepMap`,
  `continuous_rho_comp_section`, and `exists_extension_levelSet_codimOne`.
* Theorem 4.1(ii), Step 2 (`arXiv:2301.01735v1`, `Normed.tex`, lines 575–589, 646–647):
  `exists_extension_levelSet_pi`, `exists_extension_levelSet_general`, and
  `exists_extension_levelSet_euclidean_prod`.

## Statement adjustments

* **Step-map slope parameter vs. exact existential constant (`arXiv:2301.01735v1`, `Normed.tex`,
  lines 585, 618, 638)**: In eq. (11) (`\label{int}`), the proof sets $\alpha := kL + 1$ in the
  unscaled supremum $f(x) = \sup_{x_0} f_{x_0}(x)$ and claims global Lipschitz constant
  $K = 2k(Lk + 2)$. Because $\rho$ is $k$-bi-Lipschitz equivalent to $d$, one has
  $d(x_0, \phi_{\tau_0}(\pi(\bar x_0))) \le k\,\delta_{\tau_0}(\bar x_0)$, introducing a second
  factor of $k$ in $|\tau(\bar x_0) - \tau(x_0)| \le k^2 L\,\delta_{\tau_0}(\bar x_0)$;
  `erratum_missing_k_factor_counterexample` in `LevelSetErrata.lean` refutes the unscaled proof
  ansatz $\sup_{x_0} f_{x_0}$ at $\alpha = kL + 1$ (where $f_{x_0}(\bar x_0) = 13 / 3 > 0$).
  Setting $\alpha := k^2 L + 1$ yields an unscaled extension with constant $K_0 = 2k(L k^2 + 2)$,
  and rescaling by $c := (Lk + 2) / (Lk^2 + 2) \in (0, 1]$ recovers the exact existential
  constant $K = 2k(Lk + 2)$ (with $(K, K)$-bi-Lipschitzness on fibers since $k / c \le K$; in
  $\ell^\infty$ coordinates `Fin s → ℝ` this gives the dimension-free constant $K$, while in
  $\ell^2$ coordinates `EuclideanSpace ℝ (Fin s)` it gives $\sqrt{s}\,K$).
* **Weak vs. strict inequality and empty base domain (`arXiv:2301.01735v1`, `Normed.tex`,
  lines 584, 639–643)**: When $\delta_{\tau_0}(\bar x_0) = 0$ (which occurs for $x_0 = \bar x_0$),
  the strict inequality $< \alpha\delta_{\tau_0}(\bar x_0)$ becomes $0 \le 0$, giving
  $f_{x_0}(\bar x_0) \le 0$ rather than $< 0$; this still suffices for
  $\sup_{x_0 \in \phi(Y')} f_{x_0}(\bar x_0) = 0$, while the degenerate case $Y' = \emptyset$ is
  handled directly via $c\,\tau$ without requiring nonemptiness of $Y'$.
* **Shifted strip domain, automatic continuity, and higher-codimension reference sections
  (`arXiv:2301.01735v1`, `Normed.tex`, lines 581–582, 610–616, 625)**: The Lipschitz hypothesis
  on $\delta_{i, x_0}$ applies on the shifted strip
  $\{|\tau_i(x) - \tau_i(x_0)| \le 2\alpha\delta_{i, x_0}(x)\}$ matching the branch threshold in
  eq. (11) (`\label{int}`). Global continuity of $\delta_{i, x_0}$ on $X$ is derived
  automatically from `IsOpenQuotientMap π` and intrinsic $k$-Lipschitzness of the reference
  sections (`continuous_rho_comp_section`), and for $s \ge 2$ the fiber-constant coordinate
  reference sections are defined on the full base of $\pi$.
-/

public section

namespace Papers.arxiv_2301_01735

open Set
open scoped NNReal

section GeodesicGluing

private theorem abs_sub_le_of_finite_closed_cover_Icc
    {m : ℕ} {C : Fin m → Set ℝ} (hclosed : ∀ i, IsClosed (C i))
    (hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ i, C i)
    {M : ℝ} {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc 0 1))
    (hlip : ∀ i, ∀ s ∈ C i ∩ Set.Icc 0 1, ∀ t ∈ C i ∩ Set.Icc 0 1,
      |h s - h t| ≤ M * |s - t|) :
    |h 1 - h 0| ≤ M := by
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | |h t - h 0| ≤ M * t}
  have h0S : (0 : ℝ) ∈ S := ⟨Set.left_mem_Icc.2 zero_le_one, by simp⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S := by
    let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ |h t - h 0| - M * t
    have hf_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ |h t - h 0| - M * t) := by
      have hh : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ h t) :=
        continuousOn_iff_continuous_domRestrict.mp hcont
      exact ((hh.sub continuous_const).abs).sub (continuous_const.mul continuous_subtype_val)
    have hS0_closed : IsClosed {t : Set.Icc (0 : ℝ) 1 | f t ≤ 0} :=
      isClosed_Iic.preimage hf_cont
    have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hS0_compact : IsCompact {t : Set.Icc (0 : ℝ) 1 | f t ≤ 0} := hS0_closed.isCompact
    have hS_eq : S = Subtype.val '' {t : Set.Icc (0 : ℝ) 1 | f t ≤ 0} := by
      ext t
      simp only [S, f, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      constructor
      · intro ⟨ht, hle⟩
        exact ⟨ht, sub_nonpos.mpr hle⟩
      · intro ⟨ht, hle⟩
        exact ⟨ht, sub_nonpos.mp hle⟩
    rw [hS_eq]
    exact (hS0_compact.image continuous_subtype_val).isClosed
  let t₀ : ℝ := sSup S
  have ht₀S : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ht₀S.1
  have ht₀_bd : |h t₀ - h 0| ≤ M * t₀ := ht₀S.2
  have ht₀_eq : t₀ = 1 := by
    refine le_antisymm ht₀_Icc.2 (le_of_not_gt fun ht₀_lt ↦ ?_)
    let u : ℕ → ℝ := fun n ↦ t₀ + (1 - t₀) / ((n : ℝ) + 2)
    have hu_gt : ∀ n : ℕ, t₀ < u n := fun n ↦ by
      have hpos : 0 < (1 - t₀) / ((n : ℝ) + 2) := by
        apply div_pos (sub_pos.mpr ht₀_lt)
        positivity
      dsimp [u]
      linarith
    have hu_le : ∀ n : ℕ, u n ≤ 1 := fun n ↦ by
      have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hdiv : (1 - t₀) / ((n : ℝ) + 2) ≤ 1 - t₀ :=
        div_le_self (sub_nonneg.mpr ht₀_Icc.2) hden
      dsimp [u]
      linarith
    have hu_Icc : ∀ n : ℕ, u n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
      ⟨ht₀_Icc.1.trans (hu_gt n).le, hu_le n⟩
    have hcov : ∀ n : ℕ, ∃ i : Fin m, u n ∈ C i := fun n ↦
      Set.mem_iUnion.1 (hcover (hu_Icc n))
    choose c hc using hcov
    obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber c
    have hi' : (c ⁻¹' {i}).Infinite := Set.infinite_coe_iff.mp hi
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds t₀) := by
      have hadd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 - t₀) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hadd
      simpa [u] using tendsto_const_nhds.add hdiv
    have hfreq : ∃ᶠ n in Filter.atTop, u n ∈ C i := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn_mem, hn_gt⟩ := hi'.exists_gt N
      have hcn : c n = i := hn_mem
      exact ⟨n, hn_gt.le, hcn ▸ hc n⟩
    have ht₀_Ci : t₀ ∈ C i := (hclosed i).mem_of_frequently_of_tendsto hfreq hu_tendsto
    obtain ⟨n₀, hn₀⟩ := hi'.nonempty
    have hcn₀ : c n₀ = i := hn₀
    have hun₀_Ci : u n₀ ∈ C i := hcn₀ ▸ hc n₀
    have hstep := hlip i (u n₀) ⟨hun₀_Ci, hu_Icc n₀⟩ t₀ ⟨ht₀_Ci, ht₀_Icc⟩
    have habs_u : |u n₀ - t₀| = u n₀ - t₀ := abs_of_pos (sub_pos.mpr (hu_gt n₀))
    rw [habs_u] at hstep
    have hu_S : u n₀ ∈ S := by
      refine ⟨hu_Icc n₀, ?_⟩
      calc
        |h (u n₀) - h 0| ≤ |h (u n₀) - h t₀| + |h t₀ - h 0| := abs_sub_le _ _ _
        _ ≤ M * (u n₀ - t₀) + M * t₀ := add_le_add hstep ht₀_bd
        _ = M * u n₀ := by ring
    exact (hu_gt n₀).not_ge (le_csSup hS_bdd hu_S)
  simpa [ht₀_eq] using ht₀_bd

/-- If a continuous real-valued map on a geodesic space is `K`-Lipschitz on every piece of a
finite closed cover, then it is globally `K`-Lipschitz. -/
theorem lipschitzWith_of_finite_closed_cover_isGeodesicSpace
    {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    {m : ℕ} {F : Fin m → Set X} (hclosed : ∀ i, IsClosed (F i))
    (hcover : (⋃ i, F i) = Set.univ)
    {K : ℝ≥0} {g : X → ℝ} (hcont : Continuous g)
    (hlip : ∀ i, LipschitzOnWith K g (F i)) :
    LipschitzWith K g := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  let C : Fin m → Set ℝ := fun i ↦ γ ⁻¹' (F i) ∩ Set.Icc 0 1
  have hC_closed : ∀ i, IsClosed (C i) := by
    intro i
    let γ₀ : Set.Icc (0 : ℝ) 1 → X := (Set.Icc (0 : ℝ) 1).domRestrict γ
    have hγ₀_cont : Continuous γ₀ := continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn
    have hpre_closed : IsClosed (γ₀ ⁻¹' F i) := (hclosed i).preimage hγ₀_cont
    have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hpre_compact : IsCompact (γ₀ ⁻¹' F i) := hpre_closed.isCompact
    have hC_eq : C i = Subtype.val '' (γ₀ ⁻¹' F i) := by
      ext t
      simp only [C, γ₀, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      constructor
      · intro ⟨hγt, ht⟩
        exact ⟨ht, hγt⟩
      · intro ⟨ht, hγt⟩
        exact ⟨hγt, ht⟩
    rw [hC_eq]
    exact (hpre_compact.image continuous_subtype_val).isClosed
  have hC_cover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ i, C i := by
    intro t ht
    have hmem : γ t ∈ ⋃ i, F i := by
      rw [hcover]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
    exact Set.mem_iUnion.2 ⟨i, hi, ht⟩
  have hcomp_cont : ContinuousOn (g ∘ γ) (Set.Icc 0 1) := hcont.comp_continuousOn hγ.continuousOn
  have hcomp_lip : ∀ i, ∀ s ∈ C i ∩ Set.Icc 0 1, ∀ t ∈ C i ∩ Set.Icc 0 1,
      |(g ∘ γ) s - (g ∘ γ) t| ≤ ((K : ℝ) * dist x y) * |s - t| := by
    intro i s hs t ht
    have hdist_g := (hlip i).dist_le_mul (γ s) hs.1.1 (γ t) ht.1.1
    rw [Real.dist_eq] at hdist_g
    rw [Function.comp_apply, Function.comp_apply]
    calc
      |g (γ s) - g (γ t)| ≤ (K : ℝ) * dist (γ s) (γ t) := hdist_g
      _ = (K : ℝ) * (|s - t| * dist x y) := by rw [hγ.dist_eq s hs.2 t ht.2]
      _ = (K : ℝ) * dist x y * |s - t| := by ring
  have h10 := abs_sub_le_of_finite_closed_cover_Icc hC_closed hC_cover hcomp_cont hcomp_lip
  rw [Function.comp_apply, Function.comp_apply, hγ.source, hγ.target] at h10
  rwa [dist_comm, Real.dist_eq]

/-- Three-branch piecewise linear step map used to extend level sets. -/
noncomputable def fiberStepMap (α τ₀ δ τx : ℝ) : ℝ :=
  if |τx - τ₀| ≤ 2 * α * δ then
    2 * (τx - τ₀ - α * δ)
  else if 2 * α * δ < τx - τ₀ then
    τx - τ₀
  else
    3 * (τx - τ₀)

/-- Definitional equality for `fiberStepMap`. -/
theorem fiberStepMap_def :
    fiberStepMap = fun α τ₀ δ τx ↦
      if |τx - τ₀| ≤ 2 * α * δ then
        2 * (τx - τ₀ - α * δ)
      else if 2 * α * δ < τx - τ₀ then
        τx - τ₀
      else
        3 * (τx - τ₀) := by rfl

/-- Evaluation formula for `fiberStepMap`. -/
@[simp, grind =]
theorem fiberStepMap_apply (α τ₀ δ τx : ℝ) :
    fiberStepMap α τ₀ δ τx =
      if |τx - τ₀| ≤ 2 * α * δ then
        2 * (τx - τ₀ - α * δ)
      else if 2 * α * δ < τx - τ₀ then
        τx - τ₀
      else
        3 * (τx - τ₀) := by rfl

/-- Middle strip branch evaluation of `fiberStepMap`. -/
theorem fiberStepMap_of_abs_le {α τ₀ δ τx : ℝ} (h : |τx - τ₀| ≤ 2 * α * δ) :
    fiberStepMap α τ₀ δ τx = 2 * (τx - τ₀ - α * δ) := by
  rw [fiberStepMap_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Upper branch evaluation of `fiberStepMap`. -/
theorem fiberStepMap_of_gt {α τ₀ δ τx : ℝ} (h : 2 * α * δ < τx - τ₀) :
    fiberStepMap α τ₀ δ τx = τx - τ₀ := by
  have hnot : ¬ |τx - τ₀| ≤ 2 * α * δ := not_le.mpr (by linarith [le_abs_self (τx - τ₀)])
  rw [fiberStepMap_apply, ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hnot),
    ite_eq_left_iff.mpr (fun h2 ↦ absurd h h2)]

/-- Lower branch evaluation of `fiberStepMap`. -/
theorem fiberStepMap_of_lt {α τ₀ δ τx : ℝ} (hδ : 0 ≤ α * δ) (h : τx - τ₀ < -(2 * α * δ)) :
    fiberStepMap α τ₀ δ τx = 3 * (τx - τ₀) := by
  have h1 : ¬ |τx - τ₀| ≤ 2 * α * δ :=
    not_le.mpr ((by linarith : 2 * α * δ < -(τx - τ₀)).trans_le (neg_le_abs _))
  rw [fiberStepMap_apply, ite_eq_right_iff.mpr (fun ha ↦ absurd ha h1),
    ite_eq_right_iff.mpr (fun hb ↦ absurd hb (not_lt.mpr (by linarith)))]

/-- Uniform upper bound `fiberStepMap α τ₀ δ τx ≤ 3 * |τx - τ₀|` for `0 ≤ α` and `0 ≤ δ`. -/
theorem fiberStepMap_le_three_mul_abs {α τ₀ δ τx : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    fiberStepMap α τ₀ δ τx ≤ 3 * |τx - τ₀| := by
  rw [fiberStepMap_apply]
  have hmul := mul_nonneg hα hδ
  have hle := le_abs_self (τx - τ₀)
  have habs := abs_nonneg (τx - τ₀)
  split_ifs <;> linarith

/-- At `δ = 0` and `τx = τ₀`, `fiberStepMap` vanishes. -/
theorem fiberStepMap_self (α τ₀ : ℝ) : fiberStepMap α τ₀ 0 τ₀ = 0 := by
  simp [fiberStepMap_apply]

/-- When `0 ≤ α` and `0 ≤ δ`, `fiberStepMap` equals the minimum of three affine expressions. -/
theorem fiberStepMap_eq_min (α τ₀ δ τx : ℝ) (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    fiberStepMap α τ₀ δ τx =
      min (τx - τ₀) (min (2 * (τx - τ₀ - α * δ)) (3 * (τx - τ₀))) := by
  have hc : 0 ≤ 2 * α * δ := by positivity
  rw [fiberStepMap_apply]
  split_ifs with h1 h2
  · rw [abs_le] at h1
    have hm1 : 2 * (τx - τ₀ - α * δ) ≤ τx - τ₀ := by linarith
    have hm2 : 2 * (τx - τ₀ - α * δ) ≤ 3 * (τx - τ₀) := by linarith
    rw [min_eq_left hm2, min_eq_right hm1]
  · have hm1 : τx - τ₀ ≤ 2 * (τx - τ₀ - α * δ) := by linarith
    have hm2 : τx - τ₀ ≤ 3 * (τx - τ₀) := by linarith
    exact (min_eq_left (le_min hm1 hm2)).symm
  · have hlt : τx - τ₀ < -(2 * α * δ) := by
      by_contra hge
      push Not at hge
      have hnot : ¬ (2 * α * δ < τx - τ₀) := h2
      push Not at hnot
      exact h1 (abs_le.2 ⟨hge, hnot⟩)
    have hm1 : 3 * (τx - τ₀) ≤ 2 * (τx - τ₀ - α * δ) := by linarith
    have hm2 : 3 * (τx - τ₀) ≤ τx - τ₀ := by linarith
    rw [min_eq_right hm1, min_eq_right hm2]

/-- Continuity of `x ↦ fiberStepMap α τ₀ (δ x) (τ x)` when `0 ≤ α`, `0 ≤ δ x`, and both `τ` and
`δ` are continuous. -/
theorem continuous_fiberStepMap {X : Type*} [TopologicalSpace X] {α τ₀ : ℝ}
    {δ τ : X → ℝ} (hα : 0 ≤ α) (hδ_nonneg : ∀ x, 0 ≤ δ x)
    (hδ_cont : Continuous δ) (hτ_cont : Continuous τ) :
    Continuous (fun x ↦ fiberStepMap α τ₀ (δ x) (τ x)) := by
  have heq : (fun x ↦ fiberStepMap α τ₀ (δ x) (τ x)) =
      fun x ↦ min (τ x - τ₀) (min (2 * (τ x - τ₀ - α * δ x)) (3 * (τ x - τ₀))) := by
    ext x
    exact fiberStepMap_eq_min α τ₀ (δ x) (τ x) hα (hδ_nonneg x)
  rw [heq]
  fun_prop

/-- On fixed nonnegative `δ`, `fiberStepMap` increases with slope at least `1`. -/
theorem sub_le_fiberStepMap_sub {α τ₀ δ τ₁ τ₂ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hτ : τ₂ ≤ τ₁) :
    τ₁ - τ₂ ≤ fiberStepMap α τ₀ δ τ₁ - fiberStepMap α τ₀ δ τ₂ := by
  rw [fiberStepMap_eq_min α τ₀ δ τ₁ hα hδ, fiberStepMap_eq_min α τ₀ δ τ₂ hα hδ]
  have hle :
      (τ₁ - τ₂) + min (τ₂ - τ₀) (min (2 * (τ₂ - τ₀ - α * δ)) (3 * (τ₂ - τ₀))) ≤
        min (τ₁ - τ₀) (min (2 * (τ₁ - τ₀ - α * δ)) (3 * (τ₁ - τ₀))) := by
    refine le_min ?_ (le_min ?_ ?_)
    · have h := min_le_left (τ₂ - τ₀) (min (2 * (τ₂ - τ₀ - α * δ)) (3 * (τ₂ - τ₀)))
      linarith
    · have h := (min_le_right (τ₂ - τ₀) _).trans
        (min_le_left (2 * (τ₂ - τ₀ - α * δ)) (3 * (τ₂ - τ₀)))
      linarith
    · have h := (min_le_right (τ₂ - τ₀) _).trans
        (min_le_right (2 * (τ₂ - τ₀ - α * δ)) (3 * (τ₂ - τ₀)))
      linarith
  linarith

/-- On fixed nonnegative `δ`, `fiberStepMap` is `3`-Lipschitz in its final argument. -/
theorem abs_fiberStepMap_sub_le {α τ₀ δ τ₁ τ₂ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    |fiberStepMap α τ₀ δ τ₁ - fiberStepMap α τ₀ δ τ₂| ≤ 3 * |τ₁ - τ₂| := by
  have hhalf : ∀ a b : ℝ, a ≤ b →
      fiberStepMap α τ₀ δ b - fiberStepMap α τ₀ δ a ≤ 3 * (b - a) := by
    intro a b hab
    rw [fiberStepMap_eq_min α τ₀ δ a hα hδ, fiberStepMap_eq_min α τ₀ δ b hα hδ]
    rcases min_choice (a - τ₀) (min (2 * (a - τ₀ - α * δ)) (3 * (a - τ₀))) with ha1 | ha2
    · rw [ha1]
      have hb := min_le_left (b - τ₀) (min (2 * (b - τ₀ - α * δ)) (3 * (b - τ₀)))
      linarith
    · rw [ha2]
      rcases min_choice (2 * (a - τ₀ - α * δ)) (3 * (a - τ₀)) with ha21 | ha22
      · rw [ha21]
        have hb := (min_le_right (b - τ₀) _).trans
          (min_le_left (2 * (b - τ₀ - α * δ)) (3 * (b - τ₀)))
        linarith
      · rw [ha22]
        have hb := (min_le_right (b - τ₀) _).trans
          (min_le_right (2 * (b - τ₀ - α * δ)) (3 * (b - τ₀)))
        linarith
  rcases le_total τ₁ τ₂ with h12 | h21
  · have hlow := sub_le_fiberStepMap_sub (α := α) (τ₀ := τ₀) hα hδ h12
    have hhi := hhalf τ₁ τ₂ h12
    rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]
    rw [abs_le]
    constructor <;> linarith
  · have hlow := sub_le_fiberStepMap_sub (α := α) (τ₀ := τ₀) hα hδ h21
    have hhi := hhalf τ₂ τ₁ h21
    rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    rw [abs_le]
    constructor <;> linarith

/-- Global Lipschitz bound for `x ↦ fiberStepMap α τ₀ (δ x) (τ x)` on a geodesic space. -/
theorem lipschitzWith_fiberStepMap
    {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    {α τ₀ k : ℝ} (hα : 0 ≤ α) (hk : 0 ≤ k)
    {τ δ : X → ℝ} (hτ_lip : LipschitzWith k.toNNReal τ)
    (hδ_nonneg : ∀ x, 0 ≤ δ x) (hδ_cont : Continuous δ)
    (hδ_lip : LipschitzOnWith k.toNNReal δ {x | |τ x - τ₀| ≤ 2 * α * δ x}) :
    LipschitzWith (max (3 * k) (2 * k + 2 * α * k)).toNNReal
      (fun x ↦ fiberStepMap α τ₀ (δ x) (τ x)) := by
  let F : Fin 3 → Set X := fun i ↦ match i with
    | 0 => {x | |τ x - τ₀| ≤ 2 * α * δ x}
    | 1 => {x | 2 * α * δ x ≤ τ x - τ₀}
    | 2 => {x | τ x - τ₀ ≤ -(2 * α * δ x)}
  have hτ_cont : Continuous τ := hτ_lip.continuous
  have hF_closed : ∀ i, IsClosed (F i) := by
    intro i
    fin_cases i
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have hF_cover : (⋃ i, F i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h0 : |τ x - τ₀| ≤ 2 * α * δ x
    · exact ⟨0, h0⟩
    · have hgt : 2 * α * δ x < |τ x - τ₀| := lt_of_not_ge h0
      rcases le_total 0 (τ x - τ₀) with hpos | hneg
      · refine ⟨1, ?_⟩
        dsimp [F]
        rw [abs_of_nonneg hpos] at hgt
        exact hgt.le
      · refine ⟨2, ?_⟩
        dsimp [F]
        rw [abs_of_nonpos hneg] at hgt
        linarith
  have hg_cont : Continuous (fun x ↦ fiberStepMap α τ₀ (δ x) (τ x)) :=
    continuous_fiberStepMap hα hδ_nonneg hδ_cont hτ_cont
  let K : ℝ≥0 := (max (3 * k) (2 * k + 2 * α * k)).toNNReal
  have hK_nonneg : 0 ≤ max (3 * k) (2 * k + 2 * α * k) := by positivity
  have hK_coe : (K : ℝ) = max (3 * k) (2 * k + 2 * α * k) := Real.coe_toNNReal _ hK_nonneg
  have hg_lip : ∀ i, LipschitzOnWith K (fun x ↦ fiberStepMap α τ₀ (δ x) (τ x)) (F i) := by
    intro i
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, hK_coe]
    fin_cases i
    · have hx' : |τ x - τ₀| ≤ 2 * α * δ x := hx
      have hy' : |τ y - τ₀| ≤ 2 * α * δ y := hy
      have hfx : fiberStepMap α τ₀ (δ x) (τ x) = 2 * (τ x - τ₀ - α * δ x) := by
        rw [fiberStepMap_apply]
        exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx'))
      have hfy : fiberStepMap α τ₀ (δ y) (τ y) = 2 * (τ y - τ₀ - α * δ y) := by
        rw [fiberStepMap_apply]
        exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy'))
      rw [hfx, hfy]
      have hτd : |τ x - τ y| ≤ k * dist x y := by
        simpa [Real.dist_eq, Real.coe_toNNReal k hk] using hτ_lip.dist_le_mul x y
      have hδd : |δ x - δ y| ≤ k * dist x y := by
        simpa [Real.dist_eq, Real.coe_toNNReal k hk] using hδ_lip.dist_le_mul x hx y hy
      have hdiff : 2 * (τ x - τ₀ - α * δ x) - 2 * (τ y - τ₀ - α * δ y) =
          2 * (τ x - τ y) - 2 * α * (δ x - δ y) := by ring
      have h2α : 0 ≤ 2 * α := by linarith
      rw [hdiff]
      calc
        |2 * (τ x - τ y) - 2 * α * (δ x - δ y)|
            ≤ |2 * (τ x - τ y)| + |2 * α * (δ x - δ y)| := abs_sub _ _
        _ = 2 * |τ x - τ y| + (2 * α) * |δ x - δ y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg h2α]
        _ ≤ 2 * (k * dist x y) + (2 * α) * (k * dist x y) := by gcongr
        _ = (2 * k + 2 * α * k) * dist x y := by ring
        _ ≤ max (3 * k) (2 * k + 2 * α * k) * dist x y :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · have hbranch : ∀ z ∈ F 1, fiberStepMap α τ₀ (δ z) (τ z) = τ z - τ₀ := by
        intro z hz
        have hz' : 2 * α * δ z ≤ τ z - τ₀ := hz
        have hδz : 0 ≤ 2 * α * δ z := mul_nonneg (by linarith) (hδ_nonneg z)
        rw [fiberStepMap_apply]
        split_ifs with h1 h2
        · have habs : τ z - τ₀ ≤ 2 * α * δ z := (abs_le.mp h1).2
          have heq : τ z - τ₀ = 2 * α * δ z := le_antisymm habs hz'
          linarith
        · rfl
        · have hle : τ z - τ₀ = 2 * α * δ z := le_antisymm (not_lt.mp h2) hz'
          exfalso
          apply h1
          rw [abs_of_nonneg (hδz.trans hz'), hle]
      rw [hbranch x hx, hbranch y hy]
      have hτd : |τ x - τ y| ≤ k * dist x y := by
        simpa [Real.dist_eq, Real.coe_toNNReal k hk] using hτ_lip.dist_le_mul x y
      have hsub : (τ x - τ₀) - (τ y - τ₀) = τ x - τ y := by ring
      rw [hsub]
      calc
        |τ x - τ y| ≤ k * dist x y := hτd
        _ ≤ (3 * k) * dist x y := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ ≤ max (3 * k) (2 * k + 2 * α * k) * dist x y :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · have hbranch : ∀ z ∈ F 2, fiberStepMap α τ₀ (δ z) (τ z) = 3 * (τ z - τ₀) := by
        intro z hz
        have hz' : τ z - τ₀ ≤ -(2 * α * δ z) := hz
        have hδz : 0 ≤ 2 * α * δ z := mul_nonneg (by linarith) (hδ_nonneg z)
        rw [fiberStepMap_apply]
        split_ifs with h1 h2
        · have habs : -(2 * α * δ z) ≤ τ z - τ₀ := (abs_le.mp h1).1
          have heq : τ z - τ₀ = -(2 * α * δ z) := le_antisymm hz' habs
          linarith
        · linarith
        · rfl
      rw [hbranch x hx, hbranch y hy]
      have hτd : |τ x - τ y| ≤ k * dist x y := by
        simpa [Real.dist_eq, Real.coe_toNNReal k hk] using hτ_lip.dist_le_mul x y
      have hsub : 3 * (τ x - τ₀) - 3 * (τ y - τ₀) = 3 * (τ x - τ y) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      calc
        3 * |τ x - τ y| ≤ 3 * (k * dist x y) := by gcongr
        _ = (3 * k) * dist x y := by ring
        _ ≤ max (3 * k) (2 * k + 2 * α * k) * dist x y :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  exact lipschitzWith_of_finite_closed_cover_isGeodesicSpace hF_closed hF_cover hg_cont hg_lip

end GeodesicGluing

section ZeroSetGraphTheorem

/-- Zero-set graph distance bound: if `f : X → E` is `Kf`-Lipschitz and `K_fib`-antilipschitz on
every fiber of `π : X → Y`, then its zero set `f ⁻¹' {0}` satisfies the intrinsic
`(1 + Kf * K_fib)`-Lipschitz graph inequality. -/
theorem dist_le_of_zero_set
    {X Y E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E] [Zero E]
    {π : X → Y} {f : X → E} {Kf K_fib : ℝ≥0}
    (hf_lip : LipschitzWith Kf f)
    (hf_anti : ∀ y, AntilipschitzOnWith K_fib f (π ⁻¹' {y}))
    {x₁ x₂ : X} (hx₁ : x₁ ∈ f ⁻¹' {0}) (hx₂ : x₂ ∈ f ⁻¹' {0}) :
    dist x₁ x₂ ≤ (1 + (Kf : ℝ) * K_fib) * Metric.infDist x₁ (π ⁻¹' {π x₂}) := by
  have hx₁0 : f x₁ = 0 := hx₁
  have hx₂0 : f x₂ = 0 := hx₂
  have hC_pos : 0 < 1 + (Kf : ℝ) * K_fib := by positivity
  have hpt : ∀ p ∈ π ⁻¹' {π x₂},
      dist x₁ x₂ / (1 + (Kf : ℝ) * K_fib) ≤ dist x₁ p := by
    intro p hp
    rw [div_le_iff₀ hC_pos]
    have hpx₂ : dist p x₂ ≤ (K_fib : ℝ) * dist (f p) (f x₂) :=
      (hf_anti (π x₂)).le_mul_dist hp (Set.mem_preimage.mpr rfl)
    have hfp : dist (f p) (f x₁) ≤ (Kf : ℝ) * dist p x₁ := hf_lip.dist_le_mul p x₁
    rw [hx₂0, ← hx₁0] at hpx₂
    rw [dist_comm p x₁] at hfp
    have htri : dist x₁ x₂ ≤ dist x₁ p + dist p x₂ := dist_triangle x₁ p x₂
    have hmul : (K_fib : ℝ) * dist (f p) (f x₁) ≤ (K_fib : ℝ) * ((Kf : ℝ) * dist x₁ p) :=
      mul_le_mul_of_nonneg_left hfp K_fib.coe_nonneg
    nlinarith
  have hne : (π ⁻¹' {π x₂}).Nonempty := ⟨x₂, Set.mem_preimage.mpr rfl⟩
  have hinf : dist x₁ x₂ / (1 + (Kf : ℝ) * K_fib) ≤ Metric.infDist x₁ (π ⁻¹' {π x₂}) :=
    (Metric.le_infDist hne).mpr hpt
  rw [div_le_iff₀ hC_pos] at hinf
  linarith [hinf]

/-- Zero-set graph theorem for global sections: if `f : X → E` is `Kf`-Lipschitz and
`K_fib`-antilipschitz on every fiber of `π : X → Y`, then any section `φ : Y → X` of `π` whose
image lies in `f ⁻¹' {0}` is intrinsically `(1 + Kf * K_fib)`-Lipschitz. -/
theorem isIntrinsicLipschitzSection_of_zero_set
    {X Y E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E] [Zero E]
    {π : X → Y} {f : X → E} {Kf K_fib : ℝ≥0}
    (hf_lip : LipschitzWith Kf f)
    (hf_anti : ∀ y, AntilipschitzOnWith K_fib f (π ⁻¹' {y}))
    {φ : Y → X} (hsec : IsSection π φ) (hzero : ∀ y, f (φ y) = 0) :
    IsIntrinsicLipschitzSection π (1 + (Kf : ℝ) * K_fib) φ := by
  refine (isIntrinsicLipschitzSection_iff _ _ _).2 ⟨hsec, fun y₁ y₂ ↦ ?_⟩
  have h := dist_le_of_zero_set hf_lip hf_anti (x₁ := φ y₁) (x₂ := φ y₂) (hzero y₁) (hzero y₂)
  simpa only [hsec.apply y₂] using h

/-- Zero-set graph theorem for partial sections: if `f : X → E` is `Kf`-Lipschitz and
`K_fib`-antilipschitz on every fiber of `π : X → Y`, then for any `Z' : Set Y`, a partial section
`φ : Z' → π ⁻¹' Z'` of `Z'.restrictPreimage π` whose image lies in `f ⁻¹' {0}` is intrinsically
`(1 + Kf * K_fib)`-Lipschitz. -/
theorem isIntrinsicLipschitzSection_of_zero_set_restrict
    {X Y E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E] [Zero E]
    {π : X → Y} {f : X → E} {Kf K_fib : ℝ≥0}
    (hf_lip : LipschitzWith Kf f)
    (hf_anti : ∀ y, AntilipschitzOnWith K_fib f (π ⁻¹' {y}))
    (Z' : Set Y) {φ : Z' → π ⁻¹' Z'}
    (hsec : IsSection (Z'.restrictPreimage π) φ) (hzero : ∀ y : Z', f (φ y).1 = 0) :
    IsIntrinsicLipschitzSection (Z'.restrictPreimage π) (1 + (Kf : ℝ) * K_fib) φ := by
  let π' : π ⁻¹' Z' → Z' := Z'.restrictPreimage π
  let f' : π ⁻¹' Z' → E := fun x ↦ f x.1
  have hf'_lip : LipschitzWith Kf f' :=
    LipschitzWith.of_dist_le_mul fun x y ↦ hf_lip.dist_le_mul x.1 y.1
  have hf'_anti : ∀ y : Z', AntilipschitzOnWith K_fib f' (π' ⁻¹' {y}) := by
    intro y
    refine AntilipschitzOnWith.of_le_mul_dist fun x₁ hx₁ x₂ hx₂ ↦ ?_
    have hx₁' : x₁.1 ∈ π ⁻¹' {y.1} := by
      have h1 : π' x₁ = y := hx₁
      exact congrArg Subtype.val h1
    have hx₂' : x₂.1 ∈ π ⁻¹' {y.1} := by
      have h2 : π' x₂ = y := hx₂
      exact congrArg Subtype.val h2
    exact (hf_anti y.1).le_mul_dist hx₁' hx₂'
  exact isIntrinsicLipschitzSection_of_zero_set hf'_lip hf'_anti hsec hzero

end ZeroSetGraphTheorem

section LevelSetExtensions

/-- If `π : X → Z` is an open quotient map and `ψ₀ : Z → X` is an intrinsically `k`-Lipschitz
section along which `σ` takes the constant value `σ x₀`, then `δ(x) = ρ(x₀, ψ₀ (π x))` is
globally continuous whenever `ρ` is nonnegative and `δ` is `k`-Lipschitz on the strip
`{x | |σ x - σ x₀| ≤ 2 * α * δ(x)}` for `0 ≤ k` and `0 ≤ α`. -/
theorem continuous_rho_comp_section
    {X Z : Type*} [PseudoMetricSpace X] [TopologicalSpace Z]
    {π : X → Z} (hπ : IsOpenQuotientMap π)
    {σ : X → ℝ} {ρ : X × X → ℝ} {k α : ℝ} (hk : 0 ≤ k) (hα : 0 ≤ α)
    (hρ_nonneg : ∀ x x', 0 ≤ ρ (x, x'))
    {ψ₀ : Z → X} (hψ_lip : IsIntrinsicLipschitzSection π k ψ₀)
    {x₀ : X} (hσ_ψ : ∀ z : Z, σ (ψ₀ z) = σ x₀)
    (hδ_lip : LipschitzOnWith k.toNNReal (fun x ↦ ρ (x₀, ψ₀ (π x)))
      {x | |σ x - σ x₀| ≤ 2 * α * ρ (x₀, ψ₀ (π x))}) :
    Continuous (fun x ↦ ρ (x₀, ψ₀ (π x))) := by
  let δ : X → ℝ := fun x ↦ ρ (x₀, ψ₀ (π x))
  let g : X → X := fun x ↦ ψ₀ (π x)
  have hg_cont : Continuous g := (hψ_lip.continuous hπ hk).comp hπ.continuous
  have hmem : ∀ x : X, g x ∈ {z | |σ z - σ x₀| ≤ 2 * α * δ z} := fun x ↦ by
    change |σ (ψ₀ (π x)) - σ x₀| ≤ 2 * α * ρ (x₀, ψ₀ (π (ψ₀ (π x))))
    rw [hσ_ψ (π x), sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hα) (hρ_nonneg _ _)
  have hcomp : Continuous (fun x ↦ δ (g x)) := hδ_lip.continuousOn.comp_continuous hg_cont hmem
  have heq : (fun x ↦ δ (g x)) = δ := by
    ext x
    change ρ (x₀, ψ₀ (π (ψ₀ (π x)))) = ρ (x₀, ψ₀ (π x))
    rw [hψ_lip.isSection.apply (π x)]
  rwa [heq] at hcomp

private theorem infDist_restrictPreimage_le
    {X Z : Type*} [PseudoMetricSpace X] {π : X → Z} {Z' : Set Z}
    {φ : Z' → π ⁻¹' Z'} (hsec : IsSection (Z'.restrictPreimage π) φ) (z₁ z₂ : Z') :
    Metric.infDist (φ z₁) ((Z'.restrictPreimage π) ⁻¹' {z₂}) ≤
      Metric.infDist (φ z₁).1 (π ⁻¹' {z₂.1}) := by
  have hne : (π ⁻¹' {z₂.1}).Nonempty :=
    ⟨(φ z₂).1, congrArg Subtype.val (hsec.apply z₂)⟩
  refine (Metric.le_infDist hne).mpr fun p hp ↦ ?_
  have hp_eq : π p = z₂.1 := hp
  have hpZ' : p ∈ π ⁻¹' Z' := by
    rw [Set.mem_preimage, hp_eq]
    exact z₂.2
  have hmem : (⟨p, hpZ'⟩ : π ⁻¹' Z') ∈ (Z'.restrictPreimage π) ⁻¹' {z₂} := Subtype.ext hp_eq
  exact Metric.infDist_le_dist_of_mem hmem

private theorem div_scale_le_const {k L : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L) :
    k * ((L * k + 2) / (L * k ^ 2 + 2))⁻¹ ≤ 2 * k * (L * k + 2) := by
  have hk_nonneg : 0 ≤ k := by linarith
  have hden : 0 < L * k + 2 := by positivity
  rw [inv_div, ← mul_div_assoc, div_le_iff₀ hden]
  have hpoly : L * k ^ 2 + 2 ≤ 2 * (L * k + 2) ^ 2 := by
    have h1 : 0 ≤ L * k ^ 2 * (2 * L - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hpoly hk_nonneg
  linarith

private theorem exists_real_extension_step
    {X Z : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] [TopologicalSpace Z]
    {π : X → Z} (hπ : IsOpenQuotientMap π)
    {σ : X → ℝ} {ρ : X × X → ℝ}
    {k L : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hσ_lip : LipschitzWith k.toNNReal σ)
    (hρ_bilip : ∀ x x', k⁻¹ * dist x x' ≤ ρ (x, x') ∧ ρ (x, x') ≤ k * dist x x')
    {ψ : X → Z → X}
    (hψ_lip : ∀ x₀, IsIntrinsicLipschitzSection π k (ψ x₀))
    (hψ_self : ∀ x₀, ψ x₀ (π x₀) = x₀)
    (hψ_σ : ∀ x₀ z, σ (ψ x₀ z) = σ x₀)
    (hδ_lip : ∀ x₀, LipschitzOnWith k.toNNReal (fun x ↦ ρ (x₀, ψ x₀ (π x)))
      {x | |σ x - σ x₀| ≤ 2 * (k ^ 2 * L + 1) * ρ (x₀, ψ x₀ (π x))})
    {Z' : Set Z} {φ : Z' → π ⁻¹' Z'}
    (hφ : IsIntrinsicLipschitzSection (Z'.restrictPreimage π) L φ) :
    ∃ f : X → ℝ,
      LipschitzWith (2 * k * (L * k + 2)).toNNReal f ∧
      (∀ z : Z, ∀ x₁ ∈ π ⁻¹' {z}, ∀ x₂ ∈ π ⁻¹' {z},
        ((L * k + 2) / (L * k ^ 2 + 2)) * |σ x₁ - σ x₂| ≤ |f x₁ - f x₂|) ∧
      (∀ z : Z', f (φ z).1 = 0) := by
  have hk_pos : 0 < k := by linarith
  let α : ℝ := k ^ 2 * L + 1
  let K₀ : ℝ := 2 * k * (L * k ^ 2 + 2)
  let K : ℝ := 2 * k * (L * k + 2)
  let c : ℝ := (L * k + 2) / (L * k ^ 2 + 2)
  have hα_pos : 0 < α := by positivity
  have hK₀_pos : 0 < K₀ := by positivity
  have hK_pos : 0 < K := by positivity
  have hc_pos : 0 < c := by positivity
  have hunscaled : ∃ f₀ : X → ℝ,
      LipschitzWith K₀.toNNReal f₀ ∧
      (∀ z : Z, ∀ x₁ ∈ π ⁻¹' {z}, ∀ x₂ ∈ π ⁻¹' {z}, |σ x₁ - σ x₂| ≤ |f₀ x₁ - f₀ x₂|) ∧
      (∀ z : Z', f₀ (φ z).1 = 0) := by
    by_cases hZ' : Z'.Nonempty
    · have hK₀_max : max (3 * k) (2 * k + 2 * α * k) = K₀ := by
        have h1 : 2 * k + 2 * α * k = K₀ := by dsimp [α, K₀]; ring
        have h2 : 3 * k ≤ K₀ := by dsimp [K₀]; nlinarith [sq_nonneg (k - 1)]
        rw [h1, max_eq_right h2]
      let δ : X → X → ℝ := fun x₀ x ↦ ρ (x₀, ψ x₀ (π x))
      let g : X → X → ℝ := fun x₀ x ↦ fiberStepMap α (σ x₀) (δ x₀ x) (σ x)
      have hρ_nonneg : ∀ x x', 0 ≤ ρ (x, x') := fun x x' ↦
        (mul_nonneg (inv_nonneg.mpr hk_pos.le) dist_nonneg).trans (hρ_bilip x x').1
      have hδ_nonneg : ∀ x₀ x, 0 ≤ δ x₀ x := fun x₀ x ↦ hρ_nonneg _ _
      have hδ_cont : ∀ x₀, Continuous (δ x₀) := fun x₀ ↦
        continuous_rho_comp_section hπ hk_pos.le hα_pos.le hρ_nonneg (hψ_lip x₀) (hψ_σ x₀)
          (hδ_lip x₀)
      have hg_lip : ∀ x₀, LipschitzWith K₀.toNNReal (g x₀) := fun x₀ ↦ by
        have h := lipschitzWith_fiberStepMap hα_pos.le hk_pos.le hσ_lip
          (hδ_nonneg x₀) (hδ_cont x₀) (hδ_lip x₀)
        simpa only [hK₀_max] using h
      have hg_self : ∀ x₀, g x₀ x₀ = 0 := fun x₀ ↦ by
        have hδ0 : δ x₀ x₀ = 0 := by
          have h1 : δ x₀ x₀ ≤ k * dist x₀ (ψ x₀ (π x₀)) := (hρ_bilip _ _).2
          rw [hψ_self x₀, dist_self, mul_zero] at h1
          exact le_antisymm h1 (hδ_nonneg x₀ x₀)
        simp only [g, hδ0, fiberStepMap_self]
      have hφ_sec : ∀ z : Z', π (φ z).1 = z.1 := fun z ↦
        congrArg Subtype.val (hφ.isSection.apply z)
      have hφ_lip : ∀ z₁ z₂ : Z',
          dist (φ z₁).1 (φ z₂).1 ≤ L * Metric.infDist (φ z₁).1 (π ⁻¹' {z₂.1}) := fun z₁ z₂ ↦
        (hφ.dist_le z₁ z₂).trans
          (mul_le_mul_of_nonneg_left
            (infDist_restrictPreimage_le hφ.isSection z₁ z₂) (by linarith))
      have hg_nonpos_on : ∀ y₁ y₂ : Z', g (φ y₁).1 (φ y₂).1 ≤ 0 := by
        intro y₁ y₂
        let x₀ : X := (φ y₁).1
        let x₁ : X := (φ y₂).1
        let w : X := ψ x₀ (π x₁)
        have hw_mem : w ∈ π ⁻¹' {y₂.1} := by
          change π (ψ x₀ (π x₁)) = y₂.1
          rw [(hψ_lip x₀).isSection.apply (π x₁), hφ_sec y₂]
        have hinf_le_x0 : Metric.infDist x₀ (π ⁻¹' {y₂.1}) ≤ dist x₀ w :=
          Metric.infDist_le_dist_of_mem hw_mem
        have hdist_x0_x1 : dist x₀ x₁ ≤ L * dist x₀ w :=
          (hφ_lip y₁ y₂).trans (mul_le_mul_of_nonneg_left hinf_le_x0 (by linarith))
        have hσ_diff : |σ x₁ - σ x₀| ≤ k * dist x₁ x₀ := by
          simpa [Real.dist_eq, Real.coe_toNNReal k hk_pos.le] using hσ_lip.dist_le_mul x₁ x₀
        have hdist_le_ρ : dist x₀ w ≤ k * δ x₀ x₁ := by
          have h1 := (hρ_bilip x₀ w).1
          have h2 := mul_le_mul_of_nonneg_left h1 hk_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at h2
        have hσ_le : |σ x₁ - σ x₀| ≤ (k ^ 2 * L) * δ x₀ x₁ := by
          calc
            |σ x₁ - σ x₀| ≤ k * dist x₀ x₁ := by simpa [dist_comm] using hσ_diff
            _ ≤ k * (L * dist x₀ w) := mul_le_mul_of_nonneg_left hdist_x0_x1 hk_pos.le
            _ ≤ k * (L * (k * δ x₀ x₁)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hdist_le_ρ (by linarith)) hk_pos.le
            _ = (k ^ 2 * L) * δ x₀ x₁ := by ring
        have hσ_bound : |σ x₁ - σ x₀| ≤ 2 * α * δ x₀ x₁ :=
          hσ_le.trans (by dsimp [α]; nlinarith [hδ_nonneg x₀ x₁, sq_nonneg k])
        change fiberStepMap α (σ x₀) (δ x₀ x₁) (σ x₁) ≤ 0
        rw [fiberStepMap_of_abs_le hσ_bound]
        have h1 : σ x₁ - σ x₀ ≤ |σ x₁ - σ x₀| := le_abs_self _
        have h2 : |σ x₁ - σ x₀| ≤ α * δ x₀ x₁ :=
          hσ_le.trans (by dsimp [α]; nlinarith [hδ_nonneg x₀ x₁])
        linarith
      let f₀ : X → ℝ := fun x ↦ sSup (Set.range fun y : Z' ↦ g (φ y).1 x)
      obtain ⟨y₀, hy₀⟩ := hZ'
      have hrange_ne : ∀ x : X, (Set.range fun y : Z' ↦ g (φ y).1 x).Nonempty := fun x ↦
        ⟨g (φ ⟨y₀, hy₀⟩).1 x, ⟨⟨y₀, hy₀⟩, rfl⟩⟩
      have hrange_bdd : ∀ x : X, BddAbove (Set.range fun y : Z' ↦ g (φ y).1 x) := by
        intro x
        refine ⟨K₀ * dist x (φ ⟨y₀, hy₀⟩).1, ?_⟩
        rintro _ ⟨y, rfl⟩
        have h1 : g (φ y).1 x - g (φ y).1 (φ ⟨y₀, hy₀⟩).1 ≤ K₀ * dist x (φ ⟨y₀, hy₀⟩).1 := by
          have hd := (hg_lip (φ y).1).dist_le_mul x (φ ⟨y₀, hy₀⟩).1
          rw [Real.dist_eq, Real.coe_toNNReal K₀ hK₀_pos.le] at hd
          exact (le_abs_self _).trans hd
        linarith [hg_nonpos_on y ⟨y₀, hy₀⟩]
      refine ⟨f₀, ?_, ?_, ?_⟩
      · refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
        rw [Real.dist_eq, Real.coe_toNNReal K₀ hK₀_pos.le, abs_le]
        have hstep : ∀ a b : X, f₀ a - f₀ b ≤ K₀ * dist a b := by
          intro a b
          have hle : f₀ a ≤ f₀ b + K₀ * dist a b := by
            refine csSup_le (hrange_ne a) ?_
            rintro _ ⟨y, rfl⟩
            have hgy : g (φ y).1 a ≤ g (φ y).1 b + K₀ * dist a b := by
              have hd := (hg_lip (φ y).1).dist_le_mul a b
              rw [Real.dist_eq, Real.coe_toNNReal K₀ hK₀_pos.le] at hd
              linarith [(le_abs_self (g (φ y).1 a - g (φ y).1 b)).trans hd]
            have hfb : g (φ y).1 b ≤ f₀ b := le_csSup (hrange_bdd b) ⟨y, rfl⟩
            linarith
          linarith
        refine ⟨?_, hstep x₁ x₂⟩
        have h2 := hstep x₂ x₁
        rw [dist_comm] at h2
        linarith
      · intro z x₁ hx₁ x₂ hx₂
        have hπ_eq : π x₁ = π x₂ := (hx₁ : π x₁ = z).trans (hx₂ : π x₂ = z).symm
        have hδ_eq : ∀ (a b w : X), π a = π b → δ w a = δ w b := fun a b w hπab ↦ by
          dsimp [δ]; rw [hπab]
        have hslope : ∀ a b : X, π a = π b → σ b ≤ σ a → σ a - σ b ≤ f₀ a - f₀ b := by
          intro a b hπab hσba
          have hle : f₀ b ≤ f₀ a - (σ a - σ b) := by
            refine csSup_le (hrange_ne b) ?_
            rintro _ ⟨y', rfl⟩
            have h1 : σ a - σ b ≤ g (φ y').1 a - g (φ y').1 b := by
              dsimp [g]
              rw [hδ_eq a b (φ y').1 hπab]
              exact sub_le_fiberStepMap_sub hα_pos.le (hδ_nonneg (φ y').1 b) hσba
            have hfa : g (φ y').1 a ≤ f₀ a := le_csSup (hrange_bdd a) ⟨y', rfl⟩
            linarith
          linarith
        rcases le_total (σ x₁) (σ x₂) with h12 | h21
        · have h1 := hslope x₂ x₁ hπ_eq.symm h12
          rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub, abs_sub_comm]
          exact h1.trans (le_abs_self _)
        · have h1 := hslope x₁ x₂ hπ_eq h21
          rw [abs_of_nonneg (sub_nonneg.mpr h21)]
          exact h1.trans (le_abs_self _)
      · intro y
        refine le_antisymm ?_ ?_
        · refine csSup_le (hrange_ne (φ y).1) ?_
          rintro _ ⟨y', rfl⟩
          exact hg_nonpos_on y' y
        · rw [← hg_self (φ y).1]
          exact le_csSup (hrange_bdd (φ y).1) ⟨y, rfl⟩
    · refine ⟨σ, hσ_lip.weaken (Real.toNNReal_le_toNNReal ?_),
        fun _ _ _ _ _ ↦ le_rfl, fun z ↦ False.elim (hZ' ⟨z.1, z.2⟩)⟩
      dsimp [K₀]
      nlinarith [sq_nonneg (k - 1)]
  obtain ⟨f₀, hf₀_lip, hf₀_lower, hf₀_zero⟩ := hunscaled
  have hcK₀ : c * K₀ = K := by
    have hden : L * k ^ 2 + 2 ≠ 0 := by positivity
    dsimp [c, K₀, K]
    field_simp
  refine ⟨fun x ↦ c * f₀ x, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal K hK_pos.le, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    have hd : |f₀ x₁ - f₀ x₂| ≤ K₀ * dist x₁ x₂ := by
      simpa only [Real.dist_eq, Real.coe_toNNReal K₀ hK₀_pos.le] using hf₀_lip.dist_le_mul x₁ x₂
    calc
      c * |f₀ x₁ - f₀ x₂| ≤ c * (K₀ * dist x₁ x₂) := mul_le_mul_of_nonneg_left hd hc_pos.le
      _ = (c * K₀) * dist x₁ x₂ := by ring
      _ = K * dist x₁ x₂ := by rw [hcK₀]
  · intro z x₁ hx₁ x₂ hx₂
    rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left (hf₀_lower z x₁ hx₁ x₂ hx₂) hc_pos.le
  · intro z
    dsimp only
    rw [hf₀_zero z, mul_zero]

/-- Codimension-`1` level-set extension theorem: every partially defined intrinsically
`L`-Lipschitz section `φ : Y' → π ⁻¹' Y'` of an open quotient map `π : X → Y` on a geodesic
space `X` extends to the zero set of a globally `K`-Lipschitz map `f : X → ℝ` with
`K = 2 * k * (L * k + 2)` that is `(K, K)`-bi-Lipschitz on every fiber of `π` and whose zero set
`f ⁻¹' {0}` is an intrinsically `(1 + K ^ 2)`-Lipschitz graph. -/
theorem exists_extension_levelSet_codimOne
    {X Y : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π)
    {τ : X → ℝ} {ρ : X × X → ℝ}
    {k L : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hτ_lip : LipschitzWith k.toNNReal τ)
    (hτ_fib : ∀ y, BiLipschitzOnWith k.toNNReal k.toNNReal τ (π ⁻¹' {y}))
    (hρ_bilip : ∀ x x', k⁻¹ * dist x x' ≤ ρ (x, x') ∧ ρ (x, x') ≤ k * dist x x')
    {ψ₀ : ℝ → Y → X}
    (hψ_lip : ∀ t₀, IsIntrinsicLipschitzSection π k (ψ₀ t₀))
    (hψ_range : ∀ t₀, τ ⁻¹' {t₀} = Set.range (ψ₀ t₀))
    (hδ_lip : ∀ x₀, LipschitzOnWith k.toNNReal (fun x ↦ ρ (x₀, ψ₀ (τ x₀) (π x)))
      {x | |τ x - τ x₀| ≤ 2 * (k ^ 2 * L + 1) * ρ (x₀, ψ₀ (τ x₀) (π x))})
    {Y' : Set Y} {φ : Y' → π ⁻¹' Y'}
    (hφ : IsIntrinsicLipschitzSection (Y'.restrictPreimage π) L φ) :
    let K : ℝ := 2 * k * (L * k + 2)
    ∃ f : X → ℝ,
      LipschitzWith K.toNNReal f ∧
      (∀ y, BiLipschitzOnWith K.toNNReal K.toNNReal f (π ⁻¹' {y})) ∧
      Set.range (Subtype.val ∘ φ) ⊆ f ⁻¹' {0} ∧
      ∀ x₁ ∈ f ⁻¹' {0}, ∀ x₂ ∈ f ⁻¹' {0},
        dist x₁ x₂ ≤ (1 + K ^ 2) * Metric.infDist x₁ (π ⁻¹' {π x₂}) := by
  intro K
  have hk_pos : 0 < k := by linarith
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let c : ℝ := (L * k + 2) / (L * k ^ 2 + 2)
  have hc_pos : 0 < c := by positivity
  have hψ_self : ∀ x₀, ψ₀ (τ x₀) (π x₀) = x₀ := by
    intro x₀
    have hmem : x₀ ∈ τ ⁻¹' {τ x₀} := rfl
    rw [hψ_range (τ x₀)] at hmem
    obtain ⟨y, hy⟩ := hmem
    have hy_eq : y = π x₀ := by rw [← hy, (hψ_lip (τ x₀)).isSection.apply y]
    rwa [hy_eq] at hy
  have hψ_τ : ∀ x₀ y, τ (ψ₀ (τ x₀) y) = τ x₀ := fun x₀ y ↦ by
    have hmem : ψ₀ (τ x₀) y ∈ Set.range (ψ₀ (τ x₀)) := ⟨y, rfl⟩
    rw [← hψ_range (τ x₀)] at hmem
    exact hmem
  obtain ⟨f, hf_lip, hf_lower, hf_zero⟩ := exists_real_extension_step hπ hk hL hτ_lip hρ_bilip
    (fun x₀ ↦ hψ_lip (τ x₀)) hψ_self hψ_τ hδ_lip hφ
  have hf_fib : ∀ y, BiLipschitzOnWith K.toNNReal K.toNNReal f (π ⁻¹' {y}) := by
    intro y
    refine (biLipschitzOnWith_iff_dist).2 fun x₁ hx₁ x₂ hx₂ ↦ ⟨?_, hf_lip.dist_le_mul x₁ x₂⟩
    have hτ_anti := (hτ_fib y).antilipschitzOnWith.le_mul_dist hx₁ hx₂
    rw [Real.dist_eq, Real.coe_toNNReal k hk_pos.le] at hτ_anti
    rw [Real.dist_eq, Real.coe_toNNReal K hK_pos.le]
    have hlow := hf_lower y x₁ hx₁ x₂ hx₂
    have hτ_le : |τ x₁ - τ x₂| ≤ c⁻¹ * |f x₁ - f x₂| := by
      have hm := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc_pos.le)
      rwa [inv_mul_cancel_left₀ hc_pos.ne'] at hm
    calc
      dist x₁ x₂ ≤ k * |τ x₁ - τ x₂| := hτ_anti
      _ ≤ k * (c⁻¹ * |f x₁ - f x₂|) := mul_le_mul_of_nonneg_left hτ_le hk_pos.le
      _ = (k * c⁻¹) * |f x₁ - f x₂| := by ring
      _ ≤ K * |f x₁ - f x₂| :=
          mul_le_mul_of_nonneg_right (div_scale_le_const hk hL) (abs_nonneg _)
  have hsub : Set.range (Subtype.val ∘ φ) ⊆ f ⁻¹' {0} := by
    rintro _ ⟨y, rfl⟩
    exact hf_zero y
  refine ⟨f, hf_lip, hf_fib, hsub, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hzero := dist_le_of_zero_set hf_lip (fun y ↦ (hf_fib y).antilipschitzOnWith) hx₁ hx₂
  rw [Real.coe_toNNReal K hK_pos.le, ← sq] at hzero
  exact hzero

/-- General codimension-`s` level-set extension theorem in `ℓ^∞` coordinates (`Fin s → ℝ`) over a
product base `Y × (Fin s → ℝ)`: every partially defined intrinsically `L`-Lipschitz section `φ`
over `Y' ×ˢ Set.univ` extends to the zero set of a globally `K`-Lipschitz map
`f : X → (Fin s → ℝ)` with exact dimension-free constant `K = 2 * k * (L * k + 2)` that is
`(K, K)`-bi-Lipschitz on every fiber of `π` and whose zero set `f ⁻¹' {0}` is an intrinsically
`(1 + K ^ 2)`-Lipschitz graph. -/
theorem exists_extension_levelSet_pi
    {X Y : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] [TopologicalSpace Y]
    {s : ℕ} {π : X → Y × (Fin s → ℝ)} (hπ : IsOpenQuotientMap π)
    {τ : X → (Fin s → ℝ)} {ρ : X × X → ℝ}
    {k L : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hτ_lip : LipschitzWith k.toNNReal τ)
    (hτ_fib : ∀ z, BiLipschitzOnWith k.toNNReal k.toNNReal τ (π ⁻¹' {z}))
    (hρ_bilip : ∀ x x', k⁻¹ * dist x x' ≤ ρ (x, x') ∧ ρ (x, x') ≤ k * dist x x')
    {ψ : Fin s → X → (Y × (Fin s → ℝ)) → X}
    (hψ_lip : ∀ i x₀, IsIntrinsicLipschitzSection π k (ψ i x₀))
    (hψ_self : ∀ i x₀, ψ i x₀ (π x₀) = x₀)
    (hψ_coord : ∀ i x₀ z, τ (ψ i x₀ z) i = τ x₀ i)
    (hδ_lip : ∀ i x₀, LipschitzOnWith k.toNNReal (fun x ↦ ρ (x₀, ψ i x₀ (π x)))
      {x | |τ x i - τ x₀ i| ≤ 2 * (k ^ 2 * L + 1) * ρ (x₀, ψ i x₀ (π x))})
    {Y' : Set Y}
    {φ : (Y' ×ˢ (Set.univ : Set (Fin s → ℝ))) → π ⁻¹' (Y' ×ˢ (Set.univ : Set (Fin s → ℝ)))}
    (hφ : IsIntrinsicLipschitzSection
      ((Y' ×ˢ (Set.univ : Set (Fin s → ℝ))).restrictPreimage π) L φ) :
    let K : ℝ := 2 * k * (L * k + 2)
    ∃ f : X → (Fin s → ℝ),
      LipschitzWith K.toNNReal f ∧
      (∀ z, BiLipschitzOnWith K.toNNReal K.toNNReal f (π ⁻¹' {z})) ∧
      Set.range (Subtype.val ∘ φ) ⊆ f ⁻¹' {0} ∧
      ∀ x₁ ∈ f ⁻¹' {0}, ∀ x₂ ∈ f ⁻¹' {0},
        dist x₁ x₂ ≤ (1 + K ^ 2) * Metric.infDist x₁ (π ⁻¹' {π x₂}) := by
  intro K
  have hk_pos : 0 < k := by linarith
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let c : ℝ := (L * k + 2) / (L * k ^ 2 + 2)
  have hc_pos : 0 < c := by positivity
  have hcoord_lip : ∀ i : Fin s, LipschitzWith k.toNNReal (fun x ↦ τ x i) := fun i ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦
      (dist_le_pi_dist (τ x₁) (τ x₂) i).trans (hτ_lip.dist_le_mul x₁ x₂)
  have hex : ∀ i : Fin s, ∃ fi : X → ℝ,
      LipschitzWith K.toNNReal fi ∧
      (∀ z, ∀ x₁ ∈ π ⁻¹' {z}, ∀ x₂ ∈ π ⁻¹' {z}, c * |τ x₁ i - τ x₂ i| ≤ |fi x₁ - fi x₂|) ∧
      (∀ z, fi (φ z).1 = 0) := fun i ↦
    exists_real_extension_step hπ hk hL (hcoord_lip i) hρ_bilip (hψ_lip i) (hψ_self i)
      (hψ_coord i) (hδ_lip i) hφ
  choose fc hfc_lip hfc_lower hfc_zero using hex
  let f : X → (Fin s → ℝ) := fun x i ↦ fc i x
  have hf_lip : LipschitzWith K.toNNReal f := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [dist_pi_le_iff (mul_nonneg K.toNNReal.coe_nonneg dist_nonneg)]
    intro i
    exact (hfc_lip i).dist_le_mul x₁ x₂
  have hf_fib : ∀ z, BiLipschitzOnWith K.toNNReal K.toNNReal f (π ⁻¹' {z}) := by
    intro z
    refine (biLipschitzOnWith_iff_dist).2 fun x₁ hx₁ x₂ hx₂ ↦ ⟨?_, hf_lip.dist_le_mul x₁ x₂⟩
    have hτ_anti := (hτ_fib z).antilipschitzOnWith.le_mul_dist hx₁ hx₂
    rw [Real.coe_toNNReal k hk_pos.le] at hτ_anti
    rw [Real.coe_toNNReal K hK_pos.le]
    have hτ_le : dist (τ x₁) (τ x₂) ≤ c⁻¹ * dist (f x₁) (f x₂) := by
      rw [dist_pi_le_iff (mul_nonneg (inv_nonneg.mpr hc_pos.le) dist_nonneg)]
      intro i
      have hlow := hfc_lower i z x₁ hx₁ x₂ hx₂
      have hm := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc_pos.le)
      rw [inv_mul_cancel_left₀ hc_pos.ne', ← Real.dist_eq, ← Real.dist_eq] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist (f x₁) (f x₂) i)
        (inv_nonneg.mpr hc_pos.le))
    calc
      dist x₁ x₂ ≤ k * dist (τ x₁) (τ x₂) := hτ_anti
      _ ≤ k * (c⁻¹ * dist (f x₁) (f x₂)) := mul_le_mul_of_nonneg_left hτ_le hk_pos.le
      _ = (k * c⁻¹) * dist (f x₁) (f x₂) := by ring
      _ ≤ K * dist (f x₁) (f x₂) :=
          mul_le_mul_of_nonneg_right (div_scale_le_const hk hL) dist_nonneg
  have hsub : Set.range (Subtype.val ∘ φ) ⊆ f ⁻¹' {0} := by
    rintro _ ⟨z, rfl⟩
    change f (φ z).1 = 0
    ext i
    exact hfc_zero i z
  refine ⟨f, hf_lip, hf_fib, hsub, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hzero := dist_le_of_zero_set hf_lip (fun z ↦ (hf_fib z).antilipschitzOnWith) hx₁ hx₂
  rw [Real.coe_toNNReal K hK_pos.le, ← sq] at hzero
  exact hzero

/-- General codimension-`s` level-set extension theorem in Euclidean `ℓ^2` coordinates
(`EuclideanSpace ℝ (Fin s)`): every partially defined intrinsically `L`-Lipschitz section
`φ : Y' → π ⁻¹' Y'` of an open quotient map `π : X → Y` on a geodesic space `X` extends to the
zero set of a globally `(Real.sqrt s * K)`-Lipschitz map `f : X → EuclideanSpace ℝ (Fin s)` with
`K = 2 * k * (L * k + 2)` that is `(K, Real.sqrt s * K)`-bi-Lipschitz on every fiber of `π` and
whose zero set `f ⁻¹' {0}` is an intrinsically `(1 + Real.sqrt s * K ^ 2)`-Lipschitz graph. -/
theorem exists_extension_levelSet_general
    {X Y : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] [TopologicalSpace Y]
    {s : ℕ} {π : X → Y} (hπ : IsOpenQuotientMap π)
    {τ : X → EuclideanSpace ℝ (Fin s)} {ρ : X × X → ℝ}
    {k L : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hτ_lip : LipschitzWith k.toNNReal τ)
    (hτ_fib : ∀ y, BiLipschitzOnWith k.toNNReal k.toNNReal τ (π ⁻¹' {y}))
    (hρ_bilip : ∀ x x', k⁻¹ * dist x x' ≤ ρ (x, x') ∧ ρ (x, x') ≤ k * dist x x')
    {ψ : Fin s → X → Y → X}
    (hψ_lip : ∀ i x₀, IsIntrinsicLipschitzSection π k (ψ i x₀))
    (hψ_self : ∀ i x₀, ψ i x₀ (π x₀) = x₀)
    (hψ_coord : ∀ i x₀ y, (τ (ψ i x₀ y)).ofLp i = (τ x₀).ofLp i)
    (hδ_lip : ∀ i x₀, LipschitzOnWith k.toNNReal (fun x ↦ ρ (x₀, ψ i x₀ (π x)))
      {x | |(τ x).ofLp i - (τ x₀).ofLp i| ≤ 2 * (k ^ 2 * L + 1) * ρ (x₀, ψ i x₀ (π x))})
    {Y' : Set Y} {φ : Y' → π ⁻¹' Y'}
    (hφ : IsIntrinsicLipschitzSection (Y'.restrictPreimage π) L φ) :
    let K : ℝ := 2 * k * (L * k + 2)
    ∃ f : X → EuclideanSpace ℝ (Fin s),
      LipschitzWith (Real.sqrt s * K).toNNReal f ∧
      (∀ y, BiLipschitzOnWith K.toNNReal (Real.sqrt s * K).toNNReal f (π ⁻¹' {y})) ∧
      Set.range (Subtype.val ∘ φ) ⊆ f ⁻¹' {0} ∧
      ∀ x₁ ∈ f ⁻¹' {0}, ∀ x₂ ∈ f ⁻¹' {0},
        dist x₁ x₂ ≤ (1 + Real.sqrt s * K ^ 2) * Metric.infDist x₁ (π ⁻¹' {π x₂}) := by
  intro K
  have hk_pos : 0 < k := by linarith
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let c : ℝ := (L * k + 2) / (L * k ^ 2 + 2)
  have hc_pos : 0 < c := by positivity
  have hcoord_lip : ∀ i : Fin s, LipschitzWith k.toNNReal (fun x ↦ (τ x).ofLp i) := by
    intro i
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    have hcomp : dist ((τ x₁).ofLp i) ((τ x₂).ofLp i) ≤ dist (τ x₁) (τ x₂) := by
      simpa only [dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (τ x₁ - τ x₂) i
    exact hcomp.trans (hτ_lip.dist_le_mul x₁ x₂)
  have hex : ∀ i : Fin s, ∃ fi : X → ℝ,
      LipschitzWith K.toNNReal fi ∧
      (∀ y : Y, ∀ x₁ ∈ π ⁻¹' {y}, ∀ x₂ ∈ π ⁻¹' {y},
        c * |(τ x₁).ofLp i - (τ x₂).ofLp i| ≤ |fi x₁ - fi x₂|) ∧
      (∀ y : Y', fi (φ y).1 = 0) := fun i ↦
    exists_real_extension_step hπ hk hL (hcoord_lip i) hρ_bilip (hψ_lip i) (hψ_self i)
      (hψ_coord i) (hδ_lip i) hφ
  choose fc hfc_lip hfc_lower hfc_zero using hex
  let f : X → EuclideanSpace ℝ (Fin s) := fun x ↦ WithLp.toLp 2 (fun i ↦ fc i x)
  have hsK_nonneg : 0 ≤ Real.sqrt s * K := by positivity
  have hf_lip : LipschitzWith (Real.sqrt s * K).toNNReal f := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.coe_toNNReal _ hsK_nonneg, EuclideanSpace.dist_eq]
    have hterm :
        ∀ i : Fin s, dist ((f x₁).ofLp i) ((f x₂).ofLp i) ^ 2 ≤ (K * dist x₁ x₂) ^ 2 := by
      intro i
      have hd : dist (fc i x₁) (fc i x₂) ≤ K * dist x₁ x₂ := by
        simpa only [Real.coe_toNNReal K hK_pos.le] using (hfc_lip i).dist_le_mul x₁ x₂
      exact pow_le_pow_left₀ dist_nonneg hd 2
    have hsum : ∑ i : Fin s, dist ((f x₁).ofLp i) ((f x₂).ofLp i) ^ 2 ≤
        (s : ℝ) * (K * dist x₁ x₂) ^ 2 := by
      calc
        ∑ i : Fin s, dist ((f x₁).ofLp i) ((f x₂).ofLp i) ^ 2
            ≤ ∑ _i : Fin s, (K * dist x₁ x₂) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (s : ℝ) * (K * dist x₁ x₂) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    calc
      Real.sqrt (∑ i : Fin s, dist ((f x₁).ofLp i) ((f x₂).ofLp i) ^ 2)
          ≤ Real.sqrt ((s : ℝ) * (K * dist x₁ x₂) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt s * Real.sqrt ((K * dist x₁ x₂) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg s) _
      _ = Real.sqrt s * (K * dist x₁ x₂) := by
          rw [Real.sqrt_sq (mul_nonneg hK_pos.le dist_nonneg)]
      _ = Real.sqrt s * K * dist x₁ x₂ := by ring
  have hf_fib : ∀ y, BiLipschitzOnWith K.toNNReal (Real.sqrt s * K).toNNReal f (π ⁻¹' {y}) := by
    intro y
    refine (biLipschitzOnWith_iff_dist).2 fun x₁ hx₁ x₂ hx₂ ↦ ⟨?_, hf_lip.dist_le_mul x₁ x₂⟩
    have hτ_anti := (hτ_fib y).antilipschitzOnWith.le_mul_dist hx₁ hx₂
    rw [Real.coe_toNNReal k hk_pos.le] at hτ_anti
    rw [Real.coe_toNNReal K hK_pos.le]
    have hc_dist : c * dist (τ x₁) (τ x₂) ≤ dist (f x₁) (f x₂) := by
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, ← Real.sqrt_sq hc_pos.le,
        ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      have hci :
          c * dist ((τ x₁).ofLp i) ((τ x₂).ofLp i) ≤ dist ((f x₁).ofLp i) ((f x₂).ofLp i) := by
        simpa only [Real.dist_eq] using hfc_lower i y x₁ hx₁ x₂ hx₂
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hc_pos.le dist_nonneg) hci 2
    have hτ_le : dist (τ x₁) (τ x₂) ≤ c⁻¹ * dist (f x₁) (f x₂) := by
      have hm := mul_le_mul_of_nonneg_left hc_dist (inv_nonneg.mpr hc_pos.le)
      rwa [inv_mul_cancel_left₀ hc_pos.ne'] at hm
    calc
      dist x₁ x₂ ≤ k * dist (τ x₁) (τ x₂) := hτ_anti
      _ ≤ k * (c⁻¹ * dist (f x₁) (f x₂)) := mul_le_mul_of_nonneg_left hτ_le hk_pos.le
      _ = (k * c⁻¹) * dist (f x₁) (f x₂) := by ring
      _ ≤ K * dist (f x₁) (f x₂) :=
          mul_le_mul_of_nonneg_right (div_scale_le_const hk hL) dist_nonneg
  have hf_zero : Set.range (Subtype.val ∘ φ) ⊆ f ⁻¹' {0} := by
    rintro _ ⟨y, rfl⟩
    change f (φ y).1 = 0
    ext i
    simpa only [f, PiLp.zero_apply] using hfc_zero i y
  refine ⟨f, hf_lip, hf_fib, hf_zero, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hzero := dist_le_of_zero_set hf_lip (fun y ↦ (hf_fib y).antilipschitzOnWith) hx₁ hx₂
  rw [Real.coe_toNNReal _ hsK_nonneg, Real.coe_toNNReal K hK_pos.le,
    show Real.sqrt s * K * K = Real.sqrt s * K ^ 2 by ring] at hzero
  exact hzero

/-- Product-base specialization of `exists_extension_levelSet_general` to an open quotient map
`π : X → Y × EuclideanSpace ℝ (Fin s)` and partial section domain
`Y' ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin s)))`. -/
theorem exists_extension_levelSet_euclidean_prod
    {X Y : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] [TopologicalSpace Y]
    {s : ℕ} {π : X → Y × EuclideanSpace ℝ (Fin s)} (hπ : IsOpenQuotientMap π)
    {τ : X → EuclideanSpace ℝ (Fin s)} {ρ : X × X → ℝ}
    {k L : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hτ_lip : LipschitzWith k.toNNReal τ)
    (hτ_fib : ∀ z, BiLipschitzOnWith k.toNNReal k.toNNReal τ (π ⁻¹' {z}))
    (hρ_bilip : ∀ x x', k⁻¹ * dist x x' ≤ ρ (x, x') ∧ ρ (x, x') ≤ k * dist x x')
    {ψ : Fin s → X → (Y × EuclideanSpace ℝ (Fin s)) → X}
    (hψ_lip : ∀ i x₀, IsIntrinsicLipschitzSection π k (ψ i x₀))
    (hψ_self : ∀ i x₀, ψ i x₀ (π x₀) = x₀)
    (hψ_coord : ∀ i x₀ z, (τ (ψ i x₀ z)).ofLp i = (τ x₀).ofLp i)
    (hδ_lip : ∀ i x₀, LipschitzOnWith k.toNNReal (fun x ↦ ρ (x₀, ψ i x₀ (π x)))
      {x | |(τ x).ofLp i - (τ x₀).ofLp i| ≤ 2 * (k ^ 2 * L + 1) * ρ (x₀, ψ i x₀ (π x))})
    {Y' : Set Y}
    {φ : (Y' ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin s)))) →
      π ⁻¹' (Y' ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin s))))}
    (hφ : IsIntrinsicLipschitzSection
      ((Y' ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin s)))).restrictPreimage π) L φ) :
    let K : ℝ := 2 * k * (L * k + 2)
    ∃ f : X → EuclideanSpace ℝ (Fin s),
      LipschitzWith (Real.sqrt s * K).toNNReal f ∧
      (∀ z, BiLipschitzOnWith K.toNNReal (Real.sqrt s * K).toNNReal f (π ⁻¹' {z})) ∧
      Set.range (Subtype.val ∘ φ) ⊆ f ⁻¹' {0} ∧
      ∀ x₁ ∈ f ⁻¹' {0}, ∀ x₂ ∈ f ⁻¹' {0},
        dist x₁ x₂ ≤ (1 + Real.sqrt s * K ^ 2) * Metric.infDist x₁ (π ⁻¹' {π x₂}) :=
  exists_extension_levelSet_general hπ hk hL hτ_lip hτ_fib hρ_bilip hψ_lip hψ_self hψ_coord
    hδ_lip hφ

end LevelSetExtensions

section NonVacuityWitnesses

/-- Joint non-vacuity witness for `exists_extension_levelSet_codimOne` (`s = 1`): on `X = ℝ × ℝ`,
`Y = ℝ`, `π = Prod.fst`, `τ = Prod.snd`, the partial section `y ↦ (y, |y|)` on
`Y' = Set.Icc (-1 : ℝ) 1` satisfies all hypotheses with `k = 1, L = 1` and admits a globally
`6`-Lipschitz extension map `f : ℝ × ℝ → ℝ` vanishing on the graph and `(6, 6)`-bi-Lipschitz on
every vertical fiber. -/
theorem witness_codimOne_extension :
    let Y' : Set ℝ := Set.Icc (-1 : ℝ) 1
    let φ : Y' → (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Y' := fun y ↦ ⟨(y.1, |y.1|), y.2⟩
    ∃ f : ℝ × ℝ → ℝ,
      LipschitzWith 6 f ∧
      (∀ y : ℝ, BiLipschitzOnWith 6 6 f (Prod.fst ⁻¹' {y})) ∧
      Set.range (Subtype.val ∘ φ) ⊆ f ⁻¹' {0} ∧
      ∀ x₁ ∈ f ⁻¹' {0}, ∀ x₂ ∈ f ⁻¹' {0},
        dist x₁ x₂ ≤ 37 * Metric.infDist x₁ (Prod.fst ⁻¹' {x₂.1}) := by
  intro Y' φ
  have hτ_fib : ∀ y : ℝ,
      BiLipschitzOnWith (1 : ℝ).toNNReal (1 : ℝ).toNNReal
        (Prod.snd : ℝ × ℝ → ℝ) (Prod.fst ⁻¹' {y}) := by
    rw [Real.toNNReal_one]
    intro y
    refine (biLipschitzOnWith_iff_dist).2 fun x₁ hx₁ x₂ hx₂ ↦ ?_
    have h1 : x₁.1 = x₂.1 := (hx₁ : x₁.1 = y).trans (hx₂ : x₂.1 = y).symm
    have hd : dist x₁ x₂ = dist x₁.2 x₂.2 := by
      rw [Prod.dist_eq, h1, dist_self, max_eq_right dist_nonneg]
    simp only [NNReal.coe_one, one_mul, hd, le_refl, and_self]
  have hρ_bilip : ∀ x x' : ℝ × ℝ,
      (1 : ℝ)⁻¹ * dist x x' ≤ dist x x' ∧ dist x x' ≤ (1 : ℝ) * dist x x' := fun x x' ↦ by
    simp
  have hψ_lip : ∀ t₀ : ℝ,
      IsIntrinsicLipschitzSection (Prod.fst : ℝ × ℝ → ℝ) 1 (fun y : ℝ ↦ (y, t₀)) := fun t₀ ↦ by
    refine (isIntrinsicLipschitzSection_iff _ _ _).2 ⟨fun _ ↦ rfl, fun y₁ y₂ ↦ ?_⟩
    rw [one_mul, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    refine (Metric.le_infDist ⟨(y₂, t₀), rfl⟩).mpr fun p hp ↦ ?_
    have hp1 : p.1 = y₂ := hp
    rw [← hp1, Prod.dist_eq]
    exact le_max_left _ _
  have hψ_range : ∀ t₀ : ℝ,
      (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {t₀} = Set.range (fun y : ℝ ↦ (y, t₀)) := by
    intro t₀
    ext ⟨u, v⟩
    simp [eq_comm]
  have hδ_formula : ∀ (x₀ x : ℝ × ℝ), dist x₀ (x.1, x₀.2) = |x₀.1 - x.1| := by
    intro x₀ x
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
  have hδ_lip : ∀ x₀ : ℝ × ℝ,
      LipschitzOnWith (1 : ℝ).toNNReal (fun x : ℝ × ℝ ↦ dist x₀ (x.1, x₀.2))
        {x | |x.2 - x₀.2| ≤ 2 * (1 ^ 2 * 1 + 1) * dist x₀ (x.1, x₀.2)} := by
    intro x₀
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.toNNReal_one, NNReal.coe_one, one_mul, Real.dist_eq, hδ_formula, hδ_formula]
    have h1 : abs (|x₀.1 - x.1| - |x₀.1 - y.1|) ≤ |(x₀.1 - x.1) - (x₀.1 - y.1)| :=
      abs_abs_sub_abs_le _ _
    have h2 : |(x₀.1 - x.1) - (x₀.1 - y.1)| = |x.1 - y.1| := by
      rw [show (x₀.1 - x.1) - (x₀.1 - y.1) = -(x.1 - y.1) by ring, abs_neg]
    have h3 : |x.1 - y.1| ≤ dist x y := by
      rw [Prod.dist_eq, Real.dist_eq]
      exact le_max_left _ _
    linarith
  have hφ : IsIntrinsicLipschitzSection (Y'.restrictPreimage (Prod.fst : ℝ × ℝ → ℝ)) 1 φ := by
    refine (isIntrinsicLipschitzSection_iff _ _ _).2 ⟨fun _ ↦ rfl, fun y₁ y₂ ↦ ?_⟩
    rw [one_mul]
    have hd2 : dist (φ y₁) (φ y₂) = |y₁.1 - y₂.1| := by
      change dist (y₁.1, |y₁.1|) (y₂.1, |y₂.1|) = |y₁.1 - y₂.1|
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_eq_left (abs_abs_sub_abs_le y₁.1 y₂.1)
    rw [hd2]
    refine (Metric.le_infDist ⟨φ y₂, rfl⟩).mpr fun p hp ↦ ?_
    have hp1 : p.1.1 = y₂.1 := congrArg Subtype.val hp
    change |y₁.1 - y₂.1| ≤ dist (y₁.1, |y₁.1|) p.1
    rw [← hp1, Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hτ_lip : LipschitzWith (1 : ℝ).toNNReal (Prod.snd : ℝ × ℝ → ℝ) := by
    rw [Real.toNNReal_one]
    exact LipschitzWith.prod_snd
  obtain ⟨f, hf_lip, hf_fib, hf_zero, hf_graph⟩ := exists_extension_levelSet_codimOne
    (π := Prod.fst) (τ := Prod.snd) (ρ := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ dist p.1 p.2)
    (ψ₀ := fun t₀ y ↦ (y, t₀))
    isOpenQuotientMap_fst le_rfl le_rfl hτ_lip hτ_fib hρ_bilip hψ_lip hψ_range hδ_lip hφ
  have hK6 : (2 * (1 : ℝ) * (1 * 1 + 2)).toNNReal = 6 := by ext; norm_num
  rw [hK6] at hf_lip hf_fib
  refine ⟨f, hf_lip, hf_fib, hf_zero, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hg := hf_graph x₁ hx₁ x₂ hx₂
  norm_num at hg
  exact hg

/-- Joint non-vacuity witness for `exists_extension_levelSet_general` (`s = 2`): on
`X = ℝ × EuclideanSpace ℝ (Fin 2)`, `Y = ℝ`, `π = Prod.fst`, `τ = Prod.snd`, the partial section
`y ↦ (y, WithLp.toLp 2 ![|y|, 0])` on `Y' = Set.Icc (-1 : ℝ) 1` satisfies all hypotheses with
`k = 1, L = 1` and admits a globally `(Real.sqrt 2 * 6).toNNReal`-Lipschitz extension map
`f : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_codimTwo_extension :
    let X := ℝ × EuclideanSpace ℝ (Fin 2)
    let Y' : Set ℝ := Set.Icc (-1 : ℝ) 1
    let φ : Y' → (Prod.fst : X → ℝ) ⁻¹' Y' :=
      fun y ↦ ⟨(y.1, WithLp.toLp 2 ![|y.1|, 0]), y.2⟩
    ∃ f : X → EuclideanSpace ℝ (Fin 2),
      LipschitzWith (Real.sqrt 2 * 6).toNNReal f ∧
      (∀ y : ℝ, BiLipschitzOnWith 6 (Real.sqrt 2 * 6).toNNReal f (Prod.fst ⁻¹' {y})) ∧
      Set.range (Subtype.val ∘ φ) ⊆ f ⁻¹' {0} ∧
      ∀ x₁ ∈ f ⁻¹' {0}, ∀ x₂ ∈ f ⁻¹' {0},
        dist x₁ x₂ ≤ (1 + Real.sqrt 2 * 36) * Metric.infDist x₁ (Prod.fst ⁻¹' {x₂.1}) := by
  intro X Y' φ
  have hτ_fib : ∀ y : ℝ,
      BiLipschitzOnWith (1 : ℝ).toNNReal (1 : ℝ).toNNReal
        (Prod.snd : X → EuclideanSpace ℝ (Fin 2)) (Prod.fst ⁻¹' {y}) := by
    rw [Real.toNNReal_one]
    intro y
    refine (biLipschitzOnWith_iff_dist).2 fun x₁ hx₁ x₂ hx₂ ↦ ?_
    have h1 : x₁.1 = x₂.1 := (hx₁ : x₁.1 = y).trans (hx₂ : x₂.1 = y).symm
    have hd : dist x₁ x₂ = dist x₁.2 x₂.2 := by
      rw [Prod.dist_eq, h1, dist_self, max_eq_right dist_nonneg]
    simp only [NNReal.coe_one, one_mul, hd, le_refl, and_self]
  have hρ_bilip : ∀ x x' : X,
      (1 : ℝ)⁻¹ * dist x x' ≤ dist x x' ∧ dist x x' ≤ (1 : ℝ) * dist x x' := fun x x' ↦ by
    simp
  have hψ_lip : ∀ (_ : Fin 2) (x₀ : X),
      IsIntrinsicLipschitzSection (Prod.fst : X → ℝ) 1 (fun y : ℝ ↦ (y, x₀.2)) :=
    fun _ x₀ ↦ by
      refine (isIntrinsicLipschitzSection_iff _ _ _).2 ⟨fun _ ↦ rfl, fun y₁ y₂ ↦ ?_⟩
      rw [one_mul, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      refine (Metric.le_infDist ⟨(y₂, x₀.2), rfl⟩).mpr fun p hp ↦ ?_
      have hp1 : p.1 = y₂ := hp
      rw [← hp1, Prod.dist_eq]
      exact le_max_left _ _
  have hδ_formula : ∀ (x₀ x : X), dist x₀ (x.1, x₀.2) = |x₀.1 - x.1| := by
    intro x₀ x
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
  have hδ_lip : ∀ (i : Fin 2) (x₀ : X),
      LipschitzOnWith (1 : ℝ).toNNReal (fun x : X ↦ dist x₀ (x.1, x₀.2))
        {x : X | |(x.2).ofLp i - (x₀.2).ofLp i| ≤ 2 * (1 ^ 2 * 1 + 1) * dist x₀ (x.1, x₀.2)} := by
    intro _ x₀
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.toNNReal_one, NNReal.coe_one, one_mul, Real.dist_eq, hδ_formula, hδ_formula]
    have h1 : abs (|x₀.1 - x.1| - |x₀.1 - y.1|) ≤ |(x₀.1 - x.1) - (x₀.1 - y.1)| :=
      abs_abs_sub_abs_le _ _
    have h2 : |(x₀.1 - x.1) - (x₀.1 - y.1)| = |x.1 - y.1| := by
      rw [show (x₀.1 - x.1) - (x₀.1 - y.1) = -(x.1 - y.1) by ring, abs_neg]
    have h3 : |x.1 - y.1| ≤ dist x y := by
      rw [Prod.dist_eq, Real.dist_eq]
      exact le_max_left _ _
    linarith
  have hφ : IsIntrinsicLipschitzSection (Y'.restrictPreimage (Prod.fst : X → ℝ)) 1 φ := by
    refine (isIntrinsicLipschitzSection_iff _ _ _).2 ⟨fun _ ↦ rfl, fun y₁ y₂ ↦ ?_⟩
    rw [one_mul]
    have hd2 : dist (φ y₁) (φ y₂) ≤ |y₁.1 - y₂.1| := by
      change dist (y₁.1, WithLp.toLp 2 ![|y₁.1|, 0]) (y₂.1, WithLp.toLp 2 ![|y₂.1|, 0]) ≤
        |y₁.1 - y₂.1|
      rw [Prod.dist_eq, Real.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq,
        sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_sq_eq_abs, abs_abs]
      exact max_le le_rfl (abs_abs_sub_abs_le y₁.1 y₂.1)
    refine hd2.trans ((Metric.le_infDist ⟨φ y₂, rfl⟩).mpr fun p hp ↦ ?_)
    have hp1 : p.1.1 = y₂.1 := congrArg Subtype.val hp
    change |y₁.1 - y₂.1| ≤ dist (y₁.1, WithLp.toLp 2 ![|y₁.1|, 0]) p.1
    rw [← hp1, Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hτ_lip : LipschitzWith (1 : ℝ).toNNReal (Prod.snd : X → EuclideanSpace ℝ (Fin 2)) := by
    rw [Real.toNNReal_one]
    exact LipschitzWith.prod_snd
  obtain ⟨f, hf_lip, hf_fib, hf_zero, hf_graph⟩ := exists_extension_levelSet_general
    (s := 2) (π := Prod.fst) (τ := Prod.snd)
    (ρ := fun p : X × X ↦ dist p.1 p.2) (ψ := fun _ x₀ y ↦ (y, x₀.2))
    isOpenQuotientMap_fst le_rfl le_rfl hτ_lip hτ_fib hρ_bilip
    hψ_lip (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hδ_lip hφ
  have hK6 : (2 * (1 : ℝ) * (1 * 1 + 2)).toNNReal = 6 := by ext; norm_num
  have hKs6 : Real.sqrt (2 : ℕ) * (2 * (1 : ℝ) * (1 * 1 + 2)) = Real.sqrt 2 * 6 := by norm_num
  rw [hKs6] at hf_lip hf_fib
  rw [hK6] at hf_fib
  refine ⟨f, hf_lip, hf_fib, hf_zero, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hg := hf_graph x₁ hx₁ x₂ hx₂
  have hK36 : 1 + Real.sqrt (2 : ℕ) * (2 * (1 : ℝ) * (1 * 1 + 2)) ^ 2 =
      1 + Real.sqrt 2 * 36 := by norm_num
  rwa [hK36] at hg

/-- Joint non-vacuity witness for `exists_extension_levelSet_pi` (`s = 2`, `k = 2`, `L = 1`) over
the product base `ℝ × (Fin 2 → ℝ)`: with `τ(z, v) = 2 • v`, rescaling achieves the exact
dimension-free constant `K = 2 * 2 * (1 * 2 + 2) = 16` (strictly below the unscaled bound
`24`). -/
theorem witness_codimTwo_pi_extension :
    let B := ℝ × (Fin 2 → ℝ)
    let X := B × (Fin 2 → ℝ)
    let Y' : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Z' : Set B := Y' ×ˢ (Set.univ : Set (Fin 2 → ℝ))
    let φ : Z' → (Prod.fst : X → B) ⁻¹' Z' :=
      fun z ↦ ⟨(z.1, fun _ ↦ |z.1.1|), z.2⟩
    ∃ f : X → (Fin 2 → ℝ),
      LipschitzWith 16 f ∧
      (∀ z : B, BiLipschitzOnWith 16 16 f (Prod.fst ⁻¹' {z})) ∧
      Set.range (Subtype.val ∘ φ) ⊆ f ⁻¹' {0} ∧
      ∀ x₁ ∈ f ⁻¹' {0}, ∀ x₂ ∈ f ⁻¹' {0},
        dist x₁ x₂ ≤ 257 * Metric.infDist x₁ (Prod.fst ⁻¹' {x₂.1}) := by
  intro B X Y' Z' φ
  let τ : X → (Fin 2 → ℝ) := fun x i ↦ 2 * x.2 i
  have h2 : (2 : ℝ).toNNReal = 2 := by ext; norm_num
  have hτ_lip : LipschitzWith (2 : ℝ).toNNReal τ := by
    rw [h2]
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [NNReal.coe_ofNat, dist_pi_le_iff (mul_nonneg zero_le_two dist_nonneg)]
    intro i
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos zero_lt_two]
    have hi : |x₁.2 i - x₂.2 i| ≤ dist x₁ x₂ :=
      (dist_le_pi_dist x₁.2 x₂.2 i).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
    exact mul_le_mul_of_nonneg_left hi zero_le_two
  have hτ_fib : ∀ z : B, BiLipschitzOnWith (2 : ℝ).toNNReal (2 : ℝ).toNNReal τ
      (Prod.fst ⁻¹' {z}) := by
    intro z
    refine (biLipschitzOnWith_iff_dist).2 fun x₁ hx₁ x₂ hx₂ ↦ ⟨?_, hτ_lip.dist_le_mul x₁ x₂⟩
    rw [h2, NNReal.coe_ofNat]
    have hz : x₁.1 = x₂.1 := (hx₁ : x₁.1 = z).trans (hx₂ : x₂.1 = z).symm
    have hd : dist x₁ x₂ = dist x₁.2 x₂.2 := by
      rw [Prod.dist_eq, hz, dist_self, max_eq_right dist_nonneg]
    rw [hd, dist_pi_le_iff (mul_nonneg zero_le_two dist_nonneg)]
    intro i
    have hti := dist_le_pi_dist (τ x₁) (τ x₂) i
    rw [Real.dist_eq] at hti ⊢
    dsimp [τ] at hti
    rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two] at hti
    linarith [abs_nonneg (x₁.2 i - x₂.2 i)]
  have hρ_bilip : ∀ x x' : X,
      (2 : ℝ)⁻¹ * dist x x' ≤ dist x x' ∧ dist x x' ≤ (2 : ℝ) * dist x x' := fun x x' ↦ by
    constructor <;> linarith [dist_nonneg (x := x) (y := x')]
  have hψ_lip : ∀ (_ : Fin 2) (x₀ : X),
      IsIntrinsicLipschitzSection (Prod.fst : X → B) 2 (fun z : B ↦ (z, x₀.2)) :=
    fun _ x₀ ↦ by
      refine (isIntrinsicLipschitzSection_iff _ _ _).2 ⟨fun _ ↦ rfl, fun z₁ z₂ ↦ ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      have hinf : dist z₁ z₂ ≤ Metric.infDist (z₁, x₀.2) (Prod.fst ⁻¹' {z₂}) := by
        refine (Metric.le_infDist ⟨(z₂, x₀.2), rfl⟩).mpr fun p hp ↦ ?_
        have hp1 : p.1 = z₂ := hp
        rw [← hp1, Prod.dist_eq]
        exact le_max_left _ _
      linarith [dist_nonneg (x := z₁) (y := z₂)]
  have hδ_lip : ∀ (i : Fin 2) (x₀ : X),
      LipschitzOnWith (2 : ℝ).toNNReal (fun x : X ↦ dist x₀ (x.1, x₀.2))
        {x : X | |τ x i - τ x₀ i| ≤ 2 * (2 ^ 2 * 1 + 1) * dist x₀ (x.1, x₀.2)} := by
    intro _ x₀
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [h2, NNReal.coe_ofNat, Real.dist_eq]
    have hdx : dist x₀ (x.1, x₀.2) = dist x₀.1 x.1 := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    have hdy : dist x₀ (y.1, x₀.2) = dist x₀.1 y.1 := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    rw [hdx, hdy]
    have htri : |dist x₀.1 x.1 - dist x₀.1 y.1| ≤ dist x.1 y.1 := by
      simpa only [dist_comm] using abs_dist_sub_le x.1 y.1 x₀.1
    have h1 : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
    linarith [dist_nonneg (x := x) (y := y)]
  have hφ : IsIntrinsicLipschitzSection (Z'.restrictPreimage (Prod.fst : X → B)) 1 φ := by
    refine (isIntrinsicLipschitzSection_iff _ _ _).2 ⟨fun _ ↦ rfl, fun z₁ z₂ ↦ ?_⟩
    rw [one_mul]
    have hd2 : dist (φ z₁) (φ z₂) = dist z₁.1 z₂.1 := by
      change dist (z₁.1, fun _ : Fin 2 ↦ |z₁.1.1|) (z₂.1, fun _ : Fin 2 ↦ |z₂.1.1|) =
        dist z₁.1 z₂.1
      rw [Prod.dist_eq]
      refine max_eq_left ?_
      rw [dist_pi_le_iff dist_nonneg]
      intro _
      rw [Real.dist_eq]
      exact (abs_abs_sub_abs_le z₁.1.1 z₂.1.1).trans
        (by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _)
    rw [hd2]
    refine (Metric.le_infDist ⟨φ z₂, rfl⟩).mpr fun p hp ↦ ?_
    have hp1 : p.1.1 = z₂.1 := congrArg Subtype.val hp
    change dist z₁.1 z₂.1 ≤ dist (z₁.1, fun _ : Fin 2 ↦ |z₁.1.1|) p.1
    rw [← hp1, Prod.dist_eq]
    exact le_max_left _ _
  obtain ⟨f, hf_lip, hf_fib, hf_zero, hf_graph⟩ := exists_extension_levelSet_pi
    (s := 2) (π := Prod.fst) (τ := τ) (ρ := fun p : X × X ↦ dist p.1 p.2)
    (ψ := fun _ x₀ z ↦ (z, x₀.2))
    isOpenQuotientMap_fst (by norm_num) le_rfl hτ_lip hτ_fib hρ_bilip
    hψ_lip (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hδ_lip hφ
  have hK16 : (2 * (2 : ℝ) * (1 * 2 + 2)).toNNReal = 16 := by ext; norm_num
  rw [hK16] at hf_lip hf_fib
  refine ⟨f, hf_lip, hf_fib, hf_zero, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hg := hf_graph x₁ hx₁ x₂ hx₂
  norm_num at hg
  exact hg

end NonVacuityWitnesses

end Papers.arxiv_2301_01735
