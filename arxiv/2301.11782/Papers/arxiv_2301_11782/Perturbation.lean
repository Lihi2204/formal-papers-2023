module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Broucke, Athanasios Kouroupis,
   Karl-Mikael Perfekt, "A note on Bohr’s theorem for Beurling integer systems",
   arXiv:2301.11782, https://arxiv.org/abs/2301.11782v3, DOI:
   https://doi.org/10.1007/s00208-023-02756-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11782.FiniteAdjoin

import Mathlib.Data.Finsupp.Encodable

/-!
# Perturbing Beurling Prime Sequences to Satisfy Bohr's Condition

This module formalizes the prime-sequence perturbation theorem from
`D12.tex`, proving that any strictly increasing sequence
$q : \mathbb{N} \to (1, \infty)$ with finite Beurling zeta convergence abscissa
$\sigma_c(\zeta_q) < \infty$ can be perturbed within $(q_n)^{-A}$ (for any $A \in \mathbb{R}$, in
particular any $A > 0$) to a genuine Beurling prime sequence $q'$ whose logarithmic Beurling
integer frequencies satisfy Bohr's condition:

* **Abscissa-driven prime summability and finite Euler bounds**: from $\sigma_c(\zeta_q) < \infty$
  and strict monotonicity of $q$, we deduce $\sum_n q_n^{-\sigma_0} < \infty$ (`σ₀ ≥ 1`) and
  $q_n \to \infty$, finite Euler product bounds $\sum_{\nu \in \mathbb{N}_F} \nu^{-\sigma} =
  \prod_{p \in F} (1 - p^{-\sigma})^{-1}$, and monotonicity of $x \mapsto x \pm x^{-M}$ on
  $[16, \infty)$.
* **Quantitative single-prime adjoining**: when $\sigma_\infty \ge 4$ and
  $(\sum_{\nu > 1} \nu^{-\sigma_\infty})(\sum_\nu \nu^{-\sigma_\infty / 4}) \le 1$, every interval
  $[x - x^{-\sigma_\infty / 2}, x + x^{-\sigma_\infty / 2}]$ for sufficiently large $x$ contains a
  prime $w$ preserving `Beurling.HasPolyGap` with unchanged constant $c \in (0, 1]$ and exponent
  $6\sigma_\infty$.
* **Iterative perturbation and order re-sorting**: combining finite-prefix perturbation from
  `Papers.arxiv_2301_11782.FiniteAdjoin` with inductive single-prime adjoining and order
  re-sorting yields `exists_isPrimeSeq_satisfiesBohrCondition_of_strictMono` and
  `exists_isPrimeSeq_satisfiesBohrCondition_le_rpow_neg`.

## Main declarations

- `Papers.arxiv_2301_11782.tendsto_atTop_of_strictMono_zetaAbscissa_lt_top`
- `Papers.arxiv_2301_11782.exists_isPrimeSeq_satisfiesBohrCondition_of_strictMono`
- `Papers.arxiv_2301_11782.exists_isPrimeSeq_satisfiesBohrCondition_le_rpow_neg`

## Source correspondence

- `D12.tex`, Theorem 1.2 (`\label{primesae}`, lines 123--128) and
  Section 2 proof of Theorem 1.2 (lines 229--287):
  `Papers.arxiv_2301_11782.exists_isPrimeSeq_satisfiesBohrCondition_of_strictMono`,
  `Papers.arxiv_2301_11782.exists_isPrimeSeq_satisfiesBohrCondition_le_rpow_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11782

open PaperLib.Beurling Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Prime Summability, Finite Euler Product Bounds, and Interval Endpoint Monotonicity -/

private lemma exists_summable_rpow_neg_of_zetaAbscissa_lt_top {q : ℕ → ℝ}
    (hq_mono : StrictMono q) (hq0 : 1 < q 0) (hσ : zetaAbscissa (Set.range q) < ⊤) :
    ∃ σ₀ : ℝ, 1 ≤ σ₀ ∧ Summable (fun n : ℕ ↦ (q n) ^ (-σ₀)) := by
  rw [zetaAbscissa_def] at hσ; obtain ⟨_, ⟨σ_raw, hsum_raw, rfl⟩, _⟩ := sInf_lt_iff.mp hσ
  let σ₀ : ℝ := max σ_raw 1
  have h1_lt : ∀ ⦃p : ℝ⦄, p ∈ Set.range q → 1 < p := by
    rintro _ ⟨n, rfl⟩; exact hq0.trans_le (hq_mono.monotone (Nat.zero_le n))
  have hsum_int : Summable (fun ν : integers (Set.range q) ↦ (ν : ℝ) ^ (-σ₀)) :=
    hsum_raw.of_nonneg_of_le
      (fun ν ↦ Real.rpow_nonneg (zero_lt_one.trans_le (one_le_of_mem_integers h1_lt ν.2)).le _)
      fun ν ↦ Real.rpow_le_rpow_of_exponent_le (one_le_of_mem_integers h1_lt ν.2)
        (neg_le_neg (le_max_left σ_raw 1))
  let emb : ℕ → integers (Set.range q) := fun n ↦ ⟨q n, subset_integers _ ⟨n, rfl⟩⟩
  have hinj : Function.Injective emb := fun _ _ h ↦
    hq_mono.injective (congrArg (Subtype.val : integers (Set.range q) → ℝ) h)
  exact ⟨σ₀, le_max_right σ_raw 1, (hsum_int.comp_injective hinj).congr fun _ ↦ rfl⟩

/-- Any strictly increasing sequence $q : \mathbb{N} \to \mathbb{R}$ with $1 < q_0$ and
$\sigma_c(\zeta_{\mathrm{range}(q)}) < \infty$ diverges to $+\infty$. -/
theorem tendsto_atTop_of_strictMono_zetaAbscissa_lt_top {q : ℕ → ℝ}
    (hq_mono : StrictMono q) (hq0 : 1 < q 0) (hσ : zetaAbscissa (Set.range q) < ⊤) :
    Tendsto q atTop atTop := by
  obtain ⟨σ₀, hσ₀_ge, hsum⟩ := exists_summable_rpow_neg_of_zetaAbscissa_lt_top hq_mono hq0 hσ
  have hσ₀_pos : 0 < σ₀ := zero_lt_one.trans_le hσ₀_ge
  rw [tendsto_atTop_atTop]; intro B
  let M : ℝ := max B 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero)
    (M ^ (-σ₀)) (Real.rpow_pos_of_pos hM_pos _)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hqn_pos : 0 < q n := zero_lt_one.trans (hq0.trans_le (hq_mono.monotone (Nat.zero_le n)))
  have hlt : (q n) ^ (-σ₀) < M ^ (-σ₀) := by
    simpa [dist_zero_right, Real.norm_of_nonneg (Real.rpow_nonneg hqn_pos.le _)] using hN n hn
  have hM_lt : M < q n := by
    by_contra! hle
    exact (not_le_of_gt hlt) (Real.rpow_le_rpow_of_nonpos hqn_pos hle (neg_nonpos.mpr hσ₀_pos.le))
  exact (le_max_left B 1).trans hM_lt.le

private lemma summable_and_tsum_rpow_neg_le {q : ℕ → ℝ} (hq_mono : StrictMono q) (hq0 : 1 < q 0)
    {σ₀ τ : ℝ} (hsum : Summable (fun n : ℕ ↦ (q n) ^ (-σ₀))) (hτ : σ₀ ≤ τ) :
    Summable (fun n : ℕ ↦ (q n) ^ (-τ)) ∧
      (∑' n : ℕ, (q n) ^ (-τ)) ≤ (q 0) ^ (-τ) * ((q 0) ^ σ₀ * ∑' n : ℕ, (q n) ^ (-σ₀)) := by
  have hq0_pos : 0 < q 0 := zero_lt_one.trans hq0
  have hbound : ∀ n : ℕ, (q n) ^ (-τ) ≤ ((q 0) ^ (-τ) * (q 0) ^ σ₀) * (q n) ^ (-σ₀) := fun n ↦ by
    have hqn_ge : q 0 ≤ q n := hq_mono.monotone (Nat.zero_le n)
    have hqn_pos : 0 < q n := hq0_pos.trans_le hqn_ge
    rw [← Real.rpow_add hq0_pos, show -τ + σ₀ = -(τ - σ₀) by ring,
      show -τ = -(τ - σ₀) + -σ₀ by ring, Real.rpow_add hqn_pos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hq0_pos hqn_ge (by linarith)) (Real.rpow_nonneg hqn_pos.le _)
  have hnn : ∀ n : ℕ, 0 ≤ (q n) ^ (-τ) := fun n ↦
    Real.rpow_nonneg (hq0_pos.trans_le (hq_mono.monotone (Nat.zero_le n))).le _
  have hsum_τ := (hsum.mul_left ((q 0) ^ (-τ) * (q 0) ^ σ₀)).of_nonneg_of_le hnn hbound
  exact ⟨hsum_τ, by
    linarith [(hsum_τ.tsum_le_tsum hbound (hsum.mul_left _)).trans_eq (tsum_mul_left ..)]⟩

private lemma tendsto_rpow_neg_atTop {b : ℝ} (hb : 1 < b) :
    Tendsto (fun x : ℝ ↦ b ^ (-x)) atTop (nhds 0) := by
  rw [show (fun x : ℝ ↦ b ^ (-x)) = fun x : ℝ ↦ Real.exp (Real.log b * (-x)) from
    funext fun x ↦ Real.rpow_def_of_pos (zero_lt_one.trans hb) (-x)]
  exact Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atBot (Real.log_pos hb) tendsto_neg_atTop_atBot)

private lemma inv_one_sub_le_exp_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have hmul : (1 - t)⁻¹ ≤ 1 + 2 * t :=
    (inv_le_iff_one_le_mul₀' (by linarith : 0 < 1 - t)).mpr (by nlinarith)
  linarith [Real.add_one_le_exp (2 * t)]

private lemma exp_two_mul_bounds_of_le_inv_six {S : ℝ} (hS : S ≤ 1 / 6) :
    Real.exp (2 * S) ≤ 3 / 2 ∧ (Real.exp (2 * S) - 1) * Real.exp (2 * S) ≤ 1 := by
  have hneg : 2 / 3 ≤ Real.exp (-(2 * S)) := by linarith [Real.add_one_le_exp (-(2 * S))]
  have hprod : Real.exp (2 * S) * Real.exp (-(2 * S)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact ⟨by nlinarith [Real.exp_pos (2 * S)], by nlinarith [Real.exp_pos (2 * S)]⟩

private lemma isPrimeSet_insert_of_log_notMem_span {P : Set ℝ} (hP : IsPrimeSet P) {w : ℝ}
    (hw : 1 < w) (hlog : Real.log w ∉ Submodule.span ℚ (Real.log '' P)) :
    w ∉ P ∧ IsPrimeSet (insert w P) := by
  classical
  have hw_notMem : w ∉ P := fun hm ↦ hlog (Submodule.subset_span ⟨w, hm, rfl⟩)
  refine ⟨hw_notMem, isPrimeSet_iff.mpr
    ⟨by rintro p (rfl | hp); exacts [hw, hP.one_lt hp], fun x ↦ ?_,
      linearIndependent_iff'.mpr fun s g hsum ↦ ?_⟩⟩
  · refine ((Set.finite_singleton w).union (hP.finite_inter_Ioc x)).subset ?_
    rintro p ⟨rfl | hp, h1, hx⟩; exacts [Or.inl rfl, Or.inr ⟨hp, h1, hx⟩]
  · set S := Submodule.span ℚ (Real.log '' P)
    let wSub : ↑(insert w P) := ⟨w, Set.mem_insert w P⟩
    have hw0 : wSub ∈ s → g wSub = 0 := fun hws ↦ by
      by_contra hgw
      have hrest : ∑ p ∈ s.erase wSub, g p • Real.log p.1 ∈ S :=
        Submodule.sum_mem S fun p hp ↦ Submodule.smul_mem S _
          (Submodule.subset_span ⟨p.1, p.2.resolve_left
            (fun hval ↦ (Finset.ne_of_mem_erase hp) (Subtype.ext hval)), rfl⟩)
      have hsplit := Finset.add_sum_erase s (fun p : ↑(insert w P) ↦ g p • Real.log p.1) hws
      rw [hsum] at hsplit
      have hsmul : g wSub • Real.log w ∈ S := by
        rw [show g wSub • Real.log w = -(∑ p ∈ s.erase wSub, g p • Real.log p.1) by
          change g wSub • Real.log wSub.1 = _; linarith]
        exact Submodule.neg_mem S hrest
      have hmem := Submodule.smul_mem S (g wSub)⁻¹ hsmul
      rw [smul_smul, inv_mul_cancel₀ hgw, one_smul] at hmem; exact hlog hmem
    have herase : ∑ p ∈ s.erase wSub, g p • Real.log p.1 = 0 := by
      by_cases hws : wSub ∈ s
      · have hsplit := Finset.add_sum_erase s (fun p : ↑(insert w P) ↦ g p • Real.log p.1) hws
        rw [hw0 hws, zero_smul, zero_add, hsum] at hsplit; exact hsplit
      · rwa [Finset.erase_eq_of_notMem hws]
    have hp_in_P : ∀ p ∈ s.erase wSub, p.1 ∈ P := fun p hp ↦
      p.2.resolve_left fun hval ↦ (Finset.ne_of_mem_erase hp) (Subtype.ext hval)
    let toP : {p // p ∈ s.erase wSub} → P := fun p ↦ ⟨p.1.1, hp_in_P p.1 p.2⟩
    have htoP_inj : ∀ a ∈ (s.erase wSub).attach, ∀ b ∈ (s.erase wSub).attach,
        toP a = toP b → a = b := fun a _ b _ h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : P → ℝ) h))
    let sP : Finset P := (s.erase wSub).attach.image toP
    let gP : P → ℚ := fun q ↦ g ⟨q.1, Set.mem_insert_of_mem w q.2⟩
    have hsumP : ∑ q ∈ sP, gP q • Real.log q.1 = 0 := by
      rw [Finset.sum_image htoP_inj, Finset.sum_congr rfl (g := fun x ↦ g x.1 • Real.log x.1.1)
        fun x _ ↦ by dsimp [gP, toP], Finset.sum_attach (s.erase wSub) fun p ↦ g p • Real.log p.1]
      exact herase
    intro p₀ hp₀; rcases eq_or_ne p₀ wSub with rfl | hp₀_ne
    · exact hw0 hp₀
    · have hp₀_er : p₀ ∈ s.erase wSub := Finset.mem_erase.mpr ⟨hp₀_ne, hp₀⟩
      have h0 := linearIndependent_iff'.mp hP.linearIndependent_log sP gP hsumP (toP ⟨p₀, hp₀_er⟩)
        (Finset.mem_image.mpr ⟨⟨p₀, hp₀_er⟩, Finset.mem_attach _ _, rfl⟩)
      have hx : (⟨p₀.1, Set.mem_insert_of_mem w (hp_in_P p₀ hp₀_er)⟩ : ↑(insert w P)) = p₀ :=
        Subtype.ext rfl
      dsimp [gP, toP] at h0; rwa [hx] at h0

private lemma volume_log_mem_span_eq_zero {P : Set ℝ} (hP : IsPrimeSet P) :
    volume {q' : ℝ | 1 < q' ∧ Real.log q' ∈ Submodule.span ℚ (Real.log '' P)} = 0 := by
  let L : Set ℝ := Real.log '' P; have : Countable L := (hP.countable.image Real.log).to_subtype
  have hspan_cnt : (Submodule.span ℚ L : Set ℝ).Countable :=
    (Set.countable_range (fun c : L →₀ ℚ ↦ (c.sum fun i a ↦ (a : ℝ) * i.1 : ℝ))).mono fun x hx ↦ by
      rw [SetLike.mem_coe, ← Subtype.range_coe (s := L),
        Finsupp.mem_span_range_iff_exists_finsupp] at hx
      obtain ⟨c, rfl⟩ := hx; exact ⟨c, by simp only [Finsupp.sum, Rat.smul_def]⟩
  refine ((hspan_cnt.image Real.exp).mono ?_).measure_zero volume
  exact fun q' ⟨hq'1, hq'm⟩ ↦ ⟨Real.log q', hq'm, Real.exp_log (zero_lt_one.trans hq'1)⟩

private lemma exists_pow_mul_mem_integers_insert {P : Set ℝ} {w z : ℝ}
    (hz : z ∈ integers (insert w P)) : ∃ (a : ℕ) (y : ℝ), y ∈ integers P ∧ z = w ^ a * y := by
  rw [mem_integers_iff] at hz; induction hz using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with rfl | hpP
    · exact ⟨1, 1, one_mem_integers P, by simp⟩
    · exact ⟨0, p, subset_integers P hpP, by simp⟩
  | one => exact ⟨0, 1, one_mem_integers P, by simp⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨a₁, y₁, hy₁, rfl⟩ := ih₁; obtain ⟨a₂, y₂, hy₂, rfl⟩ := ih₂
    exact ⟨a₁ + a₂, y₁ * y₂, (integers P).mul_mem hy₁ hy₂, by rw [pow_add]; ring⟩

private noncomputable def insertIntEquiv {P : Set ℝ} {w : ℝ} (hw_not : w ∉ P)
    (hP' : IsPrimeSet (insert w P)) : ℕ × integers P ≃ integers (insert w P) := by
  let wSub : ↑(insert w P) := ⟨w, Set.mem_insert w P⟩
  let toFun : ℕ × integers P → integers (insert w P) := fun p ↦
    ⟨w ^ p.1 * (p.2 : ℝ), (integers (insert w P)).mul_mem
      ((integers _).pow_mem (subset_integers _ (Set.mem_insert w P)) p.1)
      (integers_mono (Set.subset_insert w P) p.2.2)⟩
  have hcoord_P : ∀ (z : ℝ) (hz : z ∈ Submonoid.closure P),
      Multiplicative.toAdd ((factorizationMulEquiv hP').symm
        ⟨z, integers_mono (Set.subset_insert w P) (mem_integers_iff.mpr hz)⟩) wSub = 0 := by
    intro z hz
    induction hz using Submonoid.closure_induction with
    | mem p hp =>
      have hp_ne : wSub ≠ ⟨p, Set.mem_insert_of_mem w hp⟩ := fun h ↦ by
        have hv : w = p := congrArg (Subtype.val : ↑(insert w P) → ℝ) h; exact hw_not (hv ▸ hp)
      have hsingle := factorizationMulEquiv_symm_single hP' ⟨p, Set.mem_insert_of_mem w hp⟩ 1
      simp only [pow_one] at hsingle; rw [hsingle, Finsupp.single_eq_of_ne hp_ne]
    | one => change Multiplicative.toAdd ((factorizationMulEquiv hP').symm 1) wSub = 0; simp
    | mul a b ha hb iha ihb =>
      have hmul : (⟨a * b, integers_mono (Set.subset_insert w P)
          (mem_integers_iff.mpr (Submonoid.mul_mem _ ha hb))⟩ : integers (insert w P)) =
          ⟨a, integers_mono (Set.subset_insert w P) (mem_integers_iff.mpr ha)⟩ *
            ⟨b, integers_mono (Set.subset_insert w P) (mem_integers_iff.mpr hb)⟩ := Subtype.ext rfl
      rw [hmul, map_mul, toAdd_mul, Finsupp.add_apply, iha, ihb, add_zero]
  have hcoord : ∀ p : ℕ × integers P,
      Multiplicative.toAdd ((factorizationMulEquiv hP').symm (toFun p)) wSub = p.1 := fun p ↦ by
    have hmul : toFun p = ⟨w ^ p.1, (integers _).pow_mem (subset_integers _ wSub.2) p.1⟩ *
        ⟨(p.2 : ℝ), integers_mono (Set.subset_insert w P) p.2.2⟩ := Subtype.ext rfl
    rw [hmul, map_mul, toAdd_mul, Finsupp.add_apply,
      factorizationMulEquiv_symm_single hP' wSub p.1, Finsupp.single_eq_same,
      hcoord_P p.2.1 (mem_integers_iff.mp p.2.2), add_zero]
  refine Equiv.ofBijective toFun ⟨fun p₁ p₂ heq ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · have ha : p₁.1 = p₂.1 := by rw [← hcoord p₁, ← hcoord p₂, heq]
    have hval := congrArg (Subtype.val : integers (insert w P) → ℝ) heq
    dsimp [toFun] at hval; rw [ha] at hval
    have hw_pos : 0 < w := zero_lt_one.trans (hP'.one_lt (Set.mem_insert w P))
    exact Prod.ext ha (Subtype.ext (mul_left_cancel₀ (pow_pos hw_pos p₂.1).ne' hval))
  · obtain ⟨a, y, hy, rfl⟩ := exists_pow_mul_mem_integers_insert hz
    exact ⟨(a, ⟨y, hy⟩), Subtype.ext rfl⟩

private lemma summable_and_tsum_integers_finset (F : Finset ℝ) (hP : IsPrimeSet (F : Set ℝ))
    {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun ν : integers (F : Set ℝ) ↦ (ν : ℝ) ^ (-σ)) ∧
      (∑' ν : integers (F : Set ℝ), (ν : ℝ) ^ (-σ)) = ∏ p ∈ F, (1 - p ^ (-σ))⁻¹ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Finset.prod_empty]
    have huniq : ∀ ν : integers (∅ : Set ℝ), ν = 1 := fun ν ↦ by
      ext; exact Submonoid.mem_bot.mp (integers_empty ▸ ν.2)
    have : Unique (integers (∅ : Set ℝ)) := ⟨⟨1⟩, huniq⟩
    exact ⟨Summable.of_finite, by
      rw [tsum_eq_single (1 : integers (∅ : Set ℝ)) fun ν hν ↦ False.elim (hν (huniq ν))]; simp⟩
  | @insert w F hwF ih =>
    rw [Finset.coe_insert] at hP ⊢
    have hPF : IsPrimeSet (F : Set ℝ) := hP.mono (Set.subset_insert w _)
    obtain ⟨hsumF, htsumF⟩ := ih hPF
    have hw_gt : 1 < w := hP.one_lt (Set.mem_insert w _); have hw_pos : 0 < w := by linarith
    have hgeom : Summable (fun a : ℕ ↦ (w ^ (-σ)) ^ a) :=
      summable_geometric_of_lt_one (Real.rpow_pos_of_pos hw_pos _).le
        (Real.rpow_lt_one_of_one_lt_of_neg hw_gt (neg_lt_zero.mpr hσ))
    let e := insertIntEquiv (Finset.mem_coe.not.mpr hwF) hP
    have hcomp : ∀ p : ℕ × integers (F : Set ℝ),
        (e p : ℝ) ^ (-σ) = (w ^ (-σ)) ^ p.1 * (p.2 : ℝ) ^ (-σ) := fun p ↦ by
      change (w ^ p.1 * (p.2 : ℝ)) ^ (-σ) = _
      rw [Real.mul_rpow (pow_nonneg hw_pos.le _) (hPF.pos_of_mem_integers p.2.2).le,
        ← Real.rpow_natCast w p.1, ← Real.rpow_mul hw_pos.le, mul_comm (p.1 : ℝ) (-σ),
        Real.rpow_mul hw_pos.le, Real.rpow_natCast]
    have hgeom_norm : Summable (fun a : ℕ ↦ ‖(w ^ (-σ)) ^ a‖) := hgeom.congr fun a ↦
      (Real.norm_of_nonneg (pow_nonneg (Real.rpow_pos_of_pos hw_pos _).le a)).symm
    have hsumF_norm : Summable (fun y : integers (F : Set ℝ) ↦ ‖(y : ℝ) ^ (-σ)‖) :=
      hsumF.congr fun y ↦
        (Real.norm_of_nonneg (Real.rpow_nonneg (hPF.pos_of_mem_integers y.2).le _)).symm
    have hhas := hgeom.hasSum.mul hsumF.hasSum (summable_mul_of_summable_norm hgeom_norm hsumF_norm)
    refine ⟨e.summable_iff.mp (hhas.summable.congr fun p ↦ (hcomp p).symm), ?_⟩
    rw [Finset.prod_insert hwF, ← e.tsum_eq]; simp_rw [hcomp]
    rw [hhas.tsum_eq, tsum_geometric_of_lt_one (Real.rpow_pos_of_pos hw_pos _).le
      (Real.rpow_lt_one_of_one_lt_of_neg hw_gt (neg_lt_zero.mpr hσ)), htsumF]

private lemma tsum_gt_one_mul_tsum_le_one (F : Finset ℝ) (hP : IsPrimeSet (F : Set ℝ))
    {σ : ℝ} (hσ : 0 < σ) (hsum_le : ∑ p ∈ F, p ^ (-(σ / 4)) ≤ 1 / 6) :
    Summable (fun ν : integers (F : Set ℝ) ↦ (ν : ℝ) ^ (-σ)) ∧
    Summable (fun ν : integers (F : Set ℝ) ↦ (ν : ℝ) ^ (-(σ / 4))) ∧
    (∑' ν : {ν : integers (F : Set ℝ) // 1 < (ν : ℝ)}, (ν.1 : ℝ) ^ (-σ)) *
      (∑' ν : integers (F : Set ℝ), (ν : ℝ) ^ (-(σ / 4))) ≤ 1 := by
  have hσ4 : 0 < σ / 4 := div_pos hσ (by norm_num)
  obtain ⟨hsum1, htsum1⟩ := summable_and_tsum_integers_finset F hP hσ
  obtain ⟨hsum4, htsum4⟩ := summable_and_tsum_integers_finset F hP hσ4
  have hsum_le1 : ∑ p ∈ F, p ^ (-σ) ≤ 1 / 6 :=
    (Finset.sum_le_sum fun p hp ↦ Real.rpow_le_rpow_of_exponent_le
      (hP.one_lt (Finset.mem_coe.mpr hp)).le (by linarith)).trans hsum_le
  have hprod_le : ∀ {τ : ℝ}, 0 < τ → ∑ p ∈ F, p ^ (-τ) ≤ 1 / 6 →
      ∏ p ∈ F, (1 - p ^ (-τ))⁻¹ ≤ Real.exp (2 * (1 / 6 : ℝ)) := fun {τ} _ hS ↦ by
    have hp_nn : ∀ q ∈ F, 0 ≤ q ^ (-τ) := fun q hq ↦
      Real.rpow_nonneg (zero_lt_one.trans (hP.one_lt (Finset.mem_coe.mpr hq))).le _
    calc ∏ p ∈ F, (1 - p ^ (-τ))⁻¹
        ≤ ∏ p ∈ F, Real.exp (2 * p ^ (-τ)) := by
          gcongr with p hp
          · intro q hq
            have hle : q ^ (-τ) ≤ 1 / 2 :=
              (Finset.single_le_sum hp_nn hq).trans (hS.trans (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2))
            exact inv_nonneg.mpr (by linarith)
          · exact inv_one_sub_le_exp_two_mul (hp_nn p hp)
              ((Finset.single_le_sum hp_nn hp).trans (hS.trans (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2)))
      _ = Real.exp (2 * ∑ p ∈ F, p ^ (-τ)) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (2 * (1 / 6 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  let S_gt : Set (integers (F : Set ℝ)) := {ν | 1 < (ν : ℝ)}
  have hcompl_eq1 : ∀ x : ↑S_gtᶜ, x = ⟨1, by simp [S_gt]⟩ := fun x ↦ by
    ext; exact le_antisymm (not_lt.mp x.2) (hP.one_le_of_mem_integers x.1.2)
  have htsum_compl : (∑' x : ↑S_gtᶜ, (x.1 : ℝ) ^ (-σ)) = 1 := by
    rw [tsum_eq_single ⟨1, by simp [S_gt]⟩ fun x hx ↦ False.elim (hx (hcompl_eq1 x))]; simp
  have hsub_sum : (∑' ν : S_gt, (ν.1 : ℝ) ^ (-σ)) =
      (∑' ν : integers (F : Set ℝ), (ν : ℝ) ^ (-σ)) - 1 := by
    linarith [hsum1.tsum_subtype_add_tsum_subtype_compl S_gt, htsum_compl]
  obtain ⟨_, hmul_exp⟩ := exp_two_mul_bounds_of_le_inv_six (le_rfl : (1 / 6 : ℝ) ≤ 1 / 6)
  have hb1 : (∑' ν : S_gt, (ν.1 : ℝ) ^ (-σ)) ≤ Real.exp (2 * (1 / 6 : ℝ)) - 1 := by
    linarith [hsub_sum, htsum1 ▸ hprod_le hσ hsum_le1]
  have hb4 : (∑' ν : integers (F : Set ℝ), (ν : ℝ) ^ (-(σ / 4))) ≤
      Real.exp (2 * (1 / 6 : ℝ)) := htsum4 ▸ hprod_le hσ4 hsum_le
  have hnn4 : 0 ≤ ∑' ν : integers (F : Set ℝ), (ν : ℝ) ^ (-(σ / 4)) :=
    tsum_nonneg fun ν ↦ Real.rpow_nonneg (hP.pos_of_mem_integers ν.2).le _
  exact ⟨hsum1, hsum4, (mul_le_mul hb1 hb4 hnn4
    (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (1 / 6))])).trans hmul_exp⟩

private lemma sub_rpow_neg_le_sub_rpow_neg {x₁ x₂ M : ℝ} (hx₁ : 0 < x₁) (hle : x₁ ≤ x₂)
    (hM : 0 < M) : x₁ - x₁ ^ (-M) ≤ x₂ - x₂ ^ (-M) := by
  linarith [Real.rpow_le_rpow_of_nonpos hx₁ hle (by linarith : -M ≤ 0)]

private lemma add_rpow_neg_le_add_rpow_neg {x₁ x₂ M : ℝ} (hx₁ : 16 ≤ x₁) (hle : x₁ ≤ x₂)
    (hM : 2 ≤ M) : x₁ + x₁ ^ (-M) ≤ x₂ + x₂ ^ (-M) := by
  have hf_deriv : ∀ u ∈ Set.uIcc x₁ x₂,
      HasDerivAt (fun t : ℝ ↦ -(t ^ (-M))) (M * u ^ (-M - 1)) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hle] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    exact (Real.hasDerivAt_rpow_const (p := -M) (Or.inl hu0)).neg.congr_deriv (by ring)
  have hcont : ContinuousOn (fun u : ℝ ↦ M * u ^ (-M - 1)) (Set.uIcc x₁ x₂) := by
    rw [Set.uIcc_of_le hle]; exact continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1]))
  have hint_eq : ∫ u in x₁..x₂, M * u ^ (-M - 1) = x₁ ^ (-M) - x₂ ^ (-M) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hcont.intervalIntegrable]; ring
  have hpt : ∀ u ∈ Set.Icc x₁ x₂, M * u ^ (-M - 1) ≤ 1 := fun u hu ↦ by
    have hu16 : 16 ≤ u := hx₁.trans hu.1; have hu_pos : 0 < u := by linarith
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hexp_neg1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have hsq := mul_self_le_mul_self (by norm_num) hexp_half
      rw [← Real.exp_add, show (-1 / 2 : ℝ) + -1 / 2 = -1 by ring] at hsq; linarith
    have hexp1_le : Real.exp 1 ≤ u := by
      have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos 1]
    have hlog_ge : 1 ≤ Real.log u := by simpa using Real.log_le_log (Real.exp_pos 1) hexp1_le
    have hM_le_pow : M ≤ u ^ (M + 1) := by
      rw [Real.rpow_def_of_pos hu_pos]
      exact (by nlinarith : M ≤ Real.log u * (M + 1) + 1).trans (Real.add_one_le_exp _)
    exact (mul_le_mul_of_nonneg_right hM_le_pow (Real.rpow_nonneg hu_pos.le _)).trans_eq
      (by rw [← Real.rpow_add hu_pos, show M + 1 + (-M - 1) = 0 by ring, Real.rpow_zero])
  have hint_le : ∫ u in x₁..x₂, M * u ^ (-M - 1) ≤ ∫ _ in x₁..x₂, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hle hcont.intervalIntegrable intervalIntegrable_const hpt
  rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hint_le; linarith

/-! ### 2. Quantitative Single-Prime Adjoining Without Constant Decay -/

private lemma abs_sub_mul_pow_le_abs_pow_sub {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    |u - v| * u ^ k ≤ |u ^ (k + 1) - v ^ (k + 1)| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : |u - v| * u ^ (k + 1) ≤ |u ^ (k + 1) - v ^ (k + 1)| * u := by
      rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ih hu
    refine hmul.trans ?_
    rcases le_total v u with hvu | huv
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _)),
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _))]
      nlinarith [mul_le_mul_of_nonneg_right hvu (pow_nonneg hv (k + 1)), pow_succ' v (k + 1),
        pow_succ u (k + 1)]
    · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu huv _)),
        abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu huv _))]
      nlinarith [mul_le_mul_of_nonneg_right huv (pow_nonneg hv (k + 1)), pow_succ' v (k + 1),
        pow_succ u (k + 1)]

private lemma diophantine_prod_le_abs_sub_unit {w z₁ z₂ u v C₀ : ℝ} {d k : ℕ}
    (hw : 1 < w) (hC₀ : 1 ≤ C₀) (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hz₁ : z₁ = w ^ d * u) (hz₂ : z₂ = w ^ (d + (k + 1)) * v)
    (hdio : u ^ (-C₀) * v ^ (-C₀) ≤ |w ^ (k + 1) - u / v|) :
    z₁ ^ (-C₀) * z₂ ^ (1 - C₀) ≤ |z₂ - z₁| := by
  have hw_pos : 0 < w := zero_lt_one.trans hw
  have hdiff : w ^ d * v * |w ^ (k + 1) - u / v| = |z₂ - z₁| := by
    rw [← abs_of_pos (mul_pos (pow_pos hw_pos d) hv_pos), ← abs_mul]
    congr 1; rw [hz₁, hz₂, pow_add]; field_simp [hv_pos.ne']; ring
  have hz₁_pow : z₁ ^ (-C₀) = w ^ ((d : ℝ) * (-C₀)) * u ^ (-C₀) := by
    rw [hz₁, Real.mul_rpow (pow_nonneg hw_pos.le d) hu_pos.le, ← Real.rpow_natCast w d,
      ← Real.rpow_mul hw_pos.le]
  have hz₂_pow : z₂ ^ (1 - C₀) =
      w ^ (((d + (k + 1) : ℕ) : ℝ) * (1 - C₀)) * (v * v ^ (-C₀)) := by
    rw [hz₂, Real.mul_rpow (pow_nonneg hw_pos.le _) hv_pos.le, ← Real.rpow_natCast w,
      ← Real.rpow_mul hw_pos.le, show v ^ (1 - C₀) = v ^ (1 + -C₀) by ring_nf,
      Real.rpow_add hv_pos, Real.rpow_one]
  have hexp_le : w ^ ((d : ℝ) * (-C₀) + ((d + (k + 1) : ℕ) : ℝ) * (1 - C₀)) ≤ w ^ d :=
    (Real.rpow_natCast w d) ▸ Real.rpow_le_rpow_of_exponent_le hw.le (by push_cast; nlinarith)
  calc z₁ ^ (-C₀) * z₂ ^ (1 - C₀)
      = w ^ ((d : ℝ) * (-C₀) + ((d + (k + 1) : ℕ) : ℝ) * (1 - C₀)) *
          (v * (u ^ (-C₀) * v ^ (-C₀))) := by rw [hz₁_pow, hz₂_pow, Real.rpow_add hw_pos]; ring
    _ ≤ w ^ d * (v * (u ^ (-C₀) * v ^ (-C₀))) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ ≤ w ^ d * v * |w ^ (k + 1) - u / v| := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hdio (by positivity)
    _ = |z₂ - z₁| := hdiff

private lemma hasPolyGap_insert_of_diophantine {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    {c σ_inf w : ℝ} (hc_le : c ≤ 1) (hσ_ge : 1 ≤ σ_inf)
    (hgap : HasPolyGap (integerSeq hP hne) c (6 * σ_inf))
    (hw : 1 < w) (hP' : IsPrimeSet (insert w P))
    (hdio : ∀ u ∈ integers P, ∀ v ∈ integers P, ∀ k : ℕ,
      u ^ (-(3 * σ_inf)) * v ^ (-(3 * σ_inf)) ≤ |w ^ (k + 1) - u / v|) :
    HasPolyGap (integerSeq hP' (Set.insert_nonempty w P)) c (6 * σ_inf) := by
  let hne' := Set.insert_nonempty w P
  set ν := integerSeq hP hne; set ν' := integerSeq hP' hne'; set C₀ : ℝ := 3 * σ_inf
  have hC₀_ge : 1 ≤ C₀ := by dsimp [C₀]; linarith
  have hw_pos : 0 < w := zero_lt_one.trans hw
  refine ⟨hgap.c_pos, integerSeq_strictMono hP' hne', one_le_integerSeq hP' hne' 0, fun n ↦ ?_⟩
  have hν'1_ge : 1 ≤ ν' (n + 1) := one_le_integerSeq hP' hne' (n + 1)
  have hν'1_pos : 0 < ν' (n + 1) := integerSeq_pos hP' hne' (n + 1)
  have hν'n_pos : 0 < ν' n := integerSeq_pos hP' hne' n
  have hν'_lt : ν' n < ν' (n + 1) := integerSeq_strictMono hP' hne' (Nat.lt_succ_self n)
  have hrpow_C₀ : c * (ν' (n + 1)) ^ (-(6 * σ_inf)) ≤
      (ν' (n + 1)) ^ (-C₀) * (ν' (n + 1)) ^ (1 - C₀) := by
    calc c * (ν' (n + 1)) ^ (-(6 * σ_inf))
        ≤ 1 * (ν' (n + 1)) ^ (1 - 2 * C₀) :=
          mul_le_mul hc_le (Real.rpow_le_rpow_of_exponent_le hν'1_ge (by dsimp [C₀]; linarith))
            (Real.rpow_nonneg hν'1_pos.le _) zero_le_one
      _ = (ν' (n + 1)) ^ (-C₀) * (ν' (n + 1)) ^ (1 - C₀) := by
          rw [one_mul, ← Real.rpow_add hν'1_pos]; congr 1; ring
  have hexp : ∀ r : ℕ, ∃ a m : ℕ, ν' r = w ^ a * ν m := fun r ↦ by
    obtain ⟨a, y, hy, heq⟩ :=
      exists_pow_mul_mem_integers_insert (integerSeq_mem_integers hP' hne' r)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, ν m = y := by rw [← Set.mem_range, range_integerSeq hP hne]; exact hy
    exact ⟨a, m, heq⟩
  obtain ⟨a, m, ha_eq⟩ := hexp (n + 1); obtain ⟨b, l, hb_eq⟩ := hexp n
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    have hd := diophantine_prod_le_abs_sub_unit hw hC₀_ge (integerSeq_pos hP hne m)
      (integerSeq_pos hP hne l) ha_eq hb_eq
      (hdio _ (integerSeq_mem_integers hP hne m) _ (integerSeq_mem_integers hP hne l) k)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hν'_lt)] at hd
    exact (hrpow_C₀.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hν'n_pos hν'_lt.le (by linarith))
      (Real.rpow_nonneg hν'1_pos.le _))).trans hd
  · have hlm_lt : l < m := (integerSeq_strictMono hP hne).lt_iff_lt.mp
      (lt_of_mul_lt_mul_left (ha_eq ▸ hb_eq ▸ hν'_lt) (pow_nonneg hw_pos.le a))
    obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hl_le : ν l ≤ ν m₀ := (integerSeq_strictMono hP hne).monotone (Nat.le_of_lt_succ hlm_lt)
    have hwa_rpow : (w ^ a) ^ (-(6 * σ_inf)) ≤ w ^ a :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hw.le) (by linarith)).trans_eq
        (Real.rpow_one _)
    calc c * (ν' (n + 1)) ^ (-(6 * σ_inf))
        = c * ((w ^ a) ^ (-(6 * σ_inf)) * (ν (m₀ + 1)) ^ (-(6 * σ_inf))) := by
          rw [ha_eq, Real.mul_rpow (pow_nonneg hw_pos.le a) (integerSeq_pos hP hne (m₀ + 1)).le]
      _ ≤ w ^ a * (c * (ν (m₀ + 1)) ^ (-(6 * σ_inf))) := by
          nlinarith [mul_le_mul_of_nonneg_right hwa_rpow
            (Real.rpow_nonneg (integerSeq_pos hP hne (m₀ + 1)).le (-(6 * σ_inf))), hgap.c_pos]
      _ ≤ ν' (n + 1) - ν' n := by
          rw [ha_eq, hb_eq, ← mul_sub]
          exact mul_le_mul_of_nonneg_left (by linarith [hgap.gap_le m₀]) (pow_nonneg hw_pos.le a)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = b + (k + 1) := ⟨a - b - 1, by omega⟩
    have hd := diophantine_prod_le_abs_sub_unit hw hC₀_ge (integerSeq_pos hP hne l)
      (integerSeq_pos hP hne m) hb_eq ha_eq
      (hdio _ (integerSeq_mem_integers hP hne l) _ (integerSeq_mem_integers hP hne m) k)
    rw [abs_of_pos (sub_pos.mpr hν'_lt)] at hd
    exact (hrpow_C₀.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hν'n_pos hν'_lt.le (by linarith))
      (Real.rpow_nonneg hν'1_pos.le _))).trans hd

private lemma exists_good_prime_in_interval {P : Set ℝ} (hP : IsPrimeSet P)
    {ε σ_inf x : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hσ_ge : 4 ≤ σ_inf)
    (hx_ge : max 16 (16 * (2 * (1 - (1 + ε / 2)⁻¹)⁻¹)) ≤ x)
    (hsum1 : Summable (fun ν : integers P ↦ (ν : ℝ) ^ (-σ_inf)))
    (hsum4 : Summable (fun ν : integers P ↦ (ν : ℝ) ^ (-(σ_inf / 4))))
    (hprod : (∑' ν : {ν : integers P // 1 < (ν : ℝ)}, (ν.1 : ℝ) ^ (-σ_inf)) *
      (∑' ν : integers P, (ν : ℝ) ^ (-(σ_inf / 4))) ≤ 1) :
    ∃ w ∈ Set.Icc (x - x ^ (-(σ_inf / 2))) (x + x ^ (-(σ_inf / 2))),
      Real.log w ∉ Submodule.span ℚ (Real.log '' P) ∧
      ∀ u ∈ integers P, ∀ v ∈ integers P, ∀ k : ℕ,
        u ^ (-(3 * σ_inf)) * v ^ (-(3 * σ_inf)) ≤ |w ^ (k + 1) - u / v| := by
  have : Countable (integers P) := hP.countable_integers.to_subtype
  set x₀ : ℝ := 1 + ε / 2; have hx₀_gt : 1 < x₀ := by dsimp [x₀]; linarith
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans hx₀_gt
  set C_ε : ℝ := 2 * (1 - x₀⁻¹)⁻¹; have hx₀_inv_lt : x₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx₀_gt
  have hC_ε_pos : 0 < C_ε := mul_pos zero_lt_two (inv_pos.mpr (sub_pos.mpr hx₀_inv_lt))
  have hx16 : 16 ≤ x := (le_max_left 16 _).trans hx_ge
  have hxC : 16 * C_ε ≤ x := (le_max_right 16 _).trans hx_ge
  have hx_pos : 0 < x := by linarith
  set r_x : ℝ := x ^ (-(σ_inf / 2)); have hr_x_pos : 0 < r_x := Real.rpow_pos_of_pos hx_pos _
  have hr_x_le1 : r_x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  set I_x : Set ℝ := Set.Icc (x - r_x) (x + r_x)
  let center : ℝ → ℝ → ℕ → ℝ := fun u v k ↦ (u / v) ^ (1 / ((k + 1 : ℕ) : ℝ))
  let rad : ℝ → ℝ → ℕ → ℝ := fun u v k ↦ (x₀ ^ k)⁻¹ * u ^ (-σ_inf) * v ^ (-σ_inf)
  let Ω : ℝ → ℝ → ℕ → Set ℝ := fun u v k ↦
    Set.Icc (center u v k - rad u v k) (center u v k + rad u v k)
  let Idx := {ν : integers P // x / 2 ≤ (ν : ℝ)} × {μ : integers P // 1 < (μ : ℝ)} × ℕ
  let N_bad : Set ℝ := ⋃ p : Idx, Ω p.1.1 p.2.1.1 p.2.2
  have htail_nu : Summable (fun ν : {ν : integers P // x / 2 ≤ (ν : ℝ)} ↦ (ν.1 : ℝ) ^ (-σ_inf)) ∧
      (∑' ν : {ν : integers P // x / 2 ≤ (ν : ℝ)}, (ν.1 : ℝ) ^ (-σ_inf)) ≤
        (8 / x) * r_x * ∑' ν : integers P, (ν : ℝ) ^ (-(σ_inf / 4)) := by
    have hsub1 : Summable (fun ν : {ν : integers P // x / 2 ≤ (ν : ℝ)} ↦ (ν.1 : ℝ) ^ (-σ_inf)) :=
      hsum1.subtype _
    have hsub4 : Summable (fun ν : {ν : integers P // x / 2 ≤ (ν : ℝ)} ↦
        (ν.1 : ℝ) ^ (-(σ_inf / 4))) := hsum4.subtype _
    have hpow_split : (x / 2) ^ (-(3 * σ_inf / 4)) ≤ (8 / x) * r_x := by
      have hid : (x / 2) ^ (-(3 * σ_inf / 4)) = (x / 8) ^ (-(σ_inf / 4)) * r_x := by
        have h1 : (x / 2) ^ (-(3 * σ_inf / 4)) =
            x ^ (-(3 * σ_inf / 4)) * (2 : ℝ) ^ (3 * (σ_inf / 4)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 2; ring
        have h2 : (2 : ℝ) ^ (3 * (σ_inf / 4)) = (8 : ℝ) ^ (σ_inf / 4) := by
          rw [Real.rpow_mul (by norm_num)]; norm_num
        have h3 : (x / 8) ^ (-(σ_inf / 4)) * r_x =
            (8 : ℝ) ^ (σ_inf / 4) * x ^ (-(3 * σ_inf / 4)) := by
          dsimp only [r_x]
          rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num), Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), neg_neg, mul_comm (x ^ (-(σ_inf / 4))), mul_assoc,
            ← Real.rpow_add hx_pos]; congr 2; ring
        rw [h1, h2, h3, mul_comm]
      have hx8_le : (x / 8) ^ (-(σ_inf / 4)) ≤ 8 / x :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -(σ_inf / 4) ≤ -1)).trans_eq
          (by rw [Real.rpow_neg_one, inv_div])
      rw [hid]; exact mul_le_mul_of_nonneg_right hx8_le hr_x_pos.le
    have hterm_le : ∀ ν : {ν : integers P // x / 2 ≤ (ν : ℝ)},
        (ν.1 : ℝ) ^ (-σ_inf) ≤ (8 / x) * r_x * (ν.1 : ℝ) ^ (-(σ_inf / 4)) := fun ν ↦ by
      have hν_pos : 0 < (ν.1 : ℝ) := by linarith [ν.2]
      rw [show -σ_inf = -(3 * σ_inf / 4) + -(σ_inf / 4) by ring, Real.rpow_add hν_pos]
      exact mul_le_mul
        ((Real.rpow_le_rpow_of_nonpos (by positivity) ν.2 (by linarith)).trans hpow_split)
        le_rfl (Real.rpow_nonneg hν_pos.le _) (by positivity)
    have htsum_sub4 : (∑' ν : {ν : integers P // x / 2 ≤ (ν : ℝ)}, (ν.1 : ℝ) ^ (-(σ_inf / 4))) ≤
        ∑' ν : integers P, (ν : ℝ) ^ (-(σ_inf / 4)) := by
      let S_half : Set (integers P) := {ν | x / 2 ≤ (ν : ℝ)}
      have hsp := hsum4.tsum_subtype_add_tsum_subtype_compl S_half
      have hnn : 0 ≤ ∑' ν : ↑S_halfᶜ, (ν.1 : ℝ) ^ (-(σ_inf / 4)) :=
        tsum_nonneg fun ν ↦ Real.rpow_nonneg (hP.pos_of_mem_integers ν.1.2).le _
      change (∑' ν : S_half, (ν.1 : ℝ) ^ (-(σ_inf / 4))) ≤ _; linarith
    refine ⟨hsub1, (hsub1.tsum_le_tsum hterm_le (hsub4.mul_left _)).trans ?_⟩
    rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left htsum_sub4 (by positivity)
  have hvol_bad : volume N_bad < volume I_x := by
    have hsum_mu : Summable (fun μ : {μ : integers P // 1 < (μ : ℝ)} ↦ (μ.1 : ℝ) ^ (-σ_inf)) :=
      hsum1.subtype _
    have hsum_k := (summable_geometric_of_lt_one (inv_nonneg.mpr hx₀_pos.le) hx₀_inv_lt).mul_left 2
    have htsum_k : (∑' k : ℕ, 2 * (x₀⁻¹) ^ k) = C_ε := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hx₀_pos.le) hx₀_inv_lt]
    have hvol_Ω : ∀ p : Idx, volume (Ω p.1.1 p.2.1.1 p.2.2) =
        ENNReal.ofReal ((p.1.1 : ℝ) ^ (-σ_inf)) *
          (ENNReal.ofReal ((p.2.1.1 : ℝ) ^ (-σ_inf)) *
            ENNReal.ofReal (2 * (x₀⁻¹) ^ p.2.2)) := fun p ↦ by
      rw [Real.volume_Icc, show center p.1.1 p.2.1.1 p.2.2 + rad p.1.1 p.2.1.1 p.2.2 -
        (center p.1.1 p.2.1.1 p.2.2 - rad p.1.1 p.2.1.1 p.2.2) =
          (p.1.1 : ℝ) ^ (-σ_inf) * ((p.2.1.1 : ℝ) ^ (-σ_inf) * (2 * (x₀⁻¹) ^ p.2.2)) by
        dsimp [rad]; rw [inv_pow]; ring,
        ENNReal.ofReal_mul (Real.rpow_nonneg (hP.pos_of_mem_integers p.1.1.2).le _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (hP.pos_of_mem_integers p.2.1.1.2).le _)]
    have hμ_nn : 0 ≤ ∑' μ : {μ : integers P // 1 < (μ : ℝ)}, (μ.1 : ℝ) ^ (-σ_inf) :=
      tsum_nonneg fun μ ↦ Real.rpow_nonneg (hP.pos_of_mem_integers μ.1.2).le _
    have hν_nn : 0 ≤ ∑' ν : {ν : integers P // x / 2 ≤ (ν : ℝ)}, (ν.1 : ℝ) ^ (-σ_inf) :=
      tsum_nonneg fun ν ↦ Real.rpow_nonneg (hP.pos_of_mem_integers ν.1.2).le _
    have htsum_eq : (∑' p : Idx, volume (Ω p.1.1 p.2.1.1 p.2.2)) =
        ENNReal.ofReal ((∑' ν : {ν : integers P // x / 2 ≤ (ν : ℝ)}, (ν.1 : ℝ) ^ (-σ_inf)) *
          ((∑' μ : {μ : integers P // 1 < (μ : ℝ)}, (μ.1 : ℝ) ^ (-σ_inf)) * C_ε)) := by
      simp_rw [hvol_Ω]; rw [tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, tsum_prod', ENNReal.tsum_mul_left]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_k, htsum_k]
      simp_rw [ENNReal.tsum_mul_right]
      rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun μ ↦ Real.rpow_nonneg (hP.pos_of_mem_integers μ.1.2).le _) hsum_mu,
        ← ENNReal.ofReal_tsum_of_nonneg
          (fun ν ↦ Real.rpow_nonneg (hP.pos_of_mem_integers ν.1.2).le _) htail_nu.1,
        ← ENNReal.ofReal_mul hμ_nn, ← ENNReal.ofReal_mul hν_nn]
    have h8C : (8 / x) * C_ε ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div]; exact (div_le_iff₀ hx_pos).mpr (by linarith)
    have hν4_nn : 0 ≤ ∑' ν : integers P, (ν : ℝ) ^ (-(σ_inf / 4)) :=
      tsum_nonneg fun ν ↦ Real.rpow_nonneg (hP.pos_of_mem_integers ν.2).le _
    have hreal_lt : (∑' ν : {ν : integers P // x / 2 ≤ (ν : ℝ)}, (ν.1 : ℝ) ^ (-σ_inf)) *
        ((∑' μ : {μ : integers P // 1 < (μ : ℝ)}, (μ.1 : ℝ) ^ (-σ_inf)) * C_ε) < 2 * r_x :=
      calc _ ≤ ((8 / x) * r_x * ∑' ν : integers P, (ν : ℝ) ^ (-(σ_inf / 4))) *
              ((∑' μ : {μ : integers P // 1 < (μ : ℝ)}, (μ.1 : ℝ) ^ (-σ_inf)) * C_ε) :=
            mul_le_mul_of_nonneg_right htail_nu.2 (mul_nonneg hμ_nn hC_ε_pos.le)
        _ = ((8 / x) * C_ε) * r_x *
              ((∑' μ : {μ : integers P // 1 < (μ : ℝ)}, (μ.1 : ℝ) ^ (-σ_inf)) *
                (∑' ν : integers P, (ν : ℝ) ^ (-(σ_inf / 4)))) := by ring
        _ ≤ (1 / 2) * r_x * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h8C hr_x_pos.le) hprod
            (mul_nonneg hμ_nn hν4_nn) (by positivity)
        _ < 2 * r_x := by linarith
    have hvol_Ix : volume I_x = ENNReal.ofReal (2 * r_x) := by rw [Real.volume_Icc]; congr 1; ring
    exact (measure_iUnion_le _).trans_lt
      (by rw [htsum_eq, hvol_Ix]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal_lt)
  obtain ⟨w, hw_Ix, hw_not_bad, hlog_w⟩ :
      ∃ w ∈ I_x, w ∉ N_bad ∧ Real.log w ∉ Submodule.span ℚ (Real.log '' P) := by
    by_contra! hall
    let spanSet := {z : ℝ | 1 < z ∧ Real.log z ∈ Submodule.span ℚ (Real.log '' P)}
    have hsub : I_x ⊆ N_bad ∪ spanSet := fun z hz ↦ by
      by_cases hzb : z ∈ N_bad
      · exact Or.inl hzb
      · exact Or.inr ⟨by linarith [hz.1], hall z hz hzb⟩
    exact not_lt_of_ge ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
      (by rw [volume_log_mem_span_eq_zero hP, add_zero]))) hvol_bad
  refine ⟨w, hw_Ix, hlog_w, fun u hu v hv k ↦ ?_⟩
  have hw_ge15 : 15 ≤ w := by linarith [hw_Ix.1]
  have hw_gt_x₀ : x₀ ≤ w := by dsimp [x₀]; linarith
  have hw_pos : 0 < w := by linarith
  have hu_ge1 : 1 ≤ u := hP.one_le_of_mem_integers hu; have hu_pos : 0 < u := by linarith
  have hv_ge1 : 1 ≤ v := hP.one_le_of_mem_integers hv; have hv_pos : 0 < v := by linarith
  by_contra! hlt
  by_cases huv1 : u = 1 ∧ v = 1
  · rcases huv1 with ⟨rfl, rfl⟩; simp only [div_one, Real.one_rpow, mul_one] at hlt
    have hw_pow : 15 ≤ w ^ (k + 1) := (by simp [hw_ge15] : (15 : ℝ) ≤ w ^ 1).trans
      (pow_le_pow_right₀ (by linarith) (Nat.succ_pos k))
    rw [abs_of_nonneg (by linarith)] at hlt; linarith
  · have hgt1_or : 1 < u ∨ 1 < v := by
      by_contra! hboth; exact huv1 ⟨le_antisymm hboth.1 hu_ge1, le_antisymm hboth.2 hv_ge1⟩
    have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu_ge1; have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv_ge1
    let u' : ℝ := u ^ 2 * v; let v' : ℝ := v ^ 2 * u
    have hu'_mem : u' ∈ integers P := (integers P).mul_mem ((integers P).pow_mem hu 2) hv
    have hv'_mem : v' ∈ integers P := (integers P).mul_mem ((integers P).pow_mem hv 2) hu
    have hu'_gt1 : 1 < u' := by rcases hgt1_or with hu1 | hv1 <;> change 1 < u ^ 2 * v <;> nlinarith
    have hv'_gt1 : 1 < v' := by rcases hgt1_or with hu1 | hv1 <;> change 1 < v ^ 2 * u <;> nlinarith
    have hdiv_eq : u' / v' = u / v := by dsimp [u', v']; field_simp [hu_pos.ne', hv_pos.ne']
    have hrpow_eq : u' ^ (-σ_inf) * v' ^ (-σ_inf) = u ^ (-(3 * σ_inf)) * v ^ (-(3 * σ_inf)) := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show u' * v' = (u * v) ^ (3 : ℕ) by dsimp [u', v']; ring,
        ← Real.rpow_natCast (u * v) 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (-σ_inf) = -(3 * σ_inf) by push_cast; ring,
        Real.mul_rpow hu_pos.le hv_pos.le]
    let c_val := center u' v' k; have hc_nn : 0 ≤ c_val := Real.rpow_nonneg (by positivity) _
    have hc_pow : c_val ^ (k + 1) = u / v := by
      dsimp [c_val, center]; rw [← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), Real.rpow_one, hdiv_eq]
    have hsub_le : |w - c_val| ≤ rad u' v' k := by
      have h1 := abs_sub_mul_pow_le_abs_pow_sub hw_pos.le hc_nn k; rw [hc_pow] at h1
      have h2 : |w - c_val| ≤ |w ^ (k + 1) - u / v| * (w ^ k)⁻¹ :=
        ((le_div_iff₀ (pow_pos hw_pos k)).mpr h1).trans_eq (div_eq_mul_inv ..)
      have hinv_le : (w ^ k)⁻¹ ≤ (x₀ ^ k)⁻¹ :=
        inv_anti₀ (pow_pos hx₀_pos k) (pow_le_pow_left₀ hx₀_pos.le hw_gt_x₀ k)
      exact (h2.trans (mul_le_mul (hrpow_eq ▸ hlt.le) hinv_le
        (inv_nonneg.mpr (pow_nonneg hw_pos.le k)) (by positivity))).trans_eq (by dsimp [rad]; ring)
    have hw_mem_Ω : w ∈ Ω u' v' k :=
      ⟨by linarith [(abs_le.mp hsub_le).1], by linarith [(abs_le.mp hsub_le).2]⟩
    have hrad_le1 : rad u' v' k ≤ 1 := by
      dsimp [rad]
      have hk1 : (x₀ ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx₀_gt.le)
      have hu1 : u' ^ (-σ_inf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu'_gt1.le (by linarith)
      have hv1 : v' ^ (-σ_inf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv'_gt1.le (by linarith)
      exact (mul_le_mul (mul_le_mul hk1 hu1 (by positivity) zero_le_one) hv1
        (by positivity) (by norm_num)).trans_eq (by ring)
    have hc_ge : x / 2 ≤ c_val := by linarith [hw_Ix.1, hw_mem_Ω.2]
    have hu'_ge_half : x / 2 ≤ u' := by
      have hpow_ge : x / 2 ≤ c_val ^ (k + 1) :=
        (le_self_pow₀ (by linarith) (Nat.succ_ne_zero k)).trans
          (pow_le_pow_left₀ (by positivity) hc_ge (k + 1))
      rw [hc_pow, ← hdiv_eq] at hpow_ge
      nlinarith [(le_div_iff₀ (zero_lt_one.trans hv'_gt1)).mp hpow_ge, hv'_gt1]
    exact hw_not_bad (Set.mem_iUnion.mpr
      ⟨(⟨⟨u', hu'_mem⟩, hu'_ge_half⟩, ⟨⟨v', hv'_mem⟩, hv'_gt1⟩, k), hw_mem_Ω⟩)

/-! ### 3. Order-Rank Pigeonhole Lemmas and Iterative Perturbation -/

private lemma sorted_le_of_forall_le {q' y : ℕ → ℝ} (hq' : StrictMono q') (π : ℕ ≃ ℕ)
    (hπ : ∀ k : ℕ, q' (π k) = y k) {n : ℕ} {U : ℝ} (hU : ∀ i ≤ n, y i ≤ U) :
    q' n ≤ U := by
  have hnot_sub : ¬ (Finset.range (n + 1)).map π.toEmbedding ⊆ Finset.range n := fun hsub ↦ by
    have hcard := Finset.card_le_card hsub; simp only [Finset.card_map, Finset.card_range] at hcard
    omega
  obtain ⟨m, hm_map, hm_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨i, hi_range, rfl⟩ := Finset.mem_map.mp hm_map
  exact (hq'.monotone (Nat.le_of_not_lt (Finset.mem_range.not.mp hm_not))).trans
    ((hπ i).trans_le (hU i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_range))))

private lemma le_sorted_of_forall_ge {q' y : ℕ → ℝ} (hq' : StrictMono q') (π : ℕ ≃ ℕ)
    (hπ : ∀ k : ℕ, q' (π k) = y k) {n : ℕ} {L : ℝ} (hL : ∀ j ≥ n, L ≤ y j) :
    L ≤ q' n := by
  have hnot_sub : ¬ (Finset.range (n + 1)).map π.symm.toEmbedding ⊆ Finset.range n := fun hsub ↦ by
    have hcard := Finset.card_le_card hsub; simp only [Finset.card_map, Finset.card_range] at hcard
    omega
  obtain ⟨j, hj_map, hj_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨k, hk_range, rfl⟩ := Finset.mem_map.mp hj_map
  calc L ≤ y (π.symm k) := hL (π.symm k) (Nat.le_of_not_lt (Finset.mem_range.not.mp hj_not))
    _ = q' k := by rw [← hπ (π.symm k), Equiv.apply_symm_apply]
    _ ≤ q' n := hq'.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range))

private lemma consecutive_gap_iff_forall_range {ν : ℕ → ℝ} (hmono : StrictMono ν) (c C : ℝ) :
    (∀ n : ℕ, c * (ν (n + 1)) ^ (-C) ≤ ν (n + 1) - ν n) ↔
      ∀ u ∈ Set.range ν, ∀ v ∈ Set.range ν, u < v → c * v ^ (-C) ≤ v - u :=
  ⟨fun h _ ⟨i, h₁⟩ _ ⟨j, h₂⟩ hij ↦ by
    subst h₁ h₂; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (by have := hmono.lt_iff_lt.mp hij; omega : j ≠ 0)
    linarith [h m, hmono.monotone (Nat.le_of_lt_succ (hmono.lt_iff_lt.mp hij))],
   fun h n ↦ h (ν n) ⟨n, rfl⟩ (ν (n + 1)) ⟨n + 1, rfl⟩ (hmono (Nat.lt_succ_self n))⟩

private lemma rpow_half_le_sub_one_of_ge_four {t : ℝ} (ht : 4 ≤ t) :
    t ^ (1 / 2 : ℝ) ≤ t - 1 := by
  have hsq : (t ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤ (t - 1) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith : 0 ≤ t)]; norm_num; nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by linarith) hsq

/-- Every strictly increasing sequence $q : \mathbb{N} \to \mathbb{R}$ with $1 < q_0$ and
$\sigma_c(\zeta_{\mathrm{range}(q)}) < \infty$ can be perturbed within $(q_n)^{-A}$ (for any
$A \in \mathbb{R}$) to a Beurling prime sequence $q'$ whose logarithmic Beurling integer frequencies
satisfy Bohr's condition. -/
theorem exists_isPrimeSeq_satisfiesBohrCondition_of_strictMono {q : ℕ → ℝ}
    (hq_mono : StrictMono q) (hq0 : 1 < q 0) (hσ : zetaAbscissa (Set.range q) < ⊤) (A : ℝ) :
    ∃ (q' : ℕ → ℝ) (hq' : IsPrimeSeq q'),
      SatisfiesBohrCondition
        (zetaFreqSeq hq'.isPrimeSet_range ⟨q' 0, Set.mem_range_self 0⟩) ∧
      ∀ n : ℕ, |q n - q' n| ≤ (q n) ^ (-A) := by
  classical
  obtain ⟨σ₀, hσ₀_ge, hsum_q⟩ := exists_summable_rpow_neg_of_zetaAbscissa_lt_top hq_mono hq0 hσ
  have hq_tendsto := tendsto_atTop_of_strictMono_zetaAbscissa_lt_top hq_mono hq0 hσ
  have hqn_gt1 : ∀ n : ℕ, 1 < q n := fun n ↦ hq0.trans_le (hq_mono.monotone (Nat.zero_le n))
  let ε : ℝ := min ((q 0 - 1) / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (div_pos (sub_pos.mpr hq0) zero_lt_two) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h1ε_lt_q0 : 1 + ε < q 0 := by linarith [min_le_left ((q 0 - 1) / 2) (1 / 2)]
  let B : ℝ := max 16 (16 * (2 * (1 - (1 + ε / 2)⁻¹)⁻¹))
  obtain ⟨N_raw, hN_raw⟩ := (tendsto_atTop.mp hq_tendsto B).exists_forall_of_atTop
  let N₀ : ℕ := max N_raw 1; have hN₀_pos : 1 ≤ N₀ := le_max_right N_raw 1
  have hB_le_q : ∀ n : ℕ, N₀ ≤ n → B ≤ q n := fun n hn ↦ hN_raw n ((le_max_left _ _).trans hn)
  let gap₀ : ℝ := (q N₀ - q (N₀ - 1)) / 3
  have hgap₀_pos : 0 < gap₀ :=
    div_pos (sub_pos.mpr (hq_mono (by omega : N₀ - 1 < N₀))) (by norm_num)
  let r_init : Fin N₀ → ℝ := fun i ↦ min ((q i.1) ^ (-A)) (min ((q 0 - (1 + ε)) / 2) gap₀)
  have hr_init_pos : ∀ i : Fin N₀, 0 < r_init i := fun i ↦
    lt_min (Real.rpow_pos_of_pos (zero_lt_one.trans (hqn_gt1 i.1)) _)
      (lt_min (by linarith) hgap₀_pos)
  obtain ⟨y_init, hy_init_mono, _, hy_init_dist, hP_init, hbohr_init⟩ :=
    exists_fin_isPrimeSet_satisfiesBohrCondition N₀
      (q := fun i : Fin N₀ ↦ q i.1) (fun i j hij ↦ hq_mono hij) (fun i ↦ hqn_gt1 i.1) hr_init_pos
  have hne_init : (Set.range y_init).Nonempty := ⟨y_init ⟨0, hN₀_pos⟩, ⟨0, hN₀_pos⟩, rfl⟩
  obtain ⟨c_init, C_init, hgap_init⟩ :=
    (satisfiesBohrCondition_zetaFreqSeq_iff_exists_hasPolyGap hP_init hne_init).mp
      (hbohr_init hne_init)
  let c : ℝ := min c_init 1; have hc_pos : 0 < c := lt_min hgap_init.c_pos zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right _ _
  have hy_init_gt : ∀ i : Fin N₀, 1 + ε < y_init i := fun i ↦ by
    have := (min_le_right ((q i.1) ^ (-A)) _).trans (min_le_left ((q 0 - (1 + ε)) / 2) gap₀)
    linarith [(abs_le.mp (hy_init_dist i)).2, hq_mono.monotone (Nat.zero_le i.1)]
  have hy_init_upper : ∀ i : Fin N₀, y_init i ≤ q N₀ - 2 * gap₀ := fun i ↦ by
    have hr : r_init i ≤ gap₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hqi : q i.1 ≤ q (N₀ - 1) := hq_mono.monotone (by omega : i.1 ≤ N₀ - 1)
    dsimp [gap₀] at hr ⊢; linarith [(abs_le.mp (hy_init_dist i)).1]
  obtain ⟨σ_inf, hσ_ge4, hA_le_half, hC_init_le, hgap_qN₀, h8σ₀_le, hsum_init_small,
      hsum_tail_small⟩ :
      ∃ σ_inf : ℝ, 4 ≤ σ_inf ∧ A ≤ σ_inf / 2 ∧ C_init ≤ 6 * σ_inf ∧
        (q N₀) ^ (-(σ_inf / 2)) ≤ gap₀ ∧ σ₀ ≤ σ_inf / 8 ∧
        (N₀ : ℝ) * (1 + ε) ^ (-(σ_inf / 4)) ≤ 1 / 12 ∧
        (q 0) ^ (-(σ_inf / 8)) * ((q 0) ^ σ₀ * ∑' n : ℕ, (q n) ^ (-σ₀)) ≤ 1 / 12 := by
    have ht1 : Tendsto (fun σ : ℝ ↦ (q N₀) ^ (-(σ / 2))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (hqn_gt1 N₀)).comp (tendsto_id.atTop_div_const zero_lt_two)
    have ht2 : Tendsto (fun σ : ℝ ↦ (N₀ : ℝ) * (1 + ε) ^ (-(σ / 4))) atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 1 < 1 + ε)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))).const_mul (N₀ : ℝ)
    have ht3 : Tendsto (fun σ : ℝ ↦
        (q 0) ^ (-(σ / 8)) * ((q 0) ^ σ₀ * ∑' n : ℕ, (q n) ^ (-σ₀))) atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hq0).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 8))).mul_const
          ((q 0) ^ σ₀ * ∑' n : ℕ, (q n) ^ (-σ₀))
    refine (?_ : ∀ᶠ σ : ℝ in atTop, _).exists
    filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (2 * A),
      eventually_ge_atTop (C_init / 6), eventually_ge_atTop (8 * σ₀),
      ht1.eventually (ge_mem_nhds hgap₀_pos),
      ht2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12)),
      ht3.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12))] with σ b1 b2 b3 b4 h1 h2 h3
    exact ⟨b1, by linarith, by linarith, h1, by linarith, h2, h3⟩
  obtain ⟨hsum8, htsum8⟩ := summable_and_tsum_rpow_neg_le hq_mono hq0 hsum_q h8σ₀_le
  have hgap_base : HasPolyGap (integerSeq hP_init hne_init) c (6 * σ_inf) :=
    ⟨hc_pos, integerSeq_strictMono hP_init hne_init, one_le_integerSeq hP_init hne_init 0,
      fun n ↦ (mul_le_mul (min_le_left c_init 1)
        (Real.rpow_le_rpow_of_exponent_le (one_le_integerSeq hP_init hne_init (n + 1))
          (neg_le_neg hC_init_le))
        (Real.rpow_nonneg (integerSeq_pos hP_init hne_init (n + 1)).le _)
        hgap_init.c_pos.le).trans (hgap_init.gap_le n)⟩
  let ValidSet : ℕ → Finset ℝ → Prop := fun m F ↦ F.Nonempty ∧
    ∑ p ∈ F, p ^ (-(σ_inf / 4)) ≤ 1 / 12 + ∑ k ∈ Finset.range m, (q (N₀ + k)) ^ (-(σ_inf / 8)) ∧
    ∃ hP : IsPrimeSet (F : Set ℝ), ∀ hne : (F : Set ℝ).Nonempty,
      HasPolyGap (integerSeq hP hne) c (6 * σ_inf)
  have hstep : ∀ (m : ℕ) (F : Finset ℝ), ValidSet m F →
      ∃ w : ℝ, w ∉ F ∧ |q (N₀ + m) - w| ≤ (q (N₀ + m)) ^ (-(σ_inf / 2)) ∧
        ValidSet (m + 1) (insert w F) := by
    rintro m F ⟨hF_ne, hF_sum, hPF, hgapF⟩
    have htail_m : ∑ k ∈ Finset.range m, (q (N₀ + k)) ^ (-(σ_inf / 8)) ≤ 1 / 12 := by
      rw [← Finset.sum_image (f := fun n ↦ (q n) ^ (-(σ_inf / 8))) (s := Finset.range m)
        (g := (N₀ + ·)) fun _ _ _ _ h ↦ Nat.add_left_cancel h]
      exact (hsum8.sum_le_tsum _ fun n _ ↦
        Real.rpow_nonneg (zero_lt_one.trans (hqn_gt1 n)).le _).trans (htsum8.trans hsum_tail_small)
    obtain ⟨hsum_z1, hsum_z4, hprod_z⟩ :=
      tsum_gt_one_mul_tsum_le_one F hPF (by linarith : 0 < σ_inf) (by linarith)
    obtain ⟨w, hw_Ix, hlog_w, hdio_w⟩ := exists_good_prime_in_interval hPF hε0 hε1 hσ_ge4
      (hB_le_q (N₀ + m) (Nat.le_add_right N₀ m)) hsum_z1 hsum_z4 hprod_z
    have hqm16 : 16 ≤ q (N₀ + m) := (le_max_left 16 _).trans (hB_le_q _ (Nat.le_add_right N₀ m))
    have hqm_pos : 0 < q (N₀ + m) := by linarith
    have hr_le1 : (q (N₀ + m)) ^ (-(σ_inf / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hw_gt1 : 1 < w := by linarith [hw_Ix.1]
    obtain ⟨hw_not_coe, hP_ins⟩ := isPrimeSet_insert_of_log_notMem_span hPF hw_gt1 hlog_w
    have hw_not_F : w ∉ F := Finset.mem_coe.not.mp hw_not_coe
    have hgap_ins := hasPolyGap_insert_of_diophantine hPF (Finset.coe_nonempty.mpr hF_ne)
      hc_le1 (by linarith) (hgapF (Finset.coe_nonempty.mpr hF_ne)) hw_gt1 hP_ins hdio_w
    have hw_rpow : w ^ (-(σ_inf / 4)) ≤ (q (N₀ + m)) ^ (-(σ_inf / 8)) :=
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hqm_pos _)
        ((rpow_half_le_sub_one_of_ge_four (by linarith : 4 ≤ q (N₀ + m))).trans
          (by linarith [hw_Ix.1]))
        (by linarith)).trans_eq (by rw [← Real.rpow_mul hqm_pos.le]; congr 1; ring)
    refine ⟨w, hw_not_F, abs_le.mpr ⟨by linarith [hw_Ix.2], by linarith [hw_Ix.1]⟩,
      Finset.insert_nonempty w F, ?_, by rwa [Finset.coe_insert], fun hne' ↦ ?_⟩
    · rw [Finset.sum_insert hw_not_F, Finset.sum_range_succ]; linarith
    · have hP_coe : IsPrimeSet ((insert w F : Finset ℝ) : Set ℝ) := by rwa [Finset.coe_insert]
      exact (eq_integerSeq hP_ins _ (integerSeq_strictMono hP_coe hne')
        ((range_integerSeq hP_coe hne').trans (by rw [Finset.coe_insert]))).symm ▸ hgap_ins
  let F₀ : Finset ℝ := Finset.univ.image y_init
  have hF₀_coe : (F₀ : Set ℝ) = Set.range y_init := by simp [F₀, Finset.coe_image]
  have hF₀_valid : ValidSet 0 F₀ := by
    refine ⟨⟨y_init ⟨0, hN₀_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_,
      hF₀_coe.symm ▸ hP_init, fun hne' ↦ ?_⟩
    · rw [Finset.sum_range_zero, add_zero,
        Finset.sum_image fun _ _ _ _ h ↦ hy_init_mono.injective h]
      exact (Finset.sum_le_sum (g := fun _ ↦ (1 + ε) ^ (-(σ_inf / 4))) fun i _ ↦
        Real.rpow_le_rpow_of_nonpos (by positivity) (hy_init_gt i).le (by linarith)).trans
          (by simpa using hsum_init_small)
    · have hP₀ : IsPrimeSet (F₀ : Set ℝ) := hF₀_coe.symm ▸ hP_init
      exact (eq_integerSeq hP_init hne_init (integerSeq_strictMono hP₀ hne')
        ((range_integerSeq hP₀ hne').trans (by rw [hF₀_coe]))).symm ▸ hgap_base
  let finState : ∀ m : ℕ, {F : Finset ℝ // ValidSet m F} := Nat.rec ⟨F₀, hF₀_valid⟩ fun m st ↦
    let hex := hstep m st.1 st.2
    ⟨insert (Classical.choose hex) st.1, (Classical.choose_spec hex).2.2⟩
  let nextElem : ℕ → ℝ := fun m ↦ Classical.choose (hstep m (finState m).1 (finState m).2)
  have hnext_spec : ∀ m : ℕ, nextElem m ∉ (finState m).1 ∧
      |q (N₀ + m) - nextElem m| ≤ (q (N₀ + m)) ^ (-(σ_inf / 2)) ∧
      (finState (m + 1)).1 = insert (nextElem m) (finState m).1 := fun m ↦
    let hs := Classical.choose_spec (hstep m (finState m).1 (finState m).2); ⟨hs.1, hs.2.1, rfl⟩
  let y : ℕ → ℝ := fun n ↦ if hn : n < N₀ then y_init ⟨n, hn⟩ else nextElem (n - N₀)
  have hy_init_eq : ∀ i : Fin N₀, y i.1 = y_init i := fun i ↦ dite_eq_left i.2
  have hy_dist : ∀ n : ℕ, N₀ ≤ n → |q n - y n| ≤ (q n) ^ (-(σ_inf / 2)) := fun n hn ↦ by
    simpa only [y, dite_eq_right (not_lt.mpr hn), Nat.add_sub_of_le hn] using
      (hnext_spec (n - N₀)).2.1
  have hfin_mem : ∀ (m : ℕ) (u : ℝ), u ∈ ((finState m).1 : Set ℝ) ↔ ∃ n, n < N₀ + m ∧ y n = u := by
    intro m u; induction m with
    | zero =>
      rw [Nat.add_zero]; change u ∈ (F₀ : Set ℝ) ↔ _; rw [hF₀_coe, Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, (hy_init_eq i).trans hi⟩,
        fun ⟨n, hn, hu⟩ ↦ ⟨⟨n, hn⟩, (hy_init_eq ⟨n, hn⟩).symm.trans hu⟩⟩
    | succ m ih =>
      rw [(hnext_spec m).2.2, Finset.coe_insert, Set.mem_insert_iff, ih]
      have hy_m : y (N₀ + m) = nextElem m := by simp [y]
      refine ⟨fun h ↦ ?_, fun ⟨n, hn, hu⟩ ↦ ?_⟩
      · rcases h with rfl | ⟨n, hn, rfl⟩
        exacts [⟨N₀ + m, by omega, hy_m⟩, ⟨n, by omega, rfl⟩]
      · subst hu; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hn) with rfl | hlt
        exacts [Or.inl hy_m, Or.inr ⟨n, hlt, rfl⟩]
  have hy_lt_ne : ∀ {i j : ℕ}, i < j → y i ≠ y j := fun {i j} hij heq ↦ by
    by_cases hj : j < N₀
    · rw [hy_init_eq ⟨i, hij.trans hj⟩, hy_init_eq ⟨j, hj⟩] at heq
      exact hij.ne (congrArg Fin.val (hy_init_mono.injective heq))
    · have hj_ge : N₀ ≤ j := not_lt.mp hj
      exact (hnext_spec (j - N₀)).1 (Finset.mem_coe.mp
        ((hfin_mem _ _).mpr ⟨i, by omega, heq.trans (dite_eq_right hj)⟩))
  have hy_inj : Function.Injective y := fun i j heq ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    exacts [False.elim (hy_lt_ne hlt heq), rfl, False.elim (hy_lt_ne hgt heq.symm)]
  have hy_tendsto : Tendsto y atTop atTop := by
    rw [tendsto_atTop_atTop]; intro K
    obtain ⟨M, hM⟩ := (tendsto_atTop.mp hq_tendsto (K + 2)).exists_forall_of_atTop
    refine ⟨max M N₀, fun n hn ↦ ?_⟩
    have hnN₀ : N₀ ≤ n := (le_max_right M N₀).trans hn
    have : (q n) ^ (-(σ_inf / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hqn_gt1 n).le (by linarith)
    linarith [(abs_le.mp (hy_dist n hnN₀)).2, hM n ((le_max_left M N₀).trans hn)]
  let Y : Set ℝ := Set.range y
  have hY_gt1 : ∀ n : ℕ, 1 < y n := fun n ↦ by
    by_cases hn : n < N₀
    · rw [hy_init_eq ⟨n, hn⟩]; linarith [hy_init_gt ⟨n, hn⟩]
    · push Not at hn; have hqn16 : 16 ≤ q n := (le_max_left 16 _).trans (hB_le_q n hn)
      have : (q n) ^ (-(σ_inf / 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (hqn_gt1 n).le (by linarith)
      linarith [(abs_le.mp (hy_dist n hn)).2]
  have hsub_Y : ∀ m : ℕ, ((finState m).1 : Set ℝ) ⊆ Y := fun m u hu ↦
    let ⟨n, _, hnu⟩ := (hfin_mem m u).mp hu; ⟨n, hnu⟩
  have hsub_fin : ∀ {k m : ℕ}, k ≤ m → ((finState k).1 : Set ℝ) ⊆ ((finState m).1 : Set ℝ) :=
    fun hkm u hu ↦ let ⟨n, hn, hnu⟩ := (hfin_mem _ u).mp hu; (hfin_mem _ u).mpr ⟨n, by omega, hnu⟩
  have hY_prime : IsPrimeSet Y := by
    refine isPrimeSet_iff.mpr ⟨by rintro _ ⟨n, rfl⟩; exact hY_gt1 n, fun x ↦ ?_,
      linearIndependent_iff'.mpr fun s g hsum p₀ hp₀ ↦ ?_⟩
    · obtain ⟨K, hK⟩ := (tendsto_atTop.mp hy_tendsto (x + 1)).exists_forall_of_atTop
      refine ((Finset.range K).image y).finite_toSet.subset ?_
      rintro _ ⟨⟨n, rfl⟩, _, hyx⟩; simp only [Finset.coe_image, Finset.coe_range, Set.mem_image]
      exact ⟨n, Set.mem_Iio.mpr (by by_contra! hle; linarith [hK n hle]), rfl⟩
    · let idxOf : Y → ℕ := fun p ↦ Classical.choose p.2
      have hidx : ∀ p : Y, y (idxOf p) = p.1 := fun p ↦ Classical.choose_spec p.2
      let m := s.sup idxOf + 1; obtain ⟨hPm, _⟩ := (finState m).2.2.2
      have hp_mem : ∀ p ∈ s, p.1 ∈ ((finState m).1 : Set ℝ) := fun p hp ↦
        (hfin_mem m p.1).mpr ⟨idxOf p, by have := Finset.le_sup (f := idxOf) hp; omega, hidx p⟩
      let toFm : {p // p ∈ s} → ((finState m).1 : Set ℝ) := fun p ↦ ⟨p.1.1, hp_mem p.1 p.2⟩
      have htoFm_inj : ∀ a ∈ s.attach, ∀ b ∈ s.attach, toFm a = toFm b → a = b := fun _ _ _ _ h ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : ((finState m).1 : Set ℝ) → ℝ) h))
      let sm : Finset ((finState m).1 : Set ℝ) := s.attach.image toFm
      let gm : ((finState m).1 : Set ℝ) → ℚ := fun q ↦ g ⟨q.1, hsub_Y m q.2⟩
      have hsum_m : ∑ q ∈ sm, gm q • Real.log q.1 = 0 := by
        rw [Finset.sum_image htoFm_inj, Finset.sum_congr rfl (g := fun x ↦ g x.1 • Real.log x.1.1)
          fun x _ ↦ by dsimp [gm, toFm], Finset.sum_attach s (fun p ↦ g p • Real.log p.1)]
        exact hsum
      simpa [gm, toFm] using linearIndependent_iff'.mp hPm.linearIndependent_log sm gm hsum_m
        (toFm ⟨p₀, hp₀⟩) (Finset.mem_image.mpr ⟨⟨p₀, hp₀⟩, Finset.mem_attach _ _, rfl⟩)
  have hY_ne : Y.Nonempty := ⟨y 0, 0, rfl⟩
  have hY_gap : HasPolyGap (integerSeq hY_prime hY_ne) c (6 * σ_inf) := by
    refine ⟨hc_pos, integerSeq_strictMono hY_prime hY_ne, one_le_integerSeq hY_prime hY_ne 0, ?_⟩
    rw [consecutive_gap_iff_forall_range (integerSeq_strictMono hY_prime hY_ne)]
    have hint_stage : ∀ z ∈ integers Y, ∃ m : ℕ, z ∈ integers ((finState m).1 : Set ℝ) := by
      intro z hz; rw [mem_integers_iff] at hz
      induction hz using Submonoid.closure_induction with
      | mem p hp =>
        obtain ⟨n, rfl⟩ := hp
        exact ⟨n + 1, subset_integers _ ((hfin_mem (n + 1) _).mpr ⟨n, by omega, rfl⟩)⟩
      | one => exact ⟨0, one_mem_integers _⟩
      | mul _ _ _ _ iha ihb =>
        obtain ⟨m₁, hm₁⟩ := iha; obtain ⟨m₂, hm₂⟩ := ihb
        exact ⟨max m₁ m₂, (integers _).mul_mem (integers_mono (hsub_fin (le_max_left _ _)) hm₁)
          (integers_mono (hsub_fin (le_max_right _ _)) hm₂)⟩
    intro u hu v hv huv; rw [range_integerSeq hY_prime hY_ne] at hu hv
    obtain ⟨m₁, hu_m⟩ := hint_stage u hu; obtain ⟨m₂, hv_m⟩ := hint_stage v hv
    let m := max m₁ m₂; obtain ⟨hPm, hgap_m⟩ := (finState m).2.2.2
    have hne_m : ((finState m).1 : Set ℝ).Nonempty := Finset.coe_nonempty.mpr (finState m).2.1
    exact (consecutive_gap_iff_forall_range (integerSeq_strictMono hPm hne_m) _ _).mp
      (hgap_m hne_m).gap_le u
      ((range_integerSeq hPm hne_m).symm ▸ integers_mono (hsub_fin (le_max_left _ _)) hu_m) v
      ((range_integerSeq hPm hne_m).symm ▸ integers_mono (hsub_fin (le_max_right _ _)) hv_m) huv
  obtain ⟨q', ⟨hq', hq'_range⟩, _⟩ :=
    hY_prime.exists_unique_isPrimeSeq (Set.infinite_range_of_injective hy_inj)
  let hq'_ne : (Set.range q').Nonempty := ⟨q' 0, Set.mem_range_self 0⟩
  have hbohr_q' : SatisfiesBohrCondition (zetaFreqSeq hq'.isPrimeSet_range hq'_ne) := by
    have heq := eq_integerSeq hY_prime hY_ne (integerSeq_strictMono hq'.isPrimeSet_range hq'_ne)
      ((range_integerSeq hq'.isPrimeSet_range hq'_ne).trans (by rw [hq'_range]))
    exact (satisfiesBohrCondition_zetaFreqSeq_iff_exists_hasPolyGap
      hq'.isPrimeSet_range hq'_ne).mpr ⟨c, 6 * σ_inf, heq.symm ▸ hY_gap⟩
  have hy_in_q' : ∀ k : ℕ, y k ∈ Set.range q' := fun k ↦ by rw [hq'_range]; exact ⟨k, rfl⟩
  have hq'_in_y : ∀ k : ℕ, q' k ∈ Set.range y := fun k ↦ by
    change q' k ∈ Y; rw [← hq'_range]; exact ⟨k, rfl⟩
  let πFun : ℕ → ℕ := fun k ↦ Classical.choose (hy_in_q' k)
  have hπ : ∀ k : ℕ, q' (πFun k) = y k := fun k ↦ Classical.choose_spec (hy_in_q' k)
  let π : ℕ ≃ ℕ := Equiv.ofBijective πFun
    ⟨fun a b hab ↦ hy_inj ((hπ a).symm.trans ((congrArg q' hab).trans (hπ b))), fun n ↦ by
      obtain ⟨k, hk⟩ := hq'_in_y n
      exact ⟨k, hq'.strictMono.injective ((hπ k).trans hk)⟩⟩
  have hπ_eq : ∀ k : ℕ, q' (π k) = y k := hπ
  have hy_sep : ∀ i < N₀, ∀ j ≥ N₀, y i < y j := fun i hi j hj ↦ by
    have hyi : y i ≤ q N₀ - 2 * gap₀ := by rw [hy_init_eq ⟨i, hi⟩]; exact hy_init_upper ⟨i, hi⟩
    have hmon_lo := sub_rpow_neg_le_sub_rpow_neg (zero_lt_one.trans (hqn_gt1 N₀))
      (hq_mono.monotone hj) (by linarith : 0 < σ_inf / 2)
    linarith [(abs_le.mp (hy_dist j hj)).2]
  refine ⟨q', hq', hbohr_q', fun n ↦ ?_⟩
  by_cases hn : n < N₀
  · have hle_u : q' n ≤ y n := sorted_le_of_forall_le hq'.strictMono π hπ_eq fun i hi ↦ by
      rw [hy_init_eq ⟨i, by omega⟩, hy_init_eq ⟨n, hn⟩]; exact hy_init_mono.monotone hi
    have hle_l : y n ≤ q' n := le_sorted_of_forall_ge hq'.strictMono π hπ_eq fun j hj ↦ by
      by_cases hjN : j < N₀
      · rw [hy_init_eq ⟨n, hn⟩, hy_init_eq ⟨j, hjN⟩]; exact hy_init_mono.monotone hj
      · exact (hy_sep n hn j (Nat.le_of_not_lt hjN)).le
    rw [(le_antisymm hle_u hle_l).trans (hy_init_eq ⟨n, hn⟩)]
    exact (hy_init_dist ⟨n, hn⟩).trans (min_le_left _ _)
  · push Not at hn; let M := σ_inf / 2; have hM_ge2 : 2 ≤ M := by dsimp [M]; linarith
    have hqn16 : 16 ≤ q n := (le_max_left 16 _).trans (hB_le_q n hn)
    have hle_u : q' n ≤ q n + (q n) ^ (-M) :=
      sorted_le_of_forall_le hq'.strictMono π hπ_eq fun i hi ↦ by
        by_cases hiN : i < N₀
        · have hyi : y i ≤ q N₀ - 2 * gap₀ := by rw [hy_init_eq ⟨i, hiN⟩]; exact hy_init_upper _
          linarith [hq_mono.monotone hn, Real.rpow_pos_of_pos (by linarith : 0 < q n) (-M)]
        · push Not at hiN
          exact (by linarith [(abs_le.mp (hy_dist i hiN)).1] : y i ≤ q i + (q i) ^ (-M)).trans
            (add_rpow_neg_le_add_rpow_neg ((le_max_left 16 _).trans (hB_le_q i hiN))
              (hq_mono.monotone hi) hM_ge2)
    have hle_l : q n - (q n) ^ (-M) ≤ q' n :=
      le_sorted_of_forall_ge hq'.strictMono π hπ_eq fun j hj ↦
        (sub_rpow_neg_le_sub_rpow_neg (by linarith) (hq_mono.monotone hj) (by linarith)).trans
          (by linarith [(abs_le.mp (hy_dist j (hn.trans hj))).2])
    exact (abs_le.mpr ⟨by linarith, by linarith⟩ : |q n - q' n| ≤ (q n) ^ (-M)).trans
      (Real.rpow_le_rpow_of_exponent_le (hqn_gt1 n).le (neg_le_neg hA_le_half))

/-- Every Beurling prime sequence $q : \mathbb{N} \to \mathbb{R}$ with
$\sigma_c(\zeta_{\mathrm{range}(q)}) < \infty$ can be perturbed within $(q_n)^{-A}$ (for any
$A \in \mathbb{R}$) to a Beurling prime sequence $q'$ whose logarithmic Beurling integer frequencies
satisfy Bohr's condition. -/
theorem exists_isPrimeSeq_satisfiesBohrCondition_le_rpow_neg {q : ℕ → ℝ}
    (hq : IsPrimeSeq q) (hσ : zetaAbscissa (Set.range q) < ⊤) (A : ℝ) :
    ∃ (q' : ℕ → ℝ) (hq' : IsPrimeSeq q'),
      SatisfiesBohrCondition
        (zetaFreqSeq hq'.isPrimeSet_range ⟨q' 0, Set.mem_range_self 0⟩) ∧
      ∀ n : ℕ, |q n - q' n| ≤ (q n) ^ (-A) :=
  exists_isPrimeSeq_satisfiesBohrCondition_of_strictMono hq.strictMono hq.one_lt_zero hσ A

end Papers.arxiv_2301_11782
