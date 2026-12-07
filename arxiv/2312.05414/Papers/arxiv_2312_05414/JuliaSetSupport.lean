module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaosong Liu, "Fisher zeros and critical
   behavior for the Ising model on Sierpinski gasket", arXiv:2312.05414v2,
   https://arxiv.org/abs/2312.05414. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2312_05414.UniversalDistance

import PaperLib.Dynamics.Complex.BrolinEquidistribution
import PaperLib.Dynamics.Complex.MandelbrotSet
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part II): Julia Set Bridge, Measure Support, and Strip Lemmas

Formalization of the Julia-set support characterization in Section 6.2 and Theorem 6.1 of
Shaosong Liu, *Fisher Zeros and its Critical Behavior for the
Ising Model on Sierpinski Gasket* (`arXiv:2312.05414v2`), together with Section 6.2 vertical-line
shift lemmas, vacuity/large-$n$ diagnostics for the two `f` vs. `h = f⁻¹` notation typos
(Lemma 6.7 and Definition 6.9 / Lemma 6.10), and sharp `invBranchH` repairs.

Using the Möbius conjugacy $\phi(x) = 4/(x - 1)$ between $f(x) = (x^2 - x + 4)/(x + 3)$ and
$g(z) = z^2 + z$, we invoke Brolin's equidistribution theorem (`Theorem 6.6`, proved
unconditionally in `PaperLib.Dynamics.Complex.BrolinEquidistribution` as
`Dynamics.brolin_equidistribution_quadratic` and its density corollary
`Dynamics.juliaSet_subset_closure_preimage_quadraticMap`), deduce backward-orbit density for $g$,
prove $\overline{\mathfrak{P}} = \mathcal{J}(f) \cup \mathfrak{P} =
\mathcal{J}(f) \cup \mathrm{allZerosSet}$, characterize the exact support of `muLimitPosMeasure`
and `muLimitMeasure.totalVariation` on `OnePoint ℂ`, prove Theorem 6.1 directly for
`muLimitPosMeasure.support`, and formalize Section 6.2 (Lemmas 6.7–6.8, Definition 6.9, and
Lemma 6.10) with vacuity/tail-failure diagnostics and sharp `invBranchH` repairs.

## Main declarations

- `Papers.arxiv_2312_05414.juliaSetRatF`: the Julia set $\mathcal{J}(f)$ via Möbius pullback.
- `Papers.arxiv_2312_05414.juliaSet_evalG_subset_closure_preimage_neg_two`:
  $\mathcal{J}(g) \subseteq \overline{\bigcup_{j \ge 0} g^{-j}(-2)}$ via Brolin equidistribution.
- `Papers.arxiv_2312_05414.closure_preimageSetP_diff_subset_juliaSetRatF`,
  `Papers.arxiv_2312_05414.closure_preimageSetP_eq_union`,
  `Papers.arxiv_2312_05414.polePreimageAt_subset_juliaSetRatF`,
  `Papers.arxiv_2312_05414.closure_preimageSetP_eq_juliaSetRatF_union_allZerosSet`:
  identities $\overline{\mathfrak{P}} = \mathcal{J}(f) \cup \mathfrak{P} =
  \mathcal{J}(f) \cup \mathrm{allZerosSet}$.
- `Papers.arxiv_2312_05414.support_muLimitPosMeasure_eq`,
  `Papers.arxiv_2312_05414.support_totalVariation_muLimitMeasure_eq`,
  `Papers.arxiv_2312_05414.coe_preimage_support_muLimitPosMeasure`,
  `Papers.arxiv_2312_05414.coe_preimage_support_muLimitPosMeasure_eq_allZeros`,
  `Papers.arxiv_2312_05414.exists_pos_dist_support_muLimitPosMeasure_nonnegReal`,
  `Papers.arxiv_2312_05414.exists_strip_support_muLimitPosMeasure`:
  measure-support characterization on `OnePoint ℂ` and Theorem 6.1 on `muLimitPosMeasure.support`.
- `Papers.arxiv_2312_05414.vertLine`, `Papers.arxiv_2312_05414.fatouShift`,
  `Papers.arxiv_2312_05414.fatouShift_comp_fatouCoordF`,
  `Papers.arxiv_2312_05414.image_fatouShift_vertLine`,
  `Papers.arxiv_2312_05414.re_ratF_le_of_mem_vertLine_eleven`,
  `Papers.arxiv_2312_05414.empty_inter_strip_ratF_eleven`,
  `Papers.arxiv_2312_05414.bounded_support_inter_strip_eleven_invBranchH`,
  `Papers.arxiv_2312_05414.bounded_support_inter_strip_eleven_sixteen`,
  `Papers.arxiv_2312_05414.re_iterate_ratF_eleven_lt_ten`,
  `Papers.arxiv_2312_05414.re_iterate_ratF_eleven_lt_two`,
  `Papers.arxiv_2312_05414.support_inter_re_gt_iterate_ratF_eleven_one_subset_rightHalfPlaneTen`,
  `Papers.arxiv_2312_05414.not_re_gt_iterate_ratF_eleven_subset_rightHalfPlaneTen`,
  `Papers.arxiv_2312_05414.not_support_inter_re_gt_iterate_ratF_eleven_subset_rightHalfPlaneTen`,
  `Papers.arxiv_2312_05414.rightShiftDomain`,
  `Papers.arxiv_2312_05414.rightShiftDomain_subset_rightHalfPlaneTen`,
  `Papers.arxiv_2312_05414.iterate_invBranchH_mapsTo_rightShiftDomain`,
  `Papers.arxiv_2312_05414.supportPartition`,
  `Papers.arxiv_2312_05414.supportPartition_zero`,
  `Papers.arxiv_2312_05414.supportPartition_of_pos`,
  `Papers.arxiv_2312_05414.supportPartition_union_eq_support`,
  `Papers.arxiv_2312_05414.supportPartition_subset_rightHalfPlaneTen`:
  Section 6.2 vertical lines, Fatou shift, vacuity/large-$n$ diagnostics, repaired support
  partition $\mathfrak{P}_n$ / $\mathfrak{P}_0$, and sharp `invBranchH` repairs.

## Source correspondence

- Section 6 (Theorem 6.1, support characterization and items 1–2):
  `juliaSetRatF`, `closure_preimageSetP_eq_union`,
  `closure_preimageSetP_eq_juliaSetRatF_union_allZerosSet`, `support_muLimitPosMeasure_eq`,
  `support_totalVariation_muLimitMeasure_eq`, `coe_preimage_support_muLimitPosMeasure_eq_allZeros`,
  `exists_pos_dist_support_muLimitPosMeasure_nonnegReal`,
  `exists_strip_support_muLimitPosMeasure`.
- Section 6.2 (Lemma 6.5): `closure_preimageSetP_diff_subset_juliaSetRatF`,
  `closure_preimageSetP_eq_union`, `coe_preimage_support_muLimitPosMeasure`,
  `polePreimageAt_subset_juliaSetRatF`.
- Section 6.2 (Theorem 6.6, Brolin): `Dynamics.brolin_equidistribution_quadratic`
  (in `PaperLib.Dynamics.Complex.BrolinEquidistribution`); specialized backward-orbit density
  corollary `juliaSet_evalG_subset_closure_preimage_neg_two`.
- Section 6.2 (Lemma 6.7, Lemma 6.8, Definition 6.9, Lemma 6.10):
  `vertLine`, `fatouShift`, `fatouShift_comp_fatouCoordF`, `image_fatouShift_vertLine`,
  `re_ratF_le_of_mem_vertLine_eleven`, `empty_inter_strip_ratF_eleven`,
  `bounded_support_inter_strip_eleven_invBranchH`, `bounded_support_inter_strip_eleven_sixteen`,
  `re_iterate_ratF_eleven_lt_ten`, `re_iterate_ratF_eleven_lt_two`,
  `support_inter_re_gt_iterate_ratF_eleven_one_subset_rightHalfPlaneTen`,
  `not_re_gt_iterate_ratF_eleven_subset_rightHalfPlaneTen`,
  `not_support_inter_re_gt_iterate_ratF_eleven_subset_rightHalfPlaneTen`,
  `rightShiftDomain`, `rightShiftDomain_subset_rightHalfPlaneTen`,
  `iterate_invBranchH_mapsTo_rightShiftDomain`, `supportPartition`,
  `supportPartition_zero`, `supportPartition_of_pos`, `supportPartition_union_eq_support`,
  `supportPartition_subset_rightHalfPlaneTen`.

## Formalization Notes

See `README.md#formalization-notes` for Section 6.2 (Lemma 6.7 and Definition 6.9 / Lemma 6.10).
-/

public section

namespace Papers.arxiv_2312_05414

open Complex Filter MeasureTheory Metric Set Topology
open scoped Papers.arxiv_2312_05414 OnePoint ENNReal NNReal

/-- The Julia set $\mathcal{J}(f)$ of $f(x) = (x^2 - x + 4)/(x + 3)$ on $\mathbb{C}$, defined by
pullback of $\mathcal{J}(z \mapsto z^2 + z)$ under the Möbius conjugacy $\phi(x) = 4/(x - 1)$. -/
@[expose] def juliaSetRatF : Set ℂ :=
  {x : ℂ | x ≠ 1 ∧ 4 / (x - 1) ∈ Dynamics.juliaSet (fun z : ℂ ↦ z ^ 2 + z)}

theorem juliaSetRatF_def :
    juliaSetRatF =
      {x : ℂ | x ≠ 1 ∧ 4 / (x - 1) ∈ Dynamics.juliaSet (fun z : ℂ ↦ z ^ 2 + z)} := rfl

@[simp, grind =]
theorem mem_juliaSetRatF {x : ℂ} :
    x ∈ juliaSetRatF ↔ x ≠ 1 ∧ 4 / (x - 1) ∈ Dynamics.juliaSet (fun z : ℂ ↦ z ^ 2 + z) :=
  Iff.rfl

private def quadG (z : ℂ) : ℂ := z ^ 2 + z

private lemma quadG_eq : quadG = fun z : ℂ ↦ z ^ 2 + z := rfl

/-- Brolin's backward-orbit density for $g(z) = z^2 + z$: $\mathcal{J}(g)$ lies in the closure
of $\bigcup_{j \ge 0} g^{-j}(-2)$, deduced via the affine conjugacy $z \mapsto z + 1/2$ from
`Dynamics.juliaSet_subset_closure_preimage_quadraticMap` at $c = 1/4$ (Section 6.2). -/
theorem juliaSet_evalG_subset_closure_preimage_neg_two :
    Dynamics.juliaSet (fun z : ℂ ↦ z ^ 2 + z) ⊆
      closure (⋃ j : ℕ, {w : ℂ | (fun z : ℂ ↦ z ^ 2 + z)^[j] w = -2}) := by
  have hconj :
      (fun z : ℂ ↦ (1 : ℂ) * z + 1 / 2) ⁻¹' Dynamics.juliaSet (Complex.quadraticMap (1 / 4)) =
        Dynamics.juliaSet (fun z : ℂ ↦ z ^ 2 + z) :=
    Dynamics.juliaSet_affine_conj one_ne_zero fun z ↦ by
      simp only [Complex.quadraticMap_def, one_mul]
      ring
  have hdens :
      Dynamics.juliaSet (Complex.quadraticMap (1 / 4)) ⊆
        closure (⋃ j : ℕ, {u : ℂ | (Complex.quadraticMap (1 / 4))^[j] u = -3 / 2}) :=
    Dynamics.juliaSet_subset_closure_preimage_quadraticMap (1 / 4) (-3 / 2) (Or.inl (by norm_num))
  have hiter_conj : ∀ (j : ℕ) (w : ℂ),
      (Complex.quadraticMap (1 / 4))^[j] (w + 1 / 2) =
        (fun z : ℂ ↦ z ^ 2 + z)^[j] w + 1 / 2 := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ k ih =>
        intro w
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih w,
          Complex.quadraticMap_def]
        ring
  intro w hw
  have hw_j : (1 : ℂ) * w + 1 / 2 ∈ Dynamics.juliaSet (Complex.quadraticMap (1 / 4)) := by
    rw [← hconj] at hw
    exact hw
  have hw_cl : w + 1 / 2 ∈
      closure (⋃ j : ℕ, {u : ℂ | (Complex.quadraticMap (1 / 4))^[j] u = -3 / 2}) := by
    simpa only [one_mul] using hdens hw_j
  have hcont : Continuous (fun u : ℂ ↦ u - 1 / 2) := continuous_id.sub continuous_const
  have himg := image_closure_subset_closure_image hcont
    (Set.mem_image_of_mem (fun u : ℂ ↦ u - 1 / 2) hw_cl)
  have heq_set :
      (fun u : ℂ ↦ u - 1 / 2) ''
          (⋃ j : ℕ, {u : ℂ | (Complex.quadraticMap (1 / 4))^[j] u = -3 / 2}) =
        ⋃ j : ℕ, {z : ℂ | (fun z : ℂ ↦ z ^ 2 + z)^[j] z = -2} := by
    ext z
    simp only [Set.mem_image, Set.mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨j, hj⟩, rfl⟩
      refine ⟨j, ?_⟩
      have hu : u = (u - 1 / 2) + 1 / 2 := by ring
      rw [hu, hiter_conj] at hj
      linear_combination hj
    · rintro ⟨j, hj⟩
      refine ⟨z + 1 / 2, ⟨j, ?_⟩, by ring⟩
      rw [hiter_conj, hj]
      norm_num
  rw [heq_set] at himg
  rwa [show w + 1 / 2 - 1 / 2 = w by ring] at himg

private lemma exists_const_or_strictMono_subseq_nat (k : ℕ → ℕ) :
    (∃ N : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, k (φ j) = N) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (k ∘ φ) := by
  classical
  by_cases hfin : (Set.range k).Finite
  · left
    have : Finite (Set.range k) := hfin
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨k n, ⟨n, rfl⟩⟩ : Set.range k))
    have hinf : {n : ℕ | k n = y.1}.Infinite :=
      (Set.infinite_coe_iff.mp hy).mono fun _ hn ↦ congrArg Subtype.val (mem_singleton_iff.mp hn)
    exact ⟨y.1, Nat.nth (fun n ↦ k n = y.1), Nat.nth_strictMono hinf,
      fun j ↦ Nat.nth_mem_of_infinite hinf j⟩
  · right
    have hinf : (Set.range k).Infinite := Set.not_finite.mp hfin
    have hchoose : ∀ M : ℕ, ∃ j > M, k M < k j := fun M ↦ by
      obtain ⟨y, ⟨j, rfl⟩, hy⟩ := hinf.exists_gt (Finset.sup (Finset.range (M + 1)) k)
      refine ⟨j, ?_, (Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_self M))).trans_lt
        hy⟩
      by_contra hle
      exact hy.not_ge
        (Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))))
    choose next hnext_gt hnext_k using hchoose
    let φ : ℕ → ℕ := fun j ↦ next^[j] 0
    refine ⟨φ, strictMono_nat_of_lt_succ fun j ↦ ?_, strictMono_nat_of_lt_succ fun j ↦ ?_⟩
    · simpa [φ, Function.iterate_succ_apply'] using hnext_gt (φ j)
    · simpa [φ, Function.iterate_succ_apply'] using hnext_k (φ j)

private lemma quadG_iterate_neg_one_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    quadG^[m] (-1) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  induction k with
  | zero => simp [quadG]
  | succ r ih => rw [Function.iterate_succ_apply', ih (by omega)]; simp [quadG]

private lemma quadG_iterate_neg_two_ge_two_pow {m : ℕ} (hm : 1 ≤ m) :
    ∃ a : ℝ, (2 : ℝ) ^ m ≤ a ∧ quadG^[m] (-2) = (a : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  induction k with
  | zero => exact ⟨2, by norm_num, by simp [quadG]; norm_num⟩
  | succ r ih =>
      obtain ⟨a, ha, heq⟩ := ih (by omega)
      have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (r + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      have ha2 : 2 ≤ a := le_trans hpow_ge ha
      refine ⟨a ^ 2 + a, ?_, ?_⟩
      · have hpow : (2 : ℝ) ^ (r + 1).succ = 2 * (2 : ℝ) ^ (r + 1) := by
          rw [Nat.succ_eq_add_one, pow_succ]
          ring
        rw [Nat.succ_eq_add_one] at ha
        nlinarith
      · rw [Function.iterate_succ_apply', heq]; simp [quadG]

private lemma mobius_conj_ratF_quadG {x : ℂ} (hx1 : x ≠ 1) (hx3 : x ≠ -3) :
    ratF x ≠ 1 ∧ 4 / (ratF x - 1) = quadG (4 / (x - 1)) := by
  have hx_sub1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hx_add3 : x + 3 ≠ 0 := fun h ↦ hx3 (eq_neg_of_add_eq_zero_left h)
  have hrat_sub1 : ratF x - 1 = (x - 1) ^ 2 / (x + 3) := by
    rw [ratF_apply, div_sub_one hx_add3]; congr 1; ring
  have hrat_ne1 : ratF x ≠ 1 := by
    intro h
    rw [sub_eq_zero.mpr h, eq_comm, div_eq_zero_iff] at hrat_sub1
    rcases hrat_sub1 with hsq | hden
    · exact pow_ne_zero 2 hx_sub1 hsq
    · exact hx_add3 hden
  refine ⟨hrat_ne1, ?_⟩
  rw [hrat_sub1]
  simp only [quadG]
  field_simp [hx_sub1, hx_add3]
  ring

private lemma mem_preimageAt_iff_quadG (j : ℕ) (x : ℂ) :
    x ∈ preimageAt j ↔ x ≠ 1 ∧ quadG^[j] (4 / (x - 1)) = -2 := by
  induction j generalizing x with
  | zero =>
      rw [mem_preimageAt_zero, Function.iterate_zero, id_eq]
      constructor
      · rintro rfl; exact ⟨by norm_num, by norm_num⟩
      · rintro ⟨hx1, hdiv⟩
        have hx_sub1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
        rw [div_eq_iff hx_sub1] at hdiv
        linear_combination (1 / 2 : ℂ) * hdiv
  | succ m ih =>
      rw [mem_preimageAt_succ, Function.iterate_succ_apply]
      constructor
      · rintro ⟨hx3, hrat_mem⟩
        obtain ⟨hrat_ne1, hconj⟩ := (ih (ratF x)).mp hrat_mem
        have hx1 : x ≠ 1 := fun h ↦ hrat_ne1 (by rw [h, ratF_apply]; norm_num)
        obtain ⟨_, hphi_eq⟩ := mobius_conj_ratF_quadG hx1 hx3
        rw [hphi_eq] at hconj
        exact ⟨hx1, hconj⟩
      · rintro ⟨hx1, hiter⟩
        have hx3 : x ≠ -3 := by
          intro h
          have hphi3 : 4 / ((-3 : ℂ) - 1) = -1 := by norm_num
          rw [h, hphi3, ← Function.iterate_succ_apply quadG m (-1),
            quadG_iterate_neg_one_eq_zero (Nat.succ_pos m)] at hiter
          norm_num at hiter
        obtain ⟨hrat_ne1, hphi_eq⟩ := mobius_conj_ratF_quadG hx1 hx3
        exact ⟨hx3, (ih (ratF x)).mpr ⟨hrat_ne1, by rw [hphi_eq]; exact hiter⟩⟩

private lemma mem_preimageSetP_iff_quadG {x : ℂ} :
    x ∈ preimageSetP ↔
      x ≠ 1 ∧ 4 / (x - 1) ∈ ⋃ j : ℕ, {w : ℂ | quadG^[j] w = -2} := by
  simp only [mem_preimageSetP, mem_preimageAt_iff_quadG, Set.mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨j, hx1, hj⟩ ↦ ⟨hx1, j, hj⟩, fun ⟨hx1, j, hj⟩ ↦ ⟨j, hx1, hj⟩⟩

/-- Unconditional inclusion
$\overline{\mathfrak{P}} \setminus \mathfrak{P} \subseteq \mathcal{J}(f)$:
every accumulation point of $\mathfrak{P}$ outside $\mathfrak{P}$ belongs to the Julia set of
$f$ (Section 6.2). -/
theorem closure_preimageSetP_diff_subset_juliaSetRatF :
    closure preimageSetP \ preimageSetP ⊆ juliaSetRatF := by
  let Qg : Set ℂ := ⋃ j : ℕ, {w : ℂ | quadG^[j] w = -2}
  intro x ⟨hx_cl, hx_notP⟩
  have hx1 : x ≠ 1 := by
    rintro rfl
    obtain ⟨w, hw_ball, hw_P⟩ := mem_closure_iff_nhds.mp hx_cl _
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
    exact Set.disjoint_left.mp disjoint_ball_one_half_allZerosSet hw_ball
      (preimageSetP_subset_allZerosSet hw_P)
  refine mem_juliaSetRatF.mpr ⟨hx1, ?_⟩
  obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hx_cl
  have hphi_cont : ContinuousAt (fun z : ℂ ↦ 4 / (z - 1)) x :=
    continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hx1)
  have hw_tendsto : Tendsto (fun n ↦ 4 / (u n - 1)) atTop (nhds (4 / (x - 1))) :=
    hphi_cont.tendsto.comp hu_tendsto
  have hw_mem : ∀ n, 4 / (u n - 1) ∈ Qg := fun n ↦ (mem_preimageSetP_iff_quadG.mp (hu_mem n)).2
  have hphix_notQ : 4 / (x - 1) ∉ Qg := fun hQ ↦
    hx_notP (mem_preimageSetP_iff_quadG.mpr ⟨hx1, hQ⟩)
  intro hfatou
  obtain ⟨V, hVo, _, hphix_V, hVext⟩ := hfatou
  have hj_ex : ∀ n : ℕ, ∃ j : ℕ, quadG^[j] (4 / (u n - 1)) = -2 := fun n ↦ by
    simpa [Qg] using hw_mem n
  choose j hj using hj_ex
  rcases exists_const_or_strictMono_subseq_nat j with ⟨N, ψ, hψ, hconst⟩ | ⟨ψ, hψ, hjψ⟩
  · have hlim_neg2 : Tendsto (fun r ↦ quadG^[N] (4 / (u (ψ r) - 1))) atTop (nhds (-2)) := by
      have heq : (fun r ↦ quadG^[N] (4 / (u (ψ r) - 1))) = fun _ ↦ (-2 : ℂ) := by
        funext r; rw [← hconst r]; exact hj (ψ r)
      rw [heq]; exact tendsto_const_nhds
    have hgN_cont : Continuous (quadG^[N]) := by
      rw [quadG_eq]; exact ((continuous_pow 2).add continuous_id).iterate N
    have hlim_val :
        Tendsto (fun r ↦ quadG^[N] (4 / (u (ψ r) - 1))) atTop (nhds (quadG^[N] (4 / (x - 1)))) :=
      (hgN_cont.tendsto _).comp (hw_tendsto.comp hψ.tendsto_atTop)
    exact hphix_notQ (Set.mem_iUnion.mpr ⟨N, tendsto_nhds_unique hlim_val hlim_neg2⟩)
  · obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
      ((hw_tendsto.comp hψ.tendsto_atTop) (hVo.mem_nhds hphix_V))
    let m : ℕ → ℕ := fun r ↦ j (ψ (r + R₀))
    let w : ℕ → ℂ := fun r ↦ 4 / (u (ψ (r + R₀)) - 1)
    have hm_mono : StrictMono m := fun a b hab ↦ hjψ (by omega)
    have hw_V : ∀ r : ℕ, w r ∈ V := fun r ↦ hR₀ (r + R₀) (by omega)
    obtain ⟨χ, hχ, ⟨hlim, _, hconv⟩ | hesc⟩ :=
      hVext (fun r ↦ quadG^[m r]) (fun r ↦ ⟨m r, by rw [← quadG_eq]⟩)
    · let z_star : ℂ := w (χ 0)
      have hconv_pt : Tendsto (fun k ↦ quadG^[m (χ k)] z_star) atTop (nhds (hlim z_star)) :=
        hconv.tendsto_at (hw_V (χ 0))
      have hnorm_top : Tendsto (fun k ↦ ‖quadG^[m (χ k)] z_star‖) atTop atTop := by
        refine Filter.tendsto_atTop.mpr fun B ↦ ?_
        obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
          ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) (eventually_ge_atTop B))
        refine Filter.eventually_atTop.mpr ⟨max K₀ 1, fun k hk ↦ ?_⟩
        have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
        have hstep : k + m (χ 0) ≤ m (χ k) := (hm_mono.comp hχ).add_le_nat k 0
        have hm_gt : m (χ 0) + k ≤ m (χ k) := by omega
        obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hm_gt
        let d := k + d'
        have hd_eq : m (χ k) = d + m (χ 0) := by omega
        have hkd : k ≤ d := by omega
        have hd1 : 1 ≤ d := by omega
        have hiter_split : quadG^[m (χ k)] z_star = quadG^[d] (-2) := by
          rw [hd_eq, Function.iterate_add_apply]
          have hbase : quadG^[m (χ 0)] z_star = -2 := hj (ψ (χ 0 + R₀))
          rw [hbase]
        obtain ⟨a, ha_pow, ha_eq⟩ := quadG_iterate_neg_two_ge_two_pow hd1
        rw [hiter_split, ha_eq, Complex.norm_real,
          Real.norm_of_nonneg (le_trans (by positivity) ha_pow)]
        have h2_mono : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hkd
        have hB : B ≤ (2 : ℝ) ^ k := hK₀ k (le_trans (le_max_left _ _) hk)
        linarith
      exact not_tendsto_nhds_of_tendsto_atTop hnorm_top (‖hlim z_star‖) hconv_pt.norm
    · let K : Set ℂ := insert (4 / (x - 1)) (Set.range fun k ↦ w (χ k))
      have hw_chi_lim : Tendsto (fun k ↦ w (χ k)) atTop (nhds (4 / (x - 1))) :=
        (hw_tendsto.comp hψ.tendsto_atTop).comp
          ((tendsto_add_atTop_nat R₀).comp hχ.tendsto_atTop)
      have hK_sub : K ⊆ V := by
        rintro y (rfl | ⟨k, rfl⟩)
        · exact hphix_V
        · exact hw_V (χ k)
      obtain ⟨k, hk⟩ := (hesc K hK_sub hw_chi_lim.isCompact_insert_range 3).exists
      have hle : 3 ≤ ‖quadG^[m (χ k)] (w (χ k))‖ := hk (w (χ k)) (Or.inr ⟨k, rfl⟩)
      rw [hj (ψ (χ k + R₀))] at hle
      have hnorm2 : ‖(-2 : ℂ)‖ = 2 := by
        rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonpos (by norm_num)]
        norm_num
      linarith

/-- **Section 6.2 (Lemma 6.5) & Theorem 6.1, support characterization**:
$\overline{\mathfrak{P}} = \mathcal{J}(f) \cup \mathfrak{P}$. -/
theorem closure_preimageSetP_eq_union :
    closure preimageSetP = juliaSetRatF ∪ preimageSetP := by
  apply Subset.antisymm
  · intro x hx
    by_cases hxP : x ∈ preimageSetP
    · exact Or.inr hxP
    · exact Or.inl (closure_preimageSetP_diff_subset_juliaSetRatF ⟨hx, hxP⟩)
  · rintro x (hxJ | hxP)
    · obtain ⟨hx1, hphixJ⟩ := mem_juliaSetRatF.mp hxJ
      have hphix_cl : 4 / (x - 1) ∈
          closure (⋃ j : ℕ, {w : ℂ | quadG^[j] w = -2}) := by
        simpa only [quadG_eq] using juliaSet_evalG_subset_closure_preimage_neg_two hphixJ
      obtain ⟨w, hw_mem, hw_tendsto⟩ := mem_closure_iff_seq_limit.mp hphix_cl
      have hphix_ne : 4 / (x - 1) ≠ 0 := div_ne_zero (by norm_num) (sub_ne_zero.mpr hx1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hw_tendsto.eventually_ne hphix_ne)
      let u : ℕ → ℂ := fun n ↦ 1 + 4 / w (n + N)
      have hu_mem : ∀ n : ℕ, u n ∈ preimageSetP := by
        intro n
        have hwn0 : w (n + N) ≠ 0 := hN (n + N) (by omega)
        have hu1 : u n ≠ 1 := by
          dsimp [u]; intro h
          have hdiv : 4 / w (n + N) = 0 := by linear_combination h
          exact (div_ne_zero (by norm_num) hwn0) hdiv
        have hphi_u : 4 / (u n - 1) = w (n + N) := by
          dsimp [u]; rw [add_sub_cancel_left]; field_simp [hwn0]
        exact mem_preimageSetP_iff_quadG.mpr ⟨hu1, by rw [hphi_u]; exact hw_mem (n + N)⟩
      have hu_tendsto : Tendsto u atTop (nhds x) := by
        have hcont : ContinuousAt (fun z : ℂ ↦ 1 + 4 / z) (4 / (x - 1)) :=
          continuousAt_const.add (continuousAt_const.div continuousAt_id hphix_ne)
        have hlim_eq : 1 + 4 / (4 / (x - 1)) = x := by
          have hx_sub1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
          field_simp [hx_sub1]; ring
        rw [← hlim_eq]
        exact (hcont.tendsto.comp hw_tendsto).comp (tendsto_add_atTop_nat N)
      exact mem_closure_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)
    · exact subset_closure hxP

/-- Unconditional membership $0 \in \mathcal{J}(z \mapsto z^2 + z)$ under standard Lean axioms. -/
theorem zero_mem_juliaSet_evalG :
    (0 : ℂ) ∈ Dynamics.juliaSet (fun z : ℂ ↦ z ^ 2 + z) := by
  let g : ℂ → ℂ := fun z ↦ z ^ 2 + z
  let rg : ℝ → ℝ := fun t ↦ t ^ 2 + t
  have hreal_iter : ∀ (n : ℕ) (t : ℝ), g^[n] (t : ℂ) = (rg^[n] t : ℂ) := by
    intro n t
    induction n with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp [g, rg]
  have hreal_ge : ∀ (n : ℕ) {t : ℝ}, 0 < t → t + (n : ℝ) * t ^ 2 ≤ rg^[n] t := by
    intro n t ht
    induction n with
    | zero => simp
    | succ m ih =>
        have hm_pos : 0 < rg^[m] t := by
          have : 0 ≤ (m : ℝ) * t ^ 2 := by positivity
          linarith
        have hsq : t ^ 2 ≤ (rg^[m] t) ^ 2 := by
          have : t ≤ rg^[m] t := by linarith [show 0 ≤ (m : ℝ) * t ^ 2 by positivity]
          nlinarith
        rw [Function.iterate_succ_apply']
        dsimp only [rg]
        push_cast
        linarith
  have hzero_iter : ∀ n : ℕ, g^[n] 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; simp [g]
  intro hfatou
  obtain ⟨V, hVo, _, h0V, hVext⟩ := hfatou
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo 0 h0V
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε
  have hrV : (r : ℂ) ∈ V := by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    change ε / 2 < ε
    linarith
  obtain ⟨φ, hφ, ⟨hlim, _, hconv⟩ | hesc⟩ :=
    hVext (fun n ↦ g^[n]) (fun n ↦ ⟨n, rfl⟩)
  · have hconv_r : Tendsto (fun k ↦ g^[φ k] (r : ℂ)) atTop (nhds (hlim (r : ℂ))) :=
      hconv.tendsto_at hrV
    have hnorm_top : Tendsto (fun k ↦ ‖g^[φ k] (r : ℂ)‖) atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun B ↦ ?_
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (B / r ^ 2))
      refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
      have hphi_ge : k ≤ φ k := hφ.id_le k
      have hk' : B / r ^ 2 ≤ (φ k : ℝ) := le_trans (hK₀ k hk) (by exact_mod_cast hphi_ge)
      have hle : B ≤ r + (φ k : ℝ) * r ^ 2 := by
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
        have hmul : B ≤ (φ k : ℝ) * r ^ 2 := (div_le_iff₀ hr2).mp hk'
        linarith
      have hiter_eq : g^[φ k] (r : ℂ) = (rg^[φ k] r : ℂ) := hreal_iter (φ k) r
      have hrg_pos : 0 ≤ rg^[φ k] r :=
        le_trans (by positivity) (hreal_ge (φ k) hr_pos)
      rw [hiter_eq, Complex.norm_real, Real.norm_of_nonneg hrg_pos]
      exact le_trans hle (hreal_ge (φ k) hr_pos)
    exact not_tendsto_nhds_of_tendsto_atTop hnorm_top (‖hlim (r : ℂ)‖) hconv_r.norm
  · obtain ⟨k, hk⟩ :=
      (hesc {(0 : ℂ)} (Set.singleton_subset_iff.mpr h0V) isCompact_singleton 1).exists
    have hle := hk (0 : ℂ) rfl
    change 1 ≤ ‖g^[φ k] 0‖ at hle
    rw [hzero_iter (φ k), norm_zero] at hle
    linarith

/-- Unconditional membership $-1 \in \mathcal{J}(z \mapsto z^2 + z)$ under standard Lean axioms. -/
theorem neg_one_mem_juliaSet_evalG :
    (-1 : ℂ) ∈ Dynamics.juliaSet (fun z : ℂ ↦ z ^ 2 + z) := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ z ^ 2 + z) :=
    (differentiable_pow 2).add differentiable_id
  have hnc : ∃ z₁ z₂ : ℂ, (fun z : ℂ ↦ z ^ 2 + z) z₁ ≠ (fun z : ℂ ↦ z ^ 2 + z) z₂ :=
    ⟨0, 1, by norm_num⟩
  have hpre := Dynamics.preimage_juliaSet_eq hdiff hnc
  rw [← hpre]
  change (-1 : ℂ) ^ 2 + (-1 : ℂ) ∈ Dynamics.juliaSet (fun z : ℂ ↦ z ^ 2 + z)
  rw [show (-1 : ℂ) ^ 2 + (-1 : ℂ) = 0 by norm_num]
  exact zero_mem_juliaSet_evalG

/-- Unconditional membership $-3 \in \mathcal{J}(f)$ under standard Lean axioms. -/
theorem neg_three_mem_juliaSetRatF : (-3 : ℂ) ∈ juliaSetRatF := by
  rw [mem_juliaSetRatF]
  refine ⟨by norm_num, ?_⟩
  rw [show (4 : ℂ) / ((-3 : ℂ) - 1) = -1 by norm_num]
  exact neg_one_mem_juliaSet_evalG

/-- Every iterated pole preimage $f^{-n}(-3)$ lies in the Julia set $\mathcal{J}(f)$
under standard Lean axioms. -/
theorem polePreimageAt_subset_juliaSetRatF (n : ℕ) : polePreimageAt n ⊆ juliaSetRatF := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ z ^ 2 + z) :=
    (differentiable_pow 2).add differentiable_id
  have hnc : ∃ z₁ z₂ : ℂ, (fun z : ℂ ↦ z ^ 2 + z) z₁ ≠ (fun z : ℂ ↦ z ^ 2 + z) z₂ :=
    ⟨0, 1, by norm_num⟩
  have hpre := Dynamics.preimage_juliaSet_eq hdiff hnc
  induction n with
  | zero =>
      intro x hx
      rw [mem_polePreimageAt_zero] at hx
      rw [hx]
      exact neg_three_mem_juliaSetRatF
  | succ m ih =>
      intro x hx
      rw [mem_polePreimageAt_succ] at hx
      obtain ⟨hx3, hrat_mem⟩ := hx
      obtain ⟨hrat_ne1, hrat_J⟩ := mem_juliaSetRatF.mp (ih hrat_mem)
      have hx1 : x ≠ 1 := fun h ↦ hrat_ne1 (by rw [h, ratF_apply]; norm_num)
      obtain ⟨_, hconj⟩ := mobius_conj_ratF_quadG hx1 hx3
      refine mem_juliaSetRatF.mpr ⟨hx1, ?_⟩
      rw [← hpre]
      change quadG (4 / (x - 1)) ∈ Dynamics.juliaSet (fun z : ℂ ↦ z ^ 2 + z)
      rw [← hconj]
      exact hrat_J

/-- **Theorem 6.1, support characterization**:
$\overline{\mathfrak{P}} = \mathcal{J}(f) \cup \mathrm{allZerosSet}$. -/
theorem closure_preimageSetP_eq_juliaSetRatF_union_allZerosSet :
    closure preimageSetP = juliaSetRatF ∪ allZerosSet := by
  have heq : juliaSetRatF ∪ preimageSetP = juliaSetRatF ∪ allZerosSet := by
    apply Subset.antisymm
    · exact Set.union_subset_union_right _ preimageSetP_subset_allZerosSet
    · refine Set.union_subset Set.subset_union_left ?_
      rintro x hx
      rcases mem_allZerosSet.mp hx with hxP | ⟨n, hn⟩
      · exact Or.inr hxP
      · exact Or.inl (polePreimageAt_subset_juliaSetRatF n hn)
  rw [← heq]
  exact closure_preimageSetP_eq_union

private lemma exists_seed_preimageAt_two :
    ∃ z₂ ∈ preimageAt 2, 2 < z₂.re ∧ 9 < ‖z₂ + 7‖ := by
  let w₁ : ℂ := (Real.sqrt 7 : ℂ) * I
  have hw₁ : w₁ ∈ preimageAt 1 := by
    rw [mem_preimageAt_succ, mem_preimageAt_zero]
    have hne3 : w₁ ≠ -3 := fun h ↦ by
      have hre := congr_arg Complex.re h
      simp [w₁] at hre
    refine ⟨hne3, ?_⟩
    have hw1_sq : w₁ ^ 2 = -7 := by
      dsimp only [w₁]
      rw [mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hden : w₁ + 3 ≠ 0 := fun h ↦ hne3 (eq_neg_of_add_eq_zero_left h)
    rw [ratF_apply, div_eq_iff hden]
    linear_combination hw1_sq
  let d : ℂ := (1 + w₁) ^ 2 - 4 * (4 - 3 * w₁)
  have hd_eq : d = ((-22 : ℝ) : ℂ) + ((14 * Real.sqrt 7 : ℝ) : ℂ) * I := by
    dsimp only [d, w₁]
    have h7 : ((Real.sqrt 7 : ℂ) * I) ^ 2 = -7 := by
      rw [mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    push_cast
    linear_combination h7
  have hd_slit : d ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    have hd_im : d.im = 14 * Real.sqrt 7 := by simp [hd_eq]
    rw [hd_im]
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne'
  let δ : ℂ := principalSqrt d
  have hδ_sq : δ ^ 2 = d := principalSqrt_sq hd_slit
  have hδ_pos : 0 < δ.re := principalSqrt_re_pos hd_slit
  have hd_norm_gt : 43 < ‖d‖ := by
    have h43 : (43 : ℝ) ^ 2 < ‖d‖ ^ 2 := by
      have hd_re : d.re = -22 := by simp [hd_eq]
      have hd_im : d.im = 14 * Real.sqrt 7 := by simp [hd_eq]
      rw [Complex.sq_norm, Complex.normSq_apply, hd_re, hd_im]
      have hsq7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    nlinarith [norm_nonneg d]
  have hδ_re_gt : 3 < δ.re := by
    have hsq_re : δ.re ^ 2 - δ.im ^ 2 = -22 := by
      have hre := congr_arg Complex.re hδ_sq
      have hd_re : d.re = -22 := by simp [hd_eq]
      rw [sq, mul_re, hd_re] at hre
      linarith
    have hsq_sum : δ.re ^ 2 + δ.im ^ 2 = ‖d‖ := by
      have hnorm := congr_arg norm hδ_sq
      rw [norm_pow, Complex.sq_norm, Complex.normSq_apply] at hnorm
      linarith
    have hre_sq : (3 : ℝ) ^ 2 < δ.re ^ 2 := by linarith
    nlinarith
  let z₂ : ℂ := (1 + w₁ + δ) / 2
  have hz₂_re : 2 < z₂.re := by
    have hz_re : z₂.re = (1 + δ.re) / 2 := by simp [z₂, w₁]
    linarith
  have hz₂_ne3 : z₂ ≠ -3 := fun h ↦ by
    have hre := congr_arg Complex.re h
    norm_num at hre
    linarith
  have hz₂_rat : ratF z₂ = w₁ := by
    have hden : z₂ + 3 ≠ 0 := fun h ↦ hz₂_ne3 (eq_neg_of_add_eq_zero_left h)
    rw [ratF_apply, div_eq_iff hden]
    have hz_poly : z₂ ^ 2 - (1 + w₁) * z₂ + (4 - 3 * w₁) = 0 := by
      dsimp only [z₂]
      linear_combination (1 / 4 : ℂ) * hδ_sq
    linear_combination hz_poly
  have hz₂_mem : z₂ ∈ preimageAt 2 := by
    rw [mem_preimageAt_succ]
    exact ⟨hz₂_ne3, hz₂_rat ▸ hw₁⟩
  have hz₂_norm9 : 9 < ‖z₂ + 7‖ := by
    have hre : 9 < (z₂ + 7).re := by simp; linarith
    exact lt_of_lt_of_le hre (Complex.re_le_norm _)
  exact ⟨z₂, hz₂_mem, hz₂_re, hz₂_norm9⟩

private lemma exists_next_preimage_re_step {w : ℂ} (hw_re : 2 < w.re) (hw_norm : 9 < ‖w + 7‖) :
    ∃ x : ℂ, x ≠ -3 ∧ ratF x = w ∧ w.re + 1 < x.re ∧ 9 < ‖x + 7‖ := by
  let d : ℂ := (w + 1) ^ 2 - 4 * (4 - 3 * w)
  obtain ⟨δ, hδ_sq⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0 < 2)
  let y₁ : ℂ := (w + 1 - δ) / 2
  let y₂ : ℂ := (w + 1 + δ) / 2
  have hsum : (y₁ + 3) + (y₂ + 3) = w + 7 := by dsimp only [y₁, y₂]; ring
  have hprod : (y₁ + 3) * (y₂ + 3) = 16 := by
    dsimp only [y₁, y₂]
    linear_combination -(1 / 4 : ℂ) * hδ_sq
  have hrat_eq : ∀ y : ℂ, y = y₁ ∨ y = y₂ → y ≠ -3 ∧ ratF y = w := by
    intro y hy
    have hpoly : y ^ 2 - (w + 1) * y + (4 - 3 * w) = 0 := by
      rcases hy with rfl | rfl <;> [dsimp only [y₁]; dsimp only [y₂]] <;>
        linear_combination (1 / 4 : ℂ) * hδ_sq
    have hy3 : y ≠ -3 := by
      intro h
      rw [h] at hpoly
      norm_num at hpoly
      have h16 : (16 : ℂ) = 0 := by linear_combination hpoly
      norm_num at h16
    have hden : y + 3 ≠ 0 := fun h ↦ hy3 (eq_neg_of_add_eq_zero_left h)
    refine ⟨hy3, ?_⟩
    rw [ratF_apply, div_eq_iff hden]
    linear_combination hpoly
  have hpick : ∀ (a b : ℂ), a + b = w + 7 → a * b = 16 → ‖a‖ ≤ ‖b‖ →
      (w.re + 1 < (b - 3).re ∧ 9 < ‖(b - 3) + 7‖) := by
    intro a b hab hmul hle
    have hnorm_mul : ‖a‖ * ‖b‖ = 16 := by
      rw [← norm_mul, hmul, show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have ha_pos : 0 < ‖a‖ := by
      by_contra h0
      have ha0 : ‖a‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg a)
      rw [ha0, zero_mul] at hnorm_mul
      norm_num at hnorm_mul
    have ha_le4 : ‖a‖ ≤ 4 := by nlinarith [norm_nonneg a]
    have ha_lt3 : ‖a‖ < 3 := by
      by_contra ha3
      have ha_ge3 : 3 ≤ ‖a‖ := not_lt.mp ha3
      have h9 : ‖w + 7‖ ≤ ‖a‖ + ‖b‖ := by rw [← hab]; exact norm_add_le a b
      have hquad : 3 * ‖a‖ ^ 2 + 48 ≤ 25 * ‖a‖ := by nlinarith
      have hsum_le : (‖a‖ + ‖b‖) * ‖a‖ ≤ (25 / 3 : ℝ) * ‖a‖ := by
        calc (‖a‖ + ‖b‖) * ‖a‖ = ‖a‖ ^ 2 + ‖a‖ * ‖b‖ := by ring
          _ = ‖a‖ ^ 2 + 16 := by rw [hnorm_mul]
          _ ≤ (25 / 3 : ℝ) * ‖a‖ := by linarith
      have hle_25 : ‖a‖ + ‖b‖ ≤ 25 / 3 := le_of_mul_le_mul_right hsum_le ha_pos
      linarith
    have ha_re : a.re < 3 := lt_of_le_of_lt (Complex.re_le_norm a) ha_lt3
    have hb_re : w.re + 4 < b.re := by
      have hre := congr_arg Complex.re hab
      simp only [add_re, re_ofNat] at hre
      linarith
    have hre1 : w.re + 1 < (b - 3).re := by simp only [sub_re, re_ofNat]; linarith
    have hnorm9 : 9 < ‖(b - 3) + 7‖ := by
      have hre_big : 9 < ((b - 3) + 7).re := by simp only [add_re, sub_re, re_ofNat]; linarith
      exact lt_of_lt_of_le hre_big (Complex.re_le_norm _)
    exact ⟨hre1, hnorm9⟩
  rcases le_total ‖y₁ + 3‖ ‖y₂ + 3‖ with hle | hle
  · obtain ⟨hx3, hrat⟩ := hrat_eq y₂ (Or.inr rfl)
    obtain ⟨hre, hnorm⟩ := hpick (y₁ + 3) (y₂ + 3) hsum hprod hle
    exact ⟨y₂, hx3, hrat, by simpa using hre, by simpa using hnorm⟩
  · obtain ⟨hx3, hrat⟩ := hrat_eq y₁ (Or.inl rfl)
    have hsum' : (y₂ + 3) + (y₁ + 3) = w + 7 := by rw [add_comm, hsum]
    have hprod' : (y₂ + 3) * (y₁ + 3) = 16 := by rw [mul_comm, hprod]
    obtain ⟨hre, hnorm⟩ := hpick (y₂ + 3) (y₁ + 3) hsum' hprod' hle
    exact ⟨y₁, hx3, hrat, by simpa using hre, by simpa using hnorm⟩

private lemma exists_mem_preimageSetP_re_gt (R : ℝ) :
    ∃ z ∈ preimageSetP, R < z.re := by
  have hstep : ∀ n : ℕ, ∃ z ∈ preimageSetP, 2 + (n : ℝ) < z.re ∧ 9 < ‖z + 7‖ := by
    intro n
    induction n with
    | zero =>
        obtain ⟨z₂, hz₂, hz₂_re, hz₂_norm⟩ := exists_seed_preimageAt_two
        exact ⟨z₂, mem_preimageSetP.mpr ⟨2, hz₂⟩, by simpa using hz₂_re, hz₂_norm⟩
    | succ m ih =>
        obtain ⟨w, hwP, hw_re, hw_norm⟩ := ih
        obtain ⟨j, hj⟩ := mem_preimageSetP.mp hwP
        obtain ⟨x, hx3, hrat, hx_re, hx_norm⟩ :=
          exists_next_preimage_re_step (by linarith [Nat.cast_nonneg (α := ℝ) m] : 2 < w.re)
            hw_norm
        refine ⟨x, mem_preimageSetP.mpr ⟨j + 1, mem_preimageAt_succ.mpr ⟨hx3, hrat ▸ hj⟩⟩,
          ?_, hx_norm⟩
        push_cast
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt R
  obtain ⟨z, hzP, hz_re, _⟩ := hstep n
  exact ⟨z, hzP, by linarith⟩

private lemma measure_finset_sum_apply_sphere (S : Finset ℂ) (A : Set (OnePoint ℂ)) :
    (∑ ω ∈ S, diracSphere ω) A = ∑ ω ∈ S, diracSphere ω A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma measure_dirac_le_finsetDiracMeasure {S : Finset ℂ} {z : ℂ} (hz : z ∈ S) :
    Measure.dirac (↑z : OnePoint ℂ) ≤ finsetDiracMeasure S := by
  refine Measure.le_intro fun A _ _ ↦ ?_
  rw [finsetDiracMeasure_def]
  rw [measure_finset_sum_apply_sphere]
  exact Finset.single_le_sum (f := fun ω ↦ diracSphere ω A) (fun _ _ ↦ by positivity) hz

/-- Exact characterization of the support of `muLimitPosMeasure` on the Riemann sphere
`OnePoint ℂ`: $\mathrm{supp}(\mu_\infty^+) = \overline{\mathfrak{P}} \cup \{\infty\}$
(unconditional, under standard Lean axioms). -/
theorem support_muLimitPosMeasure_eq :
    muLimitPosMeasure.support =
      ((↑) '' closure preimageSetP : Set (OnePoint ℂ)) ∪ {(∞ : OnePoint ℂ)} := by
  let T : Set (OnePoint ℂ) :=
    ((↑) '' closure preimageSetP : Set (OnePoint ℂ)) ∪ {(∞ : OnePoint ℂ)}
  have hT_closed : IsClosed T := by
    rw [OnePoint.isClosed_iff_of_mem (Or.inr rfl : (∞ : OnePoint ℂ) ∈ T)]
    have hpre : ((↑) : ℂ → OnePoint ℂ) ⁻¹' T = closure preimageSetP := by
      ext z
      simp [T]
    rw [hpre]
    exact isClosed_closure
  have hT_ae : T ∈ ae muLimitPosMeasure := by
    change muLimitPosMeasure Tᶜ = 0
    rw [muLimitPosMeasure_def, Measure.sum_apply _ hT_closed.isOpen_compl.measurableSet,
      tsum_eq_zero_iff]
    intro j
    have hfin_zero : finsetDiracMeasure (fiberF j (-1)) Tᶜ = 0 := by
      rw [finsetDiracMeasure_def, measure_finset_sum_apply_sphere, Finset.sum_eq_zero]
      intro ω hω
      have hωP : ω ∈ preimageSetP :=
        mem_preimageSetP.mpr ⟨j, coe_fiberF_neg_one_eq_preimageAt j ▸ hω⟩
      have hmem : (↑ω : OnePoint ℂ) ∈ T :=
        Or.inl ⟨ω, subset_closure hωP, rfl⟩
      simp [diracSphere_def, hmem]
    rw [smul_apply, hfin_zero, smul_zero]
  apply Subset.antisymm
  · exact Measure.support_subset_of_isClosed hT_closed hT_ae
  · have hP_sub : ((↑) '' preimageSetP : Set (OnePoint ℂ)) ⊆ muLimitPosMeasure.support := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨j, hj⟩ := mem_preimageSetP.mp hz
      have hzf : z ∈ fiberF j (-1) := by
        rw [← Finset.mem_coe, coe_fiberF_neg_one_eq_preimageAt]
        exact hj
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.mp hU
      have hterm_le :
          ((1 / (3 : ℝ≥0) ^ (j + 1)) • finsetDiracMeasure (fiberF j (-1))) ≤
            muLimitPosMeasure := by
        rw [muLimitPosMeasure_def]
        exact Measure.le_sum
          (fun k ↦ (1 / (3 : ℝ≥0) ^ (k + 1)) • finsetDiracMeasure (fiberF k (-1))) j
      have hdirac_le :
          ((1 / (3 : ℝ≥0) ^ (j + 1)) • Measure.dirac (↑z : OnePoint ℂ)) V ≤
            muLimitPosMeasure V := by
        refine le_trans ?_ (hterm_le V)
        rw [smul_apply, smul_apply]
        gcongr
        exact measure_dirac_le_finsetDiracMeasure hzf
      have hcoeff_pos : (0 : ℝ≥0∞) < ((1 / (3 : ℝ≥0) ^ (j + 1) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_pos]
        positivity
      have hV_pos : 0 < ((1 / (3 : ℝ≥0) ^ (j + 1)) • Measure.dirac (↑z : OnePoint ℂ)) V := by
        rw [smul_apply, Measure.dirac_apply' _ hVo.measurableSet, Set.indicator_of_mem hzV]
        change 0 < ((1 / (3 : ℝ≥0) ^ (j + 1) : ℝ≥0) : ℝ≥0∞) * 1
        rw [mul_one]
        exact hcoeff_pos
      exact lt_of_lt_of_le (lt_of_lt_of_le hV_pos hdirac_le) (measure_mono hVU)
    have hcl_sub :
        ((↑) '' closure preimageSetP : Set (OnePoint ℂ)) ⊆ muLimitPosMeasure.support := by
      intro p hp
      obtain ⟨z, hz, rfl⟩ := hp
      have hmem_cl : (↑z : OnePoint ℂ) ∈ closure ((↑) '' preimageSetP) :=
        image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
      exact Measure.isClosed_support.closure_subset_iff.mpr hP_sub hmem_cl
    refine Set.union_subset hcl_sub ?_
    rintro p hp
    rw [Set.mem_singleton_iff.mp hp, Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVo, hinfV⟩ := mem_nhds_iff.mp hU
    have hK_comp : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' V)ᶜ :=
      ((OnePoint.isOpen_iff_of_mem hinfV).mp hVo).2
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨z, hzP, hz_re⟩ := exists_mem_preimageSetP_re_gt (max R 0)
    have hz_notK : z ∉ (((↑) : ℂ → OnePoint ℂ) ⁻¹' V)ᶜ := by
      intro hzK
      have hnorm : ‖z‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hzK
      linarith [Complex.re_le_norm z, le_max_left R 0]
    have hzV : (↑z : OnePoint ℂ) ∈ V := not_not.mp hz_notK
    have hz_supp : (↑z : OnePoint ℂ) ∈ muLimitPosMeasure.support := hP_sub ⟨z, hzP, rfl⟩
    have hV_pos : 0 < muLimitPosMeasure V :=
      (Measure.mem_support_iff_forall _).mp hz_supp V (hVo.mem_nhds hzV)
    exact lt_of_lt_of_le hV_pos (measure_mono hVU)

/-- Exact support equality between the total variation `muLimitMeasure.totalVariation` and
`muLimitPosMeasure` on `OnePoint ℂ` (unconditional, under standard Lean axioms). -/
theorem support_totalVariation_muLimitMeasure_eq :
    muLimitMeasure.totalVariation.support =
      ((↑) '' closure preimageSetP : Set (OnePoint ℂ)) ∪ {(∞ : OnePoint ℂ)} := by
  have := isFiniteMeasure_muLimitPos
  have := isFiniteMeasure_diracInfty
  have hmut : muLimitPosMeasure ⟂ₘ diracInfty := by
    refine ⟨{(∞ : OnePoint ℂ)}, measurableSet_singleton (∞ : OnePoint ℂ), ?_, ?_⟩
    · rw [muLimitPosMeasure_def, Measure.sum_apply _ (measurableSet_singleton (∞ : OnePoint ℂ)),
        tsum_eq_zero_iff]
      intro j
      have heq : (finsetDiracMeasure (fiberF j (-1))) {(∞ : OnePoint ℂ)} = 0 := by
        rw [finsetDiracMeasure_def, measure_finset_sum_apply_sphere, Finset.sum_eq_zero]
        intro ω _
        simp [diracSphere_def]
      rw [smul_apply, heq, smul_zero]
    · simp [diracInfty_def]
  have hj :
      muLimitMeasure =
        ({ posPart := muLimitPosMeasure, negPart := diracInfty,
            mutuallySingular := hmut } : JordanDecomposition (OnePoint ℂ)).toSignedMeasure :=
    muLimitMeasure_def
  have htv : muLimitMeasure.totalVariation = muLimitPosMeasure + diracInfty := by
    rw [SignedMeasure.totalVariation, SignedMeasure.toJordanDecomposition_eq hj]
  rw [htv, Measure.support_add, support_muLimitPosMeasure_eq]
  have hdirac_sub : diracInfty.support ⊆ {(∞ : OnePoint ℂ)} :=
    Measure.support_subset_of_isClosed isClosed_singleton (by simp [diracInfty_def])
  apply Subset.antisymm
  · exact Set.union_subset Set.Subset.rfl (hdirac_sub.trans Set.subset_union_right)
  · exact Set.subset_union_left

/-- Finite complex part of `muLimitPosMeasure.support`:
$\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C} = \mathcal{J}(f) \cup \mathfrak{P}$. -/
theorem coe_preimage_support_muLimitPosMeasure :
    ((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support = juliaSetRatF ∪ preimageSetP := by
  rw [support_muLimitPosMeasure_eq]
  have hpre :
      ((↑) : ℂ → OnePoint ℂ) ⁻¹'
          (((↑) '' closure preimageSetP : Set (OnePoint ℂ)) ∪ {(∞ : OnePoint ℂ)}) =
        closure preimageSetP := by
    ext z
    simp
  rw [hpre]
  exact closure_preimageSetP_eq_union

/-- **Theorem 6.1, support characterization**:
$\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C} = \mathcal{J}(f) \cup \mathrm{allZerosSet}$. -/
theorem coe_preimage_support_muLimitPosMeasure_eq_allZeros :
    ((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support = juliaSetRatF ∪ allZerosSet := by
  rw [support_muLimitPosMeasure_eq]
  have hpre :
      ((↑) : ℂ → OnePoint ℂ) ⁻¹'
          (((↑) '' closure preimageSetP : Set (OnePoint ℂ)) ∪ {(∞ : OnePoint ℂ)}) =
        closure preimageSetP := by
    ext z
    simp
  rw [hpre]
  exact closure_preimageSetP_eq_juliaSetRatF_union_allZerosSet

/-- **Theorem 6.1, item 1 on `muLimitPosMeasure.support`** (unconditional): there exists $Q > 0$
such that $\mathrm{dist}(\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C}, [0, \infty)) > Q$. -/
theorem exists_pos_dist_support_muLimitPosMeasure_nonnegReal :
    ∃ Q : ℝ, 0 < Q ∧
      ∀ z ∈ ((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support,
        ∀ t : ℝ, 0 ≤ t → Q < dist z (t : ℂ) := by
  rw [support_muLimitPosMeasure_eq]
  have hpre :
      ((↑) : ℂ → OnePoint ℂ) ⁻¹'
          (((↑) '' closure preimageSetP : Set (OnePoint ℂ)) ∪ {(∞ : OnePoint ℂ)}) =
        closure preimageSetP := by
    ext z
    simp
  rw [hpre]
  exact exists_pos_dist_closure_preimageSetP_nonnegReal

/-- **Theorem 6.1, item 2 on `muLimitPosMeasure.support`** (unconditional): there exists $R > 0$
such that $\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C} \subseteq [-3, \infty) \times [-R, R]$. -/
theorem exists_strip_support_muLimitPosMeasure :
    ∃ R : ℝ, 0 < R ∧
      ∀ z ∈ ((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support,
        -3 ≤ z.re ∧ |z.im| ≤ R := by
  rw [support_muLimitPosMeasure_eq]
  have hpre :
      ((↑) : ℂ → OnePoint ℂ) ⁻¹'
          (((↑) '' closure preimageSetP : Set (OnePoint ℂ)) ∪ {(∞ : OnePoint ℂ)}) =
        closure preimageSetP := by
    ext z
    simp
  rw [hpre]
  exact exists_strip_closure_preimageSetP

/-! ### Section 6.2 Vertical Lines, Fatou Shift, Diagnostics, and Sharp Repairs -/

/-- The vertical line $L_a = \{x \in \mathbb{C} \mid \Re(x) = a\}$ (Section 6.2, Lemma 6.7). -/
@[expose] def vertLine (a : ℝ) : Set ℂ := {x : ℂ | x.re = a}

theorem vertLine_def (a : ℝ) : vertLine a = {x : ℂ | x.re = a} := rfl

@[simp, grind =]
theorem mem_vertLine {a : ℝ} {x : ℂ} : x ∈ vertLine a ↔ x.re = a := Iff.rfl

/-- The shift map $l(w) = w + 4$ satisfying $F \circ h = l \circ F$ on $\mathbb{H}_0$
(Section 6.2, Lemma 6.8). -/
@[expose] def fatouShift (w : ℂ) : ℂ := w + 4

theorem fatouShift_def (w : ℂ) : fatouShift w = w + 4 := rfl

@[simp, grind =]
theorem fatouShift_apply (w : ℂ) : fatouShift w = w + 4 := rfl

/-- The Fatou coordinate conjugates the inverse branch $h$ to the shift $l(w) = w + 4$ on
$\mathbb{H}_0$: $l(F(x)) = F(h(x))$ (Section 6.2, Lemma 6.8). -/
theorem fatouShift_comp_fatouCoordF {x : ℂ} (hx : x ∈ rightHalfPlaneTen) :
    fatouShift (fatouCoordF x) = fatouCoordF (invBranchH x) := by
  rw [fatouShift_apply, fatouCoordF_invBranchH hx]

/-- The shift map $l$ sends each vertical line $L_a$ onto $L_{a + 4}$ (Section 6.2, Lemma 6.8). -/
theorem image_fatouShift_vertLine (a : ℝ) : fatouShift '' vertLine a = vertLine (a + 4) := by
  ext w
  simp only [Set.mem_image, mem_vertLine, fatouShift_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [hx]
  · intro hw
    refine ⟨w - 4, ?_, by ring⟩
    simp [hw]

/-- **Section 6.2 (Lemma 6.7), part 1**: every point $x \in L_{11}$ has $\Re(f(x)) \le 57/7 < 11$,
and $f(11) = 57/7$. -/
theorem re_ratF_le_of_mem_vertLine_eleven {x : ℂ} (hx : x ∈ vertLine 11) :
    (ratF x).re ≤ 57 / 7 := by
  have hx_re : x.re = 11 := hx
  have hx3_re : (x + 3).re = 14 := by simp [hx_re]; norm_num
  have hx3_ne : x + 3 ≠ 0 := fun h ↦ by simp [h] at hx3_re
  have hx_ne3 : x ≠ -3 := fun h ↦ hx3_ne (by rw [h]; ring)
  have hrat : ratF x = x - 4 + 16 / (x + 3) := by
    rw [ratF_apply]
    field_simp [hx3_ne]
    ring
  have hinv_re : (16 / (x + 3)).re ≤ 8 / 7 := by
    rw [div_eq_mul_inv, show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply, hx3_re]
    have hden_ge : (196 : ℝ) ≤ 14 * 14 + (x + 3).im * (x + 3).im := by
      nlinarith
    have hdiv_le : 14 / (14 * 14 + (x + 3).im * (x + 3).im) ≤ 14 / 196 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
    linarith
  rw [hrat, add_re, sub_re, hx_re, re_ofNat]
  linarith

/-- Exact evaluation $f(11) = 57/7$ (Section 6.2, Lemma 6.7). -/
theorem ratF_eleven : ratF (11 : ℂ) = 57 / 7 := by
  rw [ratF_apply]
  norm_num

/-- **Section 6.2 (Lemma 6.7) vacuity witness**: because $\Re(f(y)) \le 57/7 < 11$ on $L_{11}$,
the strip $\{x \in \mathbb{C} \mid 11 < \Re(x) < \Re(f(y))\}$ is empty for every $y \in L_{11}$.
Hence Lemma 6.7 as literally written for $f$ (with the set-vs-scalar abuse $\Re(f(L_{11}))$) is
vacuously true because $\emptyset$ is bounded, rather than giving the intended nontrivial strip
bound for the inverse branch $h = f^{-1}$. -/
theorem empty_inter_strip_ratF_eleven {y : ℂ} (hy : y ∈ vertLine 11) :
    (((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) ∩
      {x : ℂ | 11 < x.re ∧ x.re < (ratF y).re} = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, mem_preimage, mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro _ h11 hlt
  linarith [re_ratF_le_of_mem_vertLine_eleven hy]

private lemma invBranchH_eleven_re_bounds :
    14 < (invBranchH 11).re ∧ (invBranchH 11).re < 16 := by
  have h11_not : (11 : ℂ) ∉ closedSegmentNegFifteenOne := by
    rw [mem_closedSegmentNegFifteenOne]
    intro ⟨_, _, hle⟩
    norm_num at hle
  have h11_ten : (11 : ℂ) ∈ rightHalfPlaneTen := by
    rw [mem_rightHalfPlaneTen]; norm_num
  have hnorm := norm_sub_invBranchH_add_four_lt_one h11_ten
  have habs : |((11 : ℂ) + 1 - invBranchH 11 + 3).re| < 1 :=
    lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm
  simp only [add_re, sub_re, one_re, re_ofNat] at habs
  have hb := abs_lt.mp habs
  constructor <;> linarith

/-- **Section 6.2 (Lemma 6.7) sharp repair**: replacing $f(L_{11})$ by $h(11)$ yields a nontrivial
nonempty open vertical strip ($14 < \Re(h(11)) < 16$) whose intersection with
$\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C}$ is bounded. -/
theorem bounded_support_inter_strip_eleven_invBranchH :
    14 < (invBranchH 11).re ∧ (invBranchH 11).re < 16 ∧
      Bornology.IsBounded
        ((((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) ∩
          {x : ℂ | 11 < x.re ∧ x.re < (invBranchH 11).re}) := by
  obtain ⟨hlo, hhi⟩ := invBranchH_eleven_re_bounds
  refine ⟨hlo, hhi, ?_⟩
  obtain ⟨R, hR, hstrip⟩ := exists_strip_support_muLimitPosMeasure
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨16 + R, fun z ⟨hz_supp, hz_lo, hz_hi⟩ ↦ ?_⟩
  obtain ⟨_, hzim⟩ := hstrip z hz_supp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre_abs : |z.re| ≤ 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 16 + R := by linarith

/-- **Section 6.2 (Lemma 6.7) strip repair with explicit upper bound 16**: the intersection
$(\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C}) \cap \{x \in \mathbb{C} \mid 11 < \Re(x) < 16\}$
is bounded. -/
theorem bounded_support_inter_strip_eleven_sixteen :
    Bornology.IsBounded
      ((((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) ∩
        {x : ℂ | 11 < x.re ∧ x.re < 16}) := by
  obtain ⟨R, _, hstrip⟩ := exists_strip_support_muLimitPosMeasure
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨16 + R, fun z ⟨hz_supp, hz_lo, hz_hi⟩ ↦ ?_⟩
  obtain ⟨_, hzim⟩ := hstrip z hz_supp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre_abs : |z.re| ≤ 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 16 + R := by linarith

private lemma iterate_ratF_eleven_real_bounds (n : ℕ) :
    ∃ u : ℝ, 1 ≤ u ∧ u ≤ 11 ∧ (n = 0 ∨ u ≤ 57 / 7) ∧ ratF^[n] (11 : ℂ) = (u : ℂ) := by
  induction n with
  | zero => exact ⟨11, by norm_num, by norm_num, Or.inl rfl, by simp⟩
  | succ k ih =>
      obtain ⟨u, hu1, hu11, _, heq⟩ := ih
      let v : ℝ := (u ^ 2 - u + 4) / (u + 3)
      have hv_ge : 1 ≤ v := by
        dsimp only [v]
        rw [le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg (u - 1)]
      have hv_le : v ≤ 57 / 7 := by
        dsimp only [v]
        rw [div_le_iff₀ (by linarith)]
        have hstep : 7 * u ^ 2 - 64 * u - 143 ≤ 0 := by nlinarith
        linarith
      refine ⟨v, hv_ge, by linarith, Or.inr hv_le, ?_⟩
      rw [Function.iterate_succ_apply', heq, ratF_apply]
      dsimp only [v]
      push_cast
      rfl

/-- **Section 6.2 (Definition 6.9 / Lemma 6.10) forward-$f$ diagnostic, part 1**: for every
$n \ge 1$, $\Re(f^{\circ n}(11)) \in [1, 57/7]$, so $f^{\circ n}(11) \notin \mathbb{H}_0$. -/
theorem re_iterate_ratF_eleven_lt_ten {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (ratF^[n] (11 : ℂ)).re ∧ (ratF^[n] (11 : ℂ)).re ≤ 57 / 7 := by
  obtain ⟨u, hu1, _, hcase, heq⟩ := iterate_ratF_eleven_real_bounds n
  have hu57 : u ≤ 57 / 7 := by
    rcases hcase with rfl | hle
    · omega
    · exact hle
  rw [heq, ofReal_re]
  exact ⟨hu1, hu57⟩

private noncomputable def ratQ (q : ℚ) : ℚ := (q ^ 2 - q + 4) / (q + 3)

private lemma ratF_ratCast (q : ℚ) : ratF (q : ℂ) = ((ratQ q : ℚ) : ℂ) := by
  rw [ratF_apply, ratQ]
  push_cast
  rfl

/-- **Section 6.2 (Definition 6.9 / Lemma 6.10) forward-$f$ diagnostic, part 2**: for every
$n \ge 4$, $\Re(f^{\circ n}(11)) < 2$. -/
theorem re_iterate_ratF_eleven_lt_two {n : ℕ} (hn : 4 ≤ n) :
    (ratF^[n] (11 : ℂ)).re < 2 := by
  have hiter_q : ∀ k : ℕ, ratF^[k] (11 : ℂ) = ((ratQ^[k] (11 : ℚ) : ℚ) : ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ratF_ratCast]
  have h4_lt : ratQ^[4] (11 : ℚ) < 2 := by
    have h1 : ratQ 11 = 57 / 7 := by norm_num [ratQ]
    have h2 : ratQ (57 / 7) = 1523 / 273 := by norm_num [ratQ]
    have h3 : ratQ (1523 / 273) = 1100933 / 319683 := by norm_num [ratQ]
    have h4 : ratQ (1100933 / 319683) < 2 := by norm_num [ratQ]
    simpa [Function.iterate_succ_apply', h1, h2, h3] using h4
  have htail : ∀ m : ℕ, 1 ≤ (ratF^[m + 4] (11 : ℂ)).re ∧ (ratF^[m + 4] (11 : ℂ)).re < 2 := by
    intro m
    induction m with
    | zero =>
        rw [zero_add, hiter_q 4, ← Complex.ofReal_ratCast, ofReal_re]
        have h4_ge1 : (1 : ℝ) ≤ ((ratQ^[4] (11 : ℚ) : ℚ) : ℝ) := by
          obtain ⟨u, hu1, _, _, heq⟩ := iterate_ratF_eleven_real_bounds 4
          rw [hiter_q 4, ← Complex.ofReal_ratCast] at heq
          have hu_eq : ((ratQ^[4] (11 : ℚ) : ℚ) : ℝ) = u := by exact_mod_cast heq
          linarith
        exact ⟨h4_ge1, by exact_mod_cast h4_lt⟩
    | succ r ih =>
        obtain ⟨u, hu1, _, _, heq⟩ := iterate_ratF_eleven_real_bounds (r + 4)
        rw [heq, ofReal_re] at ih
        rw [show r + 1 + 4 = (r + 4) + 1 by omega, Function.iterate_succ_apply', heq, ratF_apply]
        have hval : ((u : ℂ) ^ 2 - (u : ℂ) + 4) / ((u : ℂ) + 3) =
            (((u ^ 2 - u + 4) / (u + 3) : ℝ) : ℂ) := by push_cast; rfl
        rw [hval, ofReal_re]
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (u - 1)]
        · rw [div_lt_iff₀ (by linarith)]; nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  exact (htail m).2

private lemma exists_mem_preimageAt_two_re_gt_two_le_ten :
    ∃ z₂ ∈ preimageAt 2, 2 < z₂.re ∧ z₂.re ≤ 10 := by
  let w₁ : ℂ := (Real.sqrt 7 : ℂ) * I
  have hw₁ : w₁ ∈ preimageAt 1 := by
    rw [mem_preimageAt_succ, mem_preimageAt_zero]
    have hne3 : w₁ ≠ -3 := fun h ↦ by
      have hre := congr_arg Complex.re h
      simp [w₁] at hre
    refine ⟨hne3, ?_⟩
    have hw1_sq : w₁ ^ 2 = -7 := by
      dsimp only [w₁]
      rw [mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hden : w₁ + 3 ≠ 0 := fun h ↦ hne3 (eq_neg_of_add_eq_zero_left h)
    rw [ratF_apply, div_eq_iff hden]
    linear_combination hw1_sq
  let d : ℂ := (1 + w₁) ^ 2 - 4 * (4 - 3 * w₁)
  have hd_eq : d = ((-22 : ℝ) : ℂ) + ((14 * Real.sqrt 7 : ℝ) : ℂ) * I := by
    dsimp only [d, w₁]
    have h7 : ((Real.sqrt 7 : ℂ) * I) ^ 2 = -7 := by
      rw [mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    push_cast
    linear_combination h7
  have hd_slit : d ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    have hd_im : d.im = 14 * Real.sqrt 7 := by simp [hd_eq]
    rw [hd_im]
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne'
  let δ : ℂ := principalSqrt d
  have hδ_sq : δ ^ 2 = d := principalSqrt_sq hd_slit
  have hδ_pos : 0 < δ.re := principalSqrt_re_pos hd_slit
  have hd_norm_sq : ‖d‖ ^ 2 = 1856 := by
    have hd_re : d.re = -22 := by simp [hd_eq]
    have hd_im : d.im = 14 * Real.sqrt 7 := by simp [hd_eq]
    rw [Complex.sq_norm, Complex.normSq_apply, hd_re, hd_im]
    have hsq7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hd_norm_gt : 43 < ‖d‖ := by nlinarith [norm_nonneg d]
  have hd_norm_lt : ‖d‖ < 44 := by nlinarith [norm_nonneg d]
  have hδ_re_bounds : 3 < δ.re ∧ δ.re < 4 := by
    have hsq_sum : δ.re ^ 2 + δ.im ^ 2 = ‖d‖ := by
      have hnorm := congr_arg norm hδ_sq
      rw [norm_pow, Complex.sq_norm, Complex.normSq_apply] at hnorm
      linarith
    have hsq_re : δ.re ^ 2 - δ.im ^ 2 = -22 := by
      have hre := congr_arg Complex.re hδ_sq
      have hd_re : d.re = -22 := by simp [hd_eq]
      rw [sq, mul_re, hd_re] at hre
      linarith
    have hre_sq_lo : (3 : ℝ) ^ 2 < δ.re ^ 2 := by linarith
    have hre_sq_hi : δ.re ^ 2 < (4 : ℝ) ^ 2 := by linarith
    constructor <;> nlinarith
  let z₂ : ℂ := (1 + w₁ + δ) / 2
  have hz₂_re : 2 < z₂.re ∧ z₂.re ≤ 10 := by
    have hz_re : z₂.re = (1 + δ.re) / 2 := by
      simp [z₂, w₁]
    constructor <;> linarith
  have hz₂_ne3 : z₂ ≠ -3 := fun h ↦ by
    have hre := congr_arg Complex.re h
    norm_num at hre
    linarith
  have hz₂_rat : ratF z₂ = w₁ := by
    have hden : z₂ + 3 ≠ 0 := fun h ↦ hz₂_ne3 (eq_neg_of_add_eq_zero_left h)
    rw [ratF_apply, div_eq_iff hden]
    have hz_poly : z₂ ^ 2 - (1 + w₁) * z₂ + (4 - 3 * w₁) = 0 := by
      dsimp only [z₂]
      linear_combination (1 / 4 : ℂ) * hδ_sq
    linear_combination hz_poly
  exact ⟨z₂, mem_preimageAt_succ.mpr ⟨hz₂_ne3, hz₂_rat ▸ hw₁⟩, hz₂_re⟩

/-- **Section 6.2 (Lemma 6.10) literal $N_1 = 1$ containment**: under the literal
$f^{\circ (n-1)}(11)$ formula, taking $N_1 = 1$ gives $f^{\circ 0}(11) = 11 > 10$, so the
existential Lemma 6.10 holds trivially at $N_1 = 1$ even though the intended large-$n$
containment in $\mathbb{H}_0$ fails under forward-$f$ iteration. -/
theorem support_inter_re_gt_iterate_ratF_eleven_one_subset_rightHalfPlaneTen :
    (((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) ∩
      {x : ℂ | (ratF^[1 - 1] (11 : ℂ)).re < x.re} ⊆ rightHalfPlaneTen := by
  intro x hx
  have hx11 : (11 : ℝ) < x.re := by simpa using hx.2
  rw [mem_rightHalfPlaneTen]
  linarith

/-- **Section 6.2 (Definition 6.9 / Lemma 6.10) large-$n$ forward-$f$ failure, part 1**: for every
$n \ge 2$, the forward-$f$ half-plane $\{x \in \mathbb{C} \mid \Re(x) > \Re(f^{\circ (n-1)}(11))\}$
fails to lie in $\mathbb{H}_0 = \{\Re(x) > 10\}$. -/
theorem not_re_gt_iterate_ratF_eleven_subset_rightHalfPlaneTen {n : ℕ} (hn : 2 ≤ n) :
    ¬ ({x : ℂ | (ratF^[n - 1] (11 : ℂ)).re < x.re} ⊆ rightHalfPlaneTen) := by
  intro hsub
  have h10 : (10 : ℂ) ∈ {x : ℂ | (ratF^[n - 1] (11 : ℂ)).re < x.re} := by
    have hlt := (re_iterate_ratF_eleven_lt_ten (by omega : 1 ≤ n - 1)).2
    simp only [mem_ofPred_eq, re_ofNat]
    linarith
  have hmem := hsub h10
  rw [mem_rightHalfPlaneTen, re_ofNat] at hmem
  linarith

/-- **Section 6.2 (Definition 6.9 / Lemma 6.10) large-$n$ forward-$f$ failure, part 2**: for every
$n \ge 5$, the forward-$f$ support intersection
$(\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C}) \cap
\{x \in \mathbb{C} \mid \Re(x) > \Re(f^{\circ (n-1)}(11))\}$
fails to lie in $\mathbb{H}_0$ (witnessed by a root $z_2 \in f^{-2}(-1)$ with
$2 < \Re(z_2) \le 10$). -/
theorem not_support_inter_re_gt_iterate_ratF_eleven_subset_rightHalfPlaneTen
    {n : ℕ} (hn : 5 ≤ n) :
    ¬ ((((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) ∩
        {x : ℂ | (ratF^[n - 1] (11 : ℂ)).re < x.re} ⊆ rightHalfPlaneTen) := by
  intro hsub
  obtain ⟨z₂, hz₂_pre, hz₂_gt2, hz₂_le10⟩ := exists_mem_preimageAt_two_re_gt_two_le_ten
  have hz₂_P : z₂ ∈ preimageSetP := mem_preimageSetP.mpr ⟨2, hz₂_pre⟩
  have hz₂_supp : z₂ ∈ ((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support := by
    rw [support_muLimitPosMeasure_eq]
    exact Or.inl ⟨z₂, subset_closure hz₂_P, rfl⟩
  have hlt2 := re_iterate_ratF_eleven_lt_two (by omega : 4 ≤ n - 1)
  have hmem := hsub ⟨hz₂_supp, by simp only [mem_ofPred_eq]; linarith⟩
  rw [mem_rightHalfPlaneTen] at hmem
  linarith

/-- **Section 6.2 sharp repair**: the shifted right half-plane
$\{x \in \mathbb{C} \mid 11 + 3(n - 1) < \Re(x)\}$ containing $h^{\circ (n-1)}(\{\Re(x) > 11\})$. -/
@[expose] def rightShiftDomain (n : ℕ) : Set ℂ := {x : ℂ | 11 + 3 * ((n : ℝ) - 1) < x.re}

theorem rightShiftDomain_def (n : ℕ) :
    rightShiftDomain n = {x : ℂ | 11 + 3 * ((n : ℝ) - 1) < x.re} := rfl

@[simp, grind =]
theorem mem_rightShiftDomain {n : ℕ} {x : ℂ} :
    x ∈ rightShiftDomain n ↔ 11 + 3 * ((n : ℝ) - 1) < x.re := Iff.rfl

/-- For every $n \ge 1$, `rightShiftDomain n` lies inside $\mathbb{H}_0 = \{\Re(x) > 10\}$. -/
theorem rightShiftDomain_subset_rightHalfPlaneTen {n : ℕ} (hn : 1 ≤ n) :
    rightShiftDomain n ⊆ rightHalfPlaneTen := by
  intro x hx
  rw [mem_rightShiftDomain] at hx
  rw [mem_rightHalfPlaneTen]
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- The $(n - 1)$-st iterate of the inverse branch $h$ maps $\{x \in \mathbb{C} \mid \Re(x) > 11\}$
into `rightShiftDomain n` (and hence into $\mathbb{H}_0$) for every $n \ge 1$. -/
theorem iterate_invBranchH_mapsTo_rightShiftDomain {n : ℕ} (hn : 1 ≤ n) :
    MapsTo (invBranchH^[n - 1]) {x : ℂ | 11 < x.re} (rightShiftDomain n) := by
  intro x hx
  have hx_ten : x ∈ rightHalfPlaneTen := by
    rw [mem_rightHalfPlaneTen]; exact lt_trans (by norm_num : (10 : ℝ) < 11) hx
  rw [mem_rightShiftDomain]
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · simp only [Nat.cast_one, sub_self, mul_zero, add_zero]; exact hx
  · have hm : 1 ≤ n - 1 := by omega
    have hgt := re_iterate_invBranchH_gt hx_ten hm
    rw [hn_cast] at hgt
    have hx' : 11 < x.re := hx
    linarith

/-- **Section 6.2 (Definition 6.9) repaired support-partition sets $\mathfrak{P}_n$**:
replacing the forward-$f$ typo $f^{n-1}(L_{11})$ by the inverse-branch threshold
$\Re(h^{\circ (n-1)}(11))$:
- for $n = k + 1 \ge 1$, $\mathfrak{P}_n := (\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C}) \cap
  \{x \in \mathbb{C} \mid \Re(h^{\circ (n-1)}(11)) < \Re(x)\}$;
- for $n = 0$, $\mathfrak{P}_0 := (\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C}) \setminus
  \bigcup_{n = 1}^{\infty} \mathfrak{P}_n$. -/
@[expose] noncomputable def supportPartition : ℕ → Set ℂ
  | 0 => (((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) \
      ⋃ k : ℕ, ((((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) ∩
        {x : ℂ | (invBranchH^[k] (11 : ℂ)).re < x.re})
  | k + 1 => (((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) ∩
      {x : ℂ | (invBranchH^[k] (11 : ℂ)).re < x.re}

/-- Unfolding of `supportPartition (k + 1)` (Definition 6.9). -/
theorem supportPartition_succ (k : ℕ) :
    supportPartition (k + 1) =
      (((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) ∩
        {x : ℂ | (invBranchH^[k] (11 : ℂ)).re < x.re} := rfl

/-- Unfolding of `supportPartition n` for $n \ge 1$ (Definition 6.9). -/
theorem supportPartition_of_pos {n : ℕ} (hn : 1 ≤ n) :
    supportPartition n =
      (((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) ∩
        {x : ℂ | (invBranchH^[n - 1] (11 : ℂ)).re < x.re} := by
  cases n with
  | zero => omega
  | succ k => rfl

/-- Exact complement formula $\mathfrak{P}_0 = (\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C})
\setminus \bigcup_{n \ge 1} \mathfrak{P}_n$ (Definition 6.9). -/
theorem supportPartition_zero :
    supportPartition 0 =
      (((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) \
        ⋃ k : ℕ, supportPartition (k + 1) := rfl

/-- The repaired sets $\mathfrak{P}_0$ and $\bigcup_{n \ge 1} \mathfrak{P}_n$ partition
$\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C}$ (Definition 6.9). -/
theorem supportPartition_union_eq_support :
    supportPartition 0 ∪ (⋃ k : ℕ, supportPartition (k + 1)) =
      ((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support := by
  rw [supportPartition_zero]
  refine Set.sdiff_union_of_subset ?_
  exact Set.iUnion_subset fun k ↦ Set.inter_subset_left

/-- Disjointness of $\mathfrak{P}_0$ and $\bigcup_{n \ge 1} \mathfrak{P}_n$ (Definition 6.9). -/
theorem disjoint_supportPartition_zero_iUnion :
    Disjoint (supportPartition 0) (⋃ k : ℕ, supportPartition (k + 1)) := by
  rw [supportPartition_zero]
  exact Set.disjoint_sdiff_left

/-- Explicit half-plane characterization
$\mathfrak{P}_0 = (\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C}) \cap \{x \mid \Re(x) \le 11\}$. -/
theorem supportPartition_zero_eq :
    supportPartition 0 =
      (((↑) : ℂ → OnePoint ℂ) ⁻¹' muLimitPosMeasure.support) ∩ {x : ℂ | x.re ≤ 11} := by
  ext x
  simp only [supportPartition_zero, Set.mem_sdiff, Set.mem_iUnion, supportPartition_succ,
    Set.mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, not_lt.mp fun h11 ↦ hnot ⟨0, hx, ?_⟩⟩
    simpa using h11
  · rintro ⟨hx, hx_le⟩
    refine ⟨hx, ?_⟩
    rintro ⟨k, _, hlt⟩
    rcases k with _ | m
    · simp only [Function.iterate_zero, id_eq, re_ofNat] at hlt
      linarith
    · have h11 : (11 : ℂ) ∈ rightHalfPlaneTen := by rw [mem_rightHalfPlaneTen]; norm_num
      have hgt := re_iterate_invBranchH_gt h11 (Nat.succ_pos m)
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      simp only [re_ofNat] at hgt
      linarith

/-- For every $n \ge 1$, the repaired set $\mathfrak{P}_n$ lies inside `rightShiftDomain n`. -/
theorem supportPartition_subset_rightShiftDomain {n : ℕ} (hn : 1 ≤ n) :
    supportPartition n ⊆ rightShiftDomain n := by
  cases n with
  | zero => omega
  | succ k =>
      intro x hx
      rw [supportPartition_succ] at hx
      rw [mem_rightShiftDomain]
      have hk_re : (11 : ℝ) + 3 * (((k + 1 : ℕ) : ℝ) - 1) ≤ (invBranchH^[k] (11 : ℂ)).re := by
        rcases k with _ | m
        · simp
        · have h11 : (11 : ℂ) ∈ rightHalfPlaneTen := by rw [mem_rightHalfPlaneTen]; norm_num
          have hgt := re_iterate_invBranchH_gt h11 (Nat.succ_pos m)
          simp only [re_ofNat] at hgt
          push_cast at hgt ⊢
          linarith
      exact lt_of_le_of_lt hk_re hx.2

/-- **Section 6.2 (Lemma 6.10) sharp $h$-branch repair**: for every $n \ge 1$, the repaired
support-partition set $\mathfrak{P}_n$ lies inside $\mathbb{H}_0 = \{\Re(x) > 10\}$. -/
theorem supportPartition_subset_rightHalfPlaneTen {n : ℕ} (hn : 1 ≤ n) :
    supportPartition n ⊆ rightHalfPlaneTen :=
  (supportPartition_subset_rightShiftDomain hn).trans (rightShiftDomain_subset_rightHalfPlaneTen hn)

/-- Monotonicity of the repaired support-partition sets: $\mathfrak{P}_n \subseteq \mathfrak{P}_m$
for $1 \le m \le n$. -/
theorem supportPartition_antitone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    supportPartition n ⊆ supportPartition m := by
  have h11 : (11 : ℂ) ∈ rightHalfPlaneTen := by rw [mem_rightHalfPlaneTen]; norm_num
  have hmono : Monotone fun k : ℕ ↦ (invBranchH^[k] (11 : ℂ)).re :=
    monotone_nat_of_le_succ fun k ↦ by
      have hk : invBranchH^[k] (11 : ℂ) ∈ rightHalfPlaneTen :=
        iterate_invBranchH_mem_rightHalfPlaneTen h11 k
      have hgt := re_iterate_invBranchH_gt hk (le_refl 1)
      simp only [Function.iterate_one, Nat.cast_one, mul_one] at hgt
      rw [← Function.iterate_succ_apply' invBranchH k (11 : ℂ)] at hgt
      linarith
  intro x hx
  rw [supportPartition_of_pos (le_trans hm hmn)] at hx
  rw [supportPartition_of_pos hm]
  exact ⟨hx.1, lt_of_le_of_lt (hmono (Nat.sub_le_sub_right hmn 1)) hx.2⟩

/-- The repaired support-partition tail $\bigcap_{n \ge 1} \mathfrak{P}_n$ is empty. -/
theorem iInter_supportPartition_eq_empty :
    (⋂ k : ℕ, supportPartition (k + 1)) = ∅ := by
  ext x
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  let k : ℕ := Nat.floor (max x.re 0) + 1
  refine ⟨k, fun hx ↦ ?_⟩
  have hdom : x ∈ rightShiftDomain (k + 1) :=
    supportPartition_subset_rightShiftDomain (Nat.succ_pos k) hx
  rw [mem_rightShiftDomain] at hdom
  have hlt : max x.re 0 < (k : ℝ) := by
    dsimp only [k]
    push_cast
    exact Nat.lt_floor_add_one (max x.re 0)
  have hle : x.re ≤ max x.re 0 := le_max_left _ _
  push_cast at hdom
  linarith

end Papers.arxiv_2312_05414

end
