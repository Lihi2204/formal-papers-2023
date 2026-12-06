module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Rolfes, Robert Schüler, Marc Christian
   Zimmermann, "Bounds on polarization problems on compact sets via mixed integer programming",
   arXiv:2303.10101, https://arxiv.org/abs/2303.10101. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Papers.arxiv_2303_10101.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Convex.Cone.Dual

/-!
# Darkest Points and Necessary Optimality Conditions

Section 2 of Jan Rolfes, Robert Schüler, and Marc Christian Zimmermann, *Bounds on polarization
problems on compact sets via mixed integer programming* (arXiv:2303.10101):

- **Necessary condition (`thm:necessary_condition`)**: every locally optimal configuration $C$ for
  the radial polarization problem on a compact nonempty set $A \subset \mathbb{R}^n$ satisfies
  $c \in \mathrm{conv}(\mathrm{Dark}_A(C))$ for all $c \in C$.
- **Instability (`prop:unstable`) & uniqueness corollary**: moving a single point $c \in C$ to any
  $c' \neq c$ when $C \subseteq \mathrm{conv}(\mathrm{Dark}_A(C))$ strictly decreases polarization
  and breaks the convex-hull containment, so at most one point $c$ completes any $(N-1)$-point
  configuration $C'$ to satisfy $\{c\} + C' \subseteq \mathrm{conv}(\mathrm{Dark}_A(\{c\} + C'))$.
- **Shadow certificate (`lem:shadow`)**: the dual shadow cone $N(p, C) = \{p + v \mid v \neq 0,\
  \forall w \in \mathrm{cone}\{p - c \mid c \in C\},\ \langle v, w \rangle \ge 0\}$ strictly
  decreases potential and certifies $p \notin \mathrm{Dark}_A(C)$ when $N(p, C) \cap A \neq
  \emptyset$.
- **Location of darkest points (`thm:darkest:points`)**: $\mathrm{Dark}_A(C) \subseteq
  \mathrm{int}(\mathrm{conv}(C)) \cup \partial A$ for any configuration $C \neq 0$, and in
  $\mathbb{R}^n$ ($n \ge 1$) any locally optimal configuration $C \neq 0$ meets the boundary
  $\partial A$ in at least one darkest point.

## Main declarations

- `subset_convexHull_darkestPoints_of_isLocalOptimal`
- `polarization_erase_add_lt`, `not_subset_convexHull_darkestPoints_erase_add`,
  `unique_completion_subset_convexHull_darkestPoints`
- `shadowSet`, `potential_lt_of_mem_shadowSet`, `notMem_darkestPoints_of_shadowSet_inter`
- `mem_interior_convexHull_or_frontier_of_mem_darkestPoints`,
  `darkestPoints_inter_frontier_nonempty_of_isLocalOptimal`

## Source correspondence

- Section 2 (`sn-article.tex`, lines 217–339):
  `thm:necessary_condition`, `prop:unstable`, unlabelled Corollary, `lem:shadow`,
  `thm:darkest:points`.

## Formalization Notes

- Lemma 2.4 (`lem:shadow`, part 1) and Theorem 2.5 (`thm:darkest:points`) assume $C \neq 0$, since
  for the empty configuration $C = 0$ the potential vanishes identically and every point of $A$ is
  darkest; Theorem 2.5 (part 2) assumes `[NeZero n]` ($n \ge 1$) since $\partial A = \emptyset$ in
  $\mathbb{R}^0$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_10101

open Set Metric Filter Topology
open scoped NNReal

variable {n : ℕ}

private theorem real_inner_lt_of_halfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p c a : E} {eps : ℝ} (heps : 0 < eps)
    (hle : inner ℝ a c + eps * ‖a‖ ^ 2 / 2 < inner ℝ a p) :
    dist p (c + eps • a) < dist p c := by
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
  have h1 : ‖p - (c + eps • a)‖ ^ 2 =
      ‖p - c‖ ^ 2 - 2 * eps * inner ℝ a (p - c) + eps ^ 2 * ‖a‖ ^ 2 := by
    rw [show p - (c + eps • a) = (p - c) - eps • a by abel, norm_sub_sq_real,
      inner_smul_right, norm_smul, Real.norm_of_nonneg heps.le]
    rw [real_inner_comm (p - c) a]
    ring
  rw [h1]
  have hin : eps * ‖a‖ ^ 2 / 2 < inner ℝ a (p - c) := by
    rw [inner_sub_right]
    linarith
  have hdiff : eps ^ 2 * ‖a‖ ^ 2 < 2 * eps * inner ℝ a (p - c) := by
    nlinarith
  linarith

/-- Section 2 (`thm:necessary_condition`): if $C$ is a locally optimal configuration on a compact
nonempty set $A \subset \mathbb{R}^n$ with respect to radial kernel $f$, then every $c \in C$ lies
in $\mathrm{conv}(\mathrm{Dark}_A(C))$. -/
theorem subset_convexHull_darkestPoints_of_isLocalOptimal {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAcpt : IsCompact A)
    {C : Multiset (EuclideanSpace ℝ (Fin n))} (hopt : IsLocalOptimal f A C) :
    ∀ c ∈ C, c ∈ convexHull ℝ (darkestPoints f A C) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨c, hcC, hc_not⟩ := hnot
  classical
  have hclosed_conv : IsClosed (convexHull ℝ (darkestPoints f A C)) :=
    (isCompact_convexHull_darkestPoints hf.continuousOn hAcpt C).isClosed
  obtain ⟨φ, u, hφc, hφconv⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed_conv hc_not
  let a : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
  have ha_eq : ∀ x : EuclideanSpace ℝ (Fin n), inner ℝ a x = φ x := fun x ↦
    InnerProductSpace.toDual_symm_apply
  have ha_ne : a ≠ 0 := by
    intro h0
    obtain ⟨d, hd⟩ :=
      exists_mem_darkestPoints hf.continuousOn (fun _ ht ↦ hf.nonneg ht) hAne hAcpt C
    have h1 : inner ℝ a c < u := by simpa [ha_eq] using hφc
    have h2 : u < inner ℝ a d := by
      simpa [ha_eq] using hφconv d (subset_convexHull ℝ _ hd)
    simp [h0] at h1 h2
    linarith
  obtain ⟨ω₀, hω₀⟩ := exists_multisetOfFn_eq C
  obtain ⟨δ, hδ, hmax⟩ := isLocalOptimal_iff_forall_rep.1 hopt ω₀ hω₀
  have hmem_ofFn : c ∈ multisetOfFn ω₀ := hω₀.symm ▸ hcC
  obtain ⟨i₀, hi₀⟩ := mem_multisetOfFn.1 hmem_ofFn
  let Hneg : Set (EuclideanSpace ℝ (Fin n)) := {p | φ p ≤ u}
  have hHneg_closed : IsClosed Hneg := isClosed_le φ.continuous continuous_const
  let Aneg : Set (EuclideanSpace ℝ (Fin n)) := A ∩ Hneg
  have hAneg_cpt : IsCompact Aneg := hAcpt.inter_right hHneg_closed
  have hpot_gt_on_Aneg : ∀ p ∈ Aneg, polarization f A C < potential f p C := by
    intro p ⟨hpA, hpHneg⟩
    refine lt_of_le_of_ne (polarization_le_potential (fun _ ht ↦ hf.nonneg ht) hpA C) ?_
    intro heq
    have hp_dark : p ∈ darkestPoints f A C := mem_darkestPoints.2 ⟨hpA, heq.symm⟩
    have hlt := hφconv p (subset_convexHull ℝ _ hp_dark)
    have hle : φ p ≤ u := hpHneg
    linarith
  have hexists_margin : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ Aneg, polarization f A C + η ≤ potential f p C := by
    by_cases hAneg_ne : Aneg.Nonempty
    · obtain ⟨p₀, hp₀, hp₀_min⟩ :=
        hAneg_cpt.exists_isMinOn hAneg_ne (continuous_potential hf.continuousOn C).continuousOn
      refine ⟨potential f p₀ C - polarization f A C, sub_pos.mpr (hpot_gt_on_Aneg p₀ hp₀),
        fun p hp ↦ ?_⟩
      have hle : potential f p₀ C ≤ potential f p C := hp₀_min hp
      linarith
    · refine ⟨1, zero_lt_one, fun p hp ↦ False.elim (hAneg_ne ⟨p, hp⟩)⟩
  obtain ⟨η, hη, hmargin⟩ := hexists_margin
  obtain ⟨R₀, hR₀⟩ := hAcpt.isBounded.exists_norm_le
  set R : ℝ := max 0 R₀ + ‖c‖ + 2
  have hunif : UniformContinuousOn f (Icc 0 R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨δf, hδf, hδf_unif⟩ :=
    (Metric.uniformContinuousOn_iff.1 hunif) (η / 2) (half_pos hη)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  set eps : ℝ := min ((u - φ c) / ‖a‖ ^ 2)
    (min (δ / (2 * ‖a‖)) (min (δf / (2 * ‖a‖)) (1 / ‖a‖)))
  have heps : 0 < eps := by
    refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))
    · exact div_pos (sub_pos.mpr hφc) (sq_pos_of_ne_zero ha_pos.ne')
    · exact div_pos hδ (by positivity)
    · exact div_pos hδf (by positivity)
    · exact div_pos zero_lt_one ha_pos
  let c' : EuclideanSpace ℝ (Fin n) := c + eps • a
  let ω' : Fin C.card → EuclideanSpace ℝ (Fin n) := Function.update ω₀ i₀ c'
  have heps_norm_lt_one : eps * ‖a‖ ≤ 1 := by
    have h1 : eps ≤ 1 / ‖a‖ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ ha_pos).1 h1
  have hω'_dist : ∀ i, dist (ω' i) (ω₀ i) < δ := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      dsimp only [ω']
      rw [Function.update_self, hi₀, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg heps.le]
      have h1 : eps ≤ δ / (2 * ‖a‖) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : eps * (2 * ‖a‖) ≤ δ := (le_div_iff₀ (by positivity)).1 h1
      linarith
    · simp [ω', hi, hδ]
  have hpol_le : polarization f A (multisetOfFn ω') ≤ polarization f A C := hmax ω' hω'_dist
  have hdiff_pot : ∀ p : EuclideanSpace ℝ (Fin n),
      potential f p (multisetOfFn ω') = potential f p C + (f (dist p c') - f (dist p c)) := by
    intro p
    conv_rhs => rw [← hω₀]
    simp only [potential_ofFn, ω']
    rw [← Finset.add_sum_erase _ (fun i ↦ f (dist p (Function.update ω₀ i₀ c' i)))
        (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ (fun i ↦ f (dist p (ω₀ i))) (Finset.mem_univ i₀)]
    have hsum_eq : ∑ x ∈ Finset.univ.erase i₀, f (dist p (Function.update ω₀ i₀ c' x)) =
        ∑ x ∈ Finset.univ.erase i₀, f (dist p (ω₀ x)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [Function.update_self, hi₀, hsum_eq]
    ring
  have hex_dark : ∃ q ∈ A, potential f q (multisetOfFn ω') ≤ polarization f A C := by
    obtain ⟨q, hq_mem⟩ := exists_mem_darkestPoints hf.continuousOn (fun _ ht ↦ hf.nonneg ht)
      hAne hAcpt (multisetOfFn ω')
    obtain ⟨hqA, hqpot⟩ := mem_darkestPoints.1 hq_mem
    exact ⟨q, hqA, hqpot.le.trans hpol_le⟩
  obtain ⟨q, hqA, hqle⟩ := hex_dark
  by_cases hqu : u < φ q
  · have hinner_lt : inner ℝ a c + eps * ‖a‖ ^ 2 / 2 < inner ℝ a q := by
      have heps_sq : eps * ‖a‖ ^ 2 ≤ u - φ c := by
        have h1 : eps ≤ (u - φ c) / ‖a‖ ^ 2 := min_le_left _ _
        exact (le_div_iff₀ (sq_pos_of_ne_zero ha_pos.ne')).1 h1
      rw [ha_eq c, ha_eq q]
      have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero ha_pos.ne'
      linarith
    have hdist_lt : dist q c' < dist q c := real_inner_lt_of_halfspace heps hinner_lt
    have hf_gt : f (dist q c) < f (dist q c') := hf.lt_of_lt dist_nonneg hdist_lt
    have hpot_gt : polarization f A C < potential f q (multisetOfFn ω') := by
      have hge := polarization_le_potential (fun _ ht ↦ hf.nonneg ht) hqA C
      linarith [hdiff_pot q]
    linarith
  · push Not at hqu
    have hqAneg : q ∈ Aneg := ⟨hqA, hqu⟩
    have hm := hmargin q hqAneg
    have hdist_cc' : dist c c' < δf := by
      rw [dist_comm, dist_eq_norm, show c' - c = eps • a by simp [c'], norm_smul,
        Real.norm_of_nonneg heps.le]
      have h1 : eps ≤ δf / (2 * ‖a‖) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : eps * (2 * ‖a‖) ≤ δf := (le_div_iff₀ (by positivity)).1 h1
      linarith
    have hdd : dist (dist q c') (dist q c) < δf := by
      rw [Real.dist_eq, dist_comm q c', dist_comm q c]
      exact (abs_dist_sub_le c' c q).trans_lt (by rw [dist_comm]; exact hdist_cc')
    have hqc : dist q c ∈ Icc 0 R := by
      refine ⟨dist_nonneg, ?_⟩
      calc dist q c = ‖q - c‖ := dist_eq_norm _ _
        _ ≤ ‖q‖ + ‖c‖ := norm_sub_le _ _
        _ ≤ R := by dsimp [R]; linarith [le_trans (hR₀ q hqA) (le_max_right 0 R₀)]
    have hqc' : dist q c' ∈ Icc 0 R := by
      refine ⟨dist_nonneg, ?_⟩
      calc dist q c' = ‖q - c'‖ := dist_eq_norm _ _
        _ ≤ ‖q‖ + ‖c'‖ := norm_sub_le _ _
        _ ≤ ‖q‖ + (‖c‖ + eps * ‖a‖) := by
          gcongr
          calc ‖c'‖ = ‖c + eps • a‖ := rfl
            _ ≤ ‖c‖ + ‖eps • a‖ := norm_add_le _ _
            _ = ‖c‖ + eps * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg heps.le]
        _ ≤ R := by
          dsimp [R]
          linarith [le_trans (hR₀ q hqA) (le_max_right 0 R₀), heps_norm_lt_one]
    have hfd : |f (dist q c') - f (dist q c)| < η / 2 := by
      simpa [Real.dist_eq] using hδf_unif _ hqc' _ hqc hdd
    have hfd_neg : -(η / 2) < f (dist q c') - f (dist q c) := (abs_lt.mp hfd).1
    linarith [hdiff_pot q]

/-- Section 2 (`prop:unstable`, part 1): if $C \subseteq \mathrm{conv}(\mathrm{Dark}_A(C))$ and we
replace $c \in C$ by $c' \neq c$, then the polarization strictly decreases:
$P_{f, A}((C \setminus \{c\}) + \{c'\}) < P_{f, A}(C)$. -/
theorem polarization_erase_add_lt {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} {C : Multiset (EuclideanSpace ℝ (Fin n))}
    (hconv : ∀ x ∈ C, x ∈ convexHull ℝ (darkestPoints f A C))
    {c c' : EuclideanSpace ℝ (Fin n)} (hc : c ∈ C) (hcc' : c' ≠ c) :
    polarization f A (c' ::ₘ C.erase c) < polarization f A C := by
  have hc_conv : c ∈ convexHull ℝ (darkestPoints f A C) := hconv c hc
  have hex_dark_hs : ∃ d ∈ darkestPoints f A C, inner ℝ (c - c') c ≤ inner ℝ (c - c') d := by
    by_contra hnone
    push Not at hnone
    have hsub : convexHull ℝ (darkestPoints f A C) ⊆
        {x : EuclideanSpace ℝ (Fin n) | inner ℝ (c - c') x < inner ℝ (c - c') c} := by
      refine convexHull_min (fun d hd ↦ hnone d hd) ?_
      have hconv_iio : Convex ℝ (Iio (inner ℝ (c - c') c)) := convex_Iio _
      exact hconv_iio.linear_preimage (innerSL ℝ (c - c')).toLinearMap
    have hc_lt : inner ℝ (c - c') c < inner ℝ (c - c') c := hsub hc_conv
    exact lt_irrefl _ hc_lt
  obtain ⟨d, hd, hd_hs⟩ := hex_dark_hs
  have hdist_lt : dist d c < dist d c' := by
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
    have h1 : ‖d - c'‖ ^ 2 = ‖d - c‖ ^ 2 + 2 * inner ℝ (d - c) (c - c') + ‖c - c'‖ ^ 2 := by
      rw [show d - c' = (d - c) + (c - c') by abel, norm_add_sq_real]
    have hpos : 0 < ‖c - c'‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hcc'.symm))
    have hin : 0 ≤ inner ℝ (d - c) (c - c') := by
      rw [real_inner_comm, inner_sub_right]
      linarith
    linarith
  have hf_lt : f (dist d c') < f (dist d c) := hf.lt_of_lt dist_nonneg hdist_lt
  have hpot_lt : potential f d (c' ::ₘ C.erase c) < potential f d C := by
    have hsplit : C = c ::ₘ C.erase c := (Multiset.cons_erase hc).symm
    conv_rhs => rw [hsplit]
    rw [potential_cons, potential_cons]
    linarith
  have hpol_le : polarization f A (c' ::ₘ C.erase c) ≤ potential f d (c' ::ₘ C.erase c) :=
    polarization_le_potential (fun _ ht ↦ hf.nonneg ht) (mem_darkestPoints.1 hd).1
      (c' ::ₘ C.erase c)
  exact hpol_le.trans_lt (hpot_lt.trans_eq (mem_darkestPoints.1 hd).2)

/-- Section 2 (`prop:unstable`, part 2): under the hypotheses of `polarization_erase_add_lt`, the
perturbed configuration $C' = (C \setminus \{c\}) + \{c'\}$ fails the convex-hull condition
$C' \subseteq \mathrm{conv}(\mathrm{Dark}_A(C'))$. -/
theorem not_subset_convexHull_darkestPoints_erase_add {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} {C : Multiset (EuclideanSpace ℝ (Fin n))}
    (hconv : ∀ x ∈ C, x ∈ convexHull ℝ (darkestPoints f A C))
    {c c' : EuclideanSpace ℝ (Fin n)} (hc : c ∈ C) (hcc' : c' ≠ c) :
    ¬ ∀ x ∈ c' ::ₘ C.erase c, x ∈ convexHull ℝ (darkestPoints f A (c' ::ₘ C.erase c)) := by
  intro hconv'
  have hlt1 : polarization f A (c' ::ₘ C.erase c) < polarization f A C :=
    polarization_erase_add_lt hf hconv hc hcc'
  have hlt2 : polarization f A (c ::ₘ (c' ::ₘ C.erase c).erase c') <
      polarization f A (c' ::ₘ C.erase c) :=
    polarization_erase_add_lt hf hconv' (Multiset.mem_cons_self _ _) hcc'.symm
  have hC_eq : c ::ₘ (c' ::ₘ C.erase c).erase c' = C := by
    rw [Multiset.erase_cons_head, Multiset.cons_erase hc]
  rw [hC_eq] at hlt2
  exact lt_asymm hlt1 hlt2

/-- Section 2 (unlabelled Corollary following `prop:unstable`): given a configuration $C'$ of
size $N - 1$ (written generally for any multiset $C'$), there is at most one point $c \in
\mathbb{R}^n$ such that $\{c\} + C' \subseteq \mathrm{conv}(\mathrm{Dark}_A(\{c\} + C'))$. -/
theorem unique_completion_subset_convexHull_darkestPoints {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (C' : Multiset (EuclideanSpace ℝ (Fin n))) {c₁ c₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : ∀ x ∈ c₁ ::ₘ C', x ∈ convexHull ℝ (darkestPoints f A (c₁ ::ₘ C')))
    (h₂ : ∀ x ∈ c₂ ::ₘ C', x ∈ convexHull ℝ (darkestPoints f A (c₂ ::ₘ C'))) :
    c₁ = c₂ := by
  by_contra hne
  have hnot := not_subset_convexHull_darkestPoints_erase_add hf h₁
    (Multiset.mem_cons_self c₁ C') (Ne.symm hne)
  rw [Multiset.erase_cons_head] at hnot
  exact hnot h₂

/-- The shadow certificate set $N(p, C) = \{p + v \mid v \neq 0,\ \forall w \in
\mathrm{cone}\{p - c \mid c \in C\},\ \langle v, w \rangle \ge 0\}$ of Lemma `lem:shadow`. -/
def shadowSet (p : EuclideanSpace ℝ (Fin n)) (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {q | q - p ≠ 0 ∧
    ∀ w ∈ (PointedCone.hull ℝ {p - c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n))),
      0 ≤ inner ℝ (q - p) w}

@[simp, grind =]
theorem mem_shadowSet {p q : EuclideanSpace ℝ (Fin n)}
    {C : Multiset (EuclideanSpace ℝ (Fin n))} :
    q ∈ shadowSet p C ↔ q - p ≠ 0 ∧
      ∀ w ∈ (PointedCone.hull ℝ {p - c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n))),
        0 ≤ inner ℝ (q - p) w := Iff.rfl

theorem add_mem_shadowSet_iff {p v : EuclideanSpace ℝ (Fin n)}
    {C : Multiset (EuclideanSpace ℝ (Fin n))} :
    p + v ∈ shadowSet p C ↔ v ≠ 0 ∧
      ∀ w ∈ (PointedCone.hull ℝ {p - c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n))),
        0 ≤ inner ℝ v w := by
  simp [shadowSet]

theorem mem_shadowSet_of_forall_mem {p v : EuclideanSpace ℝ (Fin n)}
    {C : Multiset (EuclideanSpace ℝ (Fin n))} (hv : v ≠ 0)
    (hinner : ∀ c ∈ C, 0 ≤ inner ℝ v (p - c)) :
    p + v ∈ shadowSet p C := by
  refine (add_mem_shadowSet_iff).2 ⟨hv, fun w hw ↦ ?_⟩
  change w ∈ (Submodule.span ℝ≥0 {p - c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n))) at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact hinner c hc
  | zero => simp
  | add x y _ _ hx hy =>
    rw [inner_add_right]
    exact add_nonneg hx hy
  | smul r x _ hx =>
    change 0 ≤ inner ℝ v ((r : ℝ) • x)
    rw [inner_smul_right]
    exact mul_nonneg r.coe_nonneg hx

/-- Section 2 (`lem:shadow`, part 1): for all $q \in N(p, C)$ we have $U_f(q, C) < U_f(p, C)$,
provided $C \neq 0$ so the nonempty sum strictly decreases. (Note: when $C = 0$, $U_f(q, 0) = 0 =
U_f(p, 0)$, so $C \neq 0$ is required for strict inequality in part 1.) -/
theorem potential_lt_of_mem_shadowSet {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {p q : EuclideanSpace ℝ (Fin n)} {C : Multiset (EuclideanSpace ℝ (Fin n))}
    (hC : C ≠ 0) (hq : q ∈ shadowSet p C) :
    potential f q C < potential f p C := by
  obtain ⟨hv, hcone⟩ := hq
  have hterm : ∀ c ∈ C, f (dist q c) < f (dist p c) := by
    intro c hc
    have hmem_cone : p - c ∈ (PointedCone.hull ℝ {p - c' | c' ∈ C} :
        Set (EuclideanSpace ℝ (Fin n))) :=
      Submodule.subset_span ⟨c, hc, rfl⟩
    have hin : 0 ≤ inner ℝ (q - p) (p - c) := hcone (p - c) hmem_cone
    have hdist_lt : dist p c < dist q c := by
      rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
      have hsq : ‖q - c‖ ^ 2 =
          ‖p - c‖ ^ 2 + 2 * inner ℝ (p - c) (q - p) + ‖q - p‖ ^ 2 := by
        rw [show q - c = (p - c) + (q - p) by abel, norm_add_sq_real]
      have hv2 : 0 < ‖q - p‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
      rw [real_inner_comm] at hsq
      linarith
    exact hf.lt_of_lt dist_nonneg hdist_lt
  clear hv hcone
  have hCpos : 0 < C.card := Multiset.card_pos.mpr hC
  induction C using Multiset.induction_on with
  | empty => simp at hCpos
  | cons c C ih =>
    rw [potential_cons, potential_cons]
    have hhead : f (dist q c) < f (dist p c) := hterm c (Multiset.mem_cons_self _ _)
    by_cases hC' : C = 0
    · subst hC'; simpa using hhead
    · have htail := ih hC' (fun d hd ↦ hterm d (Multiset.mem_cons_of_mem hd))
        (Multiset.card_pos.mpr hC')
      exact add_lt_add hhead htail

/-- Section 2 (`lem:shadow`, part 2): if $N(p, C) \cap A \neq \emptyset$ and $C \neq 0$, then
$p \notin \mathrm{Dark}_A(C)$. -/
theorem notMem_darkestPoints_of_shadowSet_inter {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)}
    {C : Multiset (EuclideanSpace ℝ (Fin n))} (hC : C ≠ 0)
    (hint : (shadowSet p C ∩ A).Nonempty) :
    p ∉ darkestPoints f A C := by
  intro hp_dark
  obtain ⟨q, hq_shadow, hqA⟩ := hint
  have hlt := potential_lt_of_mem_shadowSet hf hC hq_shadow
  have hle := polarization_le_potential (fun _ ht ↦ hf.nonneg ht) hqA C
  linarith [(mem_darkestPoints.1 hp_dark).2]

private lemma exists_nonzero_separating_of_notMem_interior_convexHull
    {C : Multiset (EuclideanSpace ℝ (Fin n))} (hC : C ≠ 0)
    {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∉ interior (convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ a : EuclideanSpace ℝ (Fin n), a ≠ 0 ∧ ∀ c ∈ C, inner ℝ a c ≤ inner ℝ a p := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {c | c ∈ C}
  let K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ S
  by_cases hKne : (interior K).Nonempty
  · obtain ⟨φ, hφne, hφmax⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ S) hp hKne
    let a : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
    refine ⟨a, ?_, fun c hc ↦ ?_⟩
    · intro ha0
      apply hφne
      ext x
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))]
      simp [a, ha0]
    · rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
      exact hφmax c (subset_convexHull ℝ S hc)
  · have hSne : S.Nonempty := by
      obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hC
      exact ⟨c, hc⟩
    obtain ⟨c₀, hc₀⟩ := hSne
    have hKne_set : K.Nonempty := ⟨c₀, subset_convexHull ℝ S hc₀⟩
    have hKconv : Convex ℝ K := convex_convexHull ℝ S
    have haff_ne_top : affineSpan ℝ S ≠ ⊤ := by
      intro htop
      have hint : (interior (convexHull ℝ S)).Nonempty :=
        (interior_convexHull_nonempty_iff_affineSpan_eq_top).mpr htop
      exact hKne hint
    by_cases hp_aff : p ∈ affineSpan ℝ S
    · have hdir_ne_top : (affineSpan ℝ S).direction ≠ ⊤ := by
        intro hdir
        apply haff_ne_top
        exact (AffineSubspace.direction_eq_top_iff_of_nonempty
          ⟨c₀, subset_affineSpan ℝ S hc₀⟩).1 hdir
      have hbot_lt : (affineSpan ℝ S).directionᗮ ≠ ⊥ := by
        intro hbot
        apply hdir_ne_top
        exact Submodule.orthogonal_eq_bot_iff.mp hbot
      obtain ⟨a, ha_orth, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot_lt
      refine ⟨a, ha_ne, fun c hc ↦ ?_⟩
      have hsub_mem : c - p ∈ (affineSpan ℝ S).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hc) hp_aff
      have hin0 : inner ℝ a (c - p) = 0 :=
        (Submodule.mem_orthogonal' _ a).1 ha_orth (c - p) hsub_mem
      rw [inner_sub_right] at hin0
      linarith
    · have haff_closed : IsClosed (affineSpan ℝ S : Set (EuclideanSpace ℝ (Fin n))) :=
        AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ S)
      obtain ⟨φ, u, hφ_aff, hφp⟩ := geometric_hahn_banach_closed_point
        (AffineSubspace.convex (affineSpan ℝ S)) haff_closed hp_aff
      let a : EuclideanSpace ℝ (Fin n) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
      refine ⟨a, ?_, fun c hc ↦ ?_⟩
      · intro ha0
        apply (show φ c₀ ≠ φ p by linarith [hφ_aff c₀ (subset_affineSpan ℝ S hc₀)])
        simp only [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
          (x := c₀) (y := φ), ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin n)) (x := p) (y := φ)]
        simp [a, ha0]
      · rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
        have hc_lt : φ c < u := hφ_aff c (subset_affineSpan ℝ S hc)
        linarith

/-- Section 2 (`thm:darkest:points`, part 1): every darkest point of a nonempty configuration
$C \neq 0$ lies either in $\mathrm{int}(\mathrm{conv}(C))$ or in the boundary $\partial A$:
$\mathrm{Dark}_A(C) \subseteq \mathrm{int}(\mathrm{conv}(C)) \cup \partial A$. -/
theorem mem_interior_convexHull_or_frontier_of_mem_darkestPoints
    {f : ℝ → ℝ} (hf : IsRadialKernel f) {A : Set (EuclideanSpace ℝ (Fin n))}
    {C : Multiset (EuclideanSpace ℝ (Fin n))} (hC : C ≠ 0)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ darkestPoints f A C) :
    p ∈ interior (convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n)))) ∨
      p ∈ frontier A := by
  by_cases hp_intC : p ∈ interior (convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n))))
  · exact Or.inl hp_intC
  · right
    refine ⟨subset_closure (mem_darkestPoints.1 hp).1, fun hp_intA ↦ ?_⟩
    obtain ⟨a, ha_ne, ha_sep⟩ := exists_nonzero_separating_of_notMem_interior_convexHull hC hp_intC
    have hnhds : A ∈ nhds p := isOpen_interior.mem_nhds hp_intA |> Filter.mem_of_superset <|
      interior_subset
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨ε, hε, hball⟩ := hnhds
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    set t : ℝ := ε / (2 * ‖a‖)
    have ht : 0 < t := div_pos hε (by positivity)
    let q : EuclideanSpace ℝ (Fin n) := p + t • a
    have hqA : q ∈ A := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le]
      have : t * ‖a‖ = ε / 2 := by
        dsimp [t]
        field_simp
      linarith
    have hq_shadow : q ∈ shadowSet p C := by
      refine mem_shadowSet_of_forall_mem (smul_ne_zero ht.ne' ha_ne) fun c hc ↦ ?_
      rw [inner_smul_left, inner_sub_right]
      exact mul_nonneg ht.le (sub_nonneg.mpr (ha_sep c hc))
    exact notMem_darkestPoints_of_shadowSet_inter hf hC ⟨q, hq_shadow, hqA⟩ hp

/-- Section 2 (`thm:darkest:points`, part 2): in $\mathbb{R}^n$ ($n \ge 1$), if $C \neq 0$ is
locally optimal for a compact nonempty set $A$, then $\mathrm{Dark}_A(C) \cap \partial A \neq
\emptyset$. -/
theorem darkestPoints_inter_frontier_nonempty_of_isLocalOptimal [NeZero n]
    {f : ℝ → ℝ} (hf : IsRadialKernel f) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAcpt : IsCompact A)
    {C : Multiset (EuclideanSpace ℝ (Fin n))} (hC : C ≠ 0) (hopt : IsLocalOptimal f A C) :
    (darkestPoints f A C ∩ frontier A).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub_int : darkestPoints f A C ⊆
      interior (convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro p hp
    rcases mem_interior_convexHull_or_frontier_of_mem_darkestPoints hf hC hp with h | hfA
    · exact h
    · exact False.elim (by
        have hmem : p ∈ darkestPoints f A C ∩ frontier A := ⟨hp, hfA⟩
        rw [hempty] at hmem
        exact hmem)
  have hconv_sub : convexHull ℝ (darkestPoints f A C) ⊆
      interior (convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n)))) :=
    convexHull_min hsub_int (convex_convexHull ℝ _).interior
  have hC_sub : ∀ c ∈ C,
      c ∈ interior (convexHull ℝ ({x | x ∈ C} : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun c hc ↦ hconv_sub (subset_convexHull_darkestPoints_of_isLocalOptimal hf hAne hAcpt hopt c hc)
  have hKsub : convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n))) ⊆
      interior (convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n)))) :=
    convexHull_min hC_sub (convex_convexHull ℝ _).interior
  have hKeq : interior (convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n)))) =
      convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n))) :=
    Subset.antisymm interior_subset hKsub
  have hK_open : IsOpen (convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [← hKeq]
    exact isOpen_interior
  have hS_fin : ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n))).Finite :=
    C.toFinset.finite_toSet.subset fun x hx ↦ Multiset.mem_toFinset.mpr hx
  have hK_cpt : IsCompact (convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n)))) :=
    hS_fin.isCompact_convexHull ℝ
  obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hC
  have hK_ne : (convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
    ⟨c₀, subset_convexHull ℝ _ hc₀⟩
  have hclopen : convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n))) = Set.univ :=
    IsClopen.eq_univ ⟨hK_cpt.isClosed, hK_open⟩ hK_ne
  have hnot_unbounded :
      ¬ Bornology.IsBounded (convexHull ℝ ({c | c ∈ C} : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [hclopen]
    intro hbd
    obtain ⟨R, hR⟩ := hbd.exists_norm_le
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (max 0 R + 1)
    have he₀ : ‖e₀‖ = max 0 R + 1 := by
      simpa [e₀] using abs_of_nonneg (by positivity : 0 ≤ max 0 R + 1)
    have hle := hR e₀ (mem_univ _)
    linarith [le_max_right 0 R]
  exact hnot_unbounded hK_cpt.isBounded

end Papers.arxiv_2303_10101
