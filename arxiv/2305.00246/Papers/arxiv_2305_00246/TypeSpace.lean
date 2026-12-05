module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00246.PreTypeSpace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type Space $T(\varepsilon)$, Reachability Sets $E_n^\varepsilon(x)$, and Measure Bridge

Deterministic Section 8 geometry of the compact type space $T(\varepsilon)$ and $n$-step
reachability sets $E_n^\varepsilon(x)$ for a homogeneous RIFS on $\mathbb{R}$, building on
`Papers.arxiv_2305_00246.PreTypeSpace`, following Michel Dekking, Károly Simon, Balázs Székely,
and Nóra Szekeres, *The interior of randomly perturbed self-similar sets on the line*
(`arXiv:2305.00246`).

## Main declarations

- `Papers.arxiv_2305_00246.preTypeComponents`, `Papers.arxiv_2305_00246.preTypeCompCount`,
  `Papers.arxiv_2305_00246.compLeft`, `Papers.arxiv_2305_00246.compRight`,
  `Papers.arxiv_2305_00246.projLeft`, `Papers.arxiv_2305_00246.projRight`,
  `Papers.arxiv_2305_00246.dHat`, `Papers.arxiv_2305_00246.minCompLength`,
  `Papers.arxiv_2305_00246.epsGeom`, `Papers.arxiv_2305_00246.typeSpace`,
  `Papers.arxiv_2305_00246.reachStep`, `Papers.arxiv_2305_00246.reachIter`,
  `Papers.arxiv_2305_00246.typeSpace_eq_iUnion_Icc`,
  `Papers.arxiv_2305_00246.exists_interval_subset_reachStep`,
  `Papers.arxiv_2305_00246.exists_reachIter_eq_typeSpace`,
  `Papers.arxiv_2305_00246.reachIter_isOpen_inter_typeSpace`,
  `Papers.arxiv_2305_00246.volume_pos_of_mem_reachIter_succ`.

## Source correspondence & errata

Formalizes Section 8 of `arXiv:2305.00246`: parameters, Claim `\label{z44}`,
type space $T(\varepsilon)$, Claim
`\label{z37}`, covering, Facts `\label{z27}`–`\label{z25}`, Claim `\label{z20}`,
and Proposition `\label{z29}`.

Two minor boundary omissions in `arXiv:2305.00246` are formalized in their exact form:
1. In Fact `\label{z27}`(a), the outermost endpoints $\widetilde{\alpha}, \widetilde{\beta}$ of
   $V_0 = (\widetilde{\alpha}, \widetilde{\beta})$ do not lie in the red-interval endpoint sets;
   left endpoints of $\mathcal{G}_m$ lie in
   $\{\widetilde{\alpha}\} \cup \bigcup_{\ell=1}^m \mathcal{J}_\ell$ and right endpoints in
   $\{\widetilde{\beta}\} \cup \bigcup_{\ell=1}^m \mathcal{B}_\ell$.
2. In Fact `\label{z26}`, $(\alpha', \beta') \cap T(\varepsilon)$ equals
   $[\alpha' + \varepsilon, \beta' - \varepsilon] \cap T(\varepsilon)$ (closed) rather than
   $(\alpha' + \varepsilon, \beta' - \varepsilon) \cap T(\varepsilon)$ (open), as used in
   Proposition `\label{z29}`.
-/

namespace Papers.arxiv_2305_00246

open Set MeasureTheory

public section

/-! ### Part 3: Type space `T(ε)`, Proposition `\label{z29}`, and positive-measure bridge -/

/-- Connected-component open intervals `{(α_i, β_i)}` of `T(0) = V_{N_0}` (`\label{z45}`(b)). -/
noncomputable def preTypeComponents {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) : List (ℝ × ℝ) :=
  preTypeIterIntervals a t θ (stabilizationTime a t θ)

/-- Number `\tau` of connected components of `T(0)` (`\label{z45}`(b)). -/
noncomputable def preTypeCompCount {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) : ℕ :=
  (preTypeComponents a t θ).length

/-- Left endpoint `\alpha_i` of the `i`-th connected component of `T(0)`. -/
noncomputable def compLeft {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ)
    (i : Fin (preTypeCompCount a t θ)) : ℝ := (preTypeComponents a t θ)[i].1

/-- Right endpoint `\beta_i` of the `i`-th connected component of `T(0)`. -/
noncomputable def compRight {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ)
    (i : Fin (preTypeCompCount a t θ)) : ℝ := (preTypeComponents a t θ)[i].2

/-- Left endpoint `a_{i,k} = a * \alpha_i + c_k` (`\label{z45}`(c)). -/
noncomputable def projLeft {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ)
    (i : Fin (preTypeCompCount a t θ)) (k : Fin (rifsStripeCount t θ)) : ℝ :=
  a * compLeft a t θ i + stripeLeft t θ k

/-- Right endpoint `b_{i,k} = a * \beta_i + d_k` (`\label{z45}`(c)). -/
noncomputable def projRight {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ)
    (i : Fin (preTypeCompCount a t θ)) (k : Fin (rifsStripeCount t θ)) : ℝ :=
  a * compRight a t θ i + stripeRight t θ k

/-- List of projected component-stripe endpoints `{a * α_i + c_k, a * β_i + d_k}`. -/
noncomputable def projEndpointList {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) : List ℝ :=
  (preTypeComponents a t θ).flatMap fun p ↦
    (rifsStripes t θ).flatMap fun s ↦ [a * p.1 + s.1, a * p.2 + s.2]

/-- List of strictly positive pairwise gaps among elements of `xs`. -/
noncomputable def posGapList (xs : List ℝ) : List ℝ :=
  (xs.flatMap fun x ↦ xs.map fun y ↦ |x - y|).filter fun d ↦
    @decide (0 < d) (Classical.propDecidable _)

/-- Minimum positive separation `\widehat{d}` among `{a_{i,k}, b_{i,k}}` (`\label{z45}`(d)). -/
noncomputable def dHat {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) : ℝ :=
  listMin (posGapList (projEndpointList a t θ))

/-- Minimum component length `min_i (\beta_i - \alpha_i)` of `T(0)`. -/
noncomputable def minCompLength {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) : ℝ :=
  listMin ((preTypeComponents a t θ).map fun p ↦ p.2 - p.1)

/-- Geometric threshold `\varepsilon_{\mathrm{geom}} := \frac{a}{10} \min(w, \widehat{d},
\min_i (\beta_i - \alpha_i))`. -/
noncomputable def epsGeom {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) : ℝ :=
  (a / 10) * min (minStripeWidth t θ) (min (dHat a t θ) (minCompLength a t θ))

/-- Type space `T(\varepsilon) := T(0) \ \bigcup_{x \in \partial T(0)} B(x, \varepsilon)`. -/
noncomputable def typeSpace {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ) : Set ℝ :=
  preTypeSpace a t θ \ ⋃ x ∈ frontier (preTypeSpace a t θ), Metric.ball x ε

/-- One-step reachability set `E_1^\varepsilon(x)`. -/
noncomputable def reachStep {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε x : ℝ) : Set ℝ :=
  {y ∈ typeSpace a t θ ε | x ∈ typeSpace a t θ ε ∧
    ∃ k : Fin (rifsStripeCount t θ), ell1 a (stripeRight t θ k) x < y ∧
      y < ell2 a (stripeLeft t θ k) x}

/-- `n`-step reachability set `E_n^\varepsilon(x)`. -/
noncomputable def reachIter {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ) : ℕ → ℝ → Set ℝ
  | 0, x => {x} ∩ typeSpace a t θ ε
  | 1, x => reachStep a t θ ε x
  | n + 2, x => ⋃ z ∈ reachIter a t θ ε (n + 1) x, reachStep a t θ ε z

theorem minCompLength_le {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (i : Fin (preTypeCompCount a t θ)) :
    minCompLength a t θ ≤ compRight a t θ i - compLeft a t θ i :=
  listMin_le (List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩)

theorem typeSpace_subset_preTypeSpace {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ) :
    typeSpace a t θ ε ⊆ preTypeSpace a t θ := sdiff_subset

theorem reachIter_succ {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    reachIter a t θ ε (n + 1) x = ⋃ z ∈ reachIter a t θ ε n x, reachStep a t θ ε z := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩; rfl

theorem reachIter_subset_typeSpace {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ) (n : ℕ) (x : ℝ) :
    reachIter a t θ ε n x ⊆ typeSpace a t θ ε := by
  match n with
  | 0 => exact inter_subset_right | 1 => exact fun _ h ↦ h.1
  | _ + 2 => exact iUnion₂_subset fun _ _ _ hy ↦ hy.1

/-- For every `n ≥ 1` and `x₀ ∈ ℝ`, `E_n^ε(x₀)` is the intersection of an open set with `T(ε)`. -/
theorem reachIter_isOpen_inter_typeSpace {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (x₀ : ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ reachIter a t θ ε n x₀ = U ∩ typeSpace a t θ ε := by
  have hstep_open : ∀ S : Set ℝ, ∃ U : Set ℝ, IsOpen U ∧
      (⋃ z ∈ S, reachStep a t θ ε z) = U ∩ typeSpace a t θ ε := fun S ↦
    ⟨⋃ z ∈ S ∩ typeSpace a t θ ε, ⋃ k : Fin (rifsStripeCount t θ),
        Ioo (ell1 a (stripeRight t θ k) z) (ell2 a (stripeLeft t θ k) z),
      isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo, by
        ext y; simp only [mem_iUnion, mem_inter_iff, reachStep, mem_ofPred_eq, mem_Ioo]
        exact ⟨fun ⟨z, hzS, hyT, hzT, k, h1, h2⟩ ↦ ⟨⟨z, ⟨hzS, hzT⟩, k, h1, h2⟩, hyT⟩,
          fun ⟨⟨z, ⟨hzS, hzT⟩, k, h1, h2⟩, hyT⟩ ↦ ⟨z, hzS, hyT, hzT, k, h1, h2⟩⟩⟩
  match n with
  | 0 => omega
  | 1 => obtain ⟨U, hU, hEq⟩ := hstep_open {x₀}; exact ⟨U, hU, by simpa [reachIter] using hEq⟩
  | k + 2 =>
    rw [reachIter_succ a t θ ε (by omega : 1 ≤ k + 1)]
    exact hstep_open (reachIter a t θ ε (k + 1) x₀)

private lemma mem_projEndpointList {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ)
    (i : Fin (preTypeCompCount a t θ)) (k : Fin (rifsStripeCount t θ)) :
    projLeft a t θ i k ∈ projEndpointList a t θ ∧ projRight a t θ i k ∈ projEndpointList a t θ :=
  ⟨List.mem_flatMap.mpr ⟨_, List.getElem_mem i.isLt,
      List.mem_flatMap.mpr ⟨_, List.getElem_mem k.isLt, List.mem_cons_self⟩⟩,
   List.mem_flatMap.mpr ⟨_, List.getElem_mem i.isLt,
      List.mem_flatMap.mpr ⟨_, List.getElem_mem k.isLt, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩⟩

private lemma dHat_le_abs_sub {L : ℕ} {a : ℝ} (t θ : Fin L → ℝ) {x y : ℝ}
    (hx : x ∈ projEndpointList a t θ) (hy : y ∈ projEndpointList a t θ) (hne : x ≠ y) :
    dHat a t θ ≤ |x - y| :=
  listMin_le (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩,
    by simp [abs_pos.mpr (sub_ne_zero.mpr hne)]⟩)

private lemma mem_Icc_of_mem_Ioo_inter_typeSpace {L : ℕ} {a : ℝ} {t θ : Fin L → ℝ} {ε u v x : ℝ}
    (hu : u ∈ frontier (preTypeSpace a t θ)) (hv : v ∈ frontier (preTypeSpace a t θ))
    (hx : x ∈ Ioo u v) (hxT : x ∈ typeSpace a t θ ε) : x ∈ Icc (u + ε) (v - ε) := by
  have hfar := hxT.2; simp only [mem_iUnion, Metric.mem_ball, Real.dist_eq, not_exists] at hfar
  have h1 := not_lt.mp (hfar u hu); rw [abs_of_pos (sub_pos.mpr hx.1)] at h1
  have h2 := not_lt.mp (hfar v hv); rw [abs_of_neg (sub_neg.mpr hx.2)] at h2
  exact ⟨by linarith, by linarith⟩

private lemma mem_biUnion_reachStep_of_stripe_overlap {L : ℕ} {a : ℝ} (ha0 : 0 < a)
    (t θ : Fin L → ℝ) {ε u v y : ℝ} (hyT : y ∈ typeSpace a t θ ε) (k : Fin (rifsStripeCount t θ))
    (hsub : Ioo u v ⊆ typeSpace a t θ ε) (huv : u < v)
    (h1 : a * y + stripeLeft t θ k < v) (h2 : u < a * y + stripeRight t θ k) :
    y ∈ ⋃ z ∈ Ioo u v, reachStep a t θ ε z := by
  have hlr : max u (a * y + stripeLeft t θ k) < min v (a * y + stripeRight t θ k) :=
    max_lt_iff.mpr ⟨lt_min huv h2, lt_min h1 (by linarith [stripeLeft_lt_stripeRight t θ k])⟩
  have hzu : u < (max u (a * y + stripeLeft t θ k) + min v (a * y + stripeRight t θ k)) / 2 := by
    linarith [le_max_left u (a * y + stripeLeft t θ k)]
  have hzv : (max u (a * y + stripeLeft t θ k) + min v (a * y + stripeRight t θ k)) / 2 < v := by
    linarith [min_le_left v (a * y + stripeRight t θ k)]
  exact mem_iUnion₂.mpr ⟨_, ⟨hzu, hzv⟩, hyT, hsub ⟨hzu, hzv⟩, k,
    by rw [ell1_def]
       exact (div_lt_iff₀ ha0).mpr (by linarith [min_le_right v (a * y + stripeRight t θ k)]),
    by rw [ell2_def]
       exact (lt_div_iff₀ ha0).mpr (by linarith [le_max_right u (a * y + stripeLeft t θ k)])⟩

section TypeSpaceTheory
variable {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
  (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i)
include hL ha0 ha1 hθ

theorem preTypeCompCount_pos : 0 < preTypeCompCount a t θ :=
  List.length_pos_of_ne_nil (preTypeIterIntervals_props hL ha0 ha1 t hθ _).2.1

theorem compLeft_lt_compRight (i : Fin (preTypeCompCount a t θ)) :
    compLeft a t θ i < compRight a t θ i :=
  (preTypeIterIntervals_props hL ha0 ha1 t hθ _).1.1 _ (List.getElem_mem i.isLt)

theorem compRight_le_compLeft_succ {i : ℕ} (hi : i + 1 < preTypeCompCount a t θ) :
    compRight a t θ ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ compLeft a t θ ⟨i + 1, hi⟩ :=
  (List.pairwise_iff_getElem.mp (preTypeIterIntervals_props hL ha0 ha1 t hθ _).1.2)
    i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)

theorem preTypeSpace_eq_iUnion_comp :
    preTypeSpace a t θ = ⋃ i : Fin (preTypeCompCount a t θ),
      Ioo (compLeft a t θ i) (compRight a t θ i) := by
  rw [preTypeSpace_def, preTypeIter_eq_biUnion_intervals hL ha0 ha1 t hθ]
  ext x; simp only [mem_iUnion, mem_Ioo]
  refine ⟨fun ⟨_, hp, h1, h2⟩ ↦ ?_, fun ⟨i, h1, h2⟩ ↦ ⟨_, List.getElem_mem i.isLt, h1, h2⟩⟩
  rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, h1, h2⟩

theorem preTypeSpace_eq_iUnion_proj :
    preTypeSpace a t θ = ⋃ i : Fin (preTypeCompCount a t θ),
      ⋃ k : Fin (rifsStripeCount t θ), Ioo (projLeft a t θ i k) (projRight a t θ i k) := by
  rw [← rifsPsi_preTypeSpace hL ha0 ha1 t hθ, rifsPsi_eq_biUnion_stripes,
    preTypeSpace_eq_iUnion_comp hL ha0 ha1 t hθ]
  ext x; simp only [mem_iUnion]
  refine ⟨fun ⟨y, ⟨i, hyi⟩, _, hs, hxy⟩ ↦ ?_, fun ⟨i, k, hx⟩ ↦ ?_⟩
  · rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
    exact ⟨i, ⟨k, hk⟩, (biUnion_Ioo_affine ha0 (compLeft_lt_compRight hL ha0 ha1 t hθ i)
      (stripeLeft_lt_stripeRight t θ ⟨k, hk⟩)) ▸ mem_iUnion₂.mpr ⟨y, hyi, hxy⟩⟩
  · have hbi := biUnion_Ioo_affine ha0 (compLeft_lt_compRight hL ha0 ha1 t hθ i)
      (stripeLeft_lt_stripeRight t θ k)
    change x ∈ Ioo (a * compLeft a t θ i + stripeLeft t θ k)
      (a * compRight a t θ i + stripeRight t θ k) at hx
    rw [← hbi] at hx; rcases mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
    exact ⟨y, ⟨i, hy⟩, _, List.getElem_mem k.isLt, hxy⟩

theorem projLeft_lt_projRight (i : Fin (preTypeCompCount a t θ)) (k : Fin (rifsStripeCount t θ)) :
    projLeft a t θ i k < projRight a t θ i k := by
  unfold projLeft projRight
  nlinarith [compLeft_lt_compRight hL ha0 ha1 t hθ i, stripeLeft_lt_stripeRight t θ k]

theorem dHat_pos : 0 < dHat a t θ := by
  have hi := preTypeCompCount_pos hL ha0 ha1 t hθ; have hk := rifsStripeCount_pos hL t hθ
  have hxy : 0 < |projLeft a t θ ⟨0, hi⟩ ⟨0, hk⟩ - projRight a t θ ⟨0, hi⟩ ⟨0, hk⟩| :=
    abs_pos.mpr (ne_of_lt (sub_neg.mpr (projLeft_lt_projRight hL ha0 ha1 t hθ ⟨0, hi⟩ ⟨0, hk⟩)))
  have hne : posGapList (projEndpointList a t θ) ≠ [] := fun he ↦ by
    have hm : |projLeft a t θ ⟨0, hi⟩ ⟨0, hk⟩ - projRight a t θ ⟨0, hi⟩ ⟨0, hk⟩| ∈
        posGapList (projEndpointList a t θ) :=
      List.mem_filter.mpr ⟨List.mem_flatMap.mpr
        ⟨_, (mem_projEndpointList a t θ ⟨0, hi⟩ ⟨0, hk⟩).1,
         List.mem_map.mpr ⟨_, (mem_projEndpointList a t θ ⟨0, hi⟩ ⟨0, hk⟩).2, rfl⟩⟩, by simp [hxy]⟩
    simp [he] at hm
  exact of_decide_eq_true (List.mem_filter.mp (listMin_mem hne)).2

theorem minCompLength_pos : 0 < minCompLength a t θ := by
  have hne : ((preTypeComponents a t θ).map fun p ↦ p.2 - p.1) ≠ [] := by
    simp [List.ne_nil_of_length_pos (preTypeCompCount_pos hL ha0 ha1 t hθ)]
  rcases List.mem_map.mp (listMin_mem hne) with ⟨p, hp, hpe⟩
  unfold minCompLength; rw [← hpe]
  linarith [(preTypeIterIntervals_props hL ha0 ha1 t hθ _).1.1 p hp]

theorem epsGeom_pos : 0 < epsGeom a t θ :=
  mul_pos (by linarith) (lt_min (minStripeWidth_pos hL t hθ)
    (lt_min (dHat_pos hL ha0 ha1 t hθ) (minCompLength_pos hL ha0 ha1 t hθ)))

/-- Claim `\label{z44}`: any projected endpoint `x ∈ T(0)` lies at distance at least `\widehat{d}`
inside some projected interval `(a_{i,k}, b_{i,k})`. -/
theorem exists_proj_margin_of_mem_preTypeSpace {x : ℝ} (hxT : x ∈ preTypeSpace a t θ)
    (hxend : ∃ (i₀ : Fin (preTypeCompCount a t θ)) (k₀ : Fin (rifsStripeCount t θ)),
      x = projLeft a t θ i₀ k₀ ∨ x = projRight a t θ i₀ k₀) :
    ∃ (i : Fin (preTypeCompCount a t θ)) (k : Fin (rifsStripeCount t θ)),
      dHat a t θ ≤ x - projLeft a t θ i k ∧ dHat a t θ ≤ projRight a t θ i k - x := by
  rw [preTypeSpace_eq_iUnion_proj hL ha0 ha1 t hθ] at hxT; simp only [mem_iUnion, mem_Ioo] at hxT
  rcases hxT with ⟨i, k, h1, h2⟩
  have hxmem : x ∈ projEndpointList a t θ := by
    rcases hxend with ⟨i₀, k₀, rfl | rfl⟩
    · exact (mem_projEndpointList a t θ i₀ k₀).1
    · exact (mem_projEndpointList a t θ i₀ k₀).2
  refine ⟨i, k, ?_, ?_⟩
  · have := dHat_le_abs_sub t θ hxmem (mem_projEndpointList a t θ i k).1 (ne_of_gt h1)
    rwa [abs_of_pos (sub_pos.mpr h1)] at this
  · have := dHat_le_abs_sub t θ (mem_projEndpointList a t θ i k).2 hxmem (ne_of_gt h2)
    rwa [abs_of_pos (sub_pos.mpr h2)] at this

private lemma frontier_preTypeSpace :
    frontier (preTypeSpace a t θ) = ⋃ p ∈ preTypeComponents a t θ, ({p.1, p.2} : Set ℝ) := by
  obtain ⟨hd, _, hu⟩ := preTypeIterIntervals_props hL ha0 ha1 t hθ (stabilizationTime a t θ)
  rw [preTypeSpace_def, ← hu]; exact frontier_openUnion hd

private lemma Icc_subset_typeSpace_of_Ioo_subset {ε u v : ℝ} (hε0 : 0 < ε)
    (hsub : Ioo u v ⊆ preTypeSpace a t θ) : Icc (u + ε) (v - ε) ⊆ typeSpace a t θ ε := by
  intro x ⟨hx1, hx2⟩
  refine ⟨hsub ⟨by linarith, by linarith⟩, ?_⟩
  simp only [mem_iUnion, Metric.mem_ball, Real.dist_eq, not_exists]
  intro y hy hxy
  have hynot : y ∉ preTypeSpace a t θ := by
    rw [frontier, (isOpen_preTypeSpace hL ha0 ha1 t hθ).interior_eq] at hy; exact hy.2
  have hnot : ¬ (u < y ∧ y < v) := fun h ↦ hynot (hsub h)
  rw [not_and_or] at hnot
  rcases hnot.imp le_of_not_gt le_of_not_gt with h | h
  · rw [abs_of_nonneg (by linarith)] at hxy; linarith
  · rw [abs_of_nonpos (by linarith)] at hxy; linarith

/-- Main Lemma Part 1: for `0 < ε`, `T(ε)` equals the disjoint union of `\tau`
compact intervals `[\alpha_i + \varepsilon, \beta_i - \varepsilon]` (nondegenerate when
`ε < epsGeom`). -/
theorem typeSpace_eq_iUnion_Icc {ε : ℝ} (hε0 : 0 < ε) :
    typeSpace a t θ ε = ⋃ i : Fin (preTypeCompCount a t θ),
      Icc (compLeft a t θ i + ε) (compRight a t θ i - ε) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun i ↦
    Icc_subset_typeSpace_of_Ioo_subset hL ha0 ha1 t hθ hε0 fun _ hz ↦
      (preTypeSpace_eq_iUnion_comp hL ha0 ha1 t hθ).symm ▸ mem_iUnion.mpr ⟨i, hz⟩)
  rcases mem_iUnion.mp ((preTypeSpace_eq_iUnion_comp hL ha0 ha1 t hθ) ▸ hx.1) with ⟨i, hxi⟩
  have hfr := frontier_preTypeSpace hL ha0 ha1 t hθ
  exact mem_iUnion.mpr ⟨i, mem_Icc_of_mem_Ioo_inter_typeSpace
    (hfr.symm ▸ mem_iUnion₂.mpr ⟨_, List.getElem_mem i.isLt, Or.inl rfl⟩)
    (hfr.symm ▸ mem_iUnion₂.mpr ⟨_, List.getElem_mem i.isLt, Or.inr rfl⟩) hxi hx⟩

theorem isCompact_typeSpace {ε : ℝ} (hε0 : 0 < ε) : IsCompact (typeSpace a t θ ε) := by
  rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hε0]; exact isCompact_iUnion fun _ ↦ isCompact_Icc

private lemma eps_lt_bounds {ε : ℝ} (hε : ε < epsGeom a t θ) :
    10 * ε < a * minStripeWidth t θ ∧ 10 * ε < a * dHat a t θ ∧
    10 * ε < a * minCompLength a t θ ∧ 10 * ε < minStripeWidth t θ ∧
    10 * ε < dHat a t θ ∧ 10 * ε < minCompLength a t θ := by
  have hw := minStripeWidth_pos hL t hθ; have hd := dHat_pos hL ha0 ha1 t hθ
  have hc := minCompLength_pos hL ha0 ha1 t hθ
  have h1 : 10 * ε < a * min (minStripeWidth t θ) (min (dHat a t θ) (minCompLength a t θ)) := by
    unfold epsGeom at hε; linarith
  have h1' := lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt ha0))
  have h2' := lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left
    (le_trans (min_le_right _ _) (min_le_left _ _)) (le_of_lt ha0))
  have h3' := lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left
    (le_trans (min_le_right _ _) (min_le_right _ _)) (le_of_lt ha0))
  exact ⟨h1', h2', h3', by nlinarith, by nlinarith, by nlinarith⟩

theorem compLeft_add_eps_lt_compRight_sub_eps {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsGeom a t θ)
    (i : Fin (preTypeCompCount a t θ)) : compLeft a t θ i + ε < compRight a t θ i - ε := by
  have := (eps_lt_bounds hL ha0 ha1 t hθ hε).2.2.2.2.2; linarith [minCompLength_le a t θ i]

theorem typeSpace_nonempty {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsGeom a t θ) :
    (typeSpace a t θ ε).Nonempty := by
  let i0 : Fin (preTypeCompCount a t θ) := ⟨0, preTypeCompCount_pos hL ha0 ha1 t hθ⟩
  exact ⟨compLeft a t θ i0 + ε, (typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hε0).symm ▸
    mem_iUnion.mpr ⟨i0, le_rfl,
      le_of_lt (compLeft_add_eps_lt_compRight_sub_eps hL ha0 ha1 t hθ hε0 hε i0)⟩⟩

/-- Fact `\label{z27}`: (a) left/right endpoints of `𝒢_m` come from `\widetilde{\alpha}` /
`\widetilde{\beta}` or earlier red intervals `ℛ_ℓ` (`ℓ < m`); (b) every endpoint of `𝒢_m` is an
endpoint of a component of `T(0)`, and every red endpoint of level `m + 1` is an endpoint of a
component of `V_{m+1}`. -/
theorem preTypeIter_endpoints_preserved :
    (∀ m : ℕ, ∀ p ∈ preTypeIterIntervals a t θ m,
      (p.1 = tildeAlpha a t θ ∨ ∃ l < m, ∃ r ∈ redIntervals a t θ l, r.2 = p.1) ∧
      (p.2 = tildeBeta a t θ ∨ ∃ l < m, ∃ r ∈ redIntervals a t θ l, r.1 = p.2)) ∧
    (∀ m : ℕ, ∀ p ∈ preTypeIterIntervals a t θ m,
      (∃ q ∈ preTypeComponents a t θ, q.1 = p.1) ∧ (∃ q ∈ preTypeComponents a t θ, q.2 = p.2)) ∧
    (∀ m : ℕ, ∀ r ∈ redIntervals a t θ m,
      (∃ q ∈ preTypeIterIntervals a t θ (m + 1), q.2 = r.1) ∧
      (∃ q ∈ preTypeIterIntervals a t θ (m + 1), q.1 = r.2)) := by
  have hstep : ∀ m n : ℕ, m ≤ n → ∀ p ∈ preTypeIterIntervals a t θ m,
      (∃ q ∈ preTypeIterIntervals a t θ n, q.1 = p.1) ∧
      (∃ q ∈ preTypeIterIntervals a t θ n, q.2 = p.2) := fun m n hmn ↦ by
    induction hmn with
    | refl => exact fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    | step _ ih =>
      intro p hp; obtain ⟨⟨q₁, hq₁, h1⟩, ⟨q₂, hq₂, h2⟩⟩ := ih p hp
      obtain ⟨⟨r₁, hr₁, hr1⟩, _⟩ := (preTypeIter_nested hL ha0 ha1 t hθ _).2.2.1 q₁ hq₁
      obtain ⟨_, ⟨r₂, hr₂, hr2⟩⟩ := (preTypeIter_nested hL ha0 ha1 t hθ _).2.2.1 q₂ hq₂
      exact ⟨⟨r₁, hr₁, hr1.trans h1⟩, ⟨r₂, hr₂, hr2.trans h2⟩⟩
  refine ⟨?_, fun m p hp ↦ ?_,
    fun m r hr ↦ (preTypeIter_nested hL ha0 ha1 t hθ m).2.1 r hr |>.2.2⟩
  · intro m; induction m with
    | zero => intro p hp; simp only [preTypeIterIntervals_zero, List.mem_singleton] at hp; subst hp
              exact ⟨Or.inl rfl, Or.inl rfl⟩
    | succ m ih =>
      intro q hq; obtain ⟨hL', hR'⟩ := (preTypeIter_nested hL ha0 ha1 t hθ m).2.2.2 q hq
      exact ⟨hL'.elim (fun ⟨c, hc, he⟩ ↦ (ih c hc).1.elim (fun h ↦ Or.inl (he ▸ h))
          fun ⟨l, hl, r, hr, h⟩ ↦ Or.inr ⟨l, Nat.lt_succ_of_lt hl, r, hr, he ▸ h⟩)
          fun ⟨r, hr, h⟩ ↦ Or.inr ⟨m, Nat.lt_succ_self m, r, hr, h⟩,
        hR'.elim (fun ⟨c, hc, he⟩ ↦ (ih c hc).2.elim (fun h ↦ Or.inl (he ▸ h))
          fun ⟨l, hl, r, hr, h⟩ ↦ Or.inr ⟨l, Nat.lt_succ_of_lt hl, r, hr, he ▸ h⟩)
          fun ⟨r, hr, h⟩ ↦ Or.inr ⟨m, Nat.lt_succ_self m, r, hr, h⟩⟩
  · rcases le_total m (stabilizationTime a t θ) with hle | hge
    · exact hstep m (stabilizationTime a t θ) hle p hp
    · have heq :
          openUnion (preTypeIterIntervals a t θ m) = openUnion (preTypeComponents a t θ) := by
        rw [(preTypeIterIntervals_props hL ha0 ha1 t hθ m).2.2, preTypeComponents,
          (preTypeIterIntervals_props hL ha0 ha1 t hθ (stabilizationTime a t θ)).2.2]
        exact (preTypeIter_eq_preTypeSpace_of_ge hL ha0 ha1 t hθ hge).trans (preTypeSpace_def a t θ)
      have hdm := (preTypeIterIntervals_props hL ha0 ha1 t hθ m).1
      have hdN := (preTypeIterIntervals_props hL ha0 ha1 t hθ (stabilizationTime a t θ)).1
      obtain ⟨q, hq, hq1, hq2⟩ := Ioo_subset_component_of_subset_openUnion hdN (hdm.1 p hp)
        (heq ▸ fun _ hz ↦ mem_iUnion₂.mpr ⟨p, hp, hz⟩)
      obtain ⟨p', hp', hp'1, hp'2⟩ := Ioo_subset_component_of_subset_openUnion hdm (hdN.1 q hq)
        (heq.symm ▸ fun _ hz ↦ mem_iUnion₂.mpr ⟨q, hq, hz⟩)
      rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem hp' with ⟨j, hj, rfl⟩
      have he := getElem_eq_of_overlap hdm hi hj (by linarith [hdm.1 _ (List.getElem_mem hi)])
        (by linarith [hdm.1 _ (List.getElem_mem hi)])
      subst he; exact ⟨⟨q, hq, le_antisymm hq1 hp'1⟩, ⟨q, hq, le_antisymm hp'2 hq2⟩⟩

/-- Fact `\label{z26}` (closed-endpoint form): `(α', β') ∩ T(ε) = [α' + ε, β' - ε] ∩ T(ε)`. -/
theorem Ioo_inter_typeSpace_eq_Icc {ε : ℝ} (hε0 : 0 < ε) {m : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ preTypeIterIntervals a t θ m) :
    Ioo p.1 p.2 ∩ typeSpace a t θ ε = Icc (p.1 + ε) (p.2 - ε) ∩ typeSpace a t θ ε := by
  obtain ⟨⟨q₁, hq₁, h1e⟩, ⟨q₂, hq₂, h2e⟩⟩ :=
    (preTypeIter_endpoints_preserved hL ha0 ha1 t hθ).2.1 m p hp
  have hfr := frontier_preTypeSpace hL ha0 ha1 t hθ
  refine Subset.antisymm (fun x ⟨hx, hxT⟩ ↦ ⟨mem_Icc_of_mem_Ioo_inter_typeSpace
    (hfr.symm ▸ mem_iUnion₂.mpr ⟨q₁, hq₁, Or.inl h1e.symm⟩)
    (hfr.symm ▸ mem_iUnion₂.mpr ⟨q₂, hq₂, Or.inr h2e.symm⟩) hx hxT, hxT⟩)
    fun _ ⟨⟨h1, h2⟩, hxT⟩ ↦ ⟨⟨by linarith, by linarith⟩, hxT⟩

/-- Fact `\label{z25}`: every component `(α', β') ∈ 𝒢_{m+1}` is the union of all projected images
`(a * u + c_k, a * v + d_k)` of components `(u, v) ∈ 𝒢_m` and stripes `k` contained in
`(α', β')`. -/
theorem preTypeIter_component_eq_biUnion_children (m : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ preTypeIterIntervals a t θ (m + 1)) :
    Ioo p.1 p.2 = ⋃ (q ∈ preTypeIterIntervals a t θ m) (k : Fin (rifsStripeCount t θ))
      (_ : Ioo (a * q.1 + stripeLeft t θ k) (a * q.2 + stripeRight t θ k) ⊆ Ioo p.1 p.2),
      Ioo (a * q.1 + stripeLeft t θ k) (a * q.2 + stripeRight t θ k) := by
  obtain ⟨hdm, _, hum⟩ := preTypeIterIntervals_props hL ha0 ha1 t hθ m
  obtain ⟨hdm1, _, hum1⟩ := preTypeIterIntervals_props hL ha0 ha1 t hθ (m + 1)
  refine Subset.antisymm (fun x hx ↦ ?_)
    (iUnion₂_subset fun _ _ ↦ iUnion_subset fun _ ↦ iUnion_subset fun h ↦ h)
  have hxm1 : x ∈ preTypeIter a t θ (m + 1) := hum1 ▸ mem_iUnion₂.mpr ⟨p, hp, hx⟩
  rw [preTypeIter_succ, rifsPsi_eq_biUnion_stripes] at hxm1; simp only [mem_iUnion] at hxm1
  rcases hxm1 with ⟨y, hym, s, hs, hxy⟩; rw [← hum] at hym
  rcases mem_iUnion₂.mp hym with ⟨q, hq, hyq⟩; rcases List.getElem_of_mem hs with ⟨k, hk, hseq⟩
  have hql := hdm.1 q hq; have hsl := stripeLeft_lt_stripeRight t θ ⟨k, hk⟩
  have hsub1 : Ioo (a * q.1 + stripeLeft t θ ⟨k, hk⟩) (a * q.2 + stripeRight t θ ⟨k, hk⟩) ⊆
      openUnion (preTypeIterIntervals a t θ (m + 1)) := by
    rw [hum1]; exact Ioo_affine_subset_preTypeIter_succ ha0 t θ hql
      (hum ▸ fun _ hz ↦ mem_iUnion₂.mpr ⟨q, hq, hz⟩) (List.getElem_mem hk)
  have hxin : x ∈ Ioo (a * q.1 + stripeLeft t θ ⟨k, hk⟩) (a * q.2 + stripeRight t θ ⟨k, hk⟩) := by
    rw [← biUnion_Ioo_affine ha0 hql hsl]
    refine mem_iUnion₂.mpr ⟨y, hyq, ?_⟩
    change x ∈ Ioo (a * y + (rifsStripes t θ)[k].1) (a * y + (rifsStripes t θ)[k].2)
    rwa [hseq]
  obtain ⟨p', hp', hp'1, hp'2⟩ := Ioo_subset_component_of_subset_openUnion hdm1 (by nlinarith) hsub1
  rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem hp' with ⟨j, hj, rfl⟩
  have he := getElem_eq_of_overlap hdm1 hi hj
    (by linarith [hx.1, hxin.2]) (by linarith [hx.2, hxin.1])
  subst he; exact mem_iUnion₂.mpr ⟨q, hq, mem_iUnion₂.mpr ⟨⟨k, hk⟩,
    fun _ hz ↦ ⟨lt_of_le_of_lt hp'1 hz.1, lt_of_lt_of_le hz.2 hp'2⟩, hxin⟩⟩

private lemma proj_in_same_comp (i : Fin (preTypeCompCount a t θ))
    {z : ℝ} (hz : z ∈ Ioo (compLeft a t θ i) (compRight a t θ i)) :
    ∃ (j : Fin (preTypeCompCount a t θ)) (k : Fin (rifsStripeCount t θ)),
      z ∈ Ioo (projLeft a t θ j k) (projRight a t θ j k) ∧
      compLeft a t θ i ≤ projLeft a t θ j k ∧ projRight a t θ j k ≤ compRight a t θ i := by
  obtain ⟨hd, _, hu⟩ := preTypeIterIntervals_props hL ha0 ha1 t hθ (stabilizationTime a t θ)
  have hz0 : z ∈ preTypeSpace a t θ :=
    (preTypeSpace_eq_iUnion_comp hL ha0 ha1 t hθ).symm ▸ mem_iUnion.mpr ⟨i, hz⟩
  rw [preTypeSpace_eq_iUnion_proj hL ha0 ha1 t hθ] at hz0; simp only [mem_iUnion] at hz0
  rcases hz0 with ⟨j, k, hzj⟩
  obtain ⟨c, hc, hc1, hc2⟩ := Ioo_subset_component_of_subset_openUnion hd
    (projLeft_lt_projRight hL ha0 ha1 t hθ j k) fun _ hx ↦ by
      rw [hu, ← preTypeSpace_def, preTypeSpace_eq_iUnion_proj hL ha0 ha1 t hθ]
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, hx⟩⟩
  rcases List.getElem_of_mem hc with ⟨r, hr, rfl⟩
  have hzi : (preTypeIterIntervals a t θ (stabilizationTime a t θ))[i.val].1 < z ∧
      z < (preTypeIterIntervals a t θ (stabilizationTime a t θ))[i.val].2 := hz
  have hzr : (preTypeIterIntervals a t θ (stabilizationTime a t θ))[r].1 < z ∧
      z < (preTypeIterIntervals a t θ (stabilizationTime a t θ))[r].2 :=
    ⟨lt_of_le_of_lt hc1 hzj.1, lt_of_lt_of_le hzj.2 hc2⟩
  have he := getElem_eq_of_overlap hd hr i.isLt (lt_trans hzr.1 hzi.2) (lt_trans hzi.1 hzr.2)
  subst he; exact ⟨j, k, hzj, hc1, hc2⟩

private lemma proj_anchored (i : Fin (preTypeCompCount a t θ)) :
    (∃ (j : Fin (preTypeCompCount a t θ)) (k : Fin (rifsStripeCount t θ)),
      projLeft a t θ j k = compLeft a t θ i ∧ projRight a t θ j k ≤ compRight a t θ i) ∧
    (∃ (j : Fin (preTypeCompCount a t θ)) (k : Fin (rifsStripeCount t θ)),
      compLeft a t θ i ≤ projLeft a t θ j k ∧ projRight a t θ j k = compRight a t θ i) := by
  classical
  let S : Finset (Fin (preTypeCompCount a t θ) × Fin (rifsStripeCount t θ)) :=
    Finset.univ.filter fun p ↦ compLeft a t θ i ≤ projLeft a t θ p.1 p.2 ∧
      projRight a t θ p.1 p.2 ≤ compRight a t θ i
  have hclt := compLeft_lt_compRight hL ha0 ha1 t hθ i
  have hSne : S.Nonempty := by
    obtain ⟨j, k, _, h1, h2⟩ := proj_in_same_comp hL ha0 ha1 t hθ i
      (z := (compLeft a t θ i + compRight a t θ i) / 2) ⟨by linarith, by linarith⟩
    exact ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  constructor
  · obtain ⟨⟨j, k⟩, hm, hmin⟩ := S.exists_min_image (fun p ↦ projLeft a t θ p.1 p.2) hSne
    have hjk := (Finset.mem_filter.mp hm).2; refine ⟨j, k, ?_, hjk.2⟩; by_contra hne
    have hlt := lt_of_le_of_ne hjk.1 (Ne.symm hne)
    obtain ⟨j', k', hz', h1', h2'⟩ := proj_in_same_comp hL ha0 ha1 t hθ i
      (z := (compLeft a t θ i + projLeft a t θ j k) / 2)
      ⟨by linarith, by linarith [projLeft_lt_projRight hL ha0 ha1 t hθ j k, hjk.2]⟩
    linarith [hmin (j', k') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2'⟩), hz'.1]
  · obtain ⟨⟨j, k⟩, hm, hmax⟩ := S.exists_max_image (fun p ↦ projRight a t θ p.1 p.2) hSne
    have hjk := (Finset.mem_filter.mp hm).2; refine ⟨j, k, hjk.1, ?_⟩; by_contra hne
    have hlt := lt_of_le_of_ne hjk.2 hne
    obtain ⟨j', k', hz', h1', h2'⟩ := proj_in_same_comp hL ha0 ha1 t hθ i
      (z := (projRight a t θ j k + compRight a t θ i) / 2)
      ⟨by linarith [projLeft_lt_projRight hL ha0 ha1 t hθ j k, hjk.1], by linarith⟩
    linarith [hmax (j', k') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2'⟩), hz'.2]

section Reachability
variable {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsGeom a t θ)
include hε0 hε

/-- Covering identity: `T(ε) = ⋃_{i,k} [a_{i,k} + ε, b_{i,k} - ε]`. -/
theorem typeSpace_eq_iUnion_proj_Icc :
    typeSpace a t θ ε = ⋃ i : Fin (preTypeCompCount a t θ), ⋃ k : Fin (rifsStripeCount t θ),
      Icc (projLeft a t θ i k + ε) (projRight a t θ i k - ε) := by
  have hb := eps_lt_bounds hL ha0 ha1 t hθ hε
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun i ↦ iUnion_subset fun k ↦
    Icc_subset_typeSpace_of_Ioo_subset hL ha0 ha1 t hθ hε0 fun _ hz ↦
      (preTypeSpace_eq_iUnion_proj hL ha0 ha1 t hθ).symm ▸
        mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨k, hz⟩⟩)
  have hx0 := (preTypeSpace_eq_iUnion_proj hL ha0 ha1 t hθ) ▸ hx.1
  simp only [mem_iUnion, mem_Ioo] at hx0; rcases hx0 with ⟨i, k, h1, h2⟩
  by_cases hmid : projLeft a t θ i k + ε ≤ x ∧ x ≤ projRight a t θ i k - ε
  · exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨k, hmid⟩⟩
  · have hcl : Icc (projLeft a t θ i k) (projRight a t θ i k) ⊆ closure (preTypeSpace a t θ) := by
      rw [← closure_Ioo (ne_of_lt (projLeft_lt_projRight hL ha0 ha1 t hθ i k))]
      exact closure_mono fun _ hz ↦ (preTypeSpace_eq_iUnion_proj hL ha0 ha1 t hθ).symm ▸
        mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨k, hz⟩⟩
    have hfar := hx.2; simp only [mem_iUnion, Metric.mem_ball, Real.dist_eq, not_exists] at hfar
    have hfr_eq : frontier (preTypeSpace a t θ) =
        closure (preTypeSpace a t θ) \ preTypeSpace a t θ := by
      rw [frontier, (isOpen_preTypeSpace hL ha0 ha1 t hθ).interior_eq]
    have hmem_of_close : ∀ {y : ℝ}, y ∈ Icc (projLeft a t θ i k) (projRight a t θ i k) →
        |x - y| < ε → y ∈ preTypeSpace a t θ := fun {y} hy hxy ↦ by
      by_contra hynot; exact hfar y (hfr_eq.symm ▸ ⟨hcl hy, hynot⟩) hxy
    rw [not_and_or] at hmid; rcases hmid.imp lt_of_not_ge lt_of_not_ge with hl | hr
    · have hm := hmem_of_close ⟨le_rfl, le_of_lt (projLeft_lt_projRight hL ha0 ha1 t hθ i k)⟩
        (by rw [abs_of_pos (by linarith)]; linarith)
      obtain ⟨i', k', hd1, hd2⟩ :=
        exists_proj_margin_of_mem_preTypeSpace hL ha0 ha1 t hθ hm ⟨i, k, Or.inl rfl⟩
      exact mem_iUnion.mpr ⟨i', mem_iUnion.mpr ⟨k', by linarith, by linarith⟩⟩
    · have hm := hmem_of_close ⟨le_of_lt (projLeft_lt_projRight hL ha0 ha1 t hθ i k), le_rfl⟩
        (by rw [abs_of_neg (by linarith)]; linarith)
      obtain ⟨i', k', hd1, hd2⟩ :=
        exists_proj_margin_of_mem_preTypeSpace hL ha0 ha1 t hθ hm ⟨i, k, Or.inr rfl⟩
      exact mem_iUnion.mpr ⟨i', mem_iUnion.mpr ⟨k', by linarith, by linarith⟩⟩

/-- Claim `\label{z37}`: for `0 < ε < epsGeom` and every `x₀ ∈ T(ε)`, `E_1^ε(x₀)` contains a
nondegenerate open interval of length `κ := ε * (1 / a - 1) > 0` inside some component of `T(ε)`. -/
theorem exists_interval_subset_reachStep {x₀ : ℝ} (hx₀ : x₀ ∈ typeSpace a t θ ε) :
    ∃ (i : Fin (preTypeCompCount a t θ)) (k : Fin (rifsStripeCount t θ)),
      projLeft a t θ i k + ε ≤ x₀ ∧ x₀ ≤ projRight a t θ i k - ε ∧
      let u := max (compLeft a t θ i + ε) (ell1 a (stripeRight t θ k) x₀)
      let v := min (compRight a t θ i - ε) (ell2 a (stripeLeft t θ k) x₀)
      ε * (1 / a - 1) ≤ v - u ∧ Ioo u v ⊆ reachStep a t θ ε x₀ := by
  have hb := eps_lt_bounds hL ha0 ha1 t hθ hε
  have hx' := (typeSpace_eq_iUnion_proj_Icc hL ha0 ha1 t hθ hε0 hε) ▸ hx₀
  simp only [mem_iUnion, mem_Icc] at hx'; rcases hx' with ⟨i, k, h1, h2⟩
  refine ⟨i, k, h1, h2, ?_, fun y ⟨hy1, hy2⟩ ↦ ⟨(typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hε0).symm ▸
    mem_iUnion.mpr ⟨i, le_of_lt (lt_of_le_of_lt (le_max_left _ _) hy1),
      le_of_lt (lt_of_lt_of_le hy2 (min_le_left _ _))⟩,
    hx₀, k, lt_of_le_of_lt (le_max_right _ _) hy1, lt_of_lt_of_le hy2 (min_le_right _ _)⟩⟩
  have hlen := minCompLength_le a t θ i; have hwid := minStripeWidth_le t θ k
  have ha : a ≠ 0 := ne_of_gt ha0; have hκ : ε * (1 / a - 1) = (ε - a * ε) / a := by field_simp
  have h1a : (ε - a * ε) / a ≤ ell2 a (stripeLeft t θ k) x₀ - (compLeft a t θ i + ε) := by
    rw [ell2_def, div_le_iff₀ ha0]; unfold projLeft at h1
    have : ((x₀ - stripeLeft t θ k) / a - (compLeft a t θ i + ε)) * a =
        x₀ - (a * compLeft a t θ i + stripeLeft t θ k) - a * ε := by field_simp; ring
    linarith
  have h2a : (ε - a * ε) / a ≤ (compRight a t θ i - ε) - ell1 a (stripeRight t θ k) x₀ := by
    rw [ell1_def, div_le_iff₀ ha0]; unfold projRight at h2
    have : (compRight a t θ i - ε - (x₀ - stripeRight t θ k) / a) * a =
        (a * compRight a t θ i + stripeRight t θ k) - x₀ - a * ε := by field_simp; ring
    linarith
  have h3a : (ε - a * ε) / a ≤ ell2 a (stripeLeft t θ k) x₀ - ell1 a (stripeRight t θ k) x₀ := by
    rw [ell1_def, ell2_def, ← sub_div, div_le_div_iff_of_pos_right ha0]; nlinarith
  have h4a : (ε - a * ε) / a ≤ (compRight a t θ i - ε) - (compLeft a t θ i + ε) := by
    rw [div_le_iff₀ ha0]; nlinarith
  rw [hκ, le_sub_iff_add_le, add_comm, ← max_add_add_right, max_le_iff]
  exact ⟨le_min (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩

/-- Fact `\label{z23}` and `\eqref{z21}`: for every `z ∈ T(ε)` and stripe `k`, there exists
`w ∈ T(ε)` with `w ∈ (a * z + c_k, a * z + d_k)` (equivalently `z ∈ (ℓ_k^1(w), ℓ_k^2(w))`). -/
theorem exists_preimage_in_typeSpace {z : ℝ} (hz : z ∈ typeSpace a t θ ε)
    (k : Fin (rifsStripeCount t θ)) :
    ∃ w ∈ typeSpace a t θ ε, a * z + stripeLeft t θ k < w ∧ w < a * z + stripeRight t θ k ∧
      ell1 a (stripeRight t θ k) w < z ∧ z < ell2 a (stripeLeft t θ k) w := by
  have hb := eps_lt_bounds hL ha0 ha1 t hθ hε
  have hsub : Ioo (a * z + stripeLeft t θ k) (a * z + stripeRight t θ k) ⊆ preTypeSpace a t θ := by
    rw [← rifsPsi_preTypeSpace hL ha0 ha1 t hθ, rifsPsi_eq_biUnion_stripes]
    exact fun _ hx ↦ mem_iUnion₂.mpr ⟨z, hz.1, mem_iUnion₂.mpr ⟨_, List.getElem_mem k.isLt, hx⟩⟩
  have hslt := stripeLeft_lt_stripeRight t θ k; have hwid := minStripeWidth_le t θ k
  exact ⟨a * z + (stripeLeft t θ k + stripeRight t θ k) / 2,
    Icc_subset_typeSpace_of_Ioo_subset hL ha0 ha1 t hθ hε0 hsub ⟨by linarith, by linarith⟩,
    by linarith, by linarith, by rw [ell1_def, div_lt_iff₀ ha0]; linarith,
    by rw [ell2_def, lt_div_iff₀ ha0]; linarith⟩

/-- Claim `\label{z20}`: the backward stripe image of `(a * u + c_k, a * v + d_k) ∩ T(ε)` covers
`(u, v) ∩ T(ε)`. -/
theorem child_subset_reachStep_biUnion {u v : ℝ} (k : Fin (rifsStripeCount t θ)) :
    Ioo u v ∩ typeSpace a t θ ε ⊆
      ⋃ x ∈ Ioo (a * u + stripeLeft t θ k) (a * v + stripeRight t θ k) ∩ typeSpace a t θ ε,
        reachStep a t θ ε x := fun z ⟨⟨hzu, hzv⟩, hzT⟩ ↦ by
  obtain ⟨w, hwT, hw1, hw2, hz1, hz2⟩ := exists_preimage_in_typeSpace hL ha0 ha1 t hθ hε0 hε hzT k
  exact mem_iUnion₂.mpr ⟨w, ⟨⟨by nlinarith, by nlinarith⟩, hwT⟩, hzT, hwT, k, hz1, hz2⟩

private lemma reachIter_full_from_component {x : ℝ} :
    ∀ m n : ℕ, 1 ≤ n → ∀ p ∈ preTypeIterIntervals a t θ m,
      Ioo p.1 p.2 ∩ typeSpace a t θ ε ⊆ reachIter a t θ ε n x →
      reachIter a t θ ε (n + m) x = typeSpace a t θ ε
  | 0, n, _, p, hp, hsub => by
    simp only [preTypeIterIntervals_zero, List.mem_singleton] at hp; subst hp
    exact Subset.antisymm (reachIter_subset_typeSpace a t θ ε n x) fun y hy ↦
      hsub ⟨preTypeSpace_subset_Ioo_tilde hL ha0 ha1 t hθ hy.1, hy⟩
  | m + 1, n, hn, p, hp, hsub => by
    have hplt := (preTypeIterIntervals_props hL ha0 ha1 t hθ (m + 1)).1.1 p hp
    have hm : (p.1 + p.2) / 2 ∈ Ioo p.1 p.2 := ⟨by linarith, by linarith⟩
    rw [preTypeIter_component_eq_biUnion_children hL ha0 ha1 t hθ m hp] at hm
    simp only [mem_iUnion] at hm; rcases hm with ⟨q, hq, k, hchild, _⟩
    have hsub' : Ioo q.1 q.2 ∩ typeSpace a t θ ε ⊆ reachIter a t θ ε (n + 1) x := by
      rw [reachIter_succ a t θ ε hn]
      exact Subset.trans (child_subset_reachStep_biUnion hL ha0 ha1 t hθ hε0 hε k)
        (biUnion_subset_biUnion_left (Subset.trans (inter_subset_inter_left _ hchild) hsub))
    have heq := reachIter_full_from_component m (n + 1) (by omega) q hq hsub'
    rwa [show n + 1 + m = n + (m + 1) by omega] at heq

private lemma reachIter_eq_typeSpace_of_ge {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {x : ℝ}
    (hfull : reachIter a t θ ε n x = typeSpace a t θ ε) :
    reachIter a t θ ε m x = typeSpace a t θ ε := by
  induction hnm with
  | refl => exact hfull
  | step hle ih =>
    refine Subset.antisymm (reachIter_subset_typeSpace a t θ ε _ x) fun y hy ↦ ?_
    rw [reachIter_succ a t θ ε (le_trans hn hle), ih]
    have hM := rifsStripeCount_pos hL t hθ
    obtain ⟨w, hwT, _, _, hy1, hy2⟩ :=
      exists_preimage_in_typeSpace hL ha0 ha1 t hθ hε0 hε hy ⟨0, hM⟩
    exact mem_iUnion₂.mpr ⟨w, hwT, hy, hwT, ⟨0, hM⟩, hy1, hy2⟩

private lemma reach_expand_Ioo {u v : ℝ} (huv : u < v) (hsubT : Ioo u v ⊆ typeSpace a t θ ε) :
    ∃ (i : Fin (preTypeCompCount a t θ)) (k : Fin (rifsStripeCount t θ)),
      let u' := max (compLeft a t θ i + ε) (ell1 a (stripeRight t θ k) u)
      let v' := min (compRight a t θ i - ε) (ell2 a (stripeLeft t θ k) v)
      Ioo u' v' ⊆ (⋃ z ∈ Ioo u v, reachStep a t θ ε z) ∧
      ((compLeft a t θ i + ε ≤ ell1 a (stripeRight t θ k) u ∧
          ell2 a (stripeLeft t θ k) v ≤ compRight a t θ i - ε ∧ (v - u) / a ≤ v' - u') ∨
       (u' = compLeft a t θ i + ε ∧ ε * (1 / a - 1) ≤ v' - u') ∨
       (v' = compRight a t θ i - ε ∧ ε * (1 / a - 1) ≤ v' - u')) := by
  have hm : (u + v) / 2 ∈ typeSpace a t θ ε := hsubT ⟨by linarith, by linarith⟩
  obtain ⟨i, k, _, _, hκ, _⟩ := exists_interval_subset_reachStep hL ha0 ha1 t hθ hε0 hε hm
  refine ⟨i, k, fun y ⟨hy1, hy2⟩ ↦ mem_biUnion_reachStep_of_stripe_overlap ha0 t θ
      ((typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hε0).symm ▸ mem_iUnion.mpr
        ⟨i, le_of_lt (lt_of_le_of_lt (le_max_left _ _) hy1),
          le_of_lt (lt_of_lt_of_le hy2 (min_le_left _ _))⟩)
      k hsubT huv (by
        have hlt := lt_of_lt_of_le hy2 (min_le_right _ _)
        rw [ell2_def] at hlt; linarith [(lt_div_iff₀ ha0).mp hlt])
      (by
        have hlt := lt_of_le_of_lt (le_max_right _ _) hy1
        rw [ell1_def] at hlt; linarith [(div_lt_iff₀ ha0).mp hlt]), ?_⟩
  have hm1 : ell1 a (stripeRight t θ k) u ≤ ell1 a (stripeRight t θ k) ((u + v) / 2) := by
    rw [ell1_def, ell1_def]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt ha0)
  have hm2 : ell2 a (stripeLeft t θ k) ((u + v) / 2) ≤ ell2 a (stripeLeft t θ k) v := by
    rw [ell2_def, ell2_def]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt ha0)
  have hge : ε * (1 / a - 1) ≤ min (compRight a t θ i - ε) (ell2 a (stripeLeft t θ k) v) -
      max (compLeft a t θ i + ε) (ell1 a (stripeRight t θ k) u) := by
    linarith [max_le_max (le_refl (compLeft a t θ i + ε)) hm1,
      min_le_min (le_refl (compRight a t θ i - ε)) hm2]
  by_cases hL1 : compLeft a t θ i + ε ≤ ell1 a (stripeRight t θ k) u
  · by_cases hR1 : ell2 a (stripeLeft t θ k) v ≤ compRight a t θ i - ε
    · refine Or.inl ⟨hL1, hR1, ?_⟩
      rw [max_eq_right hL1, min_eq_right hR1, ell1_def, ell2_def, ← sub_div,
        div_le_div_iff_of_pos_right ha0]
      linarith [stripeLeft_lt_stripeRight t θ k]
    · exact Or.inr (Or.inr ⟨min_eq_left (le_of_not_ge hR1), hge⟩)
  · exact Or.inr (Or.inl ⟨max_eq_left (le_of_not_ge hL1), hge⟩)

private lemma reach_expand_anchored (i : Fin (preTypeCompCount a t θ)) :
    (∀ w : ℝ, compLeft a t θ i + ε < w → w ≤ compRight a t θ i - ε →
      ∃ j : Fin (preTypeCompCount a t θ),
        Ioo (compLeft a t θ j + ε) (min (compRight a t θ j - ε)
          (compLeft a t θ j + ε + (w - (compLeft a t θ i + ε)) / a)) ⊆
          ⋃ z ∈ Ioo (compLeft a t θ i + ε) w, reachStep a t θ ε z) ∧
    (∀ u : ℝ, compLeft a t θ i + ε ≤ u → u < compRight a t θ i - ε →
      ∃ j : Fin (preTypeCompCount a t θ),
        Ioo (max (compLeft a t θ j + ε)
          (compRight a t θ j - ε - (compRight a t θ i - ε - u) / a)) (compRight a t θ j - ε) ⊆
          ⋃ z ∈ Ioo u (compRight a t θ i - ε), reachStep a t θ ε z) ∧
    (∃ j : Fin (preTypeCompCount a t θ),
      Icc (compLeft a t θ j + ε) (compRight a t θ j - ε) ⊆
        ⋃ z ∈ Ioo (compLeft a t θ i + ε) (compRight a t θ i - ε), reachStep a t θ ε z) := by
  have hb := eps_lt_bounds hL ha0 ha1 t hθ hε
  obtain ⟨⟨jL, kL, hL1, hL2⟩, ⟨jR, kR, hR1, hR2⟩⟩ := proj_anchored hL ha0 ha1 t hθ i
  have hsubC : ∀ j, Icc (compLeft a t θ j + ε) (compRight a t θ j - ε) ⊆ typeSpace a t θ ε :=
    fun j _ hz ↦ (typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hε0).symm ▸ mem_iUnion.mpr ⟨j, hz⟩
  have hsubI : ∀ {u v : ℝ}, compLeft a t θ i + ε ≤ u → v ≤ compRight a t θ i - ε →
      Ioo u v ⊆ typeSpace a t θ ε := fun hu hv _ ⟨hz1, hz2⟩ ↦ hsubC i ⟨by linarith, by linarith⟩
  refine ⟨fun w hw hwR ↦ ⟨jL, fun y ⟨hy1, hy2⟩ ↦ ?_⟩,
    fun u huL hu ↦ ⟨jR, fun y ⟨hy1, hy2⟩ ↦ ?_⟩, ⟨jL, fun y ⟨hy1, hy2⟩ ↦ ?_⟩⟩
  · have hmul : (y - (compLeft a t θ jL + ε)) * a < w - (compLeft a t θ i + ε) :=
      (lt_div_iff₀ ha0).mp (by linarith [lt_of_lt_of_le hy2 (min_le_right _ _)])
    have hwid := minStripeWidth_le t θ kL; unfold projLeft at hL1
    exact mem_biUnion_reachStep_of_stripe_overlap ha0 t θ
      (hsubC jL ⟨le_of_lt hy1, le_of_lt (lt_of_lt_of_le hy2 (min_le_left _ _))⟩)
      kL (hsubI le_rfl hwR) hw (by nlinarith) (by nlinarith)
  · have hmul : (compRight a t θ jR - ε - y) * a < compRight a t θ i - ε - u :=
      (lt_div_iff₀ ha0).mp (by linarith [lt_of_le_of_lt (le_max_right _ _) hy1])
    have hwid := minStripeWidth_le t θ kR; unfold projRight at hR2
    exact mem_biUnion_reachStep_of_stripe_overlap ha0 t θ
      (hsubC jR ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hy1), le_of_lt hy2⟩)
      kR (hsubI huL le_rfl) hu (by nlinarith) (by nlinarith)
  · have hwid := minStripeWidth_le t θ kL; have hcl := minCompLength_le a t θ i
    unfold projLeft at hL1; unfold projRight at hL2
    exact mem_biUnion_reachStep_of_stripe_overlap ha0 t θ (hsubC jL ⟨hy1, hy2⟩)
      kL (hsubI le_rfl le_rfl) (by linarith) (by nlinarith) (by nlinarith)

private lemma reachIter_full_comp_of_anchor {N₁ : ℕ} {x₀ : ℝ}
    (hN₁ : tildeBeta a t θ - tildeAlpha a t θ < ε * (1 / a - 1) * (1 / a) ^ N₁) :
    ∀ d m n : ℕ, d = N₁ - m → m ≤ N₁ → 1 ≤ n →
      ∀ i : Fin (preTypeCompCount a t θ), ∀ u v : ℝ,
        compLeft a t θ i + ε ≤ u → v ≤ compRight a t θ i - ε →
        (u = compLeft a t θ i + ε ∨ v = compRight a t θ i - ε) →
        ε * (1 / a - 1) * (1 / a) ^ m ≤ v - u → Ioo u v ⊆ reachIter a t θ ε n x₀ →
        ∃ n' : ℕ, 1 ≤ n' ∧ n' ≤ n + d + 1 ∧ ∃ j : Fin (preTypeCompCount a t θ),
          Icc (compLeft a t θ j + ε) (compRight a t θ j - ε) ⊆ reachIter a t θ ε n' x₀
  | 0, m, _, hd, hmle, _, i, u, v, huL, hvR, _, hlen, _ => by
    exfalso; have hm : m = N₁ := by omega
    subst hm
    obtain ⟨h1, h2⟩ := Ioo_subset_Ioo_endpoints (compLeft_lt_compRight hL ha0 ha1 t hθ i)
      (Subset.trans (fun _ hz ↦ (preTypeSpace_eq_iUnion_comp hL ha0 ha1 t hθ).symm ▸
        mem_iUnion.mpr ⟨i, hz⟩) (preTypeSpace_subset_Ioo_tilde hL ha0 ha1 t hθ))
    linarith
  | d + 1, m, n, hd, hmle, hn, i, u, v, huL, hvR, hside, hlen, hsub => by
    have hκ : 0 < ε * (1 / a - 1) := mul_pos hε0 (sub_pos.mpr ((one_lt_div ha0).mpr ha1))
    have hlp : 0 < v - u := lt_of_lt_of_le (mul_pos hκ (pow_pos (div_pos one_pos ha0) m)) hlen
    have hstep_full : ∀ j : Fin (preTypeCompCount a t θ),
        Ioo (compLeft a t θ j + ε) (compRight a t θ j - ε) ⊆ reachIter a t θ ε (n + 1) x₀ →
        ∃ n' : ℕ, 1 ≤ n' ∧ n' ≤ n + (d + 1) + 1 ∧ ∃ j' : Fin (preTypeCompCount a t θ),
          Icc (compLeft a t θ j' + ε) (compRight a t θ j' - ε) ⊆ reachIter a t θ ε n' x₀ := by
      intro j hj_sub; obtain ⟨j', hj'⟩ := (reach_expand_anchored hL ha0 ha1 t hθ hε0 hε j).2.2
      exact ⟨n + 2, by omega, by omega, j',
        (reachIter_succ a t θ ε (show 1 ≤ n + 1 by omega) x₀).symm ▸
          Subset.trans hj' (biUnion_subset_biUnion_left hj_sub)⟩
    rcases hside with rfl | rfl
    · obtain ⟨j, hj⟩ := (reach_expand_anchored hL ha0 ha1 t hθ hε0 hε i).1 v (by linarith) hvR
      have hj_sub := (reachIter_succ a t θ ε hn x₀).symm ▸
        Subset.trans hj (biUnion_subset_biUnion_left hsub)
      by_cases hfull : compRight a t θ j - ε ≤
          compLeft a t θ j + ε + (v - (compLeft a t θ i + ε)) / a
      · rw [min_eq_left hfull] at hj_sub; exact hstep_full j hj_sub
      · push Not at hfull; rw [min_eq_right (le_of_lt hfull)] at hj_sub
        obtain ⟨n', hn'1, hn'2, j', hj'⟩ := reachIter_full_comp_of_anchor hN₁ d (m + 1) (n + 1)
          (by omega) (by omega) (by omega) j _ _ le_rfl (le_of_lt hfull) (Or.inl rfl)
          (by rw [add_sub_cancel_left, pow_succ, ← mul_assoc, mul_one_div]
              exact div_le_div_of_nonneg_right hlen (le_of_lt ha0)) hj_sub
        exact ⟨n', hn'1, by omega, j', hj'⟩
    · obtain ⟨j, hj⟩ := (reach_expand_anchored hL ha0 ha1 t hθ hε0 hε i).2.1 u huL (by linarith)
      have hj_sub := (reachIter_succ a t θ ε hn x₀).symm ▸
        Subset.trans hj (biUnion_subset_biUnion_left hsub)
      by_cases hfull : compRight a t θ j - ε - (compRight a t θ i - ε - u) / a ≤
          compLeft a t θ j + ε
      · rw [max_eq_left hfull] at hj_sub; exact hstep_full j hj_sub
      · push Not at hfull; rw [max_eq_right (le_of_lt hfull)] at hj_sub
        obtain ⟨n', hn'1, hn'2, j', hj'⟩ := reachIter_full_comp_of_anchor hN₁ d (m + 1) (n + 1)
          (by omega) (by omega) (by omega) j _ _ (le_of_lt hfull) le_rfl (Or.inr rfl)
          (by rw [sub_sub_cancel, pow_succ, ← mul_assoc, mul_one_div]
              exact div_le_div_of_nonneg_right hlen (le_of_lt ha0)) hj_sub
        exact ⟨n', hn'1, by omega, j', hj'⟩

private lemma reachIter_full_comp_of_free {N₁ : ℕ} {x₀ : ℝ}
    (hN₁ : tildeBeta a t θ - tildeAlpha a t θ < ε * (1 / a - 1) * (1 / a) ^ N₁) :
    ∀ d m n : ℕ, d = N₁ - m → m ≤ N₁ → 1 ≤ n → ∀ u v : ℝ,
      ε * (1 / a - 1) * (1 / a) ^ m ≤ v - u → Ioo u v ⊆ reachIter a t θ ε n x₀ →
      ∃ n' : ℕ, 1 ≤ n' ∧ n' ≤ n + d + N₁ + 1 ∧ ∃ j : Fin (preTypeCompCount a t θ),
        Icc (compLeft a t θ j + ε) (compRight a t θ j - ε) ⊆ reachIter a t θ ε n' x₀
  | 0, m, n, hd, hmle, _, u, v, hlen, hsub => by
    exfalso; have hm : m = N₁ := by omega
    subst hm
    have hκ : 0 < ε * (1 / a - 1) := mul_pos hε0 (sub_pos.mpr ((one_lt_div ha0).mpr ha1))
    have hlp : 0 < v - u := lt_of_lt_of_le (mul_pos hκ (pow_pos (div_pos one_pos ha0) m)) hlen
    obtain ⟨h1, h2⟩ := Ioo_subset_Ioo_endpoints (by linarith)
      (Subset.trans hsub (Subset.trans (reachIter_subset_typeSpace a t θ ε n x₀)
        (Subset.trans sdiff_subset (preTypeSpace_subset_Ioo_tilde hL ha0 ha1 t hθ))))
    linarith
  | d + 1, m, n, hd, hmle, hn, u, v, hlen, hsub => by
    have hκ : 0 < ε * (1 / a - 1) := mul_pos hε0 (sub_pos.mpr ((one_lt_div ha0).mpr ha1))
    have hlp : 0 < v - u := lt_of_lt_of_le (mul_pos hκ (pow_pos (div_pos one_pos ha0) m)) hlen
    obtain ⟨i, k, hexp, hcase⟩ := reach_expand_Ioo hL ha0 ha1 t hθ hε0 hε (by linarith)
      (Subset.trans hsub (reachIter_subset_typeSpace a t θ ε n x₀))
    have hexp' := (reachIter_succ a t θ ε hn x₀).symm ▸
      Subset.trans hexp (biUnion_subset_biUnion_left hsub)
    rcases hcase with ⟨_, _, hgrow⟩ | ⟨hL_eq, hκ'⟩ | ⟨hR_eq, hκ'⟩
    · obtain ⟨n', hn'1, hn'2, j, hj⟩ := reachIter_full_comp_of_free hN₁ d (m + 1) (n + 1)
        (by omega) (by omega) (by omega) _ _
        (by rw [pow_succ, ← mul_assoc, mul_one_div]
            exact le_trans (div_le_div_of_nonneg_right hlen (le_of_lt ha0)) hgrow) hexp'
      exact ⟨n', hn'1, by omega, j, hj⟩
    · rw [hL_eq] at hexp' hκ'
      obtain ⟨n', hn'1, hn'2, j, hj⟩ := reachIter_full_comp_of_anchor hL ha0 ha1 t hθ hε0 hε hN₁
        N₁ 0 (n + 1) (by omega) (Nat.zero_le _) (by omega) i _ _ le_rfl (min_le_left _ _)
        (Or.inl rfl) (by simpa [pow_zero, mul_one] using hκ') hexp'
      exact ⟨n', hn'1, by omega, j, hj⟩
    · rw [hR_eq] at hexp' hκ'
      obtain ⟨n', hn'1, hn'2, j, hj⟩ := reachIter_full_comp_of_anchor hL ha0 ha1 t hθ hε0 hε hN₁
        N₁ 0 (n + 1) (by omega) (Nat.zero_le _) (by omega) i _ _ (le_max_left _ _) le_rfl
        (Or.inr rfl) (by simpa [pow_zero, mul_one] using hκ') hexp'
      exact ⟨n', hn'1, by omega, j, hj⟩

/-- Proposition `\label{z29}` (Main Lemma Part 2, geometric reachability): for every
`0 < ε < epsGeom`, there exists a uniform `n ≥ 2` such that `E_n^ε(x₀) = T(ε)` for all
`x₀ ∈ T(ε)`. -/
theorem exists_reachIter_eq_typeSpace :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ x₀ ∈ typeSpace a t θ ε, reachIter a t θ ε n x₀ = typeSpace a t θ ε := by
  have hκ : 0 < ε * (1 / a - 1) := mul_pos hε0 (sub_pos.mpr ((one_lt_div ha0).mpr ha1))
  have hD : 0 < tildeBeta a t θ - tildeAlpha a t θ :=
    sub_pos.mpr (tildeAlpha_lt_tildeBeta hL ha1 t hθ)
  obtain ⟨N₁, hN₁'⟩ := exists_pow_lt_of_lt_one (div_pos hκ hD) ha1
  have hN₁ : tildeBeta a t θ - tildeAlpha a t θ < ε * (1 / a - 1) * (1 / a) ^ N₁ := by
    have hmul := (lt_div_iff₀ hD).mp hN₁'
    rw [one_div_pow, mul_one_div, lt_div_iff₀ (pow_pos ha0 N₁)]; linarith
  refine ⟨2 * N₁ + 2 + stabilizationTime a t θ, by omega, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨i, k, _, _, hκ0, hsub0⟩ := exists_interval_subset_reachStep hL ha0 ha1 t hθ hε0 hε hx₀
  obtain ⟨n, hn1, hnle, j, hj⟩ := reachIter_full_comp_of_free hL ha0 ha1 t hθ hε0 hε hN₁
    N₁ 0 1 (by omega) (Nat.zero_le _) le_rfl _ _ (by simpa [pow_zero, mul_one] using hκ0) hsub0
  have hcomp_eq := Ioo_inter_typeSpace_eq_Icc hL ha0 ha1 t hθ hε0
    (p := (preTypeComponents a t θ)[j.val]) (List.getElem_mem j.isLt)
  have hfull_n := reachIter_full_from_component hL ha0 ha1 t hθ hε0 hε
    (stabilizationTime a t θ) n hn1 (preTypeComponents a t θ)[j.val] (List.getElem_mem j.isLt)
    (hcomp_eq.symm ▸ Subset.trans inter_subset_left hj)
  exact reachIter_eq_typeSpace_of_ge hL ha0 ha1 t hθ hε0 hε (by omega) (by omega) hfull_n

/-- Positive-measure bridge: for `0 < ε < epsGeom`, `n ≥ 1`, and `y ∈ E_{n+1}^ε(x₀)`, the set of
intermediate points `z ∈ T(ε)` with `z ∈ E_n^ε(x₀)` and `y ∈ E_1^ε(z)` has strictly positive
Lebesgue measure. -/
theorem volume_pos_of_mem_reachIter_succ {n : ℕ} (hn : 1 ≤ n) {x₀ y : ℝ}
    (hy : y ∈ reachIter a t θ ε (n + 1) x₀) :
    0 < volume {z ∈ typeSpace a t θ ε | z ∈ reachIter a t θ ε n x₀ ∧ y ∈ reachStep a t θ ε z} := by
  rw [reachIter_succ a t θ ε hn] at hy; simp only [mem_iUnion] at hy
  rcases hy with ⟨z₀, hz₀_reach, hyT, hz₀T, k, hy1, hy2⟩
  obtain ⟨U, hUopen, hUeq⟩ := reachIter_isOpen_inter_typeSpace a t θ ε hn x₀
  have hz₀_open : z₀ ∈ U ∩ Ioo (a * y + stripeLeft t θ k) (a * y + stripeRight t θ k) := by
    rw [ell1_def] at hy1; rw [ell2_def] at hy2
    exact ⟨(hUeq ▸ hz₀_reach).1, by linarith [(lt_div_iff₀ ha0).mp hy2],
      by linarith [(div_lt_iff₀ ha0).mp hy1]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hUopen.inter isOpen_Ioo) z₀ hz₀_open
  rcases mem_iUnion.mp ((typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hε0) ▸ hz₀T) with ⟨i, hi1, hi2⟩
  have hci := compLeft_add_eps_lt_compRight_sub_eps hL ha0 ha1 t hθ hε0 hε i
  let l := max (compLeft a t θ i + ε) (z₀ - δ / 2)
  let r := min (compRight a t θ i - ε) (z₀ + δ / 2)
  have hlr : l < r := max_lt_iff.mpr ⟨lt_min hci (by linarith), lt_min (by linarith) (by linarith)⟩
  have hsub : Ioo l r ⊆
      {z ∈ typeSpace a t θ ε | z ∈ reachIter a t θ ε n x₀ ∧ y ∈ reachStep a t θ ε z} := by
    intro z ⟨hz1, hz2⟩
    have hzT : z ∈ typeSpace a t θ ε := (typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hε0).symm ▸
      mem_iUnion.mpr ⟨i, le_of_lt (lt_of_le_of_lt (le_max_left _ _) hz1),
        le_of_lt (lt_of_lt_of_le hz2 (min_le_left _ _))⟩
    obtain ⟨hzU, hzk1, hzk2⟩ := hball (show z ∈ Metric.ball z₀ δ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (compLeft a t θ i + ε) (z₀ - δ / 2)],
        by linarith [min_le_right (compRight a t θ i - ε) (z₀ + δ / 2)]⟩)
    exact ⟨hzT, hUeq.symm ▸ ⟨hzU, hzT⟩, hyT, hzT, k,
      by rw [ell1_def]; exact (div_lt_iff₀ ha0).mpr (by linarith),
      by rw [ell2_def]; exact (lt_div_iff₀ ha0).mpr (by linarith)⟩
  calc 0 < volume (Ioo l r) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr)
    _ ≤ volume _ := measure_mono hsub

end Reachability

end TypeSpaceTheory

end

end Papers.arxiv_2305_00246
