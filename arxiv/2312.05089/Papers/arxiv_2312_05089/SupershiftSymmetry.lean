module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05089.EntireSupershift

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Translation and Reflection Symmetries of Regular Supershifts

Formalizes Section 3, Lemma 3.1 of F. Colombo, I. Sabadini, D. C. Struppa,
and A. Yger, *Analyticity and supershift with irregular sampling* (`arXiv:2312.05089`):

1. **Openness of the supershift domain**: `isOpen_supershiftDomain`.
2. **Translation invariance of regular $\mathbb{C}$-supershifts**:
   `isRegularSupershift_translate_iff` (Lemma 3.1, first part).
3. **Reflection invariance of regular $\mathbb{C}$-supershifts**:
   `regularTrigPoly_reflect_eq` and `isRegularSupershift_neg_iff`
   (Lemma 3.1, second part).

## Main declarations

* `isOpen_supershiftDomain`: openness of $\mathbb{A}(A)$ when $A \subseteq \mathbb{R}$ is open.
* `isRegularSupershift_translate_iff`: Lemma 3.1 (`\label{sect4-lem1}`, translation equivalence).
* `regularTrigPoly_reflect_eq`: binomial index-reversal identity.
* `isRegularSupershift_neg_iff`: Lemma 3.1 (`\label{sect4-lem1}`, reflection equivalence).

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 3, Lemma 3.1 and Eq. —
  `isRegularSupershift_translate_iff`, `regularTrigPoly_reflect_eq`, `isRegularSupershift_neg_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2312_05089

/-- If $A \subseteq \mathbb{R}$ is open, then the translation-commuting supershift domain
$\mathbb{A}(A) = \{(a, a') \in \mathbb{R} \times A : a' + [-1, 1] \subseteq A,\, a + a' \in A\}$
is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_supershiftDomain {A : Set ℝ} (hA : IsOpen A) : IsOpen (supershiftDomain A) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have h1 : {q : ℝ × ℝ | q.2 ∈ A} ∈ nhds p :=
    (hA.preimage continuous_snd).mem_nhds hp1
  have h3 : {q : ℝ × ℝ | q.1 + q.2 ∈ A} ∈ nhds p :=
    (hA.preimage (continuous_fst.add continuous_snd)).mem_nhds hp3
  have htube := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (hA.preimage (continuous_fst.add continuous_snd))
    (by
      rintro ⟨x, h⟩ ⟨hx, hh⟩
      rcases mem_singleton_iff.mp hx with rfl
      exact hp2 h hh)
  obtain ⟨U, V, hU_open, _, hp2U, hIV, hUV⟩ := htube
  have h2 : {q : ℝ × ℝ | ∀ h ∈ Icc (-1 : ℝ) 1, q.2 + h ∈ A} ∈ nhds p := by
    refine Filter.mem_of_superset
      ((hU_open.preimage continuous_snd).mem_nhds (hp2U (mem_singleton p.2))) ?_
    intro q hq h hh
    exact hUV (mk_mem_prod hq (hIV hh))
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
  exact ⟨hq1, hq2, hq3⟩

/-- Forward translation preservation for `IsRegularSupershift`. -/
private theorem isRegularSupershift_translate_of.{u} {A : Set ℝ} {ψ : ℝ → ℂ}
    (h : IsRegularSupershift.{u} A ψ) (a₀ : ℝ) :
    IsRegularSupershift.{u} ((fun a ↦ a₀ + a) '' A) (fun a ↦ ψ (a - a₀)) where
  isOpen_A := (Homeomorph.addLeft a₀).isOpenMap A h.isOpen_A
  ordConnected_A := by
    rw [Set.ordConnected_iff]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv z hz
    refine ⟨z - a₀, h.ordConnected_A.out hu hv ?_, add_sub_cancel a₀ z⟩
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  length_gt_two := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h.length_gt_two
    exact ⟨a₀ + x, ⟨x, hx, rfl⟩, a₀ + y, ⟨y, hy, rfl⟩, by linarith⟩
  continuousOn_ψ := by
    refine h.continuousOn_ψ.comp (continuous_id.sub continuous_const).continuousOn ?_
    rintro _ ⟨u, hu, rfl⟩
    simpa [add_sub_cancel_left] using hu
  tcsp_single {ε} hε K hK hK_comp := by
    let K' : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.1, p.2 - a₀)) '' K
    have hK'_comp : IsCompact K' :=
      hK_comp.image (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    have hK'_sub : K' ⊆ supershiftDomain A := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨⟨u₁, hu₁, hu₁_eq⟩, htube, ⟨u₂, hu₂, hu₂_eq⟩⟩ := hK hp
      refine ⟨by simpa [← hu₁_eq] using hu₁, fun h_off hh ↦ ?_, ?_⟩
      · obtain ⟨u₃, hu₃, hu₃_eq⟩ := htube h_off hh
        have : p.2 - a₀ + h_off = u₃ := by linarith
        rwa [this]
      · have : p.1 + (p.2 - a₀) = u₂ := by linarith
        rwa [this]
    have hspec := h.tcsp_single hε K' hK'_sub hK'_comp
    rw [Metric.tendstoUniformlyOn_iff] at hspec ⊢
    intro δ hδ
    filter_upwards [hspec δ hδ] with n hn p hp
    have hmem : (p.1, p.2 - a₀) ∈ K' := ⟨p, hp, rfl⟩
    have hpt := hn (p.1, p.2 - a₀) hmem
    have harg1 : ∀ ν : Fin (n + 2),
        p.2 + regularFreq ε n ν - a₀ = p.2 - a₀ + regularFreq ε n ν := fun _ ↦ by ring
    have harg2 : p.1 + p.2 - a₀ = p.1 + (p.2 - a₀) := by ring
    simpa only [harg1, harg2] using hpt
  tcsp_uniform {ι} {ε} hε_mem hε_unif K hK hK_comp := by
    let K' : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.1, p.2 - a₀)) '' K
    have hK'_comp : IsCompact K' :=
      hK_comp.image (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    have hK'_sub : K' ⊆ supershiftDomain A := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨⟨u₁, hu₁, hu₁_eq⟩, htube, ⟨u₂, hu₂, hu₂_eq⟩⟩ := hK hp
      refine ⟨by simpa [← hu₁_eq] using hu₁, fun h_off hh ↦ ?_, ?_⟩
      · obtain ⟨u₃, hu₃, hu₃_eq⟩ := htube h_off hh
        have : p.2 - a₀ + h_off = u₃ := by linarith
        rwa [this]
      · have : p.1 + (p.2 - a₀) = u₂ := by linarith
        rwa [this]
    have hspec := h.tcsp_uniform hε_mem hε_unif K' hK'_sub hK'_comp
    rw [Metric.tendstoUniformlyOn_iff] at hspec ⊢
    intro δ hδ
    filter_upwards [hspec δ hδ] with n hn q hq
    have hmem : (q.1, (q.2.1, q.2.2 - a₀)) ∈ univ ×ˢ K' := ⟨mem_univ _, ⟨q.2, hq.2, rfl⟩⟩
    have hpt := hn (q.1, (q.2.1, q.2.2 - a₀)) hmem
    have harg1 : ∀ ν : Fin (n + 2),
        q.2.2 + regularFreq (ε q.1) n ν - a₀ = q.2.2 - a₀ + regularFreq (ε q.1) n ν :=
      fun _ ↦ by ring
    have harg2 : q.2.1 + q.2.2 - a₀ = q.2.1 + (q.2.2 - a₀) := by ring
    simpa only [harg1, harg2] using hpt

/-- Translation invariance of regular $\mathbb{C}$-supershifts: for any interval
$A \subseteq \mathbb{R}$ and $a_0 \in \mathbb{R}$, $\psi$ is a regular $\mathbb{C}$-supershift
on $A$ if and only if $a \mapsto \psi(a - a_0)$ is a regular $\mathbb{C}$-supershift on
$a_0 + A$. -/
theorem isRegularSupershift_translate_iff.{u} {A : Set ℝ} {ψ : ℝ → ℂ} (a₀ : ℝ) :
    IsRegularSupershift.{u} A ψ ↔
      IsRegularSupershift.{u} ((fun a ↦ a₀ + a) '' A) (fun a ↦ ψ (a - a₀)) := by
  refine ⟨fun h ↦ isRegularSupershift_translate_of h a₀, fun h' ↦ ?_⟩
  have hback := isRegularSupershift_translate_of h' (-a₀)
  have hA_eq : (fun a ↦ -a₀ + a) '' ((fun a ↦ a₀ + a) '' A) = A := by
    ext x
    simp [neg_add_cancel_left]
  have hψ_eq : (fun a ↦ ψ (a - -a₀ - a₀)) = ψ := by
    ext x
    congr 1
    ring
  rwa [hA_eq, hψ_eq] at hback

/-- Binomial index-reversal identity relating evaluation at reflected regular nodes
$-(a' + h_{n+1,\nu}(\boldsymbol{\epsilon}))$ to shifted regular nodes
$(-a' + 2\epsilon_{n+1}) + h_{n+1, n+1-\nu}(\boldsymbol{\epsilon})$. -/
theorem regularTrigPoly_reflect_eq (n : ℕ) (a a' r : ℝ) (ψ : ℝ → ℂ) :
    (∑ ν : Fin (n + 2),
      regularCoeff n ν a *
        ψ (-(a' + (1 - 2 * ((ν.1 + r * ((n + 1 - ν.1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)))))) =
    ∑ ν : Fin (n + 2),
      regularCoeff n ν (-a) *
        ψ ((-a' + 2 * r) +
          (1 - 2 * ((ν.1 + r * ((n + 1 - ν.1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)))) := by
  refine Finset.sum_bij (fun (ν : Fin (n + 2)) _ ↦ (⟨n + 1 - ν.1, by omega⟩ : Fin (n + 2)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro ν₁ _ ν₂ _ h
    have hv := congrArg Fin.val h
    dsimp only at hv
    ext
    omega
  · intro μ _
    refine ⟨⟨n + 1 - μ.1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp only
    omega
  · intro ν _
    have hν_le : ν.1 ≤ n + 1 := Nat.le_of_lt_succ ν.2
    have hN_ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hcoeff :
        regularCoeff n ν a = regularCoeff n ⟨n + 1 - ν.1, by omega⟩ (-a) := by
      simp only [regularCoeff_def]
      have hsub_sub : n + 1 - (n + 1 - ν.1) = ν.1 := Nat.sub_sub_self hν_le
      have hcho : (n + 1).choose (n + 1 - ν.1) = (n + 1).choose ν.1 := Nat.choose_symm hν_le
      have h1 : (1 + -a) / 2 = (1 - a) / 2 := by ring
      have h2 : (1 - -a) / 2 = (1 + a) / 2 := by ring
      rw [hsub_sub, hcho, h1, h2]
      push_cast
      ring
    have harg :
        -(a' + (1 - 2 * ((ν.1 + r * ((n + 1 - ν.1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)))) =
        (-a' + 2 * r) +
          (1 - 2 * ((((n + 1 - ν.1 : ℕ) : ℝ) +
            r * ((n + 1 - (n + 1 - ν.1) : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ))) := by
      have hsub_sub : n + 1 - (n + 1 - ν.1) = ν.1 := Nat.sub_sub_self hν_le
      rw [hsub_sub, Nat.cast_sub hν_le]
      field_simp [hN_ne]
      ring
    rw [hcoeff, harg]

/-- Forward reflection preservation for `IsRegularSupershift`. -/
private theorem isRegularSupershift_neg_of.{u} {A : Set ℝ} {ψ : ℝ → ℂ}
    (h : IsRegularSupershift.{u} A ψ) :
    IsRegularSupershift.{u} (Neg.neg '' A) (fun a ↦ ψ (-a)) where
  isOpen_A := (Homeomorph.neg ℝ).isOpenMap A h.isOpen_A
  ordConnected_A := by
    rw [Set.ordConnected_iff]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv z hz
    refine ⟨-z, h.ordConnected_A.out hv hu ?_, neg_neg z⟩
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  length_gt_two := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h.length_gt_two
    exact ⟨-y, ⟨y, hy, rfl⟩, -x, ⟨x, hx, rfl⟩, by linarith⟩
  continuousOn_ψ := by
    refine h.continuousOn_ψ.comp continuous_neg.continuousOn ?_
    rintro _ ⟨u, hu, rfl⟩
    simpa using hu
  tcsp_single {ε} hε K hK hK_comp := by
    let K_neg : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) '' K
    have hK_neg_comp : IsCompact K_neg :=
      hK_comp.image (continuous_fst.neg.prodMk continuous_snd.neg)
    have hK_neg_sub : K_neg ⊆ supershiftDomain A := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨⟨u₁, hu₁, hu₁_eq⟩, htube, ⟨u₂, hu₂, hu₂_eq⟩⟩ := hK hp
      refine ⟨by simpa [← hu₁_eq] using hu₁, fun h_off hh ↦ ?_, ?_⟩
      · obtain ⟨u₃, hu₃, hu₃_eq⟩ := htube (-h_off) ⟨by linarith [hh.2], by linarith [hh.1]⟩
        have : -p.2 + h_off = u₃ := by linarith
        rwa [this]
      · have : -p.1 + -p.2 = u₂ := by linarith
        rwa [this]
    by_cases hK_emp : K = ∅
    · subst hK_emp
      simp [TendstoUniformlyOn]
    · obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hK_neg_comp.exists_thickening_subset_open
        (isOpen_supershiftDomain h.isOpen_A) hK_neg_sub
      let r₁ : ℝ := r₀ / 2
      have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
      let K_thick : Set (ℝ × ℝ) := Metric.cthickening r₁ K_neg
      have hK_thick_comp : IsCompact K_thick := hK_neg_comp.cthickening
      have hr₁_lt : r₁ < r₀ := by dsimp [r₁]; linarith
      have hK_thick_sub : K_thick ⊆ supershiftDomain A :=
        (Metric.cthickening_subset_thickening (δ₁ := ⟨r₁, hr₁_pos.le⟩)
          (by exact_mod_cast hr₁_lt) K_neg).trans hr₀_sub
      let K_sum : Set ℝ := (fun p : ℝ × ℝ ↦ p.1 + p.2) '' K_thick
      have hK_sum_comp : IsCompact K_sum :=
        hK_thick_comp.image (continuous_fst.add continuous_snd)
      have hK_sum_sub : K_sum ⊆ A := by
        rintro _ ⟨p, hp, rfl⟩
        exact (hK_thick_sub hp).2.2
      have hψ_uc : UniformContinuousOn ψ K_sum :=
        hK_sum_comp.uniformContinuousOn_of_continuous (h.continuousOn_ψ.mono hK_sum_sub)
      have htcsp := h.tcsp_single hε K_thick hK_thick_sub hK_thick_comp
      rw [Metric.tendstoUniformlyOn_iff] at htcsp ⊢
      rw [Metric.uniformContinuousOn_iff] at hψ_uc
      intro δ hδ
      obtain ⟨η, hη_pos, hη_uc⟩ := hψ_uc (δ / 2) (half_pos hδ)
      have h_eps_r : ∀ᶠ n in atTop, ε n < r₁ / 2 :=
        (tendsto_order.mp hε.2).2 (r₁ / 2) (half_pos hr₁_pos)
      have h_eps_η : ∀ᶠ n in atTop, ε n < η / 2 :=
        (tendsto_order.mp hε.2).2 (η / 2) (half_pos hη_pos)
      filter_upwards [htcsp (δ / 2) (half_pos hδ), h_eps_r, h_eps_η] with n hn hr_n hη_n p hp
      have hq_mem : (-p.1, -p.2 + 2 * ε n) ∈ K_thick := by
        have hdist : dist (-p.1, -p.2 + 2 * ε n) (-p.1, -p.2) ≤ r₁ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          have habs : |-p.2 + 2 * ε n - -p.2| ≤ r₁ := by
            have h0 : 0 ≤ ε n := (hε.1 n).1
            rw [show -p.2 + 2 * ε n - -p.2 = 2 * ε n by ring, abs_of_nonneg (by positivity)]
            linarith
          exact max_le hr₁_pos.le habs
        exact Metric.mem_cthickening_of_dist_le (-p.1, -p.2 + 2 * ε n) (-p.1, -p.2) r₁ K_neg
          ⟨p, hp, rfl⟩ hdist
      have hq0_mem : (-p.1, -p.2) ∈ K_thick :=
        Metric.self_subset_cthickening K_neg ⟨p, hp, rfl⟩
      have hpt := hn (-p.1, -p.2 + 2 * ε n) hq_mem
      have huc := hη_uc (-p.1 + (-p.2 + 2 * ε n)) ⟨(-p.1, -p.2 + 2 * ε n), hq_mem, rfl⟩
        (-p.1 + -p.2) ⟨(-p.1, -p.2), hq0_mem, rfl⟩ (by
          rw [Real.dist_eq]
          have h0 : 0 ≤ ε n := (hε.1 n).1
          rw [show -p.1 + (-p.2 + 2 * ε n) - (-p.1 + -p.2) = 2 * ε n by ring,
            abs_of_nonneg (by positivity)]
          linarith)
      have hcast_sub : ∀ ν : Fin (n + 2),
          (((n + 1 - ν.1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) - (ν.1 : ℝ) :=
        fun ν ↦ Nat.cast_sub (Nat.le_of_lt_succ ν.2)
      have hrew :
          (∑ ν : Fin (n + 2), regularCoeff n ν p.1 * ψ (-(p.2 + regularFreq ε n ν))) =
          ∑ ν : Fin (n + 2),
            regularCoeff n ν (-p.1) * ψ (-p.2 + 2 * ε n + regularFreq ε n ν) := by
        simpa only [regularFreq_def, hcast_sub] using regularTrigPoly_reflect_eq n p.1 p.2 (ε n) ψ
      dsimp only at hpt ⊢
      rw [hrew]
      have hneg_add : -(p.1 + p.2) = -p.1 + -p.2 := by ring
      rw [hneg_add]
      calc
        dist (ψ (-p.1 + -p.2))
            (∑ ν : Fin (n + 2),
              regularCoeff n ν (-p.1) * ψ (-p.2 + 2 * ε n + regularFreq ε n ν))
            ≤ dist (ψ (-p.1 + -p.2)) (ψ (-p.1 + (-p.2 + 2 * ε n))) +
                dist (ψ (-p.1 + (-p.2 + 2 * ε n)))
                  (∑ ν : Fin (n + 2),
                    regularCoeff n ν (-p.1) * ψ (-p.2 + 2 * ε n + regularFreq ε n ν)) :=
              dist_triangle _ _ _
        _ = dist (ψ (-p.1 + (-p.2 + 2 * ε n))) (ψ (-p.1 + -p.2)) +
              dist (ψ (-p.1 + (-p.2 + 2 * ε n)))
                (∑ ν : Fin (n + 2),
                  regularCoeff n ν (-p.1) * ψ (-p.2 + 2 * ε n + regularFreq ε n ν)) := by
              rw [dist_comm]
        _ < δ / 2 + δ / 2 := add_lt_add huc hpt
        _ = δ := add_halves δ
  tcsp_uniform {ι} {ε} hε_mem hε_unif K hK hK_comp := by
    let K_neg : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) '' K
    have hK_neg_comp : IsCompact K_neg :=
      hK_comp.image (continuous_fst.neg.prodMk continuous_snd.neg)
    have hK_neg_sub : K_neg ⊆ supershiftDomain A := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨⟨u₁, hu₁, hu₁_eq⟩, htube, ⟨u₂, hu₂, hu₂_eq⟩⟩ := hK hp
      refine ⟨by simpa [← hu₁_eq] using hu₁, fun h_off hh ↦ ?_, ?_⟩
      · obtain ⟨u₃, hu₃, hu₃_eq⟩ := htube (-h_off) ⟨by linarith [hh.2], by linarith [hh.1]⟩
        have : -p.2 + h_off = u₃ := by linarith
        rwa [this]
      · have : -p.1 + -p.2 = u₂ := by linarith
        rwa [this]
    by_cases hK_emp : K = ∅
    · subst hK_emp
      simp [TendstoUniformlyOn]
    · obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hK_neg_comp.exists_thickening_subset_open
        (isOpen_supershiftDomain h.isOpen_A) hK_neg_sub
      let r₁ : ℝ := r₀ / 2
      have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
      let K_thick : Set (ℝ × ℝ) := Metric.cthickening r₁ K_neg
      have hK_thick_comp : IsCompact K_thick := hK_neg_comp.cthickening
      have hr₁_lt : r₁ < r₀ := by dsimp [r₁]; linarith
      have hK_thick_sub : K_thick ⊆ supershiftDomain A :=
        (Metric.cthickening_subset_thickening (δ₁ := ⟨r₁, hr₁_pos.le⟩)
          (by exact_mod_cast hr₁_lt) K_neg).trans hr₀_sub
      let K_sum : Set ℝ := (fun p : ℝ × ℝ ↦ p.1 + p.2) '' K_thick
      have hK_sum_comp : IsCompact K_sum :=
        hK_thick_comp.image (continuous_fst.add continuous_snd)
      have hK_sum_sub : K_sum ⊆ A := by
        rintro _ ⟨p, hp, rfl⟩
        exact (hK_thick_sub hp).2.2
      have hψ_uc : UniformContinuousOn ψ K_sum :=
        hK_sum_comp.uniformContinuousOn_of_continuous (h.continuousOn_ψ.mono hK_sum_sub)
      have htcsp := h.tcsp_uniform hε_mem hε_unif K_thick hK_thick_sub hK_thick_comp
      rw [Metric.tendstoUniformlyOn_iff] at htcsp hε_unif ⊢
      rw [Metric.uniformContinuousOn_iff] at hψ_uc
      intro δ hδ
      obtain ⟨η, hη_pos, hη_uc⟩ := hψ_uc (δ / 2) (half_pos hδ)
      filter_upwards [htcsp (δ / 2) (half_pos hδ),
        hε_unif (r₁ / 2) (half_pos hr₁_pos), hε_unif (η / 2) (half_pos hη_pos)]
        with n hn hr_n hη_n q hq
      have hε_r : ε q.1 n < r₁ / 2 := by
        have hpt_r := hr_n q.1 (mem_univ _)
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hε_mem q.1 n).1] at hpt_r
        exact hpt_r
      have hε_η : ε q.1 n < η / 2 := by
        have hpt_η := hη_n q.1 (mem_univ _)
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hε_mem q.1 n).1] at hpt_η
        exact hpt_η
      have hq_mem : (-q.2.1, -q.2.2 + 2 * ε q.1 n) ∈ K_thick := by
        have hdist : dist (-q.2.1, -q.2.2 + 2 * ε q.1 n) (-q.2.1, -q.2.2) ≤ r₁ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          have habs : |-q.2.2 + 2 * ε q.1 n - -q.2.2| ≤ r₁ := by
            have h0 : 0 ≤ ε q.1 n := (hε_mem q.1 n).1
            rw [show -q.2.2 + 2 * ε q.1 n - -q.2.2 = 2 * ε q.1 n by ring,
              abs_of_nonneg (by positivity)]
            linarith
          exact max_le hr₁_pos.le habs
        exact Metric.mem_cthickening_of_dist_le (-q.2.1, -q.2.2 + 2 * ε q.1 n) (-q.2.1, -q.2.2) r₁
          K_neg ⟨q.2, hq.2, rfl⟩ hdist
      have hq0_mem : (-q.2.1, -q.2.2) ∈ K_thick :=
        Metric.self_subset_cthickening K_neg ⟨q.2, hq.2, rfl⟩
      have hpt := hn (q.1, (-q.2.1, -q.2.2 + 2 * ε q.1 n)) ⟨mem_univ _, hq_mem⟩
      have huc := hη_uc (-q.2.1 + (-q.2.2 + 2 * ε q.1 n))
        ⟨(-q.2.1, -q.2.2 + 2 * ε q.1 n), hq_mem, rfl⟩
        (-q.2.1 + -q.2.2) ⟨(-q.2.1, -q.2.2), hq0_mem, rfl⟩ (by
          rw [Real.dist_eq]
          have h0 : 0 ≤ ε q.1 n := (hε_mem q.1 n).1
          rw [show -q.2.1 + (-q.2.2 + 2 * ε q.1 n) - (-q.2.1 + -q.2.2) = 2 * ε q.1 n by ring,
            abs_of_nonneg (by positivity)]
          linarith)
      have hcast_sub : ∀ ν : Fin (n + 2),
          (((n + 1 - ν.1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) - (ν.1 : ℝ) :=
        fun ν ↦ Nat.cast_sub (Nat.le_of_lt_succ ν.2)
      have hrew :
          (∑ ν : Fin (n + 2),
            regularCoeff n ν q.2.1 * ψ (-(q.2.2 + regularFreq (ε q.1) n ν))) =
          ∑ ν : Fin (n + 2),
            regularCoeff n ν (-q.2.1) *
              ψ (-q.2.2 + 2 * ε q.1 n + regularFreq (ε q.1) n ν) := by
        simpa only [regularFreq_def, hcast_sub] using
          regularTrigPoly_reflect_eq n q.2.1 q.2.2 (ε q.1 n) ψ
      dsimp only at hpt ⊢
      rw [hrew]
      have hneg_add : -(q.2.1 + q.2.2) = -q.2.1 + -q.2.2 := by ring
      rw [hneg_add]
      calc
        dist (ψ (-q.2.1 + -q.2.2))
            (∑ ν : Fin (n + 2),
              regularCoeff n ν (-q.2.1) *
                ψ (-q.2.2 + 2 * ε q.1 n + regularFreq (ε q.1) n ν))
            ≤ dist (ψ (-q.2.1 + -q.2.2)) (ψ (-q.2.1 + (-q.2.2 + 2 * ε q.1 n))) +
                dist (ψ (-q.2.1 + (-q.2.2 + 2 * ε q.1 n)))
                  (∑ ν : Fin (n + 2),
                    regularCoeff n ν (-q.2.1) *
                      ψ (-q.2.2 + 2 * ε q.1 n + regularFreq (ε q.1) n ν)) :=
              dist_triangle _ _ _
        _ = dist (ψ (-q.2.1 + (-q.2.2 + 2 * ε q.1 n))) (ψ (-q.2.1 + -q.2.2)) +
              dist (ψ (-q.2.1 + (-q.2.2 + 2 * ε q.1 n)))
                (∑ ν : Fin (n + 2),
                  regularCoeff n ν (-q.2.1) *
                    ψ (-q.2.2 + 2 * ε q.1 n + regularFreq (ε q.1) n ν)) := by
              rw [dist_comm]
        _ < δ / 2 + δ / 2 := add_lt_add huc hpt
        _ = δ := add_halves δ

/-- Reflection invariance of regular $\mathbb{C}$-supershifts: for any interval
$A \subseteq \mathbb{R}$, $\psi$ is a regular $\mathbb{C}$-supershift on $A$ if and only if
$a \mapsto \psi(-a)$ is a regular $\mathbb{C}$-supershift on $-A$. -/
theorem isRegularSupershift_neg_iff.{u} {A : Set ℝ} {ψ : ℝ → ℂ} :
    IsRegularSupershift.{u} A ψ ↔ IsRegularSupershift.{u} (Neg.neg '' A) (fun a ↦ ψ (-a)) := by
  refine ⟨isRegularSupershift_neg_of, fun h' ↦ ?_⟩
  have hback := isRegularSupershift_neg_of h'
  have hA_eq : Neg.neg '' (Neg.neg '' A) = A := by
    ext x
    simp
  have hψ_eq : (fun a ↦ ψ (- -a)) = ψ := by
    ext x
    simp
  rwa [hA_eq, hψ_eq] at hback

end Papers.arxiv_2312_05089
