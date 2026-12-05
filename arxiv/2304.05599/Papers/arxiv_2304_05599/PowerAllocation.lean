module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi Kara, Hakan Kaya, Halim
   Yanikomeroglu, Chan-Tong Lam, Ben K. Ng, "Bit-Interleaved Multiple Access: Improved Fairness,
   Reliability, and Latency for Massive IoT Networks", arXiv:2304.05599 (v1),
   https://arxiv.org/abs/2304.05599v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_05599/README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2304_05599.Defs

/-!
# Square QAM Geometry, SIC Recursion, and Detectable Power Allocation

Formalization of unit-average-energy square $M$-QAM constellation geometry, Voronoi open-box
maximum-likelihood detectability, downward successive interference cancellation (SIC) exact
recovery, necessity and sufficiency of the finite-alphabet power allocation (PA) constraint in
conventional NOMA, three-user $4$-QAM specializations and benchmark checks, and exponential power
decay of the weakest-power user in conventional NOMA contrasted with unconstrained single-stage ML
detection in Bit-Interleaved Multiple Access (BIMA).

## Main declarations

- `Papers.arxiv_2304_05599.pamHalfSpacing_pos`, `pamHalfSpacing_sq`, `two_mul_pamHalfSpacing_eq`,
  `qamPoint_injective`, `card_qamConstellation`, `qamConstellation_nonempty`: PAM spacing and
  square $(2k)^2$-QAM cardinality properties.
- `Papers.arxiv_2304_05599.qamConstellation_sum_norm_sq`, `qamConstellation_avg_energy_eq_one`,
  `qamConstellation_min_dist`, `exists_qamConstellation_dist_eq_min`, `qamConstellation_max_re_im`,
  `qamConstellation_corner_mem`, `isUniquelyMLDetected_qamConstellation_of_voronoi`: unit average
  symbol energy, minimum Euclidean distance, maximum coordinate amplitude, and Voronoi open-box
  sufficient condition for strict ML detectability.
- `Papers.arxiv_2304_05599.pa_spacing_bound_iff`, `ValidPowerAllocation.pos`,
  `sicResidual_eq_of_validPowerAllocation`, `isUniquelyMLDetected_sicStage_of_validPowerAllocation`,
  `sicDetectedSymbol_eq_of_validPowerAllocation`, `exists_undetectable_of_not_pa_bound`: algebraic
  equivalence of PAM-spacing and closed-form PA bounds, exact noiseless SIC residual recursion and
  symbol recovery under `ValidPowerAllocation`, and boundary-crossing converse upon violation.
- `Papers.arxiv_2304_05599.validPowerAllocation_three_qpsk_iff`,
  `validPowerAllocation_three_qpsk_proposed`, `not_validPowerAllocation_three_qpsk_benchmark`:
  three-device $4$-QAM PA characterization, verification of the proposed allocation
  $(0.0261, 0.1948, 0.7791)$, and refutation of $(1/6, 1/3, 1/2)$.
- `Papers.arxiv_2304_05599.validPowerAllocation_uniform_gt_geom`,
  `validPowerAllocation_uniform_first_mul_le_one`, `validPowerAllocation_uniform_first_mul_lt_one`,
  `validPowerAllocation_uniform_first_lt_exp_decay`,
  `tendsto_validPowerAllocation_uniform_first_zero`,
  `bima_noiseless_mlDetect_eq`, `exists_bima_qam_order_of_devices`: exponential $O(M^{-(L-1)})$
  decay of $\alpha_1$ in uniform-$M$ NOMA versus unconstrained noiseless ML recovery in BIMA.

## Source correspondence

- `main.tex` (`arXiv:2304.05599v1`), Section II.A (Eqs. (1)–(7),
  Theorem 1), Section II.B (Eqs. (9)–(12)), Section V.A (Table I), Section V.B (Remark 2), and
  Appendix A (Proof of Theorem 1, Eqs. (A.1)–(A.5), Fig. 16).
-/

public section

namespace Papers.arxiv_2304_05599

open Filter
open scoped BigOperators Topology

/-! ### Square $(2k)^2$-QAM Constellation Geometry and Voronoi Detectability -/

/-- The half-spacing $d_M = \sqrt{3 / (2(M - 1))}$ is strictly positive for every $M \ge 2$. -/
theorem pamHalfSpacing_pos {M : ℕ} (hM : 2 ≤ M) : 0 < pamHalfSpacing M := by
  change 0 < Real.sqrt (3 / (2 * ((M : ℝ) - 1)))
  apply Real.sqrt_pos.mpr
  have hM' : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  positivity

/-- Squared PAM half-spacing identity $d_M^2 = 3 / (2(M - 1))$ for $M \ge 2$. -/
theorem pamHalfSpacing_sq {M : ℕ} (hM : 2 ≤ M) :
    pamHalfSpacing M ^ 2 = 3 / (2 * ((M : ℝ) - 1)) := by
  have hd : pamHalfSpacing M = Real.sqrt (3 / (2 * ((M : ℝ) - 1))) := rfl
  rw [hd, Real.sq_sqrt]
  have hM' : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  positivity

/-- Adjacent points along a $2k$-PAM axis of a square $(2k)^2$-QAM constellation are separated by
$2 d_M = 2 \sqrt{3 / (2(M - 1))}$ where $M = (2k)^2$. -/
theorem two_mul_pamHalfSpacing_eq {k : ℕ} {a : Fin (2 * k)} (ha : a.1 + 1 < 2 * k) :
    (pamGridLevel k ⟨a.1 + 1, ha⟩ - pamGridLevel k a) * pamHalfSpacing ((2 * k) ^ 2) =
      2 * Real.sqrt (3 / (2 * ((((2 * k) ^ 2 : ℕ) : ℝ) - 1))) := by
  have hd : pamHalfSpacing ((2 * k) ^ 2) =
      Real.sqrt (3 / (2 * ((((2 * k) ^ 2 : ℕ) : ℝ) - 1))) := rfl
  rw [hd]
  simp only [pamGridLevel_apply]
  push_cast
  ring

private lemma two_le_two_mul_sq {k : ℕ} (hk : 1 ≤ k) : 2 ≤ (2 * k) ^ 2 := by
  nlinarith

/-- The coordinate map `qamPoint k` from `Fin (2 * k) × Fin (2 * k)` into $\mathbb{C}$ is
injective. -/
theorem qamPoint_injective (k : ℕ) : Function.Injective (qamPoint k) := by
  intro ab₁ ab₂ h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 ab₁.1
  · have hd : pamHalfSpacing ((2 * k) ^ 2) ≠ 0 :=
      (pamHalfSpacing_pos (two_le_two_mul_sq hk)).ne'
    have hre : (qamPoint k ab₁).re = (qamPoint k ab₂).re := congrArg Complex.re h
    have him : (qamPoint k ab₁).im = (qamPoint k ab₂).im := congrArg Complex.im h
    simp only [qamPoint_re, qamPoint_im, mul_eq_mul_right_iff, hd, or_false,
      pamGridLevel_apply] at hre him
    have ha : (ab₁.1 : ℝ) = (ab₂.1 : ℝ) := by linarith
    have hb : (ab₁.2 : ℝ) = (ab₂.2 : ℝ) := by linarith
    ext
    · exact_mod_cast ha
    · exact_mod_cast hb

/-- The square $(2k)^2$-QAM constellation contains exactly $(2k)^2$ distinct complex symbols. -/
theorem card_qamConstellation (k : ℕ) : (qamConstellation k).card = (2 * k) ^ 2 := by
  change (Finset.univ.image (qamPoint k)).card = (2 * k) ^ 2
  rw [Finset.card_image_of_injective _ (qamPoint_injective k),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- For every $k \ge 1$, the square $(2k)^2$-QAM constellation is nonempty. -/
theorem qamConstellation_nonempty {k : ℕ} (hk : 1 ≤ k) : (qamConstellation k).Nonempty := by
  refine ⟨qamPoint k (⟨0, by omega⟩, ⟨0, by omega⟩), ?_⟩
  rw [mem_qamConstellation_iff]
  exact ⟨_, rfl⟩

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma sum_pamGridLevel_sq (k : ℕ) :
    ∑ a : Fin (2 * k), pamGridLevel k a ^ 2 = 2 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [show (∑ a : Fin (2 * (k + 1)), pamGridLevel (k + 1) a ^ 2) =
        ∑ a : Fin ((2 * k + 1) + 1),
          (2 * (a.1 : ℝ) - (2 * ((k + 1 : ℕ) : ℝ) - 1)) ^ 2 by
      refine Finset.sum_equiv (finCongr h2) (by simp) (fun a _ ↦ ?_)
      simp [pamGridLevel_apply]]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hmid : (∑ j : Fin (2 * k),
        (2 * (((j.castSucc.succ : Fin ((2 * k + 1) + 1)).1 : ℕ) : ℝ) -
          (2 * ((k + 1 : ℕ) : ℝ) - 1)) ^ 2) =
        ∑ j : Fin (2 * k), pamGridLevel k j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, Fin.val_castSucc, pamGridLevel_apply]
      push_cast
      ring
    rw [hmid, ih]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_last]
    push_cast
    ring

/-- The total squared Euclidean norm summed over all points of `qamConstellation k` equals
$(2k)^2$ for every $k \ge 1$. -/
theorem qamConstellation_sum_norm_sq {k : ℕ} (hk : 1 ≤ k) :
    ∑ z ∈ qamConstellation k, ‖z‖ ^ 2 = (((2 * k) ^ 2 : ℕ) : ℝ) := by
  change ∑ z ∈ Finset.univ.image (qamPoint k), ‖z‖ ^ 2 = (((2 * k) ^ 2 : ℕ) : ℝ)
  rw [Finset.sum_image (fun _ _ _ _ h ↦ qamPoint_injective k h)]
  simp_rw [complex_norm_sq_eq, qamPoint_re, qamPoint_im]
  rw [Fintype.sum_prod_type]
  have hsum : (∑ a : Fin (2 * k), ∑ b : Fin (2 * k),
      ((pamGridLevel k a * pamHalfSpacing ((2 * k) ^ 2)) ^ 2 +
        (pamGridLevel k b * pamHalfSpacing ((2 * k) ^ 2)) ^ 2)) =
      4 * (k : ℝ) * (∑ a : Fin (2 * k), pamGridLevel k a ^ 2) *
        pamHalfSpacing ((2 * k) ^ 2) ^ 2 := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hpull : ∀ f : Fin (2 * k) → ℝ,
        (∑ x : Fin (2 * k), (f x * pamHalfSpacing ((2 * k) ^ 2)) ^ 2) =
          (∑ x : Fin (2 * k), f x ^ 2) * pamHalfSpacing ((2 * k) ^ 2) ^ 2 := by
      intro f
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [← Finset.mul_sum, hpull]
    push_cast
    ring
  rw [hsum, sum_pamGridLevel_sq, pamHalfSpacing_sq (two_le_two_mul_sq hk)]
  have hden : (4 * (k : ℝ) ^ 2 - 1) ≠ 0 := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hcast : (((2 * k) ^ 2 : ℕ) : ℝ) - 1 = 4 * (k : ℝ) ^ 2 - 1 := by
    push_cast
    ring
  rw [hcast]
  push_cast
  field_simp [hden]
  ring

/-- Unit average symbol energy of the square $(2k)^2$-QAM constellation: for every $k \ge 1$, the
arithmetic mean of $\|z\|^2$ over $z \in \mathrm{qamConstellation}(k)$ is $1$. -/
theorem qamConstellation_avg_energy_eq_one {k : ℕ} (hk : 1 ≤ k) :
    (∑ z ∈ qamConstellation k, ‖z‖ ^ 2) / (((2 * k) ^ 2 : ℕ) : ℝ) = 1 := by
  rw [qamConstellation_sum_norm_sq hk, div_self]
  have hk' : 0 < (2 * k) ^ 2 := by positivity
  exact_mod_cast hk'.ne'

private lemma two_le_abs_sub_pamGridLevel {k : ℕ} {a₁ a₂ : Fin (2 * k)} (hne : a₁ ≠ a₂) :
    2 ≤ |pamGridLevel k a₁ - pamGridLevel k a₂| := by
  have hval : a₁.1 ≠ a₂.1 := fun h ↦ hne (Fin.ext h)
  have habs : (1 : ℝ) ≤ |(a₁.1 : ℝ) - (a₂.1 : ℝ)| := by
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have h1 : (a₁.1 : ℝ) + 1 ≤ (a₂.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have h1 : (a₂.1 : ℝ) + 1 ≤ (a₁.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]
      linarith
  have hdiff : pamGridLevel k a₁ - pamGridLevel k a₂ = 2 * ((a₁.1 : ℝ) - (a₂.1 : ℝ)) := by
    simp only [pamGridLevel_apply]
    ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Minimum Euclidean distance of `qamConstellation k`: any two distinct constellation points are
separated by at least $2 d_{(2k)^2}$. -/
theorem qamConstellation_min_dist {k : ℕ} (hk : 1 ≤ k) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ qamConstellation k) (hz₂ : z₂ ∈ qamConstellation k) (hne : z₁ ≠ z₂) :
    2 * pamHalfSpacing ((2 * k) ^ 2) ≤ ‖z₁ - z₂‖ := by
  rcases mem_qamConstellation_iff.mp hz₁ with ⟨ab₁, rfl⟩
  rcases mem_qamConstellation_iff.mp hz₂ with ⟨ab₂, rfl⟩
  have hab : ab₁ ≠ ab₂ := fun h ↦ hne (congrArg (qamPoint k) h)
  have hd : 0 < pamHalfSpacing ((2 * k) ^ 2) := pamHalfSpacing_pos (two_le_two_mul_sq hk)
  by_cases h1 : ab₁.1 = ab₂.1
  · have h2 : ab₁.2 ≠ ab₂.2 := fun h2 ↦ hab (Prod.ext h1 h2)
    calc 2 * pamHalfSpacing ((2 * k) ^ 2)
        ≤ |pamGridLevel k ab₁.2 - pamGridLevel k ab₂.2| * pamHalfSpacing ((2 * k) ^ 2) :=
          mul_le_mul_of_nonneg_right (two_le_abs_sub_pamGridLevel h2) hd.le
      _ = |(qamPoint k ab₁ - qamPoint k ab₂).im| := by
          simp only [Complex.sub_im, qamPoint_im, ← sub_mul, abs_mul, abs_of_pos hd]
      _ ≤ ‖qamPoint k ab₁ - qamPoint k ab₂‖ := Complex.abs_im_le_norm _
  · calc 2 * pamHalfSpacing ((2 * k) ^ 2)
        ≤ |pamGridLevel k ab₁.1 - pamGridLevel k ab₂.1| * pamHalfSpacing ((2 * k) ^ 2) :=
          mul_le_mul_of_nonneg_right (two_le_abs_sub_pamGridLevel h1) hd.le
      _ = |(qamPoint k ab₁ - qamPoint k ab₂).re| := by
          simp only [Complex.sub_re, qamPoint_re, ← sub_mul, abs_mul, abs_of_pos hd]
      _ ≤ ‖qamPoint k ab₁ - qamPoint k ab₂‖ := Complex.abs_re_le_norm _

/-- Adjacent grid neighbors in `qamConstellation k` ($k \ge 1$) attain the minimum Euclidean
distance $2 d_{(2k)^2}$ with equality. -/
theorem exists_qamConstellation_dist_eq_min {k : ℕ} (hk : 1 ≤ k) :
    ∃ z₁ ∈ qamConstellation k, ∃ z₂ ∈ qamConstellation k,
      z₁ ≠ z₂ ∧ ‖z₁ - z₂‖ = 2 * pamHalfSpacing ((2 * k) ^ 2) := by
  let ab₁ : Fin (2 * k) × Fin (2 * k) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let ab₂ : Fin (2 * k) × Fin (2 * k) := (⟨1, by omega⟩, ⟨0, by omega⟩)
  refine ⟨qamPoint k ab₂, mem_qamConstellation_iff.mpr ⟨ab₂, rfl⟩,
    qamPoint k ab₁, mem_qamConstellation_iff.mpr ⟨ab₁, rfl⟩, ?_, ?_⟩
  · intro h
    have hab := qamPoint_injective k h
    have hval : (ab₂.1 : ℕ) = (ab₁.1 : ℕ) := congrArg (fun p ↦ p.1.1) hab
    simp [ab₁, ab₂] at hval
  · have hsub : qamPoint k ab₂ - qamPoint k ab₁ =
        ((2 * pamHalfSpacing ((2 * k) ^ 2) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [ab₁, ab₂, pamGridLevel_apply]
      ring
    have hd := pamHalfSpacing_pos (two_le_two_mul_sq hk)
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

private lemma pamMaxAmplitude_two_mul_sq (k : ℕ) :
    pamMaxAmplitude ((2 * k) ^ 2) =
      (2 * (k : ℝ) - 1) * pamHalfSpacing ((2 * k) ^ 2) := by
  have hmax : pamMaxAmplitude ((2 * k) ^ 2) =
      (Real.sqrt (((2 * k) ^ 2 : ℕ) : ℝ) - 1) * pamHalfSpacing ((2 * k) ^ 2) := rfl
  rw [hmax]
  have hsq : (((2 * k) ^ 2 : ℕ) : ℝ) = (2 * (k : ℝ)) ^ 2 := by push_cast; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Every point of `qamConstellation k` ($k \ge 1$) has in-phase and quadrature magnitudes at most
$d_{(2k)^2,\max}$. -/
theorem qamConstellation_max_re_im {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ qamConstellation k) :
    |z.re| ≤ pamMaxAmplitude ((2 * k) ^ 2) ∧ |z.im| ≤ pamMaxAmplitude ((2 * k) ^ 2) := by
  rcases mem_qamConstellation_iff.mp hz with ⟨ab, rfl⟩
  have hd : 0 < pamHalfSpacing ((2 * k) ^ 2) := pamHalfSpacing_pos (two_le_two_mul_sq hk)
  have hgrid : ∀ a : Fin (2 * k), |pamGridLevel k a| ≤ 2 * (k : ℝ) - 1 := by
    intro a
    have ha_le : (a.1 : ℝ) ≤ 2 * (k : ℝ) - 1 := by
      have : a.1 + 1 ≤ 2 * k := a.2
      have hcast : (a.1 : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast this
      linarith
    have ha_nonneg : (0 : ℝ) ≤ (a.1 : ℝ) := Nat.cast_nonneg a.1
    rw [pamGridLevel_apply, abs_le]
    constructor <;> linarith
  rw [pamMaxAmplitude_two_mul_sq]
  constructor
  · rw [qamPoint_re, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_right (hgrid ab.1) hd.le
  · rw [qamPoint_im, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_right (hgrid ab.2) hd.le

/-- All four outer corner points $(\pm d_{M,\max}) + (\pm d_{M,\max}) i$ with $M = (2k)^2$ belong
to `qamConstellation k` whenever $k \ge 1$. -/
theorem qamConstellation_corner_mem {k : ℕ} (hk : 1 ≤ k) {s₁ s₂ : ℝ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ((s₁ * pamMaxAmplitude ((2 * k) ^ 2) : ℝ) : ℂ) +
      ((s₂ * pamMaxAmplitude ((2 * k) ^ 2) : ℝ) : ℂ) * Complex.I ∈ qamConstellation k := by
  have hcoord : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∃ a : Fin (2 * k),
        pamGridLevel k a * pamHalfSpacing ((2 * k) ^ 2) =
          s * pamMaxAmplitude ((2 * k) ^ 2) := by
    intro s hs
    rcases hs with rfl | rfl
    · refine ⟨⟨2 * k - 1, by omega⟩, ?_⟩
      rw [pamMaxAmplitude_two_mul_sq, pamGridLevel_apply]
      have hsub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        have h1 : 1 ≤ 2 * k := by omega
        rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hsub]
      ring
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [pamMaxAmplitude_two_mul_sq, pamGridLevel_apply]
      simp only [Nat.cast_zero]
      ring
  rcases hcoord s₁ hs₁ with ⟨a₁, ha₁⟩
  rcases hcoord s₂ hs₂ with ⟨a₂, ha₂⟩
  rw [mem_qamConstellation_iff]
  refine ⟨(a₁, a₂), ?_⟩
  apply Complex.ext <;> simp [ha₁, ha₂]

private lemma pam_coord_voronoi_sq {k : ℕ} {scale p : ℝ}
    (hp : |p| < scale * pamHalfSpacing ((2 * k) ^ 2))
    (a₁ a₂ : Fin (2 * k)) :
    (a₁ = a₂ →
      (p + scale * (pamGridLevel k a₁ * pamHalfSpacing ((2 * k) ^ 2) -
        pamGridLevel k a₂ * pamHalfSpacing ((2 * k) ^ 2))) ^ 2 = p ^ 2) ∧
    (a₁ ≠ a₂ →
      p ^ 2 < (p + scale * (pamGridLevel k a₁ * pamHalfSpacing ((2 * k) ^ 2) -
        pamGridLevel k a₂ * pamHalfSpacing ((2 * k) ^ 2))) ^ 2) := by
  constructor
  · intro heq
    subst heq
    ring
  · intro hne
    set d := pamHalfSpacing ((2 * k) ^ 2)
    set δ := scale * (pamGridLevel k a₁ * d - pamGridLevel k a₂ * d)
    have hsd_pos : 0 < scale * d := lt_of_le_of_lt (abs_nonneg p) hp
    have hδ : 2 * (scale * d) ≤ |δ| := by
      have hrew : δ = (scale * d) * (pamGridLevel k a₁ - pamGridLevel k a₂) := by ring
      rw [hrew, abs_mul, abs_of_pos hsd_pos]
      have h2 := two_le_abs_sub_pamGridLevel hne
      nlinarith
    have htri : |δ| ≤ |p + δ| + |p| := by
      calc |δ| = |(p + δ) - p| := by ring_nf
        _ ≤ |p + δ| + |p| := abs_sub (p + δ) p
    have hlt_abs : |p| < |p + δ| := by linarith
    nlinarith [sq_abs p, sq_abs (p + δ), abs_nonneg p, abs_nonneg (p + δ)]

/-- Open-box Voronoi sufficient condition for strict maximum-likelihood detectability on
`qamConstellation k`: if $y = a h x + h w$ with $h \ne 0$, $|\mathrm{Re}(w)| < a d_M$, and
$|\mathrm{Im}(w)| < a d_M$, then $x$ is the unique strict ML minimizer over `qamConstellation k`. -/
theorem isUniquelyMLDetected_qamConstellation_of_voronoi {k : ℕ} {scale : ℝ}
    {h y x pert : ℂ} (hh : h ≠ 0) (hx : x ∈ qamConstellation k)
    (hy : y = (scale : ℂ) * h * x + h * pert)
    (hre : |pert.re| < scale * pamHalfSpacing ((2 * k) ^ 2))
    (him : |pert.im| < scale * pamHalfSpacing ((2 * k) ^ 2)) :
    IsUniquelyMLDetected y scale h (qamConstellation k) x := by
  rw [isUniquelyMLDetected_iff]
  refine ⟨hx, fun c hc hne ↦ ?_⟩
  rcases mem_qamConstellation_iff.mp hx with ⟨ab₁, rfl⟩
  rcases mem_qamConstellation_iff.mp hc with ⟨ab₂, rfl⟩
  have hab : ab₂ ≠ ab₁ := fun hEq ↦ hne (congrArg (qamPoint k) hEq)
  have hsub₁ : y - (scale : ℂ) * h * qamPoint k ab₁ = h * pert := by
    rw [hy]
    ring
  have hsub₂ : y - (scale : ℂ) * h * qamPoint k ab₂ =
      h * (pert + (scale : ℂ) * (qamPoint k ab₁ - qamPoint k ab₂)) := by
    rw [hy]
    ring
  rw [hsub₁, hsub₂, norm_mul, norm_mul, mul_pow, mul_pow]
  have hh_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  refine mul_lt_mul_of_pos_left ?_ hh_pos
  rw [complex_norm_sq_eq, complex_norm_sq_eq]
  have u_re : (pert + (scale : ℂ) * (qamPoint k ab₁ - qamPoint k ab₂)).re =
      pert.re + scale * ((qamPoint k ab₁).re - (qamPoint k ab₂).re) := by simp
  have u_im : (pert + (scale : ℂ) * (qamPoint k ab₁ - qamPoint k ab₂)).im =
      pert.im + scale * ((qamPoint k ab₁).im - (qamPoint k ab₂).im) := by simp
  rw [u_re, u_im, qamPoint_re, qamPoint_re, qamPoint_im, qamPoint_im]
  have h1 := pam_coord_voronoi_sq hre ab₁.1 ab₂.1
  have h2 := pam_coord_voronoi_sq him ab₁.2 ab₂.2
  by_cases heq1 : ab₁.1 = ab₂.1
  · have hne2 : ab₁.2 ≠ ab₂.2 := fun heq2 ↦ hab (Prod.ext heq1 heq2).symm
    linarith [h1.1 heq1, h2.2 hne2]
  · by_cases heq2 : ab₁.2 = ab₂.2
    · linarith [h1.2 heq1, h2.1 heq2]
    · linarith [h1.2 heq1, h2.2 heq2]

/-! ### Detectable Power Allocation Constraint and Downward SIC Exact Recovery -/

/-- Algebraic equivalence between the PAM decision-boundary inequality
$\sum_{j < i} \sqrt{\alpha_j} d_{M_j,\max} < \sqrt{\alpha_i} d_{M_i}$ and the closed-form power
allocation inequality when $M_j \ge 2$ and $\alpha_j \ge 0$. -/
theorem pa_spacing_bound_iff {L : ℕ} {M : Fin L → ℕ} {α : Fin L → ℝ}
    (hM : ∀ j : Fin L, 2 ≤ M j) (hα : ∀ j : Fin L, 0 ≤ α j) (i : Fin L) :
    ∑ j ∈ Finset.Iio i, Real.sqrt (α j) * pamMaxAmplitude (M j) <
        Real.sqrt (α i) * pamHalfSpacing (M i) ↔
      ((M i : ℝ) - 1) *
        (∑ j ∈ Finset.Iio i,
          Real.sqrt (α j / ((M j : ℝ) - 1)) * (Real.sqrt (M j : ℝ) - 1)) ^ 2 < α i := by
  have hM_sub_pos : ∀ j : Fin L, 0 < (M j : ℝ) - 1 := fun j ↦ by
    have : (1 : ℝ) < (M j : ℝ) := by exact_mod_cast (show 1 < M j by have := hM j; omega)
    linarith
  have hterm : ∀ j : Fin L,
      Real.sqrt (α j) * pamMaxAmplitude (M j) =
        Real.sqrt (3 / 2) *
          (Real.sqrt (α j / ((M j : ℝ) - 1)) * (Real.sqrt (M j : ℝ) - 1)) := by
    intro j
    have hmax : pamMaxAmplitude (M j) = (Real.sqrt (M j : ℝ) - 1) * pamHalfSpacing (M j) := rfl
    have hd : pamHalfSpacing (M j) = Real.sqrt (3 / (2 * ((M j : ℝ) - 1))) := rfl
    rw [hmax, hd, ← div_div,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_div (hα j)]
    ring
  have hrhs : Real.sqrt (α i) * pamHalfSpacing (M i) =
      Real.sqrt (3 / 2) * (Real.sqrt (α i) / Real.sqrt ((M i : ℝ) - 1)) := by
    have hdi : pamHalfSpacing (M i) = Real.sqrt (3 / (2 * ((M i : ℝ) - 1))) := rfl
    rw [hdi, ← div_div, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    ring
  simp_rw [hterm, ← Finset.mul_sum, hrhs]
  set S := ∑ j ∈ Finset.Iio i,
    Real.sqrt (α j / ((M j : ℝ) - 1)) * (Real.sqrt (M j : ℝ) - 1)
  have hS_nonneg : 0 ≤ S := by
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) ?_
    have h1 : (1 : ℝ) ≤ (M j : ℝ) := by
      have := hM j
      exact_mod_cast (show 1 ≤ M j by omega)
    have hsqrt1 : 1 ≤ Real.sqrt (M j : ℝ) := by
      simpa using Real.sqrt_le_sqrt h1
    linarith
  have hc32 : 0 < Real.sqrt (3 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hroot_pos : 0 < Real.sqrt ((M i : ℝ) - 1) := Real.sqrt_pos.mpr (hM_sub_pos i)
  rw [mul_lt_mul_iff_right₀ hc32, lt_div_iff₀ hroot_pos]
  have hmul_nonneg : 0 ≤ S * Real.sqrt ((M i : ℝ) - 1) := mul_nonneg hS_nonneg hroot_pos.le
  constructor
  · intro hlt
    have hsq : (S * Real.sqrt ((M i : ℝ) - 1)) ^ 2 < Real.sqrt (α i) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (α i)]
    rw [mul_pow, Real.sq_sqrt (hM_sub_pos i).le, Real.sq_sqrt (hα i)] at hsq
    linarith
  · intro hlt
    have hsq : (S * Real.sqrt ((M i : ℝ) - 1)) ^ 2 < Real.sqrt (α i) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hM_sub_pos i).le, Real.sq_sqrt (hα i)]
      linarith
    nlinarith [Real.sqrt_nonneg (α i)]

/-- Under `ValidPowerAllocation M α` with $M_j \ge 2$ for all $j$, every user's power allocation
coefficient $\alpha_i$ is strictly positive. -/
theorem ValidPowerAllocation.pos {L : ℕ} {M : Fin L → ℕ} {α : Fin L → ℝ}
    (hM : ∀ j : Fin L, 2 ≤ M j) (hPA : ValidPowerAllocation M α) (i : Fin L) :
    0 < α i := by
  have hbound := hPA.1 i
  have hMi : (0 : ℝ) < (M i : ℝ) - 1 := by
    have : (1 : ℝ) < (M i : ℝ) := by exact_mod_cast (show 1 < M i by have := hM i; omega)
    linarith
  have hnonneg : 0 ≤ ((M i : ℝ) - 1) *
      (∑ j ∈ Finset.Iio i,
        Real.sqrt (α j / ((M j : ℝ) - 1)) * (Real.sqrt (M j : ℝ) - 1)) ^ 2 :=
    mul_nonneg hMi.le (sq_nonneg _)
  exact lt_of_le_of_lt hnonneg hbound

private lemma sic_stage_unique_and_residual {L : ℕ} {k : Fin L → ℕ}
    (hk : ∀ j : Fin L, 1 ≤ k j) {α : Fin L → ℝ}
    (hPA : ValidPowerAllocation (fun j ↦ (2 * k j) ^ 2) α)
    {P : ℝ} (hP : 0 < P) {h : ℂ} (hh : h ≠ 0) {x : Fin L → ℂ}
    (hx : ∀ j : Fin L, x j ∈ qamConstellation (k j))
    {hC : ∀ j : Fin L, (qamConstellation (k j)).Nonempty} :
    ∀ (s : ℕ) (hs : s ≤ L),
      sicResidual P α (fun j ↦ qamConstellation (k j)) hC
          (receivedSignal P (superpositionSymbol α x) h 0) h s hs =
        (Real.sqrt P : ℂ) *
          (∑ r ∈ Finset.filter (fun r : Fin L ↦ r.1 < L - s) Finset.univ,
            (Real.sqrt (α r) : ℂ) * x r) * h := by
  have hM : ∀ j : Fin L, 2 ≤ (2 * k j) ^ 2 := fun j ↦ two_le_two_mul_sq (hk j)
  have hα_pos : ∀ j : Fin L, 0 < α j := ValidPowerAllocation.pos hM hPA
  have hα_nn : ∀ j : Fin L, 0 ≤ α j := fun j ↦ (hα_pos j).le
  intro s
  induction s with
  | zero =>
    intro hs
    have hsup : superpositionSymbol α x = ∑ i : Fin L, (Real.sqrt (α i) : ℂ) * x i := rfl
    rw [sicResidual_zero, receivedSignal_apply, hsup, add_zero]
    have hfilt : Finset.filter (fun r : Fin L ↦ r.1 < L - 0) Finset.univ = Finset.univ := by
      ext r
      simp
    rw [hfilt]
  | succ s ih =>
    intro hs
    rw [sicResidual_succ]
    set j : Fin L := ⟨L - 1 - s, by omega⟩
    have ih_s := ih (by omega)
    have hsplit : Finset.filter (fun r : Fin L ↦ r.1 < L - s) Finset.univ =
        insert j (Finset.Iio j) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_Iio, Fin.ext_iff, Fin.lt_def, j]
      omega
    have hj_not_mem : j ∉ Finset.Iio j := by simp
    set pert : ℂ := (Real.sqrt P : ℂ) * ∑ r ∈ Finset.Iio j, (Real.sqrt (α r) : ℂ) * x r
    have hyPrev_split :
        sicResidual P α (fun j ↦ qamConstellation (k j)) hC
          (receivedSignal P (superpositionSymbol α x) h 0) h s (by omega) =
        (Real.sqrt (P * α j) : ℂ) * h * x j + h * pert := by
      rw [ih_s, hsplit, Finset.sum_insert hj_not_mem, Real.sqrt_mul hP.le]
      push_cast
      ring
    have hpa_j := (pa_spacing_bound_iff hM hα_nn j).mpr (hPA.1 j)
    have hsqrtP_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
    have hpert_re : |pert.re| < Real.sqrt (P * α j) * pamHalfSpacing ((2 * k j) ^ 2) := by
      have hre_eq : pert.re =
          Real.sqrt P * ∑ r ∈ Finset.Iio j, Real.sqrt (α r) * (x r).re := by
        simp [pert]
      rw [hre_eq, abs_mul, abs_of_pos hsqrtP_pos, Real.sqrt_mul hP.le, mul_assoc]
      refine mul_lt_mul_of_pos_left ?_ hsqrtP_pos
      calc |∑ r ∈ Finset.Iio j, Real.sqrt (α r) * (x r).re|
          ≤ ∑ r ∈ Finset.Iio j, |Real.sqrt (α r) * (x r).re| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ Finset.Iio j, Real.sqrt (α r) * |(x r).re| := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ ∑ r ∈ Finset.Iio j, Real.sqrt (α r) * pamMaxAmplitude ((2 * k r) ^ 2) := by
            refine Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_left (qamConstellation_max_re_im (hk r) (hx r)).1
                (Real.sqrt_nonneg _)
        _ < Real.sqrt (α j) * pamHalfSpacing ((2 * k j) ^ 2) := hpa_j
    have hpert_im : |pert.im| < Real.sqrt (P * α j) * pamHalfSpacing ((2 * k j) ^ 2) := by
      have him_eq : pert.im =
          Real.sqrt P * ∑ r ∈ Finset.Iio j, Real.sqrt (α r) * (x r).im := by
        simp [pert]
      rw [him_eq, abs_mul, abs_of_pos hsqrtP_pos, Real.sqrt_mul hP.le, mul_assoc]
      refine mul_lt_mul_of_pos_left ?_ hsqrtP_pos
      calc |∑ r ∈ Finset.Iio j, Real.sqrt (α r) * (x r).im|
          ≤ ∑ r ∈ Finset.Iio j, |Real.sqrt (α r) * (x r).im| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ Finset.Iio j, Real.sqrt (α r) * |(x r).im| := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ ∑ r ∈ Finset.Iio j, Real.sqrt (α r) * pamMaxAmplitude ((2 * k r) ^ 2) := by
            refine Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_left (qamConstellation_max_re_im (hk r) (hx r)).2
                (Real.sqrt_nonneg _)
        _ < Real.sqrt (α j) * pamHalfSpacing ((2 * k j) ^ 2) := hpa_j
    have hunique := isUniquelyMLDetected_qamConstellation_of_voronoi hh (hx j)
      hyPrev_split hpert_re hpert_im
    have hml := mlDetect_eq_of_unique (hC j) hunique
    dsimp only
    rw [hml, ih_s, hsplit, Finset.sum_insert hj_not_mem]
    have hfilt_next : Finset.Iio j =
        Finset.filter (fun r : Fin L ↦ r.1 < L - (s + 1)) Finset.univ := by
      ext r
      simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, j]
      omega
    rw [← hfilt_next]
    ring

/-- Under `ValidPowerAllocation`, at every SIC cancellation stage $s \le L$ on the noiseless
downlink received signal, the residual equals the exact superposition of the remaining $L - s$
lower-power users. -/
theorem sicResidual_eq_of_validPowerAllocation {L : ℕ} {k : Fin L → ℕ}
    (hk : ∀ j : Fin L, 1 ≤ k j) {α : Fin L → ℝ}
    (hPA : ValidPowerAllocation (fun j ↦ (2 * k j) ^ 2) α)
    {P : ℝ} (hP : 0 < P) {h : ℂ} (hh : h ≠ 0) {x : Fin L → ℂ}
    (hx : ∀ j : Fin L, x j ∈ qamConstellation (k j))
    {hC : ∀ j : Fin L, (qamConstellation (k j)).Nonempty} (s : ℕ) (hs : s ≤ L) :
    sicResidual P α (fun j ↦ qamConstellation (k j)) hC
        (receivedSignal P (superpositionSymbol α x) h 0) h s hs =
      (Real.sqrt P : ℂ) *
        (∑ r ∈ Finset.filter (fun r : Fin L ↦ r.1 < L - s) Finset.univ,
          (Real.sqrt (α r) : ℂ) * x r) * h :=
  sic_stage_unique_and_residual hk hPA hP hh hx s hs

/-- Under `ValidPowerAllocation`, $P > 0$, and $h \ne 0$, every user $i$ is strictly uniquely
ML-detected at its SIC stage from the noiseless superposition signal. -/
theorem isUniquelyMLDetected_sicStage_of_validPowerAllocation {L : ℕ} {k : Fin L → ℕ}
    (hk : ∀ j : Fin L, 1 ≤ k j) {α : Fin L → ℝ}
    (hPA : ValidPowerAllocation (fun j ↦ (2 * k j) ^ 2) α)
    {P : ℝ} (hP : 0 < P) {h : ℂ} (hh : h ≠ 0) {x : Fin L → ℂ}
    (hx : ∀ j : Fin L, x j ∈ qamConstellation (k j))
    {hC : ∀ j : Fin L, (qamConstellation (k j)).Nonempty} (i : Fin L) :
    IsUniquelyMLDetected
      (sicResidual P α (fun j ↦ qamConstellation (k j)) hC
        (receivedSignal P (superpositionSymbol α x) h 0) h (L - 1 - i.1) (by omega))
      (Real.sqrt (P * α i)) h (qamConstellation (k i)) (x i) := by
  have hM : ∀ j : Fin L, 2 ≤ (2 * k j) ^ 2 := fun j ↦ two_le_two_mul_sq (hk j)
  have hα_pos : ∀ j : Fin L, 0 < α j := ValidPowerAllocation.pos hM hPA
  have hα_nn : ∀ j : Fin L, 0 ≤ α j := fun j ↦ (hα_pos j).le
  have hres := sicResidual_eq_of_validPowerAllocation hk hPA hP hh hx (hC := hC)
    (L - 1 - i.1) (by omega)
  have hsplit : Finset.filter (fun r : Fin L ↦ r.1 < L - (L - 1 - i.1)) Finset.univ =
      insert i (Finset.Iio i) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_Iio, Fin.ext_iff, Fin.lt_def]
    omega
  have hi_not_mem : i ∉ Finset.Iio i := by simp
  set pert : ℂ := (Real.sqrt P : ℂ) * ∑ r ∈ Finset.Iio i, (Real.sqrt (α r) : ℂ) * x r
  have hyStage :
      sicResidual P α (fun j ↦ qamConstellation (k j)) hC
        (receivedSignal P (superpositionSymbol α x) h 0) h (L - 1 - i.1) (by omega) =
      (Real.sqrt (P * α i) : ℂ) * h * x i + h * pert := by
    rw [hres, hsplit, Finset.sum_insert hi_not_mem, Real.sqrt_mul hP.le]
    push_cast
    ring
  have hpa_i := (pa_spacing_bound_iff hM hα_nn i).mpr (hPA.1 i)
  have hsqrtP_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hpert_re : |pert.re| < Real.sqrt (P * α i) * pamHalfSpacing ((2 * k i) ^ 2) := by
    have hre_eq : pert.re =
        Real.sqrt P * ∑ r ∈ Finset.Iio i, Real.sqrt (α r) * (x r).re := by simp [pert]
    rw [hre_eq, abs_mul, abs_of_pos hsqrtP_pos, Real.sqrt_mul hP.le, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hsqrtP_pos
    calc |∑ r ∈ Finset.Iio i, Real.sqrt (α r) * (x r).re|
        ≤ ∑ r ∈ Finset.Iio i, |Real.sqrt (α r) * (x r).re| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ Finset.Iio i, Real.sqrt (α r) * |(x r).re| := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ r ∈ Finset.Iio i, Real.sqrt (α r) * pamMaxAmplitude ((2 * k r) ^ 2) := by
          refine Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (qamConstellation_max_re_im (hk r) (hx r)).1
              (Real.sqrt_nonneg _)
      _ < Real.sqrt (α i) * pamHalfSpacing ((2 * k i) ^ 2) := hpa_i
  have hpert_im : |pert.im| < Real.sqrt (P * α i) * pamHalfSpacing ((2 * k i) ^ 2) := by
    have him_eq : pert.im =
        Real.sqrt P * ∑ r ∈ Finset.Iio i, Real.sqrt (α r) * (x r).im := by simp [pert]
    rw [him_eq, abs_mul, abs_of_pos hsqrtP_pos, Real.sqrt_mul hP.le, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hsqrtP_pos
    calc |∑ r ∈ Finset.Iio i, Real.sqrt (α r) * (x r).im|
        ≤ ∑ r ∈ Finset.Iio i, |Real.sqrt (α r) * (x r).im| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ Finset.Iio i, Real.sqrt (α r) * |(x r).im| := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ r ∈ Finset.Iio i, Real.sqrt (α r) * pamMaxAmplitude ((2 * k r) ^ 2) := by
          refine Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (qamConstellation_max_re_im (hk r) (hx r)).2
              (Real.sqrt_nonneg _)
      _ < Real.sqrt (α i) * pamHalfSpacing ((2 * k i) ^ 2) := hpa_i
  exact isUniquelyMLDetected_qamConstellation_of_voronoi hh (hx i)
    hyStage hpert_re hpert_im

/-- Sufficiency of `ValidPowerAllocation` for exact iterative SIC decoding: when $P > 0$ and
$h \ne 0$, every user $i$ recovers its exact transmitted symbol $x_i$ from the noiseless
superposition-coded received signal. -/
theorem sicDetectedSymbol_eq_of_validPowerAllocation {L : ℕ} {k : Fin L → ℕ}
    (hk : ∀ j : Fin L, 1 ≤ k j) {α : Fin L → ℝ}
    (hPA : ValidPowerAllocation (fun j ↦ (2 * k j) ^ 2) α)
    {P : ℝ} (hP : 0 < P) {h : ℂ} (hh : h ≠ 0) {x : Fin L → ℂ}
    (hx : ∀ j : Fin L, x j ∈ qamConstellation (k j))
    {hC : ∀ j : Fin L, (qamConstellation (k j)).Nonempty} (i : Fin L) :
    sicDetectedSymbol P α (fun j ↦ qamConstellation (k j)) hC
        (receivedSignal P (superpositionSymbol α x) h 0) h i = x i := by
  exact mlDetect_eq_of_unique (hC i)
    (isUniquelyMLDetected_sicStage_of_validPowerAllocation hk hPA hP hh hx i)

/-- Boundary-crossing converse for the finite-alphabet power allocation bound: if $P > 0$,
$h \ne 0$, $\alpha_j \ge 0$ for all $j$, and the detectability inequality fails at user $i$, then
even after exact cancellation of all higher-index users $j > i$ and with zero noise, there exist
constellation symbols $x_j \in C_j$ and an erroneous symbol $c \in C_i$ ($c \ne x_i$) whose ML
metric at the noiseless post-cancellation residual is at most (and strictly less than when
$\alpha_i > 0$ and the violation is strict) that of $x_i$. -/
theorem exists_undetectable_of_not_pa_bound {L : ℕ} {k : Fin L → ℕ}
    (hk : ∀ j : Fin L, 1 ≤ k j) {α : Fin L → ℝ} (hα : ∀ j : Fin L, 0 ≤ α j)
    {P : ℝ} (hP : 0 < P) {h : ℂ} (hh : h ≠ 0) (i : Fin L)
    (hfail : α i ≤ ((((2 * k i) ^ 2 : ℕ) : ℝ) - 1) *
      (∑ j ∈ Finset.Iio i,
        Real.sqrt (α j / ((((2 * k j) ^ 2 : ℕ) : ℝ) - 1)) *
          (Real.sqrt (((2 * k j) ^ 2 : ℕ) : ℝ) - 1)) ^ 2) :
    ∃ (x : Fin L → ℂ) (c : ℂ),
      (∀ j : Fin L, x j ∈ qamConstellation (k j)) ∧
      c ∈ qamConstellation (k i) ∧
      c ≠ x i ∧
      let yRes := (Real.sqrt P : ℂ) * (∑ r ∈ Finset.Iic i, (Real.sqrt (α r) : ℂ) * x r) * h
      ‖yRes - (Real.sqrt (P * α i) : ℂ) * h * c‖ ^ 2 ≤
        ‖yRes - (Real.sqrt (P * α i) : ℂ) * h * x i‖ ^ 2 ∧
      ¬ IsUniquelyMLDetected yRes (Real.sqrt (P * α i)) h (qamConstellation (k i)) (x i) ∧
      (0 < α i ∧ α i < ((((2 * k i) ^ 2 : ℕ) : ℝ) - 1) *
        (∑ j ∈ Finset.Iio i,
          Real.sqrt (α j / ((((2 * k j) ^ 2 : ℕ) : ℝ) - 1)) *
            (Real.sqrt (((2 * k j) ^ 2 : ℕ) : ℝ) - 1)) ^ 2 →
        ‖yRes - (Real.sqrt (P * α i) : ℂ) * h * c‖ ^ 2 <
          ‖yRes - (Real.sqrt (P * α i) : ℂ) * h * x i‖ ^ 2) := by
  have hM : ∀ j : Fin L, 2 ≤ (2 * k j) ^ 2 := fun j ↦ two_le_two_mul_sq (hk j)
  have hiff := pa_spacing_bound_iff hM hα i
  have hle_spacing : Real.sqrt (α i) * pamHalfSpacing ((2 * k i) ^ 2) ≤
      ∑ j ∈ Finset.Iio i, Real.sqrt (α j) * pamMaxAmplitude ((2 * k j) ^ 2) := by
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hfail (hiff.mp hlt)
  let xi : ℂ := qamPoint (k i) (⟨k i - 1, by have := hk i; omega⟩,
    ⟨k i - 1, by have := hk i; omega⟩)
  let c : ℂ := qamPoint (k i) (⟨k i, by have := hk i; omega⟩,
    ⟨k i - 1, by have := hk i; omega⟩)
  let x : Fin L → ℂ := fun j ↦
    if j = i then xi
    else qamPoint (k j) (⟨2 * k j - 1, by have := hk j; omega⟩,
      ⟨2 * k j - 1, by have := hk j; omega⟩)
  have hx_mem : ∀ j : Fin L, x j ∈ qamConstellation (k j) := by
    intro j
    dsimp only [x]
    split_ifs with hji
    · subst hji
      exact mem_qamConstellation_iff.mpr ⟨_, rfl⟩
    · exact mem_qamConstellation_iff.mpr ⟨_, rfl⟩
  have hxi_eq : x i = xi := by simp [x]
  have hc_mem : c ∈ qamConstellation (k i) := mem_qamConstellation_iff.mpr ⟨_, rfl⟩
  have hc_ne : c ≠ x i := by
    rw [hxi_eq]
    intro heq
    have hab := qamPoint_injective (k i) heq
    have hval : k i = k i - 1 := congrArg (fun p ↦ p.1.1) hab
    have := hk i
    omega
  refine ⟨x, c, hx_mem, hc_mem, hc_ne, ?_⟩
  intro yRes
  have hIic : Finset.Iic i = insert i (Finset.Iio i) := by
    ext r
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt, eq_comm]
  have hi_not_mem : i ∉ Finset.Iio i := by simp
  set Ilow : ℂ := ∑ j ∈ Finset.Iio i, (Real.sqrt (α j) : ℂ) * x j
  have hyRes_split : yRes = (Real.sqrt P : ℂ) * h * ((Real.sqrt (α i) : ℂ) * x i + Ilow) := by
    dsimp only [yRes]
    rw [hIic, Finset.sum_insert hi_not_mem]
    ring
  have hdiff_xi : yRes - (Real.sqrt (P * α i) : ℂ) * h * x i =
      (Real.sqrt P : ℂ) * h * Ilow := by
    rw [hyRes_split, Real.sqrt_mul hP.le]
    push_cast
    ring
  have hdiff_c : yRes - (Real.sqrt (P * α i) : ℂ) * h * c =
      (Real.sqrt P : ℂ) * h * (Ilow + (Real.sqrt (α i) : ℂ) * (x i - c)) := by
    rw [hyRes_split, Real.sqrt_mul hP.le]
    push_cast
    ring
  have hxic_re : (x i - c).re = -2 * pamHalfSpacing ((2 * k i) ^ 2) := by
    rw [hxi_eq]
    simp only [xi, c, Complex.sub_re, qamPoint_re, pamGridLevel_apply]
    have hsub : ((k i - 1 : ℕ) : ℝ) = (k i : ℝ) - 1 := by
      rw [Nat.cast_sub (hk i), Nat.cast_one]
    rw [hsub]
    ring
  have hxic_im : (x i - c).im = 0 := by
    rw [hxi_eq]
    simp [xi, c]
  have hIlow_re : Ilow.re =
      ∑ j ∈ Finset.Iio i, Real.sqrt (α j) * pamMaxAmplitude ((2 * k j) ^ 2) := by
    simp only [Ilow, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne_ji : j ≠ i := (Finset.mem_Iio.mp hj).ne
    simp only [x, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ji), qamPoint_re, pamGridLevel_apply,
      pamMaxAmplitude_two_mul_sq]
    have hsub : ((2 * k j - 1 : ℕ) : ℝ) = 2 * (k j : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * k j := by have := hk j; omega
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hsub]
    ring
  set A : ℝ := Real.sqrt (α i) * pamHalfSpacing ((2 * k i) ^ 2)
  set Smax : ℝ := ∑ j ∈ Finset.Iio i, Real.sqrt (α j) * pamMaxAmplitude ((2 * k j) ^ 2)
  have hPh_pos : 0 < ‖(Real.sqrt P : ℂ) * h‖ ^ 2 := by
    have hsqrtP_ne : (Real.sqrt P : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne'
    exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hsqrtP_ne hh))
  have hnorm_xi : ‖yRes - (Real.sqrt (P * α i) : ℂ) * h * x i‖ ^ 2 =
      ‖(Real.sqrt P : ℂ) * h‖ ^ 2 * (Smax ^ 2 + Ilow.im ^ 2) := by
    rw [hdiff_xi, norm_mul, mul_pow, complex_norm_sq_eq Ilow, hIlow_re]
  have hnorm_c : ‖yRes - (Real.sqrt (P * α i) : ℂ) * h * c‖ ^ 2 =
      ‖(Real.sqrt P : ℂ) * h‖ ^ 2 * ((Smax - 2 * A) ^ 2 + Ilow.im ^ 2) := by
    rw [hdiff_c, norm_mul, mul_pow, complex_norm_sq_eq (Ilow + (Real.sqrt (α i) : ℂ) * (x i - c))]
    have hre : (Ilow + (Real.sqrt (α i) : ℂ) * (x i - c)).re = Smax - 2 * A := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hIlow_re, hxic_re, A, Smax]
      ring
    have him : (Ilow + (Real.sqrt (α i) : ℂ) * (x i - c)).im = Ilow.im := by
      simp [hxic_im]
    rw [hre, him]
  have hA_nonneg : 0 ≤ A :=
    mul_nonneg (Real.sqrt_nonneg _) (pamHalfSpacing_pos (hM i)).le
  have hle_norm : ‖yRes - (Real.sqrt (P * α i) : ℂ) * h * c‖ ^ 2 ≤
      ‖yRes - (Real.sqrt (P * α i) : ℂ) * h * x i‖ ^ 2 := by
    rw [hnorm_c, hnorm_xi]
    refine mul_le_mul_of_nonneg_left ?_ hPh_pos.le
    have hsq_diff : (Smax - 2 * A) ^ 2 - Smax ^ 2 = 4 * A * (A - Smax) := by ring
    nlinarith [hle_spacing]
  refine ⟨hle_norm, ?_, ?_⟩
  · rw [isUniquelyMLDetected_iff]
    intro hu
    exact not_lt_of_ge hle_norm (hu.2 c hc_mem hc_ne)
  · rintro ⟨hαi_pos, hstrict⟩
    have hlt_spacing : A < Smax := by
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hgt | heq
      · exact not_lt_of_ge (hiff.mp hgt).le hstrict
      · have h_eq_rhs : α i = ((((2 * k i) ^ 2 : ℕ) : ℝ) - 1) *
            (∑ j ∈ Finset.Iio i,
              Real.sqrt (α j / ((((2 * k j) ^ 2 : ℕ) : ℝ) - 1)) *
                (Real.sqrt (((2 * k j) ^ 2 : ℕ) : ℝ) - 1)) ^ 2 := by
          have hterm : ∀ j : Fin L,
              Real.sqrt (α j) * pamMaxAmplitude ((2 * k j) ^ 2) =
                Real.sqrt (3 / 2) *
                  (Real.sqrt (α j / ((((2 * k j) ^ 2 : ℕ) : ℝ) - 1)) *
                    (Real.sqrt (((2 * k j) ^ 2 : ℕ) : ℝ) - 1)) := by
            intro j
            have hmax : pamMaxAmplitude ((2 * k j) ^ 2) =
                (Real.sqrt (((2 * k j) ^ 2 : ℕ) : ℝ) - 1) *
                  pamHalfSpacing ((2 * k j) ^ 2) := rfl
            have hd : pamHalfSpacing ((2 * k j) ^ 2) =
                Real.sqrt (3 / (2 * ((((2 * k j) ^ 2 : ℕ) : ℝ) - 1))) := rfl
            rw [hmax, hd, ← div_div,
              Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_div (hα j)]
            ring
          have hlhs : A = Real.sqrt (3 / 2) *
              (Real.sqrt (α i) / Real.sqrt ((((2 * k i) ^ 2 : ℕ) : ℝ) - 1)) := by
            have hdi : pamHalfSpacing ((2 * k i) ^ 2) =
                Real.sqrt (3 / (2 * ((((2 * k i) ^ 2 : ℕ) : ℝ) - 1))) := rfl
            dsimp only [A]
            rw [hdi, ← div_div, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3 / 2)]
            ring
          have hS_eq : Smax = Real.sqrt (3 / 2) *
              ∑ j ∈ Finset.Iio i,
                Real.sqrt (α j / ((((2 * k j) ^ 2 : ℕ) : ℝ) - 1)) *
                  (Real.sqrt (((2 * k j) ^ 2 : ℕ) : ℝ) - 1) := by
            dsimp only [Smax]
            simp_rw [hterm, ← Finset.mul_sum]
          have hc32 : (Real.sqrt (3 / 2 : ℝ)) ≠ 0 :=
            (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hMi_pos : 0 < ((((2 * k i) ^ 2 : ℕ) : ℝ) - 1) := by
            have : (1 : ℝ) < (((2 * k i) ^ 2 : ℕ) : ℝ) := by
              exact_mod_cast (show 1 < (2 * k i) ^ 2 by have := hM i; omega)
            linarith
          have hdiv_eq : Real.sqrt (α i) / Real.sqrt ((((2 * k i) ^ 2 : ℕ) : ℝ) - 1) =
              ∑ j ∈ Finset.Iio i,
                Real.sqrt (α j / ((((2 * k j) ^ 2 : ℕ) : ℝ) - 1)) *
                  (Real.sqrt (((2 * k j) ^ 2 : ℕ) : ℝ) - 1) := by
            apply mul_left_cancel₀ hc32
            rw [← hlhs, ← hS_eq, heq]
          have hmul_eq : Real.sqrt (α i) =
              Real.sqrt ((((2 * k i) ^ 2 : ℕ) : ℝ) - 1) *
                ∑ j ∈ Finset.Iio i,
                  Real.sqrt (α j / ((((2 * k j) ^ 2 : ℕ) : ℝ) - 1)) *
                    (Real.sqrt (((2 * k j) ^ 2 : ℕ) : ℝ) - 1) := by
            rw [← hdiv_eq]
            field_simp [(Real.sqrt_pos.mpr hMi_pos).ne']
          have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hmul_eq
          rw [Real.sq_sqrt (hα i), mul_pow, Real.sq_sqrt hMi_pos.le] at hsq
          exact hsq
        exact lt_irrefl _ (h_eq_rhs ▸ hstrict)
    have hA_pos : 0 < A := mul_pos (Real.sqrt_pos.mpr hαi_pos) (pamHalfSpacing_pos (hM i))
    rw [hnorm_c, hnorm_xi]
    refine mul_lt_mul_of_pos_left ?_ hPh_pos
    have hsq_diff : (Smax - 2 * A) ^ 2 - Smax ^ 2 = 4 * A * (A - Smax) := by ring
    nlinarith

/-! ### Three-Device $4$-QAM Specialization and Power Allocation Benchmarks -/

/-- For $L = 3$ devices with uniform $4$-QAM modulation $M = (4, 4, 4)$, `ValidPowerAllocation`
simplifies unconditionally to $\alpha_0 > 0$, $\sqrt{\alpha_0 / 2} < \sqrt{\alpha_1 / 2}$,
$\sqrt{\alpha_0 / 2} + \sqrt{\alpha_1 / 2} < \sqrt{\alpha_2 / 2}$, and
$\alpha_0 + \alpha_1 + \alpha_2 = 1$. -/
theorem validPowerAllocation_three_qpsk_iff (α : Fin 3 → ℝ) :
    ValidPowerAllocation ![4, 4, 4] α ↔
      0 < α 0 ∧
      Real.sqrt (α 0 / 2) < Real.sqrt (α 1 / 2) ∧
      Real.sqrt (α 0 / 2) + Real.sqrt (α 1 / 2) < Real.sqrt (α 2 / 2) ∧
      α 0 + α 1 + α 2 = 1 := by
  have hM : ∀ j : Fin 3, 2 ≤ (![4, 4, 4] : Fin 3 → ℕ) j := by
    intro j
    fin_cases j <;> decide
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd4 : pamHalfSpacing 4 = 1 / Real.sqrt 2 := by
    have hd : pamHalfSpacing 4 = Real.sqrt (3 / (2 * ((4 : ℕ) - 1))) := rfl
    rw [hd]
    have h4 : (3 : ℝ) / (2 * ((4 : ℕ) - 1)) = 2⁻¹ := by norm_num
    rw [h4, Real.sqrt_inv, one_div]
  have hmax4 : pamMaxAmplitude 4 = 1 / Real.sqrt 2 := by
    have hmax : pamMaxAmplitude 4 = (Real.sqrt ((4 : ℕ) : ℝ) - 1) * pamHalfSpacing 4 := rfl
    rw [hmax, Nat.cast_ofNat, hsqrt4, hd4]
    ring
  have hdiv_sqrt2 : ∀ x : ℝ, 0 ≤ x → Real.sqrt x * (1 / Real.sqrt 2) = Real.sqrt (x / 2) := by
    intro x hx
    rw [Real.sqrt_div hx]
    ring
  have hvec2 : (![4, 4, 4] : Fin 3 → ℕ) 2 = 4 := rfl
  constructor
  · intro hPA
    have hpos : ∀ j : Fin 3, 0 < α j := ValidPowerAllocation.pos hM hPA
    have hnn : ∀ j : Fin 3, 0 ≤ α j := fun j ↦ (hpos j).le
    have h1 := (pa_spacing_bound_iff hM hnn 1).mpr (hPA.1 1)
    have h2 := (pa_spacing_bound_iff hM hnn 2).mpr (hPA.1 2)
    have hIio1 : Finset.Iio (1 : Fin 3) = {0} := by decide
    have hIio2 : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
    rw [hIio1, Finset.sum_singleton] at h1
    rw [hIio2, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at h2
    rw [hvec2] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd4, hmax4] at h1 h2
    rw [hdiv_sqrt2 _ (hnn 0), hdiv_sqrt2 _ (hnn 1)] at h1
    rw [hdiv_sqrt2 _ (hnn 0), hdiv_sqrt2 _ (hnn 1), hdiv_sqrt2 _ (hnn 2)] at h2
    have hsum := hPA.2.2
    rw [Fin.sum_univ_three] at hsum
    exact ⟨hpos 0, h1, h2, by linarith⟩
  · rintro ⟨h0, h1, h2, hsum⟩
    have hs0_pos : 0 < Real.sqrt (α 0 / 2) := Real.sqrt_pos.mpr (by linarith)
    have h1_pos : 0 < α 1 := by
      by_contra hle
      push Not at hle
      have : Real.sqrt (α 1 / 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
      linarith
    have h2_pos : 0 < α 2 := by
      by_contra hle
      push Not at hle
      have : Real.sqrt (α 2 / 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
      have hs1_nn : 0 ≤ Real.sqrt (α 1 / 2) := Real.sqrt_nonneg _
      linarith
    have hnn : ∀ j : Fin 3, 0 ≤ α j := fun j ↦ by
      fin_cases j
      · exact h0.le
      · exact h1_pos.le
      · exact h2_pos.le
    refine ⟨?_, fun _ ↦ h0, ?_⟩
    · have hpa_step : ∀ i : Fin 3,
          ∑ j ∈ Finset.Iio i, Real.sqrt (α j) * pamMaxAmplitude (![4, 4, 4] j) <
            Real.sqrt (α i) * pamHalfSpacing (![4, 4, 4] i) := fun i ↦ by
        fin_cases i
        · change ∑ j ∈ Finset.Iio (0 : Fin 3), Real.sqrt (α j) * pamMaxAmplitude (![4, 4, 4] j) <
            Real.sqrt (α 0) * pamHalfSpacing (![4, 4, 4] 0)
          have hIio0 : Finset.Iio (0 : Fin 3) = ∅ := by decide
          rw [hIio0, Finset.sum_empty]
          exact mul_pos (Real.sqrt_pos.mpr h0) (pamHalfSpacing_pos (by decide))
        · change ∑ j ∈ Finset.Iio (1 : Fin 3), Real.sqrt (α j) * pamMaxAmplitude (![4, 4, 4] j) <
            Real.sqrt (α 1) * pamHalfSpacing (![4, 4, 4] 1)
          have hIio1 : Finset.Iio (1 : Fin 3) = {0} := by decide
          rw [hIio1, Finset.sum_singleton]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd4, hmax4]
          rw [hdiv_sqrt2 _ (hnn 0), hdiv_sqrt2 _ (hnn 1)]
          exact h1
        · change ∑ j ∈ Finset.Iio (2 : Fin 3), Real.sqrt (α j) * pamMaxAmplitude (![4, 4, 4] j) <
            Real.sqrt (α 2) * pamHalfSpacing (![4, 4, 4] 2)
          have hIio2 : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
          rw [hIio2, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hvec2]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd4, hmax4]
          rw [hdiv_sqrt2 _ (hnn 0), hdiv_sqrt2 _ (hnn 1), hdiv_sqrt2 _ (hnn 2)]
          exact h2
      intro i
      exact (pa_spacing_bound_iff hM hnn i).mp (hpa_step i)
    · rw [Fin.sum_univ_three]
      linarith

/-- Intended-domain inhabitation check: the proposed three-device $4$-QAM power allocation
$(0.0261, 0.1948, 0.7791)$ satisfies `ValidPowerAllocation ![4, 4, 4]`. -/
theorem validPowerAllocation_three_qpsk_proposed :
    ValidPowerAllocation ![4, 4, 4] ![261 / 10000, 1948 / 10000, 7791 / 10000] := by
  rw [validPowerAllocation_three_qpsk_iff]
  change 0 < (261 / 10000 : ℝ) ∧
    Real.sqrt (261 / 10000 / 2) < Real.sqrt (1948 / 10000 / 2) ∧
    Real.sqrt (261 / 10000 / 2) + Real.sqrt (1948 / 10000 / 2) <
      Real.sqrt (7791 / 10000 / 2) ∧
    (261 / 10000 : ℝ) + 1948 / 10000 + 7791 / 10000 = 1
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have h0 : Real.sqrt (261 / 10000 / 2 : ℝ) < 17 / Real.sqrt 20000 := by
      rw [show (261 / 10000 / 2 : ℝ) = 261 / 20000 by norm_num,
        Real.sqrt_div (by norm_num)]
      refine div_lt_div_of_pos_right ?_ (Real.sqrt_pos.mpr (by norm_num))
      rw [show (17 : ℝ) = Real.sqrt (17 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1 : Real.sqrt (1948 / 10000 / 2 : ℝ) < 45 / Real.sqrt 20000 := by
      rw [show (1948 / 10000 / 2 : ℝ) = 1948 / 20000 by norm_num,
        Real.sqrt_div (by norm_num)]
      refine div_lt_div_of_pos_right ?_ (Real.sqrt_pos.mpr (by norm_num))
      rw [show (45 : ℝ) = Real.sqrt (45 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : 62 / Real.sqrt 20000 < Real.sqrt (7791 / 10000 / 2 : ℝ) := by
      rw [show (7791 / 10000 / 2 : ℝ) = 7791 / 20000 by norm_num,
        Real.sqrt_div (by norm_num)]
      refine div_lt_div_of_pos_right ?_ (Real.sqrt_pos.mpr (by norm_num))
      rw [show (62 : ℝ) = Real.sqrt (62 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsum62 : (17 : ℝ) / Real.sqrt 20000 + 45 / Real.sqrt 20000 = 62 / Real.sqrt 20000 := by
      ring
    linarith

/-- Negative benchmark check: the Shannon-based three-device power allocation $(1/6, 1/3, 1/2)$
violates `ValidPowerAllocation ![4, 4, 4]`. -/
theorem not_validPowerAllocation_three_qpsk_benchmark :
    ¬ ValidPowerAllocation ![4, 4, 4] ![1 / 6, 1 / 3, 1 / 2] := by
  rw [validPowerAllocation_three_qpsk_iff]
  rintro ⟨_, _, h2, _⟩
  change Real.sqrt (1 / 6 / 2 : ℝ) + Real.sqrt (1 / 3 / 2 : ℝ) < Real.sqrt (1 / 2 / 2 : ℝ) at h2
  have h0 : (1 / 4 : ℝ) < Real.sqrt (1 / 6 / 2 : ℝ) :=
    calc (1 / 4 : ℝ) = Real.sqrt ((1 / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (1 / 6 / 2 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : (1 / 3 : ℝ) < Real.sqrt (1 / 3 / 2 : ℝ) :=
    calc (1 / 3 : ℝ) = Real.sqrt ((1 / 3) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (1 / 3 / 2 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_half : Real.sqrt (1 / 2 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 2 / 2 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-! ### Exponential Power Decay in Conventional NOMA vs Unconstrained BIMA -/

private lemma mul_sum_range_pow (r : ℝ) (n : ℕ) :
    (r - 1) * ∑ t ∈ Finset.range n, r ^ t = r ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    linear_combination ih

private lemma two_le_sqrt_of_four_le {M : ℕ} (hM : 4 ≤ M) : (2 : ℝ) ≤ Real.sqrt (M : ℝ) := by
  have h4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hsq4 : Real.sqrt (4 : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt h4
  have h2 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma uniform_pa_sqrt_step {L M : ℕ} (hM : 4 ≤ M) {α : Fin L → ℝ}
    (hPA : ValidPowerAllocation (fun _ ↦ M) α) (i : Fin L) :
    (Real.sqrt (M : ℝ) - 1) * (∑ j ∈ Finset.Iio i, Real.sqrt (α j)) < Real.sqrt (α i) := by
  have hM2 : ∀ _ : Fin L, 2 ≤ M := fun _ ↦ by omega
  have hα_pos : ∀ j : Fin L, 0 < α j := ValidPowerAllocation.pos hM2 hPA
  have hM1_pos : 0 < (M : ℝ) - 1 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
    linarith
  have hbound := hPA.1 i
  have hrew : (∑ j ∈ Finset.Iio i,
      Real.sqrt (α j / ((M : ℝ) - 1)) * (Real.sqrt (M : ℝ) - 1)) =
      ((Real.sqrt (M : ℝ) - 1) / Real.sqrt ((M : ℝ) - 1)) *
        ∑ j ∈ Finset.Iio i, Real.sqrt (α j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.sqrt_div (hα_pos j).le]
    ring
  rw [hrew, mul_pow, div_pow, Real.sq_sqrt hM1_pos.le] at hbound
  have hcancel : ((M : ℝ) - 1) *
      (((Real.sqrt (M : ℝ) - 1) ^ 2 / ((M : ℝ) - 1)) *
        (∑ j ∈ Finset.Iio i, Real.sqrt (α j)) ^ 2) =
      ((Real.sqrt (M : ℝ) - 1) * ∑ j ∈ Finset.Iio i, Real.sqrt (α j)) ^ 2 := by
    rw [mul_pow]
    field_simp [hM1_pos.ne']
  rw [hcancel, ← Real.sq_sqrt (hα_pos i).le] at hbound
  have hsqrtM_ge2 := two_le_sqrt_of_four_le hM
  have h_lhs_nn : 0 ≤ (Real.sqrt (M : ℝ) - 1) * ∑ j ∈ Finset.Iio i, Real.sqrt (α j) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  nlinarith [Real.sqrt_nonneg (α i)]

private lemma uniform_pa_sqrt_gt_geom {L M : ℕ} (hM : 4 ≤ M) {α : Fin L → ℝ}
    (hPA : ValidPowerAllocation (fun _ ↦ M) α) :
    ∀ (m : ℕ) (hm : m < L), 1 ≤ m →
      (Real.sqrt (M : ℝ) - 1) * Real.sqrt (M : ℝ) ^ (m - 1) *
        Real.sqrt (α ⟨0, by omega⟩) < Real.sqrt (α ⟨m, hm⟩) := by
  have hsqrtM_ge2 := two_le_sqrt_of_four_le hM
  have hr1_pos : 0 < Real.sqrt (M : ℝ) - 1 := by linarith
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hm1
    rcases m with _ | m'
    · omega
    · simp only [Nat.add_sub_cancel]
      have hstep := uniform_pa_sqrt_step hM hPA ⟨m' + 1, hm⟩
      have hbij : ∑ j ∈ Finset.Iio (⟨m' + 1, hm⟩ : Fin L), Real.sqrt (α j) =
          ∑ k : Fin (m' + 1), Real.sqrt (α ⟨k.1, lt_trans k.2 hm⟩) := by
        refine (Finset.sum_bij (fun (k : Fin (m' + 1)) _ ↦ (⟨k.1, lt_trans k.2 hm⟩ : Fin L))
          ?_ ?_ ?_ ?_).symm
        · intro k _
          rw [Finset.mem_Iio, Fin.lt_def]
          exact k.2
        · intro k₁ _ k₂ _ heq
          exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) heq)
        · intro j hj
          exact ⟨⟨j.1, Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩, Finset.mem_univ _, rfl⟩
        · intro k _
          rfl
      rw [hbij, Fin.sum_univ_succ] at hstep
      have hsum_ge : (∑ t : Fin m',
          (Real.sqrt (M : ℝ) - 1) * Real.sqrt (M : ℝ) ^ t.1 * Real.sqrt (α ⟨0, by omega⟩)) ≤
          ∑ t : Fin m', Real.sqrt (α ⟨t.succ.1, lt_trans t.succ.2 hm⟩) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have htm : t.1 + 1 < m' + 1 := Nat.add_lt_add_right t.2 1
        have htL : t.1 + 1 < L := lt_trans htm hm
        exact (ih (t.1 + 1) htm htL (by omega)).le
      have htele : Real.sqrt (α ⟨0, by omega⟩) +
          (∑ t : Fin m',
            (Real.sqrt (M : ℝ) - 1) * Real.sqrt (M : ℝ) ^ t.1 * Real.sqrt (α ⟨0, by omega⟩)) =
          Real.sqrt (M : ℝ) ^ m' * Real.sqrt (α ⟨0, by omega⟩) := by
        have hpull : (∑ t : Fin m',
            (Real.sqrt (M : ℝ) - 1) * Real.sqrt (M : ℝ) ^ t.1 * Real.sqrt (α ⟨0, by omega⟩)) =
            ((Real.sqrt (M : ℝ) - 1) * ∑ t ∈ Finset.range m', Real.sqrt (M : ℝ) ^ t) *
              Real.sqrt (α ⟨0, by omega⟩) := by
          rw [← Fin.sum_univ_eq_sum_range (fun t ↦ Real.sqrt (M : ℝ) ^ t) m',
            Finset.mul_sum, Finset.sum_mul]
        rw [hpull, mul_sum_range_pow]
        ring
      calc (Real.sqrt (M : ℝ) - 1) * Real.sqrt (M : ℝ) ^ m' *
            Real.sqrt (α ⟨0, by omega⟩)
          = (Real.sqrt (M : ℝ) - 1) *
              (Real.sqrt (α ⟨0, by omega⟩) +
                ∑ t : Fin m',
                  (Real.sqrt (M : ℝ) - 1) * Real.sqrt (M : ℝ) ^ t.1 *
                    Real.sqrt (α ⟨0, by omega⟩)) := by
              rw [htele]
              ring
        _ ≤ (Real.sqrt (M : ℝ) - 1) *
              (Real.sqrt (α ⟨0, by omega⟩) +
                ∑ t : Fin m', Real.sqrt (α ⟨t.succ.1, lt_trans t.succ.2 hm⟩)) :=
              mul_le_mul_of_nonneg_left (by linarith) hr1_pos.le
        _ < Real.sqrt (α ⟨m' + 1, hm⟩) := hstep

/-- Under `ValidPowerAllocation` with uniform modulation order $M \ge 4$, every user $i$ with
$i \ge 1$ requires strictly more than $(\sqrt{M} - 1)^2 M^{i - 1} \alpha_0$ transmit power. -/
theorem validPowerAllocation_uniform_gt_geom {L M : ℕ} (hM : 4 ≤ M) {α : Fin L → ℝ}
    (hPA : ValidPowerAllocation (fun _ ↦ M) α) (i : Fin L) (hi : 1 ≤ i.1) :
    (Real.sqrt (M : ℝ) - 1) ^ 2 * (M : ℝ) ^ (i.1 - 1) * α ⟨0, by omega⟩ < α i := by
  have hsqrt := uniform_pa_sqrt_gt_geom hM hPA i.1 i.2 hi
  have hα0_nn : 0 ≤ α ⟨0, by omega⟩ :=
    (ValidPowerAllocation.pos (fun _ ↦ by omega) hPA ⟨0, by omega⟩).le
  have hαi_nn : 0 ≤ α i :=
    (ValidPowerAllocation.pos (fun _ ↦ by omega) hPA i).le
  have hsqrtM_ge2 := two_le_sqrt_of_four_le hM
  have h_lhs_nn : 0 ≤ (Real.sqrt (M : ℝ) - 1) * Real.sqrt (M : ℝ) ^ (i.1 - 1) *
      Real.sqrt (α ⟨0, by omega⟩) := by
    refine mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      (Real.sqrt_nonneg _)
  have hsq : ((Real.sqrt (M : ℝ) - 1) * Real.sqrt (M : ℝ) ^ (i.1 - 1) *
      Real.sqrt (α ⟨0, by omega⟩)) ^ 2 < Real.sqrt (α i) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (α i)]
  rw [Real.sq_sqrt hαi_nn, mul_pow, mul_pow, Real.sq_sqrt hα0_nn, ← pow_mul,
    mul_comm (i.1 - 1) 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg M)] at hsq
  exact hsq

private lemma uniform_geom_tail_identity {M : ℕ} (hM : 4 ≤ M) (n : ℕ) :
    (Real.sqrt (M : ℝ) - 1) ^ 2 * (∑ t ∈ Finset.range n, (M : ℝ) ^ t) =
      (Real.sqrt (M : ℝ) - 1) / (Real.sqrt (M : ℝ) + 1) * ((M : ℝ) ^ n - 1) := by
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) + 1 := by positivity
  have hM1 : (M : ℝ) - 1 = (Real.sqrt (M : ℝ) - 1) * (Real.sqrt (M : ℝ) + 1) := by
    have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
    nlinarith
  have hM1_ne : (M : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hr1_ne : Real.sqrt (M : ℝ) - 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hM1
    exact hM1_ne hM1
  have hsum := mul_sum_range_pow (M : ℝ) n
  have hsum_eq : ∑ t ∈ Finset.range n, (M : ℝ) ^ t = ((M : ℝ) ^ n - 1) / ((M : ℝ) - 1) := by
    rw [eq_div_iff hM1_ne, mul_comm]
    exact hsum
  rw [hsum_eq, hM1]
  field_simp [hsqrtM_pos.ne', hr1_ne]

/-- Under `ValidPowerAllocation` with uniform modulation order $M \ge 4$ across $L \ge 1$ users,
the weakest-power user satisfies
$\alpha_0 (1 + \frac{\sqrt{M} - 1}{\sqrt{M} + 1} (M^{L - 1} - 1)) \le 1$. -/
theorem validPowerAllocation_uniform_first_mul_le_one {L M : ℕ} (hL : 1 ≤ L) (hM : 4 ≤ M)
    {α : Fin L → ℝ} (hPA : ValidPowerAllocation (fun _ ↦ M) α) :
    α ⟨0, by omega⟩ *
      (1 + (Real.sqrt (M : ℝ) - 1) / (Real.sqrt (M : ℝ) + 1) * ((M : ℝ) ^ (L - 1) - 1)) ≤ 1 := by
  rcases L with _ | L'
  · omega
  · have hsum_one := hPA.2.2
    rw [Fin.sum_univ_succ] at hsum_one
    have htail : (∑ j : Fin L',
        (Real.sqrt (M : ℝ) - 1) ^ 2 * (M : ℝ) ^ j.1 * α 0) ≤
        ∑ j : Fin L', α j.succ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa using (validPowerAllocation_uniform_gt_geom hM hPA j.succ (by simp)).le
    have hsum_fin : (∑ j : Fin L', (M : ℝ) ^ j.1) = ∑ t ∈ Finset.range L', (M : ℝ) ^ t :=
      Fin.sum_univ_eq_sum_range (fun t ↦ (M : ℝ) ^ t) L'
    have hpull : (∑ j : Fin L',
        (Real.sqrt (M : ℝ) - 1) ^ 2 * (M : ℝ) ^ j.1 * α 0) =
        α 0 * ((Real.sqrt (M : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range L', (M : ℝ) ^ t) := by
      rw [← hsum_fin, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, uniform_geom_tail_identity hM L'] at htail
    simp only [Nat.add_sub_cancel]
    change α 0 * _ ≤ 1
    linarith

/-- For $L \ge 2$ users with uniform modulation order $M \ge 4$, the geometric sum bound
$\alpha_0 (1 + \frac{\sqrt{M} - 1}{\sqrt{M} + 1} (M^{L - 1} - 1)) < 1$ holds strictly. -/
theorem validPowerAllocation_uniform_first_mul_lt_one {L M : ℕ} (hL : 2 ≤ L) (hM : 4 ≤ M)
    {α : Fin L → ℝ} (hPA : ValidPowerAllocation (fun _ ↦ M) α) :
    α ⟨0, by omega⟩ *
      (1 + (Real.sqrt (M : ℝ) - 1) / (Real.sqrt (M : ℝ) + 1) * ((M : ℝ) ^ (L - 1) - 1)) < 1 := by
  rcases L with _ | L'
  · omega
  · have hL'_pos : 0 < L' := by omega
    have : Nonempty (Fin L') := Fin.pos_iff_nonempty.mp hL'_pos
    have hsum_one := hPA.2.2
    rw [Fin.sum_univ_succ] at hsum_one
    have htail : (∑ j : Fin L',
        (Real.sqrt (M : ℝ) - 1) ^ 2 * (M : ℝ) ^ j.1 * α 0) <
        ∑ j : Fin L', α j.succ := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
      simpa using validPowerAllocation_uniform_gt_geom hM hPA j.succ (by simp)
    have hsum_fin : (∑ j : Fin L', (M : ℝ) ^ j.1) = ∑ t ∈ Finset.range L', (M : ℝ) ^ t :=
      Fin.sum_univ_eq_sum_range (fun t ↦ (M : ℝ) ^ t) L'
    have hpull : (∑ j : Fin L',
        (Real.sqrt (M : ℝ) - 1) ^ 2 * (M : ℝ) ^ j.1 * α 0) =
        α 0 * ((Real.sqrt (M : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range L', (M : ℝ) ^ t) := by
      rw [← hsum_fin, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, uniform_geom_tail_identity hM L'] at htail
    simp only [Nat.add_sub_cancel]
    change α 0 * _ < 1
    linarith

/-- Exponential upper bound $\alpha_0 < \frac{M - 1}{(\sqrt{M} - 1) M^{L - 1}}$ on the weakest-power
device's allocation in uniform-$M$ conventional NOMA ($L \ge 1$, $M \ge 4$). -/
theorem validPowerAllocation_uniform_first_lt_exp_decay {L M : ℕ} (hL : 1 ≤ L) (hM : 4 ≤ M)
    {α : Fin L → ℝ} (hPA : ValidPowerAllocation (fun _ ↦ M) α) :
    α ⟨0, by omega⟩ < ((M : ℝ) - 1) / ((Real.sqrt (M : ℝ) - 1) * (M : ℝ) ^ (L - 1)) := by
  have hle := validPowerAllocation_uniform_first_mul_le_one hL hM hPA
  have hα0_pos : 0 < α ⟨0, by omega⟩ :=
    ValidPowerAllocation.pos (fun _ ↦ by omega) hPA ⟨0, by omega⟩
  have hsqrtM_ge2 := two_le_sqrt_of_four_le hM
  have hr_plus_pos : 0 < Real.sqrt (M : ℝ) + 1 := by linarith
  have hr_minus_pos : 0 < Real.sqrt (M : ℝ) - 1 := by linarith
  have hM_pos : 0 < (M : ℝ) := by
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hden_pos : 0 < (Real.sqrt (M : ℝ) - 1) * (M : ℝ) ^ (L - 1) :=
    mul_pos hr_minus_pos (pow_pos hM_pos _)
  have hcomb : 1 + (Real.sqrt (M : ℝ) - 1) / (Real.sqrt (M : ℝ) + 1) * ((M : ℝ) ^ (L - 1) - 1) =
      (2 + (Real.sqrt (M : ℝ) - 1) * (M : ℝ) ^ (L - 1)) / (Real.sqrt (M : ℝ) + 1) := by
    field_simp [hr_plus_pos.ne']
    ring
  rw [hcomb, mul_div_assoc', div_le_one hr_plus_pos] at hle
  have hM1_eq : (M : ℝ) - 1 = (Real.sqrt (M : ℝ) - 1) * (Real.sqrt (M : ℝ) + 1) := by
    have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
    nlinarith
  rw [lt_div_iff₀ hden_pos]
  have hr_plus_le_M1 : Real.sqrt (M : ℝ) + 1 ≤ (M : ℝ) - 1 := by
    rw [hM1_eq]
    nlinarith
  nlinarith

/-- For any sequence of valid uniform-$M$ ($M \ge 4$) power allocations across $L + 1$ devices,
the first device's power share $\alpha_L(0)$ converges to $0$ as $L \to \infty$. -/
theorem tendsto_validPowerAllocation_uniform_first_zero {M : ℕ} (hM : 4 ≤ M)
    {α : ∀ L : ℕ, Fin (L + 1) → ℝ}
    (hPA : ∀ L : ℕ, ValidPowerAllocation (fun _ ↦ M) (α L)) :
    Tendsto (fun L : ℕ ↦ α L 0) atTop (nhds 0) := by
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hr_minus_pos : 0 < Real.sqrt (M : ℝ) - 1 := by
    have := two_le_sqrt_of_four_le hM
    linarith
  have hinv_lt1 : (1 : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr hM_gt1
  have hinv_nn : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
  have hgeom : Tendsto (fun L : ℕ ↦ ((1 : ℝ) / (M : ℝ)) ^ L) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt1
  have hupper : Tendsto
      (fun L : ℕ ↦ ((M : ℝ) - 1) / ((Real.sqrt (M : ℝ) - 1) * (M : ℝ) ^ L))
      atTop (nhds 0) := by
    have hrew : (fun L : ℕ ↦ ((M : ℝ) - 1) / ((Real.sqrt (M : ℝ) - 1) * (M : ℝ) ^ L)) =
        fun L : ℕ ↦ (((M : ℝ) - 1) / (Real.sqrt (M : ℝ) - 1)) * ((1 : ℝ) / (M : ℝ)) ^ L := by
      ext L
      rw [one_div_pow, div_mul_eq_div_div, div_eq_mul_inv, one_div]
    rw [hrew, show (0 : ℝ) = (((M : ℝ) - 1) / (Real.sqrt (M : ℝ) - 1)) * 0 by ring]
    exact tendsto_const_nhds.mul hgeom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun L ↦ ?_)
    (fun L ↦ ?_)
  · exact (ValidPowerAllocation.pos (fun _ ↦ by omega) (hPA L) 0).le
  · simpa using
      (validPowerAllocation_uniform_first_lt_exp_decay (L := L + 1) (by omega) hM (hPA L)).le

/-- Unconstrained single-stage noiseless ML recovery in BIMA: for any square $(2k)^2$-QAM
constellation ($k \ge 1$), transmit power $P > 0$, and nonzero channel gain $h \ne 0$, every
aggregate constellation symbol $x_{bw}$ is strictly uniquely ML-detected and recovered by
`mlDetect` with zero power-allocation constraints. -/
theorem bima_noiseless_mlDetect_eq {k : ℕ} (hk : 1 ≤ k) {P : ℝ} (hP : 0 < P) {h xBw : ℂ}
    (hh : h ≠ 0) (hx : xBw ∈ qamConstellation k) {hC : (qamConstellation k).Nonempty} :
    IsUniquelyMLDetected (receivedSignal P xBw h 0) (Real.sqrt P) h (qamConstellation k) xBw ∧
      mlDetect (receivedSignal P xBw h 0) (Real.sqrt P) h (qamConstellation k) hC = xBw := by
  have hscale_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hd_pos : 0 < Real.sqrt P * pamHalfSpacing ((2 * k) ^ 2) :=
    mul_pos hscale_pos (pamHalfSpacing_pos (two_le_two_mul_sq hk))
  have hy : receivedSignal P xBw h 0 = (Real.sqrt P : ℂ) * h * xBw + h * 0 := by
    rw [receivedSignal_apply]
    ring
  have hunique := isUniquelyMLDetected_qamConstellation_of_voronoi hh hx hy
    (by simpa using hd_pos) (by simpa using hd_pos)
  exact ⟨hunique, mlDetect_eq_of_unique hC hunique⟩

/-- For any number of devices $L \ge 1$ and arbitrary per-device square QAM parameters
$k_i \ge 1$, the aggregate BIMA modulation order $M_{bw} = \prod_{i=1}^L (2 k_i)^2$ is itself a
valid nonempty square $(2m)^2$-QAM modulation order ($m \ge 1$). -/
theorem exists_bima_qam_order_of_devices {L : ℕ} (hL : 1 ≤ L) {k : Fin L → ℕ}
    (hk : ∀ i : Fin L, 1 ≤ k i) :
    ∃ m : ℕ, 1 ≤ m ∧ bimaModulationOrder (fun i ↦ (2 * k i) ^ 2) = (2 * m) ^ 2 := by
  rcases L with _ | L'
  · omega
  · refine ⟨k 0 * ∏ j : Fin L', (2 * k j.succ), ?_, ?_⟩
    · have hprod_pos : 1 ≤ ∏ j : Fin L', (2 * k j.succ) :=
        Finset.one_le_prod fun j _ ↦ by have := hk j.succ; omega
      exact Nat.le_mul_of_pos_right _ (by omega) |> le_trans (hk 0)
    · rw [bimaModulationOrder_apply]
      have hsq_prod : (∏ i : Fin (L' + 1), (2 * k i) ^ 2) =
          (∏ i : Fin (L' + 1), (2 * k i)) ^ 2 := Finset.prod_pow _ 2 _
      rw [hsq_prod, Fin.prod_univ_succ]
      ring

end Papers.arxiv_2304_05599
