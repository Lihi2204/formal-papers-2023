module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.ComplexRLIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Unit Disk Carriers, Clockwise Circle Order, and Boundary Cross-Ratio

Formalizes the boundary circle geometry, cyclic clockwise order, subarc lengths, and
boundary cross-ratio pseudometric from Section 2 and Section 3 (Lemma `dTHETA`) of
Charalampos Charitos, Ioannis Papadoperakis, and Georgios Tsapogas,
*Geometries on Polygons in the unit disc* (`arXiv:2311.05968`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_05968.Disk2D`, `Papers.arxiv_2311_05968.ClosedDisk2D`,
  `Papers.arxiv_2311_05968.Circle2D`, `Papers.arxiv_2311_05968.CirclePt`,
  `Papers.arxiv_2311_05968.DiskPt`, `Papers.arxiv_2311_05968.ClosedDiskPt`:
  canonical carriers in `ℂ` for the open unit disk $\mathbb{D}^2$, closed unit disk
  $\overline{\mathbb{D}^2}$, and unit circle $\partial \mathbb{D}^2$.
- `Papers.arxiv_2311_05968.cwArcLen`: clockwise Euclidean arc length in $[0, 2\pi)$ from
  $\theta_1$ to $\theta_2$ on $\partial \mathbb{D}^2$, with range bounds, additivity, symmetry,
  and continuity off the diagonal.
- `Papers.arxiv_2311_05968.cwArc`, `Papers.arxiv_2311_05968.openCwArc`,
  `Papers.arxiv_2311_05968.arcAvoiding`, `Papers.arxiv_2311_05968.arcLenAvoiding`:
  oriented clockwise arcs and unoriented subarcs $\wideparen{\theta_1\theta_2}$ avoiding a third
  boundary point $\theta_3$.
- `Papers.arxiv_2311_05968.CyclicOrder4`, `Papers.arxiv_2311_05968.StrictCyclicOrder4`,
  `Papers.arxiv_2311_05968.AlternatingOnCircle`: cyclic clockwise order of four boundary points
  and alternating pairs on $\partial \mathbb{D}^2$.
- `Papers.arxiv_2311_05968.boundaryCrossRatio`, `Papers.arxiv_2311_05968.arcCrossRatioDist`:
  the boundary cross-ratio $[\theta_1, \theta_2, \theta_3, \theta_4]$ and the logarithmic
  cross-ratio pseudometric $d_\theta(x, y)$ with equality on aligned triples (Case A), the
  triangle inequality (Case B), and joint continuity on the open valid domain.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_05968

/-! ### Canonical Unit Disk and Boundary Circle Carriers -/

/-- The open unit disk $\mathbb{D}^2 \subset \mathbb{C}$. -/
noncomputable abbrev Disk2D : Set ℂ := Metric.ball (0 : ℂ) 1

/-- The closed unit disk $\overline{\mathbb{D}^2} \subset \mathbb{C}$. -/
noncomputable abbrev ClosedDisk2D : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- The unit circle $\partial \mathbb{D}^2 \subset \mathbb{C}$. -/
noncomputable abbrev Circle2D : Set ℂ := Metric.sphere (0 : ℂ) 1

/-- A point on the unit circle $\partial \mathbb{D}^2$. -/
noncomputable abbrev CirclePt := ↥Circle2D

/-- A point in the open unit disk $\mathbb{D}^2$. -/
noncomputable abbrev DiskPt := ↥Disk2D

/-- A point in the closed unit disk $\overline{\mathbb{D}^2}$. -/
noncomputable abbrev ClosedDiskPt := ↥ClosedDisk2D

lemma circlePt_norm (θ : CirclePt) : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2

lemma circlePt_ne_zero (θ : CirclePt) : θ.1 ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [circlePt_norm]; exact one_ne_zero)

lemma circlePt_div_norm (θ₁ θ₂ : CirclePt) : ‖θ₁.1 / θ₂.1‖ = 1 := by
  rw [norm_div, circlePt_norm, circlePt_norm, div_one]

/-! ### Clockwise Euclidean Arc Length on the Unit Circle -/

/-- Clockwise Euclidean arc length in $[0, 2\pi)$ from $\theta_1$ to $\theta_2$ on the unit circle
$\partial \mathbb{D}^2$. -/
noncomputable def cwArcLen (θ₁ θ₂ : CirclePt) : ℝ := Complex.argZeroTwoPi (θ₁.1 / θ₂.1)

lemma cwArcLen_def (θ₁ θ₂ : CirclePt) :
    cwArcLen θ₁ θ₂ = Complex.argZeroTwoPi (θ₁.1 / θ₂.1) := by
  rfl

theorem cwArcLen_nonneg (θ₁ θ₂ : CirclePt) : 0 ≤ cwArcLen θ₁ θ₂ := Complex.argZeroTwoPi_nonneg _

theorem cwArcLen_lt_two_pi (θ₁ θ₂ : CirclePt) : cwArcLen θ₁ θ₂ < 2 * Real.pi :=
  Complex.argZeroTwoPi_lt_two_pi _

theorem cwArcLen_mem_Ico (θ₁ θ₂ : CirclePt) : cwArcLen θ₁ θ₂ ∈ Ico (0 : ℝ) (2 * Real.pi) :=
  ⟨cwArcLen_nonneg θ₁ θ₂, cwArcLen_lt_two_pi θ₁ θ₂⟩

@[simp, grind =]
theorem cwArcLen_self (θ : CirclePt) : cwArcLen θ θ = 0 := by
  rw [cwArcLen_def, div_self (circlePt_ne_zero θ), Complex.argZeroTwoPi_one]

theorem exp_I_mul_cwArcLen (θ₁ θ₂ : CirclePt) :
    Complex.exp (Complex.I * cwArcLen θ₁ θ₂) = θ₁.1 / θ₂.1 := by
  have harg : Complex.exp ((θ₁.1 / θ₂.1).arg * Complex.I) = θ₁.1 / θ₂.1 := by
    have h := Complex.norm_mul_exp_arg_mul_I (θ₁.1 / θ₂.1)
    rwa [circlePt_div_norm, Complex.ofReal_one, one_mul] at h
  rw [cwArcLen_def, Complex.argZeroTwoPi_def]
  split_ifs
  · rw [mul_comm, harg]
  · rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I, harg,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]

theorem eq_cwArcLen_of_mem_Ico {θ₁ θ₂ : CirclePt} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hexp : Complex.exp (Complex.I * t) = θ₁.1 / θ₂.1) :
    t = cwArcLen θ₁ θ₂ := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (hexp.trans (exp_I_mul_cwArcLen θ₁ θ₂).symm)
  have hre : t = cwArcLen θ₁ θ₂ + (n : ℝ) * (2 * Real.pi) := by
    have hmul := congr_arg (fun z : ℂ ↦ (z / Complex.I).re) hn
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    simpa [mul_div_cancel_left₀ _ hI, mul_div_assoc, mul_div_cancel_right₀ _ hI] using hmul
  have ha := cwArcLen_mem_Ico θ₁ θ₂
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlo' : ((-1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; nlinarith [ht.1, ha.2]
  have hhi' : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [ht.2, ha.1]
  have hlo : (-1 : ℤ) < n := Int.cast_lt.mp hlo'
  have hhi : n < 1 := Int.cast_lt.mp hhi'
  have hn0 : n = 0 := by omega
  subst hn0; simpa using hre

@[simp, grind =]
theorem cwArcLen_eq_zero_iff {θ₁ θ₂ : CirclePt} : cwArcLen θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ h ▸ cwArcLen_self θ₁⟩
  have hexp := exp_I_mul_cwArcLen θ₁ θ₂
  rw [h, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hexp
  exact (div_eq_one_iff_eq (circlePt_ne_zero θ₂)).mp hexp.symm

theorem cwArcLen_pos_iff {θ₁ θ₂ : CirclePt} : 0 < cwArcLen θ₁ θ₂ ↔ θ₁ ≠ θ₂ := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [cwArcLen_nonneg, cwArcLen_eq_zero_iff]

theorem cwArcLen_add_symm {θ₁ θ₂ : CirclePt} (h : θ₁ ≠ θ₂) :
    cwArcLen θ₁ θ₂ + cwArcLen θ₂ θ₁ = 2 * Real.pi := by
  have ha : 0 < cwArcLen θ₁ θ₂ := cwArcLen_pos_iff.mpr h
  have ha_lt : cwArcLen θ₁ θ₂ < 2 * Real.pi := cwArcLen_lt_two_pi θ₁ θ₂
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi - cwArcLen θ₁ θ₂ : ℝ) : ℂ)) =
      θ₂.1 / θ₁.1 := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, exp_I_mul_cwArcLen, one_div, inv_div]
  have heq := eq_cwArcLen_of_mem_Ico ⟨by linarith, by linarith⟩ hexp
  linarith

theorem cwArcLen_add_of_le {θ₁ θ₂ θ₃ : CirclePt} (h : cwArcLen θ₁ θ₂ ≤ cwArcLen θ₁ θ₃) :
    cwArcLen θ₁ θ₂ + cwArcLen θ₂ θ₃ = cwArcLen θ₁ θ₃ := by
  have h1 : 0 ≤ cwArcLen θ₁ θ₃ - cwArcLen θ₁ θ₂ := sub_nonneg.mpr h
  have h2 : cwArcLen θ₁ θ₃ - cwArcLen θ₁ θ₂ < 2 * Real.pi := by
    linarith [cwArcLen_nonneg θ₁ θ₂, cwArcLen_lt_two_pi θ₁ θ₃]
  have hexp : Complex.exp (Complex.I * ((cwArcLen θ₁ θ₃ - cwArcLen θ₁ θ₂ : ℝ) : ℂ)) =
      θ₂.1 / θ₃.1 := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, exp_I_mul_cwArcLen, exp_I_mul_cwArcLen]
    field_simp [circlePt_ne_zero θ₁, circlePt_ne_zero θ₂, circlePt_ne_zero θ₃]
  have heq := eq_cwArcLen_of_mem_Ico ⟨h1, h2⟩ hexp
  linarith

theorem cwArcLen_add_of_gt {θ₁ θ₂ θ₃ : CirclePt} (h : cwArcLen θ₁ θ₃ < cwArcLen θ₁ θ₂) :
    cwArcLen θ₁ θ₂ + cwArcLen θ₂ θ₃ = cwArcLen θ₁ θ₃ + 2 * Real.pi := by
  have h1 : 0 ≤ cwArcLen θ₁ θ₃ + 2 * Real.pi - cwArcLen θ₁ θ₂ := by
    linarith [cwArcLen_nonneg θ₁ θ₃, cwArcLen_lt_two_pi θ₁ θ₂]
  have h2 : cwArcLen θ₁ θ₃ + 2 * Real.pi - cwArcLen θ₁ θ₂ < 2 * Real.pi := by linarith
  have hexp : Complex.exp
      (Complex.I * ((cwArcLen θ₁ θ₃ + 2 * Real.pi - cwArcLen θ₁ θ₂ : ℝ) : ℂ)) =
      θ₂.1 / θ₃.1 := by
    rw [Complex.ofReal_sub, Complex.ofReal_add, mul_sub, mul_add, Complex.exp_sub, Complex.exp_add,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one, exp_I_mul_cwArcLen, exp_I_mul_cwArcLen]
    field_simp [circlePt_ne_zero θ₁, circlePt_ne_zero θ₂, circlePt_ne_zero θ₃]
  have heq := eq_cwArcLen_of_mem_Ico ⟨h1, h2⟩ hexp
  linarith

theorem cwArcLen_add_cases (θ₁ θ₂ θ₃ : CirclePt) :
    (cwArcLen θ₁ θ₂ ≤ cwArcLen θ₁ θ₃ ∧ cwArcLen θ₁ θ₂ + cwArcLen θ₂ θ₃ = cwArcLen θ₁ θ₃) ∨
      (cwArcLen θ₁ θ₃ < cwArcLen θ₁ θ₂ ∧
        cwArcLen θ₁ θ₂ + cwArcLen θ₂ θ₃ = cwArcLen θ₁ θ₃ + 2 * Real.pi) := by
  rcases le_or_gt (cwArcLen θ₁ θ₂) (cwArcLen θ₁ θ₃) with hle | hgt
  · exact Or.inl ⟨hle, cwArcLen_add_of_le hle⟩
  · exact Or.inr ⟨hgt, cwArcLen_add_of_gt hgt⟩

private lemma argZeroTwoPi_eq_arg_neg_add_pi {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    Complex.argZeroTwoPi z = (-z).arg + Real.pi := by
  rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_pos, neg_ne_zero] at hz
  rcases lt_trichotomy z.im 0 with him | him | him
  · rw [Complex.argZeroTwoPi_eq_arg_add_two_pi_of_neg (Complex.arg_neg_iff.mpr him),
      Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
    ring
  · have hre : z.re < 0 := hz.resolve_right (not_not.mpr him)
    have harg : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩
    have hnarg : (-z).arg = 0 :=
      Complex.arg_eq_zero_iff.mpr ⟨by rw [Complex.neg_re]; linarith, by simp [him]⟩
    rw [Complex.argZeroTwoPi_eq_arg_of_nonneg (by rw [harg]; exact Real.pi_pos.le), harg, hnarg,
      zero_add]
  · rw [Complex.argZeroTwoPi_eq_arg_of_nonneg (Complex.arg_nonneg_iff.mpr him.le),
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
    ring

private lemma continuousAt_argZeroTwoPi_of_neg_mem_slitPlane {z : ℂ}
    (hz : -z ∈ Complex.slitPlane) : ContinuousAt Complex.argZeroTwoPi z := by
  have hev : ∀ᶠ w in 𝓝 z, -w ∈ Complex.slitPlane :=
    (Complex.isOpen_slitPlane.preimage continuous_neg).mem_nhds hz
  refine ContinuousAt.congr_of_eventuallyEq ?_
    (hev.mono fun _ hw ↦ argZeroTwoPi_eq_arg_neg_add_pi hw)
  exact ((Complex.continuousAt_arg hz).comp continuous_neg.continuousAt).add continuousAt_const

theorem continuousAt_cwArcLen {θ₁ θ₂ : CirclePt} (h : θ₁ ≠ θ₂) :
    ContinuousAt (fun p : CirclePt × CirclePt ↦ cwArcLen p.1 p.2) (θ₁, θ₂) := by
  have hslit : -(θ₁.1 / θ₂.1) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_pos, neg_ne_zero]
    by_contra hnot
    push Not at hnot
    have hre1 : (θ₁.1 / θ₂.1).re = 1 := by
      have hn : ‖θ₁.1 / θ₂.1‖ = 1 := circlePt_div_norm θ₁ θ₂
      rw [← Complex.re_add_im (θ₁.1 / θ₂.1), hnot.2, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.norm_real, Real.norm_of_nonneg hnot.1] at hn
      exact hn
    have hdiv1 : θ₁.1 / θ₂.1 = 1 := Complex.ext hre1 hnot.2
    exact h (Subtype.ext ((div_eq_one_iff_eq (circlePt_ne_zero θ₂)).mp hdiv1))
  have hdiv : ContinuousAt (fun p : CirclePt × CirclePt ↦ p.1.1 / p.2.1) (θ₁, θ₂) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.div
      (continuous_subtype_val.comp continuous_snd).continuousAt (circlePt_ne_zero θ₂)
  exact ContinuousAt.comp (g := Complex.argZeroTwoPi)
    (f := fun p : CirclePt × CirclePt ↦ p.1.1 / p.2.1)
    (continuousAt_argZeroTwoPi_of_neg_mem_slitPlane hslit) hdiv

/-! ### Oriented Clockwise Arcs and Subarcs Avoiding a Third Point -/

/-- The closed clockwise arc from $\theta_1$ to $\theta_2$ on $\partial \mathbb{D}^2$. -/
@[expose] def cwArc (θ₁ θ₂ : CirclePt) : Set CirclePt :=
  {θ | cwArcLen θ₁ θ + cwArcLen θ θ₂ = cwArcLen θ₁ θ₂}

/-- The open clockwise arc from $\theta_1$ to $\theta_2$ on $\partial \mathbb{D}^2$, excluding
the endpoints $\theta_1$ and $\theta_2$. -/
@[expose] def openCwArc (θ₁ θ₂ : CirclePt) : Set CirclePt :=
  cwArc θ₁ θ₂ \ {θ₁, θ₂}

theorem mem_cwArc_iff {θ₁ θ₂ θ : CirclePt} :
    θ ∈ cwArc θ₁ θ₂ ↔ cwArcLen θ₁ θ + cwArcLen θ θ₂ = cwArcLen θ₁ θ₂ := Iff.rfl

theorem mem_cwArc_iff_le {θ₁ θ₂ θ : CirclePt} :
    θ ∈ cwArc θ₁ θ₂ ↔ cwArcLen θ₁ θ ≤ cwArcLen θ₁ θ₂ :=
  ⟨fun h ↦ by have := cwArcLen_nonneg θ θ₂; linarith [mem_cwArc_iff.mp h], cwArcLen_add_of_le⟩

@[simp]
theorem left_mem_cwArc (θ₁ θ₂ : CirclePt) : θ₁ ∈ cwArc θ₁ θ₂ := by
  rw [mem_cwArc_iff, cwArcLen_self, zero_add]

@[simp]
theorem right_mem_cwArc (θ₁ θ₂ : CirclePt) : θ₂ ∈ cwArc θ₁ θ₂ := by
  rw [mem_cwArc_iff, cwArcLen_self, add_zero]

@[simp]
theorem cwArc_self (θ : CirclePt) : cwArc θ θ = {θ} := by
  ext x
  simp only [mem_cwArc_iff_le, cwArcLen_self, mem_singleton_iff]
  exact ⟨fun h ↦ (cwArcLen_eq_zero_iff.mp (le_antisymm h (cwArcLen_nonneg θ x))).symm,
    fun h ↦ h ▸ (cwArcLen_self θ).le⟩

theorem mem_openCwArc_iff {θ₁ θ₂ θ : CirclePt} :
    θ ∈ openCwArc θ₁ θ₂ ↔ 0 < cwArcLen θ₁ θ ∧ cwArcLen θ₁ θ < cwArcLen θ₁ θ₂ := by
  rw [openCwArc, Set.mem_sdiff, mem_cwArc_iff_le, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨fun ⟨hle, hne1, hne2⟩ ↦
      ⟨cwArcLen_pos_iff.mpr (Ne.symm hne1), lt_of_le_of_ne hle fun heq ↦ ?_⟩,
    fun ⟨hpos, hlt⟩ ↦ ⟨hlt.le, fun h1 ↦ by simp [h1] at hpos, fun h2 ↦ by simp [h2] at hlt⟩⟩
  have hadd := cwArcLen_add_of_le hle
  rw [heq] at hadd
  exact hne2 (cwArcLen_eq_zero_iff.mp (by linarith))

theorem openCwArc.ne {θ₁ θ₂ θ : CirclePt} (h : θ ∈ openCwArc θ₁ θ₂) : θ₁ ≠ θ₂ := by
  obtain ⟨hpos, hlt⟩ := mem_openCwArc_iff.mp h
  exact cwArcLen_pos_iff.mp (hpos.trans hlt)

theorem openCwArc.ne_left {θ₁ θ₂ θ : CirclePt} (h : θ ∈ openCwArc θ₁ θ₂) : θ ≠ θ₁ :=
  fun h1 ↦ h.2 (Or.inl h1)

theorem openCwArc.ne_right {θ₁ θ₂ θ : CirclePt} (h : θ ∈ openCwArc θ₁ θ₂) : θ ≠ θ₂ :=
  fun h2 ↦ h.2 (Or.inr h2)

theorem cwArc_subset_cwArc_of_mem {a b z : CirclePt} (hz : z ∈ cwArc a b) :
    cwArc a z ⊆ cwArc a b ∧ cwArc z b ⊆ cwArc a b := by
  rw [mem_cwArc_iff] at hz
  refine ⟨fun w hw ↦ mem_cwArc_iff_le.mpr ?_, fun w hw ↦ mem_cwArc_iff_le.mpr ?_⟩
  · have hw' := mem_cwArc_iff_le.mp hw
    linarith [cwArcLen_nonneg z b]
  · have hw' := mem_cwArc_iff_le.mp hw
    rcases le_or_gt (cwArcLen a z) (cwArcLen a w) with hle | hgt
    · have hadd := cwArcLen_add_of_le hle
      linarith
    · linarith [cwArcLen_nonneg z b]

theorem cwArc_union_cwArc_symm {θ₁ θ₂ : CirclePt} (h : θ₁ ≠ θ₂) :
    cwArc θ₁ θ₂ ∪ cwArc θ₂ θ₁ = univ := by
  ext θ
  simp only [mem_union, mem_univ, iff_true]
  by_cases hmem : θ ∈ cwArc θ₁ θ₂
  · exact Or.inl hmem
  · right
    rw [mem_cwArc_iff_le] at hmem ⊢
    push Not at hmem
    have hadd := cwArcLen_add_of_le hmem.le
    have hsymm := cwArcLen_add_symm h
    linarith [cwArcLen_lt_two_pi θ₁ θ]

theorem cwArc_inter_cwArc_symm {θ₁ θ₂ : CirclePt} (h : θ₁ ≠ θ₂) :
    cwArc θ₁ θ₂ ∩ cwArc θ₂ θ₁ = {θ₁, θ₂} := by
  ext θ
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    have hs1 := cwArcLen_add_symm (Ne.symm hne.1)
    have hs2 := cwArcLen_add_symm (Ne.symm hne.2)
    have hs12 := cwArcLen_add_symm h
    rw [mem_cwArc_iff] at h1 h2
    linarith [Real.pi_pos]
  · rintro (rfl | rfl)
    · exact ⟨left_mem_cwArc _ _, right_mem_cwArc _ _⟩
    · exact ⟨right_mem_cwArc _ _, left_mem_cwArc _ _⟩

theorem not_mem_cwArc_iff {θ₁ θ₂ θ : CirclePt} (h₁₂ : θ₁ ≠ θ₂) (h₁ : θ ≠ θ₁) (h₂ : θ ≠ θ₂) :
    θ ∉ cwArc θ₁ θ₂ ↔ θ ∈ cwArc θ₂ θ₁ := by
  refine ⟨fun hnot ↦ ?_, fun hmem hmem' ↦ ?_⟩
  · have hunion : θ ∈ cwArc θ₁ θ₂ ∪ cwArc θ₂ θ₁ := by rw [cwArc_union_cwArc_symm h₁₂]; trivial
    exact hunion.resolve_left hnot
  · have hinter : θ ∈ cwArc θ₁ θ₂ ∩ cwArc θ₂ θ₁ := ⟨hmem', hmem⟩
    rw [cwArc_inter_cwArc_symm h₁₂] at hinter
    rcases hinter with rfl | rfl <;> contradiction

/-- The unoriented subarc of $\partial \mathbb{D}^2$ with endpoints $\theta_1, \theta_2$ that does
not contain $\theta_3$ ($\wideparen{\theta_1\theta_2}$ relative to $\theta_3$). -/
noncomputable def arcAvoiding (θ₁ θ₂ θ₃ : CirclePt) : Set CirclePt := by
  classical
  exact if θ₃ ∈ cwArc θ₁ θ₂ then cwArc θ₂ θ₁ else cwArc θ₁ θ₂

/-- The Euclidean arc length $|\wideparen{\theta_1\theta_2}|$ of the subarc between $\theta_1$
and $\theta_2$ not containing $\theta_3$. -/
noncomputable def arcLenAvoiding (θ₁ θ₂ θ₃ : CirclePt) : ℝ := by
  classical
  exact if θ₃ ∈ cwArc θ₁ θ₂ then cwArcLen θ₂ θ₁ else cwArcLen θ₁ θ₂

theorem arcAvoiding_def (θ₁ θ₂ θ₃ : CirclePt) :
    arcAvoiding θ₁ θ₂ θ₃ =
      @ite _ (θ₃ ∈ cwArc θ₁ θ₂) (Classical.propDecidable _) (cwArc θ₂ θ₁) (cwArc θ₁ θ₂) := by
  rfl

theorem arcLenAvoiding_def (θ₁ θ₂ θ₃ : CirclePt) :
    arcLenAvoiding θ₁ θ₂ θ₃ =
      @ite _ (θ₃ ∈ cwArc θ₁ θ₂) (Classical.propDecidable _)
        (cwArcLen θ₂ θ₁) (cwArcLen θ₁ θ₂) := by rfl

@[simp]
theorem left_mem_arcAvoiding (θ₁ θ₂ θ₃ : CirclePt) : θ₁ ∈ arcAvoiding θ₁ θ₂ θ₃ := by
  rw [arcAvoiding_def]; split_ifs <;> simp

@[simp]
theorem right_mem_arcAvoiding (θ₁ θ₂ θ₃ : CirclePt) : θ₂ ∈ arcAvoiding θ₁ θ₂ θ₃ := by
  rw [arcAvoiding_def]; split_ifs <;> simp

theorem not_mem_arcAvoiding {θ₁ θ₂ θ₃ : CirclePt} (h₁₂ : θ₁ ≠ θ₂) (h₃₁ : θ₃ ≠ θ₁)
    (h₃₂ : θ₃ ≠ θ₂) : θ₃ ∉ arcAvoiding θ₁ θ₂ θ₃ := by
  rw [arcAvoiding_def]; split_ifs with h
  · exact (not_mem_cwArc_iff h₁₂ h₃₁ h₃₂).mpr.mt (not_not.mpr h)
  · exact h

theorem arcAvoiding_symm {θ₁ θ₂ θ₃ : CirclePt} (h₁₂ : θ₁ ≠ θ₂) (h₃₁ : θ₃ ≠ θ₁)
    (h₃₂ : θ₃ ≠ θ₂) : arcAvoiding θ₁ θ₂ θ₃ = arcAvoiding θ₂ θ₁ θ₃ := by
  simp only [arcAvoiding_def]
  by_cases h : θ₃ ∈ cwArc θ₁ θ₂
  · rw [ite_eq_left h, ite_eq_right ((not_mem_cwArc_iff h₁₂ h₃₁ h₃₂).mpr.mt (not_not.mpr h))]
  · rw [ite_eq_right h, ite_eq_left ((not_mem_cwArc_iff h₁₂ h₃₁ h₃₂).mp h)]

theorem arcLenAvoiding_symm {θ₁ θ₂ θ₃ : CirclePt} (h₁₂ : θ₁ ≠ θ₂) (h₃₁ : θ₃ ≠ θ₁)
    (h₃₂ : θ₃ ≠ θ₂) : arcLenAvoiding θ₁ θ₂ θ₃ = arcLenAvoiding θ₂ θ₁ θ₃ := by
  simp only [arcLenAvoiding_def]
  by_cases h : θ₃ ∈ cwArc θ₁ θ₂
  · rw [ite_eq_left h, ite_eq_right ((not_mem_cwArc_iff h₁₂ h₃₁ h₃₂).mpr.mt (not_not.mpr h))]
  · rw [ite_eq_right h, ite_eq_left ((not_mem_cwArc_iff h₁₂ h₃₁ h₃₂).mp h)]

theorem arcLenAvoiding_nonneg (θ₁ θ₂ θ₃ : CirclePt) : 0 ≤ arcLenAvoiding θ₁ θ₂ θ₃ := by
  rw [arcLenAvoiding_def]; split_ifs <;> exact cwArcLen_nonneg _ _

@[simp]
theorem arcLenAvoiding_self (θ₁ θ₃ : CirclePt) : arcLenAvoiding θ₁ θ₁ θ₃ = 0 := by
  rw [arcLenAvoiding_def]; split_ifs <;> exact cwArcLen_self θ₁

theorem arcLenAvoiding_pos {θ₁ θ₂ : CirclePt} (h : θ₁ ≠ θ₂) (θ₃ : CirclePt) :
    0 < arcLenAvoiding θ₁ θ₂ θ₃ := by
  rw [arcLenAvoiding_def]; split_ifs
  · exact cwArcLen_pos_iff.mpr h.symm
  · exact cwArcLen_pos_iff.mpr h

theorem arcLenAvoiding_add {x y z θ : CirclePt} (hz : z ∈ arcAvoiding x y θ)
    (hθx : θ ≠ x) (hθy : θ ≠ y) :
    arcLenAvoiding x z θ + arcLenAvoiding z y θ = arcLenAvoiding x y θ := by
  by_cases hxy : x = y
  · subst hxy
    have hzx : z = x := by
      rw [arcAvoiding_def, cwArc_self] at hz
      split_ifs at hz <;> exact mem_singleton_iff.mp hz
    subst hzx; simp
  · have haux : ∀ {a b : CirclePt}, a ≠ b → θ ≠ a → θ ≠ b → θ ∉ cwArc a b → z ∈ cwArc a b →
        arcLenAvoiding a z θ + arcLenAvoiding z b θ = arcLenAvoiding a b θ := by
      intro a b _ _ _ hθab hzab
      obtain ⟨hsub1, hsub2⟩ := cwArc_subset_cwArc_of_mem hzab
      simp only [arcLenAvoiding_def, ite_eq_right hθab,
        ite_eq_right (fun h ↦ hθab (hsub1 h)), ite_eq_right (fun h ↦ hθab (hsub2 h))]
      exact mem_cwArc_iff.mp hzab
    by_cases hθxy : θ ∈ cwArc x y
    · have hz' : z ∈ cwArc y x := by rwa [arcAvoiding_def, ite_eq_left hθxy] at hz
      have hθz : θ ≠ z := fun h ↦ by
        subst h; exact (not_mem_cwArc_iff hxy hθx hθy).mpr.mt (not_not.mpr hθxy) hz'
      have hθyx : θ ∉ cwArc y x := (not_mem_cwArc_iff hxy hθx hθy).mpr.mt (not_not.mpr hθxy)
      by_cases hxz : x = z
      · subst hxz; simp
      · by_cases hzy : z = y
        · subst hzy; simp
        · rw [arcLenAvoiding_symm hxz hθx hθz, arcLenAvoiding_symm hzy hθz hθy,
            arcLenAvoiding_symm hxy hθx hθy, add_comm]
          exact haux (Ne.symm hxy) hθy hθx hθyx hz'
    · have hz' : z ∈ cwArc x y := by rwa [arcAvoiding_def, ite_eq_right hθxy] at hz
      exact haux hxy hθx hθy hθxy hz'

theorem continuousAt_arcLenAvoiding {θ₁ θ₂ θ₃ : CirclePt} (h₁₂ : θ₁ ≠ θ₂)
    (h₃₁ : θ₃ ≠ θ₁) (h₃₂ : θ₃ ≠ θ₂) :
    ContinuousAt (fun p : CirclePt × CirclePt × CirclePt ↦ arcLenAvoiding p.1 p.2.1 p.2.2)
      (θ₁, θ₂, θ₃) := by
  have hc13 : ContinuousAt (fun p : CirclePt × CirclePt × CirclePt ↦ cwArcLen p.1 p.2.2)
      (θ₁, θ₂, θ₃) :=
    ContinuousAt.comp (g := fun q : CirclePt × CirclePt ↦ cwArcLen q.1 q.2)
      (f := fun p : CirclePt × CirclePt × CirclePt ↦ (p.1, p.2.2))
      (continuousAt_cwArcLen h₃₁.symm)
      (continuous_fst.continuousAt.prodMk (continuous_snd.comp continuous_snd).continuousAt)
  have hc12 : ContinuousAt (fun p : CirclePt × CirclePt × CirclePt ↦ cwArcLen p.1 p.2.1)
      (θ₁, θ₂, θ₃) :=
    ContinuousAt.comp (g := fun q : CirclePt × CirclePt ↦ cwArcLen q.1 q.2)
      (f := fun p : CirclePt × CirclePt × CirclePt ↦ (p.1, p.2.1))
      (continuousAt_cwArcLen h₁₂)
      (continuous_fst.continuousAt.prodMk (continuous_fst.comp continuous_snd).continuousAt)
  have hc21 : ContinuousAt (fun p : CirclePt × CirclePt × CirclePt ↦ cwArcLen p.2.1 p.1)
      (θ₁, θ₂, θ₃) :=
    ContinuousAt.comp (g := fun q : CirclePt × CirclePt ↦ cwArcLen q.1 q.2)
      (f := fun p : CirclePt × CirclePt × CirclePt ↦ (p.2.1, p.1))
      (continuousAt_cwArcLen h₁₂.symm)
      ((continuous_fst.comp continuous_snd).continuousAt.prodMk continuous_fst.continuousAt)
  by_cases hmem : θ₃ ∈ cwArc θ₁ θ₂
  · have hopen : θ₃ ∈ openCwArc θ₁ θ₂ := ⟨hmem, by simp [h₃₁, h₃₂]⟩
    have hlt := (mem_openCwArc_iff.mp hopen).2
    have hev : ∀ᶠ p : CirclePt × CirclePt × CirclePt in 𝓝 (θ₁, θ₂, θ₃),
        cwArcLen p.1 p.2.2 < cwArcLen p.1 p.2.1 := hc13.eventually_lt hc12 hlt
    refine hc21.congr_of_eventuallyEq (hev.mono fun p hp ↦ ?_)
    dsimp only
    rw [arcLenAvoiding_def, ite_eq_left (mem_cwArc_iff_le.mpr hp.le)]
  · have hgt : cwArcLen θ₁ θ₂ < cwArcLen θ₁ θ₃ := by
      rw [mem_cwArc_iff_le, not_le] at hmem; exact hmem
    have hev : ∀ᶠ p : CirclePt × CirclePt × CirclePt in 𝓝 (θ₁, θ₂, θ₃),
        cwArcLen p.1 p.2.1 < cwArcLen p.1 p.2.2 := hc12.eventually_lt hc13 hgt
    refine hc12.congr_of_eventuallyEq (hev.mono fun p hp ↦ ?_)
    dsimp only
    rw [arcLenAvoiding_def, ite_eq_right (by rw [mem_cwArc_iff_le]; exact not_le.mpr hp)]

/-! ### Cyclic Clockwise Order of Boundary Points -/

/-- Weak cyclic clockwise order of four points $(\theta_1, \theta_2, \theta_3, \theta_4)$ on
$\partial \mathbb{D}^2$: the four consecutive clockwise arc lengths sum to $2\pi$. -/
@[expose] def CyclicOrder4 (θ₁ θ₂ θ₃ θ₄ : CirclePt) : Prop :=
  cwArcLen θ₁ θ₂ + cwArcLen θ₂ θ₃ + cwArcLen θ₃ θ₄ + cwArcLen θ₄ θ₁ = 2 * Real.pi

/-- Strict cyclic clockwise order of four distinct points
$(\theta_1, \theta_2, \theta_3, \theta_4)$ on $\partial \mathbb{D}^2$. -/
@[expose] def StrictCyclicOrder4 (θ₁ θ₂ θ₃ θ₄ : CirclePt) : Prop :=
  CyclicOrder4 θ₁ θ₂ θ₃ θ₄ ∧
    0 < cwArcLen θ₁ θ₂ ∧ 0 < cwArcLen θ₂ θ₃ ∧ 0 < cwArcLen θ₃ θ₄ ∧ 0 < cwArcLen θ₄ θ₁

/-- Two pairs $\{\xi_1, \xi_2\}$ and $\{\eta_1, \eta_2\}$ alternate on $\partial \mathbb{D}^2$,
appearing in strict cyclic clockwise order $(\xi_1, \eta_1, \xi_2, \eta_2)$ or
$(\xi_1, \eta_2, \xi_2, \eta_1)$. -/
@[expose] def AlternatingOnCircle (ξ₁ ξ₂ η₁ η₂ : CirclePt) : Prop :=
  StrictCyclicOrder4 ξ₁ η₁ ξ₂ η₂ ∨ StrictCyclicOrder4 ξ₁ η₂ ξ₂ η₁

theorem CyclicOrder4.rotate {θ₁ θ₂ θ₃ θ₄ : CirclePt} (h : CyclicOrder4 θ₁ θ₂ θ₃ θ₄) :
    CyclicOrder4 θ₂ θ₃ θ₄ θ₁ := by
  unfold CyclicOrder4 at h ⊢; linarith

theorem cyclicOrder4_rotate_iff (θ₁ θ₂ θ₃ θ₄ : CirclePt) :
    CyclicOrder4 θ₁ θ₂ θ₃ θ₄ ↔ CyclicOrder4 θ₂ θ₃ θ₄ θ₁ :=
  ⟨CyclicOrder4.rotate, fun h ↦ h.rotate.rotate.rotate⟩

theorem StrictCyclicOrder4.rotate {θ₁ θ₂ θ₃ θ₄ : CirclePt} (h : StrictCyclicOrder4 θ₁ θ₂ θ₃ θ₄) :
    StrictCyclicOrder4 θ₂ θ₃ θ₄ θ₁ :=
  ⟨h.1.rotate, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.2.1⟩

theorem strictCyclicOrder4_rotate_iff (θ₁ θ₂ θ₃ θ₄ : CirclePt) :
    StrictCyclicOrder4 θ₁ θ₂ θ₃ θ₄ ↔ StrictCyclicOrder4 θ₂ θ₃ θ₄ θ₁ :=
  ⟨StrictCyclicOrder4.rotate, fun h ↦ h.rotate.rotate.rotate⟩

theorem AlternatingOnCircle.symm_pairs {ξ₁ ξ₂ η₁ η₂ : CirclePt}
    (h : AlternatingOnCircle ξ₁ ξ₂ η₁ η₂) : AlternatingOnCircle η₁ η₂ ξ₁ ξ₂ := by
  rcases h with h1 | h2
  · exact Or.inr h1.rotate
  · exact Or.inl h2.rotate.rotate.rotate

theorem StrictCyclicOrder4.ne₁₂ {θ₁ θ₂ θ₃ θ₄ : CirclePt} (h : StrictCyclicOrder4 θ₁ θ₂ θ₃ θ₄) :
    θ₁ ≠ θ₂ := cwArcLen_pos_iff.mp h.2.1
theorem StrictCyclicOrder4.ne₂₃ {θ₁ θ₂ θ₃ θ₄ : CirclePt} (h : StrictCyclicOrder4 θ₁ θ₂ θ₃ θ₄) :
    θ₂ ≠ θ₃ := cwArcLen_pos_iff.mp h.2.2.1
theorem StrictCyclicOrder4.ne₃₄ {θ₁ θ₂ θ₃ θ₄ : CirclePt} (h : StrictCyclicOrder4 θ₁ θ₂ θ₃ θ₄) :
    θ₃ ≠ θ₄ := cwArcLen_pos_iff.mp h.2.2.2.1
theorem StrictCyclicOrder4.ne₄₁ {θ₁ θ₂ θ₃ θ₄ : CirclePt} (h : StrictCyclicOrder4 θ₁ θ₂ θ₃ θ₄) :
    θ₄ ≠ θ₁ := cwArcLen_pos_iff.mp h.2.2.2.2

theorem StrictCyclicOrder4.ne₁₃ {θ₁ θ₂ θ₃ θ₄ : CirclePt} (h : StrictCyclicOrder4 θ₁ θ₂ θ₃ θ₄) :
    θ₁ ≠ θ₃ := by
  rintro rfl
  have hs1 := cwArcLen_add_symm h.ne₁₂
  have hs2 := cwArcLen_add_symm h.ne₃₄
  have hcyc : cwArcLen θ₁ θ₂ + cwArcLen θ₂ θ₁ + cwArcLen θ₁ θ₄ + cwArcLen θ₄ θ₁ = 2 * Real.pi :=
    h.1
  linarith [Real.pi_pos]

theorem StrictCyclicOrder4.ne₂₄ {θ₁ θ₂ θ₃ θ₄ : CirclePt} (h : StrictCyclicOrder4 θ₁ θ₂ θ₃ θ₄) :
    θ₂ ≠ θ₄ := h.rotate.ne₁₃

theorem CyclicOrder4.mem_cwArc₁₂₃ {θ₁ θ₂ θ₃ θ₄ : CirclePt} (h : CyclicOrder4 θ₁ θ₂ θ₃ θ₄)
    (h₁₃ : θ₁ ≠ θ₃) : θ₂ ∈ cwArc θ₁ θ₃ := by
  rw [mem_cwArc_iff]
  have hcyc : cwArcLen θ₁ θ₂ + cwArcLen θ₂ θ₃ + cwArcLen θ₃ θ₄ + cwArcLen θ₄ θ₁ = 2 * Real.pi := h
  have h34 := cwArcLen_nonneg θ₃ θ₄
  have h41 := cwArcLen_nonneg θ₄ θ₁
  have hpos13 := cwArcLen_pos_iff.mpr h₁₃
  have hsymm := cwArcLen_add_symm h₁₃
  rcases cwArcLen_add_cases θ₁ θ₂ θ₃ with ⟨_, heq⟩ | ⟨_, hgt⟩
  · exact heq
  · exfalso
    rcases cwArcLen_add_cases θ₃ θ₄ θ₁ with ⟨_, heq2⟩ | ⟨_, hgt2⟩ <;> linarith [Real.pi_pos]

theorem strictCyclicOrder4_iff_mem_openCwArc (θ₁ θ₂ θ₃ θ₄ : CirclePt) :
    StrictCyclicOrder4 θ₁ θ₂ θ₃ θ₄ ↔
      θ₁ ≠ θ₃ ∧ θ₂ ∈ openCwArc θ₁ θ₃ ∧ θ₄ ∈ openCwArc θ₃ θ₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁₃, h₂, h₄⟩ ↦ ?_⟩
  · have h₁₃ := h.ne₁₃
    exact ⟨h₁₃, ⟨h.1.mem_cwArc₁₂₃ h₁₃, by simp [h.ne₁₂.symm, h.ne₂₃]⟩,
      ⟨h.rotate.rotate.1.mem_cwArc₁₂₃ h₁₃.symm, by simp [h.ne₃₄.symm, h.ne₄₁]⟩⟩
  · obtain ⟨h₂_pos, h₂_lt⟩ := mem_openCwArc_iff.mp h₂
    obtain ⟨h₄_pos, h₄_lt⟩ := mem_openCwArc_iff.mp h₄
    have hadd1 := cwArcLen_add_of_le h₂_lt.le
    have hadd2 := cwArcLen_add_of_le h₄_lt.le
    have hsymm := cwArcLen_add_symm h₁₃
    refine ⟨?_, h₂_pos, by linarith, h₄_pos, by linarith⟩
    unfold CyclicOrder4; linarith

/-! ### Boundary Cross-Ratio and Arc Log-Cross-Ratio Pseudometric -/

/-- Boundary cross-ratio $[\theta_1, \theta_2, \theta_3, \theta_4]$ on $\partial \mathbb{D}^2$,
defined using the Euclidean lengths of the subarcs $\wideparen{\theta_i\theta_j}$ avoiding the
remaining boundary points (Eq. `starTHETAA` in `arXiv:2311.05968`). -/
noncomputable def boundaryCrossRatio (θ₁ θ₂ θ₃ θ₄ : CirclePt) : ℝ :=
  (arcLenAvoiding θ₁ θ₃ θ₄ * arcLenAvoiding θ₄ θ₂ θ₁) /
    (arcLenAvoiding θ₁ θ₂ θ₄ * arcLenAvoiding θ₄ θ₃ θ₁)

theorem boundaryCrossRatio_def (θ₁ θ₂ θ₃ θ₄ : CirclePt) :
    boundaryCrossRatio θ₁ θ₂ θ₃ θ₄ =
      (arcLenAvoiding θ₁ θ₃ θ₄ * arcLenAvoiding θ₄ θ₂ θ₁) /
        (arcLenAvoiding θ₁ θ₂ θ₄ * arcLenAvoiding θ₄ θ₃ θ₁) := by rfl

/-- Boundary logarithmic cross-ratio pseudometric $d_\theta(x, y)$ between two boundary points
$x, y \in \wideparen{\eta\xi}$ relative to a supporting arc $(\eta, \xi)$ opposite $\theta$
(Eq. `starTHETA` in `arXiv:2311.05968`). -/
noncomputable def arcCrossRatioDist (θ ξ η x y : CirclePt) : ℝ :=
  |Real.log (arcLenAvoiding η x θ / arcLenAvoiding ξ x θ) -
    Real.log (arcLenAvoiding η y θ / arcLenAvoiding ξ y θ)|

theorem arcCrossRatioDist_def (θ ξ η x y : CirclePt) :
    arcCrossRatioDist θ ξ η x y =
      |Real.log (arcLenAvoiding η x θ / arcLenAvoiding ξ x θ) -
        Real.log (arcLenAvoiding η y θ / arcLenAvoiding ξ y θ)| := by rfl

private lemma arcLenAvoiding_of_mem_openCwArc {η ξ x θ : CirclePt}
    (hx : x ∈ openCwArc η ξ) (hθ : θ ∉ cwArc η ξ) :
    arcLenAvoiding η x θ = cwArcLen η x ∧ arcLenAvoiding ξ x θ = cwArcLen x ξ := by
  obtain ⟨hsub1, hsub2⟩ := cwArc_subset_cwArc_of_mem hx.1
  have hθξ : θ ≠ ξ := fun h ↦ hθ (h ▸ right_mem_cwArc η ξ)
  have hθx : θ ≠ x := fun h ↦ hθ (h ▸ hx.1)
  refine ⟨?_, ?_⟩
  · rw [arcLenAvoiding_def, ite_eq_right (fun h ↦ hθ (hsub1 h))]
  · rw [arcLenAvoiding_symm (openCwArc.ne_right hx).symm hθξ hθx,
      arcLenAvoiding_def, ite_eq_right (fun h ↦ hθ (hsub2 h))]

private lemma left_not_mem_cwArc_of_mem_openCwArc {η ξ x : CirclePt} (hx : x ∈ openCwArc η ξ) :
    η ∉ cwArc x ξ := by
  intro hmem
  have h1 := mem_cwArc_iff.mp hx.1
  have h2 := mem_cwArc_iff_le.mp hmem
  have hsymm := cwArcLen_add_symm (openCwArc.ne_left hx).symm
  linarith [cwArcLen_lt_two_pi η ξ]

private lemma mem_cwArc_right_iff_le {η ξ x y : CirclePt}
    (hx : x ∈ openCwArc η ξ) (hy : y ∈ openCwArc η ξ) :
    x ∈ cwArc y ξ ↔ cwArcLen η y ≤ cwArcLen η x := by
  have hadd_x := cwArcLen_add_of_le (mem_cwArc_iff_le.mp hx.1)
  have hadd_y := cwArcLen_add_of_le (mem_cwArc_iff_le.mp hy.1)
  refine ⟨fun hyx ↦ ?_, fun hle ↦ ?_⟩
  · have hadd_yx := cwArcLen_add_of_le (mem_cwArc_iff_le.mp hyx)
    linarith [cwArcLen_nonneg y x]
  · have hadd_xy := cwArcLen_add_of_le hle
    exact mem_cwArc_iff.mpr (by linarith)

private lemma cwArc_sub_cwArc_of_openCwArc {η ξ x y : CirclePt}
    (hy : y ∈ openCwArc η ξ) (hyx : x ∈ cwArc y ξ) :
    cwArc y x ⊆ cwArc η ξ :=
  (cwArc_subset_cwArc_of_mem hyx).1.trans (cwArc_subset_cwArc_of_mem hy.1).2

theorem arcCrossRatioDist_nonneg (θ ξ η x y : CirclePt) : 0 ≤ arcCrossRatioDist θ ξ η x y :=
  abs_nonneg _

@[simp]
theorem arcCrossRatioDist_self (θ ξ η x : CirclePt) : arcCrossRatioDist θ ξ η x x = 0 := by
  simp [arcCrossRatioDist]

theorem arcCrossRatioDist_symm (θ ξ η x y : CirclePt) :
    arcCrossRatioDist θ ξ η x y = arcCrossRatioDist θ ξ η y x :=
  abs_sub_comm _ _

private lemma arcLenAvoiding_endpoints_of_mem_openCwArc {η ξ x : CirclePt}
    (hx : x ∈ openCwArc η ξ) :
    arcLenAvoiding η x ξ = cwArcLen η x ∧ arcLenAvoiding ξ x η = cwArcLen x ξ := by
  refine ⟨?_, ?_⟩
  · rw [arcLenAvoiding_def,
      ite_eq_right (by rw [mem_cwArc_iff_le, not_le]; exact (mem_openCwArc_iff.mp hx).2)]
  · rw [arcLenAvoiding_symm (openCwArc.ne_right hx).symm (openCwArc.ne hx)
      (openCwArc.ne_left hx).symm, arcLenAvoiding_def,
      ite_eq_right (left_not_mem_cwArc_of_mem_openCwArc hx)]

theorem arcCrossRatioDist_eq_log_boundaryCrossRatio {θ ξ η x y : CirclePt}
    (hx : x ∈ openCwArc η ξ) (hy : y ∈ openCwArc η ξ) (hθ : θ ∉ cwArc η ξ)
    (hyx : x ∈ cwArc y ξ) :
    arcCrossRatioDist θ ξ η x y = Real.log (boundaryCrossRatio η y x ξ) := by
  obtain ⟨hηx_θ, hξx_θ⟩ := arcLenAvoiding_of_mem_openCwArc hx hθ
  obtain ⟨hηy_θ, hξy_θ⟩ := arcLenAvoiding_of_mem_openCwArc hy hθ
  obtain ⟨hηx_ξ, hξx_η⟩ := arcLenAvoiding_endpoints_of_mem_openCwArc hx
  obtain ⟨hηy_ξ, hξy_η⟩ := arcLenAvoiding_endpoints_of_mem_openCwArc hy
  have hadd_x := cwArcLen_add_of_le (mem_cwArc_iff_le.mp hx.1)
  have hadd_y := cwArcLen_add_of_le (mem_cwArc_iff_le.mp hy.1)
  have hy_le_x : cwArcLen η y ≤ cwArcLen η x := (mem_cwArc_right_iff_le hx hy).mp hyx
  have hx_le_y_ξ : cwArcLen x ξ ≤ cwArcLen y ξ := by linarith
  have hpos_ηy : 0 < cwArcLen η y := (mem_openCwArc_iff.mp hy).1
  have hpos_xξ : 0 < cwArcLen x ξ := by linarith [(mem_openCwArc_iff.mp hx).2]
  have hpos_ηx : 0 < cwArcLen η x := lt_of_lt_of_le hpos_ηy hy_le_x
  have hpos_yξ : 0 < cwArcLen y ξ := lt_of_lt_of_le hpos_xξ hx_le_y_ξ
  have hlog_le : Real.log (cwArcLen η y / cwArcLen y ξ) ≤
      Real.log (cwArcLen η x / cwArcLen x ξ) :=
    Real.log_le_log (div_pos hpos_ηy hpos_yξ)
      (div_le_div₀ hpos_ηx.le hy_le_x hpos_xξ hx_le_y_ξ)
  rw [arcCrossRatioDist, hηx_θ, hξx_θ, hηy_θ, hξy_θ, abs_of_nonneg (sub_nonneg.mpr hlog_le),
    ← Real.log_div (div_ne_zero hpos_ηx.ne' hpos_xξ.ne') (div_ne_zero hpos_ηy.ne' hpos_yξ.ne'),
    div_div_div_eq, mul_comm (cwArcLen x ξ), boundaryCrossRatio, hηx_ξ, hξy_η, hηy_ξ, hξx_η]

theorem arcCrossRatioDist_eq_zero_iff {θ ξ η x y : CirclePt}
    (hx : x ∈ openCwArc η ξ) (hy : y ∈ openCwArc η ξ) (hθ : θ ∉ cwArc η ξ) :
    arcCrossRatioDist θ ξ η x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ arcCrossRatioDist_self θ ξ η x⟩
  obtain ⟨hηx_θ, hξx_θ⟩ := arcLenAvoiding_of_mem_openCwArc hx hθ
  obtain ⟨hηy_θ, hξy_θ⟩ := arcLenAvoiding_of_mem_openCwArc hy hθ
  rw [arcCrossRatioDist, hηx_θ, hξx_θ, hηy_θ, hξy_θ, abs_eq_zero, sub_eq_zero] at h
  have hpos_ηx : 0 < cwArcLen η x := (mem_openCwArc_iff.mp hx).1
  have hpos_ηy : 0 < cwArcLen η y := (mem_openCwArc_iff.mp hy).1
  have hadd_x := cwArcLen_add_of_le (mem_cwArc_iff_le.mp hx.1)
  have hadd_y := cwArcLen_add_of_le (mem_cwArc_iff_le.mp hy.1)
  have hpos_xξ : 0 < cwArcLen x ξ := by linarith [(mem_openCwArc_iff.mp hx).2]
  have hpos_yξ : 0 < cwArcLen y ξ := by linarith [(mem_openCwArc_iff.mp hy).2]
  have hdiv_eq : cwArcLen η x / cwArcLen x ξ = cwArcLen η y / cwArcLen y ξ :=
    Real.log_injOn_pos (div_pos hpos_ηx hpos_xξ) (div_pos hpos_ηy hpos_yξ) h
  have hmul : cwArcLen η x * cwArcLen y ξ = cwArcLen η y * cwArcLen x ξ :=
    (div_eq_div_iff hpos_xξ.ne' hpos_yξ.ne').mp hdiv_eq
  have hlen_eq : cwArcLen η x = cwArcLen η y := by
    have hpos_ηξ : 0 < cwArcLen η ξ := cwArcLen_pos_iff.mpr (openCwArc.ne hx)
    have hprod : cwArcLen η x * cwArcLen η ξ = cwArcLen η y * cwArcLen η ξ := by
      calc cwArcLen η x * cwArcLen η ξ
          = cwArcLen η x * (cwArcLen η y + cwArcLen y ξ) := by rw [hadd_y]
        _ = cwArcLen η x * cwArcLen η y + cwArcLen η x * cwArcLen y ξ := by ring
        _ = cwArcLen η x * cwArcLen η y + cwArcLen η y * cwArcLen x ξ := by rw [hmul]
        _ = cwArcLen η y * (cwArcLen η x + cwArcLen x ξ) := by ring
        _ = cwArcLen η y * cwArcLen η ξ := by rw [hadd_x]
    exact mul_right_cancel₀ hpos_ηξ.ne' hprod
  have hxy0 : cwArcLen x y = 0 := by
    have hadd := cwArcLen_add_of_le (le_of_eq hlen_eq)
    linarith
  exact cwArcLen_eq_zero_iff.mp hxy0

theorem arcCrossRatioDist_add_of_mem_arcAvoiding {θ ξ η x y z : CirclePt}
    (hx : x ∈ openCwArc η ξ) (hy : y ∈ openCwArc η ξ) (hz : z ∈ openCwArc η ξ)
    (hθ : θ ∉ cwArc η ξ) (hzxy : z ∈ arcAvoiding x y θ) :
    arcCrossRatioDist θ ξ η x z + arcCrossRatioDist θ ξ η z y = arcCrossRatioDist θ ξ η x y := by
  let φ : CirclePt → ℝ := fun w ↦ Real.log (arcLenAvoiding η w θ / arcLenAvoiding ξ w θ)
  have hmono : ∀ {u v : CirclePt}, u ∈ openCwArc η ξ → v ∈ openCwArc η ξ →
      u ∈ cwArc v ξ → φ v ≤ φ u := by
    intro u v hu hv huv
    obtain ⟨hηu, hξu⟩ := arcLenAvoiding_of_mem_openCwArc hu hθ
    obtain ⟨hηv, hξv⟩ := arcLenAvoiding_of_mem_openCwArc hv hθ
    have haddu := cwArcLen_add_of_le (mem_cwArc_iff_le.mp hu.1)
    have haddv := cwArcLen_add_of_le (mem_cwArc_iff_le.mp hv.1)
    have hpos_ηv : 0 < cwArcLen η v := (mem_openCwArc_iff.mp hv).1
    have hpos_uξ : 0 < cwArcLen u ξ := by linarith [(mem_openCwArc_iff.mp hu).2]
    have hv_le_u : cwArcLen η v ≤ cwArcLen η u := (mem_cwArc_right_iff_le hu hv).mp huv
    have hu_le_v : cwArcLen u ξ ≤ cwArcLen v ξ := by linarith
    simp only [φ, hηu, hξu, hηv, hξv]
    exact Real.log_le_log (div_pos hpos_ηv (lt_of_lt_of_le hpos_uξ hu_le_v))
      (div_le_div₀ (lt_of_lt_of_le hpos_ηv hv_le_u).le hv_le_u hpos_uξ hu_le_v)
  have hmain : ∀ {a b : CirclePt}, a ∈ openCwArc η ξ → b ∈ openCwArc η ξ →
      a ∈ cwArc b ξ → z ∈ arcAvoiding a b θ →
      arcCrossRatioDist θ ξ η a z + arcCrossRatioDist θ ξ η z b = arcCrossRatioDist θ ξ η a b := by
    intro a b ha hb hba hzab
    have hθa : θ ≠ a := fun h ↦ hθ (h ▸ ha.1)
    have hθb : θ ≠ b := fun h ↦ hθ (h ▸ hb.1)
    by_cases hab : a = b
    · subst hab
      have hza : z = a := by
        rw [arcAvoiding_def, cwArc_self] at hzab
        split_ifs at hzab <;> exact mem_singleton_iff.mp hzab
      subst hza; simp
    · have hba_sub : cwArc b a ⊆ cwArc η ξ := cwArc_sub_cwArc_of_openCwArc hb hba
      have hθ_not_ba : θ ∉ cwArc b a := fun h ↦ hθ (hba_sub h)
      have hθ_in_ab : θ ∈ cwArc a b := (not_mem_cwArc_iff (Ne.symm hab) hθb hθa).mp hθ_not_ba
      have hzba : z ∈ cwArc b a := by
        rw [arcAvoiding_def, ite_eq_left hθ_in_ab] at hzab; exact hzab
      have hzbξ : z ∈ cwArc b ξ := (cwArc_subset_cwArc_of_mem hba).1 hzba
      have hazξ : a ∈ cwArc z ξ := by
        have h1 := mem_cwArc_iff.mp hzba
        have h2 := mem_cwArc_iff.mp hba
        have h3 := mem_cwArc_iff.mp hzbξ
        exact mem_cwArc_iff.mpr (by linarith)
      have hφ1 : φ b ≤ φ z := hmono hz hb hzbξ
      have hφ2 : φ z ≤ φ a := hmono ha hz hazξ
      simp only [arcCrossRatioDist]
      change |φ a - φ z| + |φ z - φ b| = |φ a - φ b|
      rw [abs_of_nonneg (sub_nonneg.mpr hφ2), abs_of_nonneg (sub_nonneg.mpr hφ1),
        abs_of_nonneg (sub_nonneg.mpr (hφ1.trans hφ2))]
      ring
  by_cases hyx : x ∈ cwArc y ξ
  · exact hmain hx hy hyx hzxy
  · have hxyξ : y ∈ cwArc x ξ := by
      rw [mem_cwArc_right_iff_le hx hy, not_le] at hyx
      exact (mem_cwArc_right_iff_le hy hx).mpr hyx.le
    have hxy : x ≠ y := fun h ↦ hyx (h ▸ left_mem_cwArc y ξ)
    have hθx : θ ≠ x := fun h ↦ hθ (h ▸ hx.1)
    have hθy : θ ≠ y := fun h ↦ hθ (h ▸ hy.1)
    have hzyx : z ∈ arcAvoiding y x θ := by rwa [arcAvoiding_symm hxy hθx hθy] at hzxy
    rw [arcCrossRatioDist_symm θ ξ η x z, arcCrossRatioDist_symm θ ξ η z y,
      arcCrossRatioDist_symm θ ξ η x y, add_comm]
    exact hmain hy hx hxyξ hzyx

theorem arcCrossRatioDist_triangle {θ ξ η : CirclePt} (x y z : CirclePt) :
    arcCrossRatioDist θ ξ η x y ≤
      arcCrossRatioDist θ ξ η x z + arcCrossRatioDist θ ξ η z y := by
  simp only [arcCrossRatioDist]
  exact abs_sub_le _ _ _

private lemma continuousAt_log_arcRatio {θ ξ η w : CirclePt}
    (hw : w ∈ openCwArc η ξ) (hθ : θ ∉ cwArc η ξ) :
    ContinuousAt
      (fun q : CirclePt × CirclePt × CirclePt × CirclePt ↦
        Real.log (arcLenAvoiding q.2.2.1 q.2.2.2 q.1 / arcLenAvoiding q.2.1 q.2.2.2 q.1))
      (θ, ξ, η, w) := by
  have hθη : θ ≠ η := fun h ↦ hθ (h ▸ left_mem_cwArc η ξ)
  have hθξ : θ ≠ ξ := fun h ↦ hθ (h ▸ right_mem_cwArc η ξ)
  have hθw : θ ≠ w := fun h ↦ hθ (h ▸ hw.1)
  have hc_ηw : ContinuousAt
      (fun q : CirclePt × CirclePt × CirclePt × CirclePt ↦
        arcLenAvoiding q.2.2.1 q.2.2.2 q.1) (θ, ξ, η, w) :=
    ContinuousAt.comp (g := fun r : CirclePt × CirclePt × CirclePt ↦ arcLenAvoiding r.1 r.2.1 r.2.2)
      (f := fun q : CirclePt × CirclePt × CirclePt × CirclePt ↦ (q.2.2.1, q.2.2.2, q.1))
      (continuousAt_arcLenAvoiding (openCwArc.ne_left hw).symm hθη hθw)
      (continuous_snd.snd.fst.continuousAt.prodMk
        (continuous_snd.snd.snd.continuousAt.prodMk continuous_fst.continuousAt))
  have hc_ξw : ContinuousAt
      (fun q : CirclePt × CirclePt × CirclePt × CirclePt ↦
        arcLenAvoiding q.2.1 q.2.2.2 q.1) (θ, ξ, η, w) :=
    ContinuousAt.comp (g := fun r : CirclePt × CirclePt × CirclePt ↦ arcLenAvoiding r.1 r.2.1 r.2.2)
      (f := fun q : CirclePt × CirclePt × CirclePt × CirclePt ↦ (q.2.1, q.2.2.2, q.1))
      (continuousAt_arcLenAvoiding (openCwArc.ne_right hw).symm hθξ hθw)
      (continuous_snd.fst.continuousAt.prodMk
        (continuous_snd.snd.snd.continuousAt.prodMk continuous_fst.continuousAt))
  have hpos_ξw : arcLenAvoiding ξ w θ ≠ 0 :=
    (arcLenAvoiding_pos (openCwArc.ne_right hw).symm θ).ne'
  have hdiv_w : arcLenAvoiding η w θ / arcLenAvoiding ξ w θ ≠ 0 :=
    div_ne_zero (arcLenAvoiding_pos (openCwArc.ne_left hw).symm θ).ne' hpos_ξw
  exact ContinuousAt.comp (g := Real.log)
    (f := fun q : CirclePt × CirclePt × CirclePt × CirclePt ↦
      arcLenAvoiding q.2.2.1 q.2.2.2 q.1 / arcLenAvoiding q.2.1 q.2.2.2 q.1)
    (Real.continuousAt_log hdiv_w) (hc_ηw.div hc_ξw hpos_ξw)

theorem continuousAt_arcCrossRatioDist {θ ξ η x y : CirclePt}
    (hx : x ∈ openCwArc η ξ) (hy : y ∈ openCwArc η ξ) (hθ : θ ∉ cwArc η ξ) :
    ContinuousAt
      (fun p : CirclePt × CirclePt × CirclePt × CirclePt × CirclePt ↦
        arcCrossRatioDist p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (θ, ξ, η, x, y) := by
  let g : CirclePt × CirclePt × CirclePt × CirclePt → ℝ := fun q ↦
    Real.log (arcLenAvoiding q.2.2.1 q.2.2.2 q.1 / arcLenAvoiding q.2.1 q.2.2.2 q.1)
  have hx' : ContinuousAt
      (fun p : CirclePt × CirclePt × CirclePt × CirclePt × CirclePt ↦
        g (p.1, p.2.1, p.2.2.1, p.2.2.2.1))
      (θ, ξ, η, x, y) :=
    ContinuousAt.comp (g := g)
      (f := fun p : CirclePt × CirclePt × CirclePt × CirclePt × CirclePt ↦
        (p.1, p.2.1, p.2.2.1, p.2.2.2.1))
      (continuousAt_log_arcRatio hx hθ)
      (continuous_fst.continuousAt.prodMk (continuous_snd.fst.continuousAt.prodMk
        (continuous_snd.snd.fst.continuousAt.prodMk continuous_snd.snd.snd.fst.continuousAt)))
  have hy' : ContinuousAt
      (fun p : CirclePt × CirclePt × CirclePt × CirclePt × CirclePt ↦
        g (p.1, p.2.1, p.2.2.1, p.2.2.2.2))
      (θ, ξ, η, x, y) :=
    ContinuousAt.comp (g := g)
      (f := fun p : CirclePt × CirclePt × CirclePt × CirclePt × CirclePt ↦
        (p.1, p.2.1, p.2.2.1, p.2.2.2.2))
      (continuousAt_log_arcRatio hy hθ)
      (continuous_fst.continuousAt.prodMk (continuous_snd.fst.continuousAt.prodMk
        (continuous_snd.snd.fst.continuousAt.prodMk continuous_snd.snd.snd.snd.continuousAt)))
  exact (hx'.sub hy').abs

end Papers.arxiv_2311_05968
