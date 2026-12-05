module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.CubeBMO
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Normed $\mathrm{BMO}(\mathbb{R}^d)$ Banach Space and Reference-Cube Equivalence

This module formalizes the normed $\mathrm{BMO}(\mathbb{R}^d)$ functional
$\|f\|^*_{\mathrm{BMO}} = \|f\|_{\mathrm{BMO}} + |f_{Q_0}|$ anchored at the unit cube $Q_0$, proves
equivalence of the induced norms when replacing $Q_0$ by any other axis-parallel cube $Q_1$, and
constructs the quotient Banach space `NormedBMO d` modulo almost-everywhere equality in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.cubeBMONormAt`, `Papers.arxiv_2308_10887.cubeBMONorm`: normed
  $\mathrm{BMO}$ functionals anchored at an arbitrary reference cube $Q_0$ and at `unitCube d`.
* `Papers.arxiv_2308_10887.exists_cubeBMONormAt_equiv`: two-sided equivalence of reference-cube
  norms across arbitrary cubes $Q_1, Q_2$.
* `Papers.arxiv_2308_10887.NormedBMO`, `Papers.arxiv_2308_10887.instCompleteSpaceNormedBMO`,
  `Papers.arxiv_2308_10887.NormedBMO.liftCLM`: quotient Banach space of `MemCubeBMO` functions
  modulo almost-everywhere equality and bounded linear operator lifting.

## Source correspondence

* `main.tex`: §1.2 (`\label{e_df_osc1}`, normed
  $\mathrm{BMO}(\mathbb{R}^d)$ Banach space and equivalence across reference cubes).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_10887

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Normed $\mathrm{BMO}(\mathbb{R}^d)$ and reference-cube norm equivalence -/

/-- The normed $\mathrm{BMO}$ functional $\|f\|_{\mathrm{BMO}} + |f_{Q_0}|$ anchored at a reference
cube `Q₀`, valued in `ℝ≥0∞`. -/
noncomputable def cubeBMONormAt {d : ℕ} (Q₀ : Cube d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ≥0∞ :=
  cubeBMOSeminorm f + ‖cubeAvg f Q₀‖ₑ

/-- The canonical normed $\mathrm{BMO}$ functional
$\|f\|^*_{\mathrm{BMO}} = \|f\|_{\mathrm{BMO}} + |f_{Q_0}|$ anchored at `Q₀ = unitCube d`. -/
noncomputable def cubeBMONorm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  cubeBMONormAt (unitCube d) f

section NormedBMOFunctional

variable {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Unfolding identity for `cubeBMONormAt`. -/
theorem cubeBMONormAt_def (Q₀ : Cube d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMONormAt Q₀ f = cubeBMOSeminorm f + ‖cubeAvg f Q₀‖ₑ := rfl

/-- Unfolding identity for `cubeBMONorm`. -/
theorem cubeBMONorm_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMONorm f = cubeBMOSeminorm f + ‖cubeAvg f (unitCube d)‖ₑ := rfl

theorem cubeBMOSeminorm_le_cubeBMONormAt (Q₀ : Cube d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMOSeminorm f ≤ cubeBMONormAt Q₀ f := le_self_add

theorem enorm_cubeAvg_le_cubeBMONormAt (Q₀ : Cube d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ‖cubeAvg f Q₀‖ₑ ≤ cubeBMONormAt Q₀ f := le_add_self

theorem cubeBMOSeminorm_le_cubeBMONorm (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMOSeminorm f ≤ cubeBMONorm f := le_self_add

theorem enorm_cubeAvg_unitCube_le_cubeBMONorm (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ‖cubeAvg f (unitCube d)‖ₑ ≤ cubeBMONorm f := le_add_self

theorem cubeBMONormAt_congr_ae (Q₀ : Cube d) (h : f =ᵐ[volume] g) :
    cubeBMONormAt Q₀ f = cubeBMONormAt Q₀ g := by
  rw [cubeBMONormAt, cubeBMONormAt, cubeBMOSeminorm_congr_ae h, cubeAvg_congr_ae h]

theorem cubeBMONorm_congr_ae (h : f =ᵐ[volume] g) :
    cubeBMONorm f = cubeBMONorm g := cubeBMONormAt_congr_ae (unitCube d) h

@[simp]
theorem cubeBMONormAt_zero (Q₀ : Cube d) :
    cubeBMONormAt Q₀ (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by simp [cubeBMONormAt]

@[simp]
theorem cubeBMONorm_zero :
    cubeBMONorm (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := cubeBMONormAt_zero (unitCube d)

@[simp]
theorem cubeBMONormAt_const (Q₀ : Cube d) (b : ℝ) :
    cubeBMONormAt Q₀ (fun _ ↦ b) = ‖b‖ₑ := by simp [cubeBMONormAt]

@[simp]
theorem cubeBMONorm_const (b : ℝ) :
    cubeBMONorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ b) = ‖b‖ₑ :=
  cubeBMONormAt_const (unitCube d) b

@[simp]
theorem cubeBMONormAt_const_smul (Q₀ : Cube d) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMONormAt Q₀ (c • f) = ‖c‖ₑ * cubeBMONormAt Q₀ f := by
  rw [cubeBMONormAt, cubeBMONormAt, cubeBMOSeminorm_const_smul, cubeAvg_const_smul, eNorm_mul,
    mul_add]

@[simp]
theorem cubeBMONorm_const_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMONorm (c • f) = ‖c‖ₑ * cubeBMONorm f :=
  cubeBMONormAt_const_smul (unitCube d) c f

@[simp]
theorem cubeBMONormAt_neg (Q₀ : Cube d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMONormAt Q₀ (-f) = cubeBMONormAt Q₀ f := by
  simpa using cubeBMONormAt_const_smul Q₀ (-1 : ℝ) f

@[simp]
theorem cubeBMONorm_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMONorm (-f) = cubeBMONorm f := cubeBMONormAt_neg (unitCube d) f

/-- Subadditivity of `cubeBMONormAt` on locally integrable functions. -/
theorem cubeBMONormAt_add_le (Q₀ : Cube d) (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) :
    cubeBMONormAt Q₀ (f + g) ≤ cubeBMONormAt Q₀ f + cubeBMONormAt Q₀ g := by
  rw [cubeBMONormAt, cubeBMONormAt, cubeBMONormAt,
    cubeAvg_add (hf.integrableOn_isCompact Q₀.isCompact_toSet)
      (hg.integrableOn_isCompact Q₀.isCompact_toSet)]
  calc cubeBMOSeminorm (f + g) + ‖cubeAvg f Q₀ + cubeAvg g Q₀‖ₑ
      ≤ (cubeBMOSeminorm f + cubeBMOSeminorm g) + (‖cubeAvg f Q₀‖ₑ + ‖cubeAvg g Q₀‖ₑ) :=
        add_le_add (cubeBMOSeminorm_add_le hf.aestronglyMeasurable g) (eNorm_add_le _ _)
    _ = (cubeBMOSeminorm f + ‖cubeAvg f Q₀‖ₑ) + (cubeBMOSeminorm g + ‖cubeAvg g Q₀‖ₑ) := by
        ac_rfl

/-- Subadditivity of `cubeBMONorm` on locally integrable functions. -/
theorem cubeBMONorm_add_le (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    cubeBMONorm (f + g) ≤ cubeBMONorm f + cubeBMONorm g :=
  cubeBMONormAt_add_le (unitCube d) hf hg

/-- Subadditivity of `cubeBMONorm` for differences of locally integrable functions. -/
theorem cubeBMONorm_sub_le (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    cubeBMONorm (f - g) ≤ cubeBMONorm f + cubeBMONorm g := by
  simpa [sub_eq_add_neg] using cubeBMONorm_add_le hf hg.neg

/-- Membership in `MemCubeBMO` is equivalent to local integrability and finiteness of
`cubeBMONormAt Q₀`. -/
theorem memCubeBMO_iff_cubeBMONormAt (Q₀ : Cube d) :
    MemCubeBMO f ↔ LocallyIntegrable f volume ∧ cubeBMONormAt Q₀ f < ∞ := by
  refine and_congr_right fun _ ↦ ?_
  rw [cubeBMONormAt, ENNReal.add_lt_top]
  exact ⟨fun h ↦ ⟨h, eNorm_lt_top⟩, fun h ↦ h.1⟩

/-- Membership in `MemCubeBMO` is equivalent to local integrability and finiteness of
`cubeBMONorm`. -/
theorem memCubeBMO_iff_cubeBMONorm :
    MemCubeBMO f ↔ LocallyIntegrable f volume ∧ cubeBMONorm f < ∞ :=
  memCubeBMO_iff_cubeBMONormAt (unitCube d)

theorem MemCubeBMO.cubeBMONormAt_lt_top (hf : MemCubeBMO f) (Q₀ : Cube d) :
    cubeBMONormAt Q₀ f < ∞ := ((memCubeBMO_iff_cubeBMONormAt Q₀).1 hf).2

theorem MemCubeBMO.cubeBMONorm_lt_top (hf : MemCubeBMO f) : cubeBMONorm f < ∞ :=
  hf.cubeBMONormAt_lt_top (unitCube d)

theorem MemCubeBMO.cubeBMONorm_ne_top (hf : MemCubeBMO f) : cubeBMONorm f ≠ ∞ :=
  hf.cubeBMONorm_lt_top.ne

/-- Vanishing of `cubeBMONormAt Q₀ f` for a locally integrable function characterizes almost
everywhere vanishing. -/
theorem cubeBMONormAt_eq_zero_iff (Q₀ : Cube d) (hf : LocallyIntegrable f volume) :
    cubeBMONormAt Q₀ f = 0 ↔ f =ᵐ[volume] 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [cubeBMONormAt_congr_ae Q₀ h, cubeBMONormAt_zero]⟩
  rw [cubeBMONormAt, add_eq_zero, eNorm_eq_zero] at h
  rcases h with ⟨hsemi, havg⟩
  rcases eq_or_ne d 0 with rfl | hd
  · have hconst : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    have hf0 : f 0 = 0 := by rw [hconst, cubeAvg_const] at havg; exact havg
    exact .of_forall fun x ↦ by rw [hconst]; exact hf0
  · have : NeZero d := ⟨hd⟩
    obtain ⟨b, hb⟩ := (cubeBMOSeminorm_eq_zero_iff hf).1 hsemi
    have hb0 : b = 0 := by rw [cubeAvg_congr_ae hb, cubeAvg_const] at havg; exact havg
    subst hb0
    exact hb

/-- Vanishing of `cubeBMONorm f` for a locally integrable function characterizes almost everywhere
vanishing. -/
theorem cubeBMONorm_eq_zero_iff (hf : LocallyIntegrable f volume) :
    cubeBMONorm f = 0 ↔ f =ᵐ[volume] 0 :=
  cubeBMONormAt_eq_zero_iff (unitCube d) hf

/-- Changing the reference cube from `Q₂` to `Q₁` changes `cubeBMONormAt` by at most a positive
constant factor depending only on `Q₁`, `Q₂`, and `d`. -/
theorem exists_cubeBMONormAt_le (Q₁ Q₂ : Cube d) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
      LocallyIntegrable f volume → cubeBMONormAt Q₁ f ≤ C * cubeBMONormAt Q₂ f := by
  let L : ℝ := 2 * (‖Q₁.c‖ + ‖Q₂.c‖) + Q₁.ℓ + Q₂.ℓ
  have hL : 0 < L := by
    have := Q₁.ℓ_pos; have := Q₂.ℓ_pos
    positivity
  let Qbig : Cube d := ⟨0, L, hL⟩
  have hQ₁ : Q₁.toSet ⊆ Qbig.toSet := by
    rw [Cube.toSet_subset_toSet_iff]
    intro i
    simp only [Qbig]
    change |Q₁.c i - 0| + Q₁.ℓ / 2 ≤ L / 2
    have hc : |Q₁.c i| ≤ ‖Q₁.c‖ := abs_apply_le_norm Q₁.c i
    rw [sub_zero]
    linarith [norm_nonneg Q₂.c, Q₂.ℓ_pos]
  have hQ₂ : Q₂.toSet ⊆ Qbig.toSet := by
    rw [Cube.toSet_subset_toSet_iff]
    intro i
    simp only [Qbig]
    change |Q₂.c i - 0| + Q₂.ℓ / 2 ≤ L / 2
    have hc : |Q₂.c i| ≤ ‖Q₂.c‖ := abs_apply_le_norm Q₂.c i
    rw [sub_zero]
    linarith [norm_nonneg Q₁.c, Q₁.ℓ_pos]
  have hKnn : 0 ≤ 2 * (L / Q₁.ℓ) ^ d + 2 * (L / Q₂.ℓ) ^ d := by
    have := Q₁.ℓ_pos; have := Q₂.ℓ_pos
    positivity
  set K : ℝ≥0 := (2 * (L / Q₁.ℓ) ^ d + 2 * (L / Q₂.ℓ) ^ d).toNNReal
  refine ⟨1 + K, add_pos_of_pos_of_nonneg one_pos zero_le, fun {f} hf ↦ ?_⟩
  have hbig : IntegrableOn f Qbig.toSet volume := hf.integrableOn_isCompact Qbig.isCompact_toSet
  have hdiff : ‖cubeAvg f Q₁ - cubeAvg f Q₂‖ₑ ≤ K * cubeBMOSeminorm f := by
    have h1 := (enorm_cubeAvg_sub_le_of_subset hQ₁ hbig).trans
      (mul_le_mul_right (cubeOsc_le_cubeBMOSeminorm f Qbig) _)
    have h2 := (enorm_cubeAvg_sub_le_of_subset hQ₂ hbig).trans
      (mul_le_mul_right (cubeOsc_le_cubeBMOSeminorm f Qbig) _)
    have htri : ‖cubeAvg f Q₁ - cubeAvg f Q₂‖ₑ ≤
        ‖cubeAvg f Q₁ - cubeAvg f Qbig‖ₑ + ‖cubeAvg f Q₂ - cubeAvg f Qbig‖ₑ := by
      rw [eNorm_sub_rev (cubeAvg f Q₂)]
      simpa only [eDist_eq_eNorm_sub] using edist_triangle (cubeAvg f Q₁) (cubeAvg f Qbig) _
    refine (htri.trans (add_le_add h1 h2)).trans_eq ?_
    have h1nn : 0 ≤ (L / Q₁.ℓ) ^ d := pow_nonneg (div_nonneg hL.le Q₁.ℓ_nonneg) d
    have h2nn : 0 ≤ (L / Q₂.ℓ) ^ d := pow_nonneg (div_nonneg hL.le Q₂.ℓ_nonneg) d
    rw [← add_mul, ← ENNReal.ofReal_coe_nnreal,
      show (K : ℝ) = 2 * (L / Q₁.ℓ) ^ d + 2 * (L / Q₂.ℓ) ^ d from Real.coe_toNNReal _ hKnn,
      ENNReal.ofReal_add (mul_nonneg zero_le_two h1nn) (mul_nonneg zero_le_two h2nn),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have havg1 : ‖cubeAvg f Q₁‖ₑ ≤ K * cubeBMOSeminorm f + ‖cubeAvg f Q₂‖ₑ := by
    calc ‖cubeAvg f Q₁‖ₑ = ‖(cubeAvg f Q₁ - cubeAvg f Q₂) + cubeAvg f Q₂‖ₑ := by ring_nf
      _ ≤ ‖cubeAvg f Q₁ - cubeAvg f Q₂‖ₑ + ‖cubeAvg f Q₂‖ₑ := eNorm_add_le _ _
      _ ≤ K * cubeBMOSeminorm f + ‖cubeAvg f Q₂‖ₑ := add_le_add_left hdiff _
  calc cubeBMONormAt Q₁ f
      = cubeBMOSeminorm f + ‖cubeAvg f Q₁‖ₑ := rfl
    _ ≤ cubeBMOSeminorm f + (K * cubeBMOSeminorm f + ‖cubeAvg f Q₂‖ₑ) :=
        add_le_add_right havg1 _
    _ = ((1 + K : ℝ≥0) : ℝ≥0∞) * cubeBMOSeminorm f + ‖cubeAvg f Q₂‖ₑ := by
        push_cast; ring
    _ ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) * (cubeBMOSeminorm f + ‖cubeAvg f Q₂‖ₑ) := by
        rw [mul_add]
        gcongr
        exact le_mul_of_one_le_left' (by exact_mod_cast le_self_add)

/-- **Norm equivalence across reference cubes**: replacing `Q₁` by any other cube `Q₂` produces an
equivalent norm on locally integrable functions. -/
theorem exists_cubeBMONormAt_equiv (Q₁ Q₂ : Cube d) :
    ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
      LocallyIntegrable f volume →
      cubeBMONormAt Q₁ f ≤ C₁ * cubeBMONormAt Q₂ f ∧
        cubeBMONormAt Q₂ f ≤ C₂ * cubeBMONormAt Q₁ f := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_cubeBMONormAt_le Q₁ Q₂
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_cubeBMONormAt_le Q₂ Q₁
  exact ⟨C₁, C₂, hC₁, hC₂, fun hf ↦ ⟨hb₁ hf, hb₂ hf⟩⟩

/-- Local $L^1(Q)$ control by `cubeBMONorm`: on every cube `Q`, the restricted $L^1$ norm is
bounded by a dimensional-and-cube constant times `cubeBMONorm f`. -/
theorem exists_eLpNorm_one_restrict_le_cubeBMONorm (Q : Cube d) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
      LocallyIntegrable f volume →
      eLpNorm f 1 (volume.restrict Q.toSet) ≤ C * cubeBMONorm f := by
  obtain ⟨C₀, hC₀, hnorm⟩ := exists_cubeBMONormAt_le Q (unitCube d)
  let V : ℝ≥0 := (Q.ℓ ^ d).toNNReal
  have hV : 0 < V := Real.toNNReal_pos.2 (pow_pos Q.ℓ_pos d)
  have hV_eq : volume Q.toSet = V := by
    rw [Q.volume_toSet, ← ENNReal.ofReal_coe_nnreal,
      show (V : ℝ) = Q.ℓ ^ d from Real.coe_toNNReal _ (pow_nonneg Q.ℓ_nonneg d)]
  refine ⟨2 * V * C₀, by positivity, fun {f} hf ↦ ?_⟩
  have hfQ : IntegrableOn f Q.toSet volume := hf.integrableOn_isCompact Q.isCompact_toSet
  have hlav : ⨍⁻ x in Q.toSet, ‖f x‖ₑ ∂volume ≤ 2 * cubeBMONormAt Q f := by
    calc ⨍⁻ x in Q.toSet, ‖f x‖ₑ ∂volume
        ≤ ⨍⁻ x in Q.toSet, (‖f x - cubeAvg f Q‖ₑ + ‖cubeAvg f Q‖ₑ) ∂volume := by
          refine setLAverage_mono_ae Q.toSet (.of_forall fun x ↦ ?_)
          simpa using eNorm_add_le (f x - cubeAvg f Q) (cubeAvg f Q)
      _ = (⨍⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ∂volume) + ‖cubeAvg f Q‖ₑ := by
          rw [setLAverage_eq, lintegral_add_right _ measurable_const, setLIntegral_const,
            ENNReal.add_div, ENNReal.mul_div_cancel_right Q.volume_toSet_ne_zero
              Q.volume_toSet_ne_top, ← setLAverage_eq]
      _ ≤ 2 * cubeOsc f Q + ‖cubeAvg f Q‖ₑ :=
          add_le_add_left (setLAverage_sub_cubeAvg_le_two_mul_cubeOsc hfQ) _
      _ ≤ 2 * cubeBMOSeminorm f + 2 * ‖cubeAvg f Q‖ₑ :=
          add_le_add (mul_le_mul_right (cubeOsc_le_cubeBMOSeminorm f Q) 2)
            (le_mul_of_one_le_left' one_le_two)
      _ = 2 * cubeBMONormAt Q f := (mul_add _ _ _).symm
  calc eLpNorm f 1 (volume.restrict Q.toSet)
      = ∫⁻ x in Q.toSet, ‖f x‖ₑ ∂volume := eLpNorm_one_eq_lintegral_eNorm hfQ.aestronglyMeasurable
    _ = volume Q.toSet * ⨍⁻ x in Q.toSet, ‖f x‖ₑ ∂volume :=
        (measure_mul_setLAverage _ Q.volume_toSet_ne_top).symm
    _ ≤ V * (2 * (C₀ * cubeBMONorm f)) := by
        rw [hV_eq]
        exact mul_le_mul_right (hlav.trans (mul_le_mul_right (hnorm hf) 2)) _
    _ = ((2 * V * C₀ : ℝ≥0) : ℝ≥0∞) * cubeBMONorm f := by
        push_cast; ring

end NormedBMOFunctional

/-! ### The quotient Banach space `NormedBMO` -/

/-- The real submodule of locally integrable functions on $\mathbb{R}^d$ with finite cube BMO
seminorm. -/
def bmoSubmodule (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {f | MemCubeBMO f}
  zero_mem' := memCubeBMO_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- The submodule of `bmoSubmodule d` consisting of functions equal to `0` almost everywhere. -/
def aeZeroBMOSubmodule (d : ℕ) : Submodule ℝ (bmoSubmodule d) where
  carrier := {f | (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact Filter.EventuallyEq.rfl
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    filter_upwards [ha, hb] with x hx hy
    change a.1 x + b.1 x = 0
    have hx' : a.1 x = 0 := hx
    have hy' : b.1 x = 0 := hy
    rw [hx', hy', add_zero]
  smul_mem' c {a} ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    filter_upwards [ha] with x hx
    change c * a.1 x = 0
    have hx' : a.1 x = 0 := hx
    rw [hx', mul_zero]

/-- The quotient Banach space $\mathrm{BMO}(\mathbb{R}^d)$ of functions in `MemCubeBMO` modulo
almost-everywhere equality with respect to Lebesgue measure, equipped with the norm
$\|f\|^*_{\mathrm{BMO}} = \|f\|_{\mathrm{BMO}} + |f_{Q_0}|$. -/
structure NormedBMO (d : ℕ) where
  /-- Constructor from the underlying quotient module. -/
  ofQuot ::
  /-- The underlying quotient element modulo almost-everywhere equality. -/
  toQuot : bmoSubmodule d ⧸ aeZeroBMOSubmodule d

section NormedBMOSpace

variable {d : ℕ}

theorem NormedBMO.toQuot_injective :
    Function.Injective (NormedBMO.toQuot (d := d)) := fun x y h ↦ by
  cases x; cases y; congr

instance instZeroNormedBMO : Zero (NormedBMO d) := ⟨⟨0⟩⟩
instance instAddNormedBMO : Add (NormedBMO d) := ⟨fun x y ↦ ⟨x.toQuot + y.toQuot⟩⟩
instance instNegNormedBMO : Neg (NormedBMO d) := ⟨fun x ↦ ⟨-x.toQuot⟩⟩
instance instSubNormedBMO : Sub (NormedBMO d) := ⟨fun x y ↦ ⟨x.toQuot - y.toQuot⟩⟩
instance instSMulNatNormedBMO : SMul ℕ (NormedBMO d) := ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩
instance instSMulIntNormedBMO : SMul ℤ (NormedBMO d) := ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩
instance instSMulRealNormedBMO : SMul ℝ (NormedBMO d) := ⟨fun c x ↦ ⟨c • x.toQuot⟩⟩

instance instAddCommGroupNormedBMO : AddCommGroup (NormedBMO d) :=
  Function.Injective.addCommGroup NormedBMO.toQuot NormedBMO.toQuot_injective rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleRealNormedBMO : Module ℝ (NormedBMO d) :=
  Function.Injective.module ℝ
    { toFun := NormedBMO.toQuot
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    NormedBMO.toQuot_injective
    (fun _ _ ↦ rfl)

/-- Equivalence class in `NormedBMO d` of a function `f` satisfying `MemCubeBMO f`. -/
def NormedBMO.mk (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : MemCubeBMO f) : NormedBMO d :=
  ⟨Submodule.Quotient.mk ⟨f, hf⟩⟩

/-- Two `MemCubeBMO` functions represent the same element of `NormedBMO d` if and only if they
agree almost everywhere with respect to Lebesgue measure. -/
@[simp]
theorem NormedBMO.mk_eq_mk {f g : EuclideanSpace ℝ (Fin d) → ℝ} {hf : MemCubeBMO f}
    {hg : MemCubeBMO g} :
    NormedBMO.mk f hf = NormedBMO.mk g hg ↔ f =ᵐ[volume] g := by
  rw [NormedBMO.mk, NormedBMO.mk, NormedBMO.ofQuot.injEq, Submodule.Quotient.eq]
  change (f - g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 ↔ f =ᵐ[volume] g
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with x hx
    exact sub_eq_zero.1 hx
  · filter_upwards [h] with x hx
    simp [hx]

/-- Every element of `NormedBMO d` is represented by some `MemCubeBMO` function. -/
theorem NormedBMO.mk_surjective (x : NormedBMO d) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : MemCubeBMO f), NormedBMO.mk f hf = x := by
  obtain ⟨⟨f, hf⟩, hq⟩ := Quotient.exists_rep x.toQuot
  exact ⟨f, hf, NormedBMO.toQuot_injective hq⟩

/-- Quotient induction principle for `NormedBMO d`. -/
theorem NormedBMO.induction_on {motive : NormedBMO d → Prop} (x : NormedBMO d)
    (mk : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : MemCubeBMO f), motive (NormedBMO.mk f hf)) :
    motive x := by
  obtain ⟨f, hf, rfl⟩ := NormedBMO.mk_surjective x
  exact mk f hf

@[simp]
theorem NormedBMO.mk_zero :
    NormedBMO.mk (0 : EuclideanSpace ℝ (Fin d) → ℝ) memCubeBMO_zero = 0 := rfl

@[simp]
theorem NormedBMO.mk_add {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemCubeBMO f)
    (hg : MemCubeBMO g) :
    NormedBMO.mk (f + g) (hf.add hg) = NormedBMO.mk f hf + NormedBMO.mk g hg := rfl

@[simp]
theorem NormedBMO.mk_neg {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemCubeBMO f) :
    NormedBMO.mk (-f) hf.neg = -NormedBMO.mk f hf := rfl

@[simp]
theorem NormedBMO.mk_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemCubeBMO f)
    (hg : MemCubeBMO g) :
    NormedBMO.mk (f - g) (hf.sub hg) = NormedBMO.mk f hf - NormedBMO.mk g hg := rfl

@[simp]
theorem NormedBMO.mk_smul (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemCubeBMO f) :
    NormedBMO.mk (c • f) (hf.const_smul c) = c • NormedBMO.mk f hf := rfl

theorem ae_eq_of_quotient_equiv {u v : bmoSubmodule d}
    (h : (Submodule.quotientRel (aeZeroBMOSubmodule d)) u v) :
    (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] v := by
  rw [Submodule.quotientRel_def] at h
  change (fun x ↦ u.1 x - v.1 x) =ᵐ[volume] 0 at h
  filter_upwards [h] with x hx
  exact sub_eq_zero.1 hx

/-- The norm $\|f\|^*_{\mathrm{BMO}} = (\mathrm{cubeBMONorm}\ f).\mathrm{toReal}$ on
`NormedBMO d`. -/
noncomputable instance instNormNormedBMO : Norm (NormedBMO d) where
  norm x := Quotient.liftOn x.toQuot (fun u ↦ (cubeBMONorm u.1).toReal) fun _ _ h ↦
    congrArg ENNReal.toReal (cubeBMONorm_congr_ae (ae_eq_of_quotient_equiv h))

@[simp]
theorem NormedBMO.norm_mk (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : MemCubeBMO f) :
    ‖NormedBMO.mk f hf‖ = (cubeBMONorm f).toReal := rfl

theorem normedBMOCore : NormedSpace.Core ℝ (NormedBMO d) where
  norm_nonneg x := by
    induction x using NormedBMO.induction_on with
    | mk f hf => rw [NormedBMO.norm_mk]; exact ENNReal.toReal_nonneg
  norm_smul c x := by
    induction x using NormedBMO.induction_on with
    | mk f hf =>
      rw [← NormedBMO.mk_smul, NormedBMO.norm_mk, NormedBMO.norm_mk, cubeBMONorm_const_smul,
        ENNReal.toReal_mul, toReal_eNorm]
  norm_triangle x y := by
    induction x using NormedBMO.induction_on with
    | mk f hf =>
      induction y using NormedBMO.induction_on with
      | mk g hg =>
        rw [← NormedBMO.mk_add, NormedBMO.norm_mk, NormedBMO.norm_mk, NormedBMO.norm_mk,
          ← ENNReal.toReal_add hf.cubeBMONorm_ne_top hg.cubeBMONorm_ne_top]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨hf.cubeBMONorm_ne_top, hg.cubeBMONorm_ne_top⟩)
          (cubeBMONorm_add_le hf.1 hg.1)
  norm_eq_zero_iff x := by
    induction x using NormedBMO.induction_on with
    | mk f hf =>
      rw [NormedBMO.norm_mk, ← NormedBMO.mk_zero, NormedBMO.mk_eq_mk,
        ENNReal.toReal_eq_zero_iff, or_iff_left hf.cubeBMONorm_ne_top]
      exact cubeBMONorm_eq_zero_iff hf.1

/-- Normed additive commutative group structure on `NormedBMO d`. -/
noncomputable instance instNormedAddCommGroupNormedBMO : NormedAddCommGroup (NormedBMO d) :=
  NormedAddCommGroup.ofCore normedBMOCore

/-- Real normed vector space structure on `NormedBMO d`. -/
noncomputable instance instNormedSpaceNormedBMO : NormedSpace ℝ (NormedBMO d) :=
  NormedSpace.ofCore normedBMOCore

@[simp]
theorem NormedBMO.enorm_mk (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : MemCubeBMO f) :
    ‖NormedBMO.mk f hf‖ₑ = cubeBMONorm f := by
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, NormedBMO.norm_mk,
    ENNReal.ofReal_toReal hf.cubeBMONorm_ne_top]

/-- The homogeneous BMO seminorm lifted to `NormedBMO d`. -/
noncomputable def NormedBMO.seminorm (x : NormedBMO d) : ℝ≥0∞ :=
  Quotient.liftOn x.toQuot (fun u ↦ cubeBMOSeminorm u.1) fun _ _ h ↦
    cubeBMOSeminorm_congr_ae (ae_eq_of_quotient_equiv h)

@[simp]
theorem NormedBMO.seminorm_mk (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : MemCubeBMO f) :
    (NormedBMO.mk f hf).seminorm = cubeBMOSeminorm f := rfl

/-- Cube integral average lifted to `NormedBMO d`. -/
noncomputable def NormedBMO.avg (x : NormedBMO d) (Q : Cube d) : ℝ :=
  Quotient.liftOn x.toQuot (fun u ↦ cubeAvg u.1 Q) fun _ _ h ↦
    cubeAvg_congr_ae (ae_eq_of_quotient_equiv h) Q

@[simp]
theorem NormedBMO.avg_mk (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : MemCubeBMO f) (Q : Cube d) :
    (NormedBMO.mk f hf).avg Q = cubeAvg f Q := rfl

/-- Canonical representative function of an element of `NormedBMO d`. -/
noncomputable def NormedBMO.rep (x : NormedBMO d) : EuclideanSpace ℝ (Fin d) → ℝ :=
  x.toQuot.out.1

/-- The canonical representative `x.rep` belongs to `MemCubeBMO`. -/
theorem NormedBMO.memCubeBMO_rep (x : NormedBMO d) : MemCubeBMO x.rep := x.toQuot.out.2

@[simp]
theorem NormedBMO.mk_rep (x : NormedBMO d) :
    NormedBMO.mk x.rep x.memCubeBMO_rep = x := by
  change NormedBMO.ofQuot (Submodule.Quotient.mk x.toQuot.out) = x
  cases x
  simp

/-- Continuous linear lift of a bounded almost-everywhere-compatible linear map on `MemCubeBMO`
representatives to the Banach space `NormedBMO d`. -/
noncomputable def NormedBMO.liftCLM
    (T : (f : EuclideanSpace ℝ (Fin d) → ℝ) → MemCubeBMO f → EuclideanSpace ℝ (Fin d) → ℝ)
    (hBMO : ∀ f hf, MemCubeBMO (T f hf))
    (hcongr : ∀ {f g} (hf : MemCubeBMO f) (hg : MemCubeBMO g),
      f =ᵐ[volume] g → T f hf =ᵐ[volume] T g hg)
    (hadd : ∀ {f g} (hf : MemCubeBMO f) (hg : MemCubeBMO g),
      T (f + g) (hf.add hg) =ᵐ[volume] T f hf + T g hg)
    (hsmul : ∀ (c : ℝ) {f} (hf : MemCubeBMO f),
      T (c • f) (hf.const_smul c) =ᵐ[volume] c • T f hf)
    {C : ℝ≥0} (hbound : ∀ f (hf : MemCubeBMO f), cubeBMONorm (T f hf) ≤ C * cubeBMONorm f) :
    NormedBMO d →L[ℝ] NormedBMO d :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ NormedBMO.mk (T x.rep x.memCubeBMO_rep) (hBMO x.rep x.memCubeBMO_rep)
      map_add' := fun x y ↦ by
        have hxy : (x + y).rep =ᵐ[volume] x.rep + y.rep :=
          NormedBMO.mk_eq_mk.1 <| by
            rw [NormedBMO.mk_add x.memCubeBMO_rep y.memCubeBMO_rep,
              NormedBMO.mk_rep, NormedBMO.mk_rep, NormedBMO.mk_rep]
        rw [← NormedBMO.mk_add, NormedBMO.mk_eq_mk]
        exact (hcongr _ _ hxy).trans (hadd (x.memCubeBMO_rep) (y.memCubeBMO_rep))
      map_smul' := fun c x ↦ by
        have hcx : (c • x).rep =ᵐ[volume] c • x.rep :=
          NormedBMO.mk_eq_mk.1 <| by
            rw [NormedBMO.mk_smul c x.memCubeBMO_rep, NormedBMO.mk_rep, NormedBMO.mk_rep]
        simp only [RingHom.id_apply, ← NormedBMO.mk_smul, NormedBMO.mk_eq_mk]
        exact (hcongr _ _ hcx).trans (hsmul c (x.memCubeBMO_rep)) }
    C
    fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [← NormedBMO.mk_rep x]
      rw [NormedBMO.norm_mk, NormedBMO.norm_mk]
      have hb := hbound x.rep x.memCubeBMO_rep
      have htop : (C : ℝ≥0∞) * cubeBMONorm x.rep ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.coe_lt_top.ne x.memCubeBMO_rep.cubeBMONorm_ne_top
      simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono htop hb

@[simp]
theorem NormedBMO.liftCLM_mk
    (T : (f : EuclideanSpace ℝ (Fin d) → ℝ) → MemCubeBMO f → EuclideanSpace ℝ (Fin d) → ℝ)
    (hBMO : ∀ f hf, MemCubeBMO (T f hf))
    (hcongr : ∀ {f g} (hf : MemCubeBMO f) (hg : MemCubeBMO g),
      f =ᵐ[volume] g → T f hf =ᵐ[volume] T g hg)
    (hadd : ∀ {f g} (hf : MemCubeBMO f) (hg : MemCubeBMO g),
      T (f + g) (hf.add hg) =ᵐ[volume] T f hf + T g hg)
    (hsmul : ∀ (c : ℝ) {f} (hf : MemCubeBMO f),
      T (c • f) (hf.const_smul c) =ᵐ[volume] c • T f hf)
    {C : ℝ≥0} (hbound : ∀ f (hf : MemCubeBMO f), cubeBMONorm (T f hf) ≤ C * cubeBMONorm f)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : MemCubeBMO f) :
    NormedBMO.liftCLM T hBMO hcongr hadd hsmul hbound (NormedBMO.mk f hf) =
      NormedBMO.mk (T f hf) (hBMO f hf) := by
  change NormedBMO.mk (T (NormedBMO.mk f hf).rep _) _ = NormedBMO.mk (T f hf) (hBMO f hf)
  rw [NormedBMO.mk_eq_mk]
  refine hcongr _ _ ?_
  rw [← @NormedBMO.mk_eq_mk d _ _ (NormedBMO.mk f hf).memCubeBMO_rep hf, NormedBMO.mk_rep]

/-! ### Completeness of `NormedBMO` -/

/-- **Completeness of normed $\mathrm{BMO}(\mathbb{R}^d)$**: `NormedBMO d` is a Banach space. -/
instance instCompleteSpaceNormedBMO : CompleteSpace (NormedBMO d) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  classical
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ (u n).rep
  have hg : ∀ n, MemCubeBMO (g n) := fun n ↦ (u n).memCubeBMO_rep
  have hmk : ∀ n, NormedBMO.mk (g n) (hg n) = u n := fun n ↦ NormedBMO.mk_rep (u n)
  have hdist : ∀ n m, dist (u n) (u m) = (cubeBMONorm (g n - g m)).toReal := fun n m ↦ by
    rw [dist_eq_norm, ← hmk n, ← hmk m, ← NormedBMO.mk_sub, NormedBMO.norm_mk]
  have hg_memLp : ∀ n (Q : Cube d), MemLp (g n) 1 (volume.restrict Q.toSet) := fun n Q ↦
    memLp_one_iff_integrable.2 ((hg n).integrableOn_cube Q)
  have hL1_conv : ∀ k : ℕ, ∃ F : Lp ℝ 1 (volume.restrict (concentricCube d k).toSet),
      Tendsto (fun n ↦ (hg_memLp n (concentricCube d k)).toLp (g n)) atTop (𝓝 F) := by
    intro k
    set Qk := concentricCube d k
    obtain ⟨Ck, _, hCk⟩ := exists_eLpNorm_one_restrict_le_cubeBMONorm Qk
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hε' : 0 < ε / ((Ck : ℝ) + 1) := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := hu (ε / ((Ck : ℝ) + 1)) hε'
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm, ← MemLp.toLp_sub (hg_memLp n Qk) (hg_memLp m Qk), Lp.norm_toLp]
    have hle := hCk ((hg n).sub (hg m)).1
    have hfin : (Ck : ℝ≥0∞) * cubeBMONorm (g n - g m) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_lt_top.ne ((hg n).sub (hg m)).cubeBMONorm_ne_top
    have hreal : (eLpNorm (g n - g m) 1 (volume.restrict Qk.toSet)).toReal ≤
        (Ck : ℝ) * (cubeBMONorm (g n - g m)).toReal := by
      simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hle
    calc (eLpNorm (g n - g m) 1 (volume.restrict Qk.toSet)).toReal
        ≤ (Ck : ℝ) * dist (u n) (u m) := by rwa [hdist]
      _ ≤ ((Ck : ℝ) + 1) * dist (u n) (u m) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ((Ck : ℝ) + 1) * (ε / ((Ck : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left (hN n hn m hm) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  choose F hF using hL1_conv
  have hF_eLp : ∀ k : ℕ, Tendsto
      (fun n ↦ eLpNorm (fun x ↦ g n x - F k x) 1
        (volume.restrict (concentricCube d k).toSet)) atTop (𝓝 0) := by
    intro k
    have hnorm0 : Tendsto
        (fun n ↦ ‖(hg_memLp n (concentricCube d k)).toLp (g n) - F k‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (hF k)
    have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm0
    rw [Function.comp_def, ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr' (Eventually.of_forall fun n ↦ ?_)
    have hsub_ae : (↑((hg_memLp n (concentricCube d k)).toLp (g n) - F k) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (concentricCube d k).toSet]
        fun x ↦ g n x - F k x :=
      (Lp.coeFn_sub _ _).trans
        ((MemLp.coeFn_toLp (hg_memLp n (concentricCube d k))).sub Filter.EventuallyEq.rfl)
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae hsub_ae]
  have hF_compat : ∀ {k m : ℕ}, k ≤ m →
      (F m : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (concentricCube d k).toSet]
        (F k : EuclideanSpace ℝ (Fin d) → ℝ) := by
    intro k m hkm
    set Qk := concentricCube d k
    set Qm := concentricCube d m
    have hsub : Qk.toSet ⊆ Qm.toSet := concentricCube_mono hkm
    have hzero : Tendsto (fun _ : ℕ ↦
        eLpNorm (fun x ↦ (F m : EuclideanSpace ℝ (Fin d) → ℝ) x - F k x) 1
          (volume.restrict Qk.toSet)) atTop (𝓝 0) := by
      have hadd0 : Tendsto (fun n : ℕ ↦
          eLpNorm (fun x ↦ g n x - F m x) 1 (volume.restrict Qm.toSet) +
            eLpNorm (fun x ↦ g n x - F k x) 1 (volume.restrict Qk.toSet)) atTop (𝓝 0) := by
        simpa [add_zero] using (hF_eLp m).add (hF_eLp k)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hadd0
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
      calc eLpNorm (fun x ↦ F m x - F k x) 1 (volume.restrict Qk.toSet)
          = eLpNorm ((fun x ↦ F m x - g n x) + (fun x ↦ g n x - F k x)) 1
              (volume.restrict Qk.toSet) := by
            congr 1; ext x; simp
        _ ≤ eLpNorm (fun x ↦ F m x - g n x) 1 (volume.restrict Qk.toSet) +
              eLpNorm (fun x ↦ g n x - F k x) 1 (volume.restrict Qk.toSet) :=
            eLpNorm_add_le le_rfl
        _ ≤ eLpNorm (fun x ↦ g n x - F m x) 1 (volume.restrict Qm.toSet) +
              eLpNorm (fun x ↦ g n x - F k x) 1 (volume.restrict Qk.toSet) := by
            gcongr
            rw [eLpNorm_one_eq_lintegral_eNorm
                  (f := fun x ↦ (F m : EuclideanSpace ℝ (Fin d) → ℝ) x - g n x)
                  ((Lp.aestronglyMeasurable (F m)).mono_set hsub |>.sub
                    (hg_memLp n Qk).aestronglyMeasurable),
                eLpNorm_one_eq_lintegral_eNorm
                  (f := fun x ↦ g n x - (F m : EuclideanSpace ℝ (Fin d) → ℝ) x)
                  ((hg_memLp n Qm).aestronglyMeasurable.sub (Lp.aestronglyMeasurable (F m)))]
            refine (lintegral_mono fun x ↦ ?_).trans (lintegral_mono_set hsub)
            exact (eNorm_sub_rev _ _).le
    have heq0 : eLpNorm (fun x ↦ (F m : EuclideanSpace ℝ (Fin d) → ℝ) x - F k x) 1
        (volume.restrict Qk.toSet) = 0 := tendsto_const_nhds_iff.1 hzero
    filter_upwards [(eLpNorm_eq_zero_iff (p := (1 : ℝ≥0∞)) one_ne_zero).1 heq0] with x hx
    exact sub_eq_zero.1 hx
  have hex_mem : ∀ x : EuclideanSpace ℝ (Fin d), ∃ k : ℕ, x ∈ (concentricCube d k).toSet :=
    fun x ↦ mem_iUnion.1 (eq_univ_iff_forall.1 iUnion_concentricCube_toSet x)
  let k₀ : EuclideanSpace ℝ (Fin d) → ℕ := fun x ↦ Nat.find (hex_mem x)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (F (k₀ x) : EuclideanSpace ℝ (Fin d) → ℝ) x
  have hf_ae : ∀ m : ℕ,
      f =ᵐ[volume.restrict (concentricCube d m).toSet] (F m : EuclideanSpace ℝ (Fin d) → ℝ) := by
    intro m
    have hall : ∀ j ∈ Finset.range (m + 1),
        ∀ᵐ x ∂volume, x ∈ (concentricCube d j).toSet →
          (F m : EuclideanSpace ℝ (Fin d) → ℝ) x = F j x := by
      intro j hj
      exact (ae_restrict_iff' (concentricCube d j).measurableSet_toSet).1
        (hF_compat (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    rw [Filter.EventuallyEq, ae_restrict_iff' (concentricCube d m).measurableSet_toSet]
    filter_upwards [(eventually_all_finset (Finset.range (m + 1))).2 hall] with x hx hxm
    have hle : k₀ x ≤ m := Nat.find_min' (hex_mem x) hxm
    have hmem : x ∈ (concentricCube d (k₀ x)).toSet := Nat.find_spec (hex_mem x)
    exact (hx (k₀ x) (Finset.mem_range.2 (Nat.lt_succ_of_le hle)) hmem).symm
  have hf_cube : ∀ Q : Cube d, IntegrableOn f Q.toSet volume ∧
      Tendsto (fun n ↦ eLpNorm (g n - f) 1 (volume.restrict Q.toSet)) atTop (𝓝 0) := by
    intro Q
    obtain ⟨m, hm⟩ := Q.exists_toSet_subset_concentricCube
    have hFm_int : IntegrableOn (F m : EuclideanSpace ℝ (Fin d) → ℝ)
        (concentricCube d m).toSet volume :=
      memLp_one_iff_integrable.1 (Lp.memLp (F m))
    have hf_int_m : IntegrableOn f (concentricCube d m).toSet volume :=
      hFm_int.congr_fun_ae (hf_ae m).symm
    refine ⟨hf_int_m.mono_set hm, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hF_eLp m)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
    have hae_sub : (g n - f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (concentricCube d m).toSet] fun x ↦ g n x - F m x :=
      Filter.EventuallyEq.rfl.sub (hf_ae m)
    have hgn_f_m : AEStronglyMeasurable (g n - f) (volume.restrict (concentricCube d m).toSet) :=
      (hg_memLp n (concentricCube d m)).aestronglyMeasurable.sub hf_int_m.aestronglyMeasurable
    calc eLpNorm (g n - f) 1 (volume.restrict Q.toSet)
        ≤ eLpNorm (g n - f) 1 (volume.restrict (concentricCube d m).toSet) := by
          rw [eLpNorm_one_eq_lintegral_eNorm (hgn_f_m.mono_set hm),
            eLpNorm_one_eq_lintegral_eNorm hgn_f_m]
          exact lintegral_mono_set hm
      _ = eLpNorm (fun x ↦ g n x - F m x) 1 (volume.restrict (concentricCube d m).toSet) :=
          eLpNorm_congr_ae hae_sub
  have hf_loc : LocallyIntegrable f volume := by
    refine locallyIntegrable_iff.2 fun K hK ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact integrableOn_empty
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (Classical.arbitrary _)
    let Q : Cube d := ⟨Classical.arbitrary _, 2 * max R 1, by positivity⟩
    have hhalf : max R 1 ≤ Q.ℓ / 2 := by simp [Q]
    have hKQ : K ⊆ Q.toSet := hR.trans <| (closedBall_subset_closedBall
      (le_max_left R 1)).trans
        ((closedBall_subset_closedBall hhalf).trans Q.closedBall_subset_toSet)
    exact (hf_cube Q).1.mono_set hKQ
  have h_lim_bound : ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      cubeBMONorm (g n - f) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    set Q₀ := unitCube d
    have h_lavg0 : ∀ Q : Cube d,
        Tendsto (fun p ↦ ⨍⁻ x in Q.toSet, ‖g p x - f x‖ₑ ∂volume) atTop (𝓝 0) := by
      intro Q
      have h1 := ENNReal.Tendsto.div_const (hf_cube Q).2 (Or.inr Q.volume_toSet_ne_zero)
      rw [ENNReal.zero_div] at h1
      refine h1.congr fun p ↦ ?_
      have hmeas : AEStronglyMeasurable (g p - f) (volume.restrict Q.toSet) :=
        ((hg p).integrableOn_cube Q).aestronglyMeasurable.sub (hf_cube Q).1.aestronglyMeasurable
      rw [setLAverage_eq, eLpNorm_one_eq_lintegral_eNorm hmeas]
      rfl
    have hQ_bound : ∀ Q : Cube d,
        cubeOsc (g n - f) Q + ‖cubeAvg (g n - f) Q₀‖ₑ ≤ ENNReal.ofReal ε := by
      intro Q
      have h_rhs : Tendsto (fun p ↦ ENNReal.ofReal ε +
          (⨍⁻ x in Q.toSet, ‖g p x - f x‖ₑ ∂volume) +
          (⨍⁻ x in Q₀.toSet, ‖g p x - f x‖ₑ ∂volume)) atTop (𝓝 (ENNReal.ofReal ε)) := by
        simpa using (tendsto_const_nhds.add (h_lavg0 Q)).add (h_lavg0 Q₀)
      refine ge_of_tendsto h_rhs (eventually_atTop.2 ⟨N, fun p hp ↦ ?_⟩)
      have hnp : cubeBMONorm (g n - g p) ≤ ENNReal.ofReal ε := by
        have hlt := (hN n hn p hp).le
        rw [hdist] at hlt
        rw [← ENNReal.ofReal_toReal ((hg n).sub (hg p)).cubeBMONorm_ne_top]
        exact ENNReal.ofReal_le_ofReal hlt
      have hsplit : g n - f = (g n - g p) + (g p - f) := by ext x; simp
      have hosc : cubeOsc (g n - f) Q ≤
          cubeOsc (g n - g p) Q + ⨍⁻ x in Q.toSet, ‖g p x - f x‖ₑ ∂volume := by
        rw [hsplit]
        refine (cubeOsc_add_le ((hg n).sub (hg p)).1.aestronglyMeasurable.restrict _).trans ?_
        refine add_le_add_right ?_ _
        simpa using cubeOsc_le (g p - f) Q 0
      have havg : ‖cubeAvg (g n - f) Q₀‖ₑ ≤
          ‖cubeAvg (g n - g p) Q₀‖ₑ + ⨍⁻ x in Q₀.toSet, ‖g p x - f x‖ₑ ∂volume := by
        rw [hsplit, cubeAvg_add (((hg n).sub (hg p)).integrableOn_cube Q₀)
          (((hg p).1.sub hf_loc).integrableOn_isCompact Q₀.isCompact_toSet)]
        exact (eNorm_add_le _ _).trans (add_le_add_right (enorm_cubeAvg_le (g p - f) Q₀) _)
      calc cubeOsc (g n - f) Q + ‖cubeAvg (g n - f) Q₀‖ₑ
          ≤ (cubeOsc (g n - g p) Q + ⨍⁻ x in Q.toSet, ‖g p x - f x‖ₑ ∂volume) +
              (‖cubeAvg (g n - g p) Q₀‖ₑ + ⨍⁻ x in Q₀.toSet, ‖g p x - f x‖ₑ ∂volume) :=
            add_le_add hosc havg
        _ = (cubeOsc (g n - g p) Q + ‖cubeAvg (g n - g p) Q₀‖ₑ) +
              (⨍⁻ x in Q.toSet, ‖g p x - f x‖ₑ ∂volume) +
              (⨍⁻ x in Q₀.toSet, ‖g p x - f x‖ₑ ∂volume) := by ac_rfl
        _ ≤ ENNReal.ofReal ε + (⨍⁻ x in Q.toSet, ‖g p x - f x‖ₑ ∂volume) +
              (⨍⁻ x in Q₀.toSet, ‖g p x - f x‖ₑ ∂volume) := by
            gcongr
            exact (add_le_add_left (cubeOsc_le_cubeBMOSeminorm _ Q) _).trans hnp
    have : Nonempty (Cube d) := ⟨unitCube d⟩
    rw [cubeBMONorm, cubeBMONormAt, cubeBMOSeminorm_def, ENNReal.iSup_add]
    exact iSup_le hQ_bound
  obtain ⟨N₀, hN₀⟩ := h_lim_bound one_pos
  have hdiff_bmo : MemCubeBMO (g N₀ - f) :=
    memCubeBMO_iff_cubeBMONorm.2
      ⟨(hg N₀).1.sub hf_loc, (hN₀ N₀ le_rfl).trans_lt ENNReal.ofReal_lt_top⟩
  have hf_bmo : MemCubeBMO f := by
    have : f = g N₀ - (g N₀ - f) := by ext x; simp
    rw [this]
    exact (hg N₀).sub hdiff_bmo
  refine ⟨NormedBMO.mk f hf_bmo, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := h_lim_bound (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ← hmk n, ← NormedBMO.mk_sub, NormedBMO.norm_mk]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at hle
  linarith

end NormedBMOSpace

end Papers.arxiv_2308_10887

end
