module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15775.PointMomentum

import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Point-Interaction Green's Kernel Traces and Unitary Equivalence

Formalization of Remark 2.1 (`pointW`, `pointE1`, boundary limits of `pointGreen`) and Remark 2.2
(unitary equivalence of `pointMomentum α` with `freeMomentum`, spectral consequences, and an
explicit counterexample refuting the printed variable-phase typo $\chi_\alpha(x) = e^{-i\alpha x}$)
from Section 2 of `arXiv:2312.15775v1`.

## Main declarations

* `Papers.«arxiv-2312.15775».pointW`, `Papers.«arxiv-2312.15775».pointE1`,
  `Papers.«arxiv-2312.15775».tendsto_pointGreen_snd_nhdsLT_zero`,
  `Papers.«arxiv-2312.15775».pointE1_jump`, `Papers.«arxiv-2312.15775».pointE1_avg_trace`,
  `Papers.«arxiv-2312.15775».pointGreen_avg_trace`.
* `Papers.«arxiv-2312.15775».pointPhaseUnitary`,
  `Papers.«arxiv-2312.15775».unitaryConj_pointPhaseUnitary_pointMomentum`,
  `Papers.«arxiv-2312.15775».unitaryEquivalent_pointMomentum`,
  `Papers.«arxiv-2312.15775».spectrum_pointMomentum_eq_real`,
  `Papers.«arxiv-2312.15775».nonDiscreteSpectrum_pointMomentum_eq_real`,
  `Papers.«arxiv-2312.15775».isPurelyAbsolutelyContinuousOn_realSpectralPVM_pointMomentum`,
  `Papers.«arxiv-2312.15775».printedVarPhase_not_map_pointMomentum_to_freeMomentum`.

## Source correspondence

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 2,
  lines 179–205): Remark `2.1` and Remark `2.2`.

## Formalization notes

* **Erratum E1 (Remark 2.2, `paper_DN_en_05.tex`, line 202)**: The source prints the unitary
  multiplier as $\chi_\alpha(x) = 1$ for $x > 0$ and $\chi_\alpha(x) = e^{-i\alpha x}$ for $x < 0$.
  Multiplying $\psi_\alpha \in \mathcal{D}(\mathfrak{D}_\alpha)$ by $e^{-i\alpha x}$ on
  $(-\infty, 0)$ gives left trace $e^0 \psi_\alpha(-0) = \psi_\alpha(-0) \neq \psi_\alpha(+0)$
  whenever $e^{i\alpha} \neq 1$ and $\psi_\alpha(-0) \neq 0$, failing to map
  $\mathcal{D}(\mathfrak{D}_\alpha)$ into $H^1(\mathbb{R})$ (and adding an unwanted potential
  $\alpha \mathbf{1}_{(-\infty, 0)}$ to $i\,\mathrm{d}/\mathrm{d}x$). The repaired constant-phase
  multiplier is $\chi_\alpha(x) = e^{i\alpha}$ for $x \le 0$ and $1$ for $x > 0$
  (`pointPhaseUnitary`), and the printed formula is refuted by
  `printedVarPhase_not_map_pointMomentum_to_freeMomentum`.
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology LinearPMap

private lemma continuous_mul_cexp_neg_I (c z : ℂ) :
    Continuous fun t : ℝ ↦ c * Complex.exp (-I * z * (t : ℂ)) := by fun_prop

private lemma realSpectralPVM_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (h : A = B)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A.realSpectralPVM hA = B.realSpectralPVM hB := by subst h; rfl

/-! ### Boundary-trace identities of `pointGreen` (`pointW`, `pointE1`, Remark 2.1) -/

section PointGreenTraces

/-- Boundary weight `w(z, α) = θ(Im z) + exp(i α) θ(-Im z)`, totalized to `0` on `z.im = 0`. -/
@[expose] def pointW (z : ℂ) (α : ℝ) : ℂ :=
  if 0 < z.im then 1 else if z.im < 0 then Complex.exp (I * α) else 0

/-- Definitional unfolding of `pointW`. -/
theorem pointW_def (z : ℂ) (α : ℝ) :
    pointW z α = if 0 < z.im then 1 else if z.im < 0 then Complex.exp (I * α) else 0 := rfl

@[simp, grind =] theorem pointW_apply_pos {z : ℂ} (hz : 0 < z.im) (α : ℝ) : pointW z α = 1 := by
  simp [pointW_def, hz]

@[simp, grind =] theorem pointW_apply_neg {z : ℂ} (hz : z.im < 0) (α : ℝ) :
    pointW z α = Complex.exp (I * α) := by simp [pointW_def, hz, not_lt.2 hz.le]

/-- Boundary slice `E₁(x, z) = g_z(x) w(z, α) = G_z(x, -0; α)`. -/
@[expose] def pointE1 (z : ℂ) (α : ℝ) (x : ℝ) : ℂ := freeGreen z x * pointW z α

/-- Definitional unfolding of `pointE1`. -/
theorem pointE1_def (z : ℂ) (α : ℝ) (x : ℝ) : pointE1 z α x = freeGreen z x * pointW z α := rfl

private lemma tendsto_freeGreen_sub_zero_snd {z : ℂ} (hz : z.im ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun y : ℝ ↦ freeGreen z (x - y)) (𝓝 0) (𝓝 (freeGreen z x)) := by
  have hcont : ContinuousAt (freeGreen z) x := by
    rcases hz.lt_or_gt with hneg | hpos <;> rcases hx.lt_or_gt with hlt | hgt
    · exact (continuousAt_const (y := 0)).congr (Filter.Eventually.mono
        (Iio_mem_nhds hlt) fun s hs ↦ by simp [freeGreen_apply_neg hneg, not_lt.2
          (mem_Iio.1 hs).le])
    · exact ((continuous_mul_cexp_neg_I (-I) z).continuousAt).congr (Filter.Eventually.mono
        (Ioi_mem_nhds hgt) fun s hs ↦ by simp [freeGreen_apply_neg hneg, mem_Ioi.1 hs])
    · exact ((continuous_mul_cexp_neg_I I z).continuousAt).congr (Filter.Eventually.mono
        (Iio_mem_nhds hlt) fun s hs ↦ by simp [freeGreen_apply_pos hpos, mem_Iio.1 hs])
    · exact (continuousAt_const (y := 0)).congr (Filter.Eventually.mono
        (Ioi_mem_nhds hgt) fun s hs ↦ by simp [freeGreen_apply_pos hpos, not_lt.2
          (mem_Ioi.1 hs).le])
  exact hcont.tendsto.comp (by simpa using (by fun_prop : Continuous fun y : ℝ ↦ x - y).tendsto 0)

/-- Second-variable left-hand limit `G_z(x, -0; α) = E₁(x, z)` for `x ≠ 0` and nonreal `z`
(Remark 2.1, `paper_DN_en_05.tex` line 185). -/
theorem tendsto_pointGreen_snd_nhdsLT_zero {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun y : ℝ ↦ pointGreen z α x y) (𝓝[<] 0) (𝓝 (pointE1 z α x)) := by
  have hstar : (star z).im ≠ 0 := by simp [hz]
  have hlim_star : Tendsto (fun y : ℝ ↦ star (freeGreen (star z) y)) (𝓝[<] 0)
      (𝓝 (star (if 0 < (star z).im then I else 0))) :=
    (continuous_star.tendsto _).comp (tendsto_freeGreen_nhdsLT_zero hstar)
  have hsum := ((tendsto_freeGreen_sub_zero_snd hz hx).mono_left
    (nhdsWithin_le_nhds (s := Iio 0))).add
      (hlim_star.const_mul (freeGreen z x * pointBeta z α))
  refine hsum.congr' (Eventually.of_forall fun y ↦ by simp [pointGreen_def]) |>.trans ?_
  have heq : freeGreen z x +
      freeGreen z x * pointBeta z α * star (if 0 < (star z).im then I else 0) =
      pointE1 z α x := by
    rw [pointE1_def]
    rcases hz.lt_or_gt with hneg | hpos
    · have hspos : 0 < (star z).im := by simp [hneg]
      simp only [hspos, ↓reduceIte, pointBeta_apply_neg hneg, pointW_apply_neg hneg,
        show star I = -I from Complex.conj_I]
      linear_combination -freeGreen z x * (Complex.exp (I * α) - 1) * Complex.I_mul_I
    · have hsneg : ¬ 0 < (star z).im := not_lt.2 (by simp [hpos.le])
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hsneg), star_zero, mul_zero, add_zero,
        pointW_apply_pos hpos, mul_one]
  rw [heq]

/-- For every `z : ℂ` and `α : ℝ`, `pointE1 z α` belongs to `L²(ℝ; ℂ)`. -/
theorem pointE1_memLp (z : ℂ) (α : ℝ) : MemLp (pointE1 z α) 2 volume :=
  (memLp_freeGreen z).mul_const (pointW z α)

/-- Left-hand limit of `pointE1 z α` at `0`: `E₁(-0, z) = i θ(Im z)`. -/
theorem tendsto_pointE1_nhdsLT_zero {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    Tendsto (pointE1 z α) (𝓝[<] 0) (𝓝 (if 0 < z.im then I else 0)) := by
  have h := (tendsto_freeGreen_nhdsLT_zero hz).mul_const (pointW z α)
  change Tendsto (fun x ↦ freeGreen z x * pointW z α) (𝓝[<] 0) (𝓝 (if 0 < z.im then I else 0))
  rcases hz.lt_or_gt with hneg | hpos
  · simp only [not_lt.2 hneg.le, ↓reduceIte, zero_mul] at h ⊢; exact h
  · simp only [hpos, ↓reduceIte, pointW_apply_pos hpos, mul_one] at h ⊢; exact h

/-- Right-hand limit of `pointE1 z α` at `0`: `E₁(+0, z) = -i e^{iα} θ(-Im z)`. -/
theorem tendsto_pointE1_nhdsGT_zero {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    Tendsto (pointE1 z α) (𝓝[>] 0) (𝓝 (if z.im < 0 then -I * Complex.exp (I * α) else 0)) := by
  have h := (tendsto_freeGreen_nhdsGT_zero hz).mul_const (pointW z α)
  change Tendsto (fun x ↦ freeGreen z x * pointW z α) (𝓝[>] 0)
    (𝓝 (if z.im < 0 then -I * Complex.exp (I * α) else 0))
  rcases hz.lt_or_gt with hneg | hpos
  · simp only [hneg, ↓reduceIte, pointW_apply_neg hneg] at h ⊢; exact h
  · simp only [not_lt.2 hpos.le, ↓reduceIte, zero_mul] at h ⊢; exact h

private lemma pointE1_toLp_eq (z : ℂ) (α : ℝ) :
    (pointE1_memLp z α).toLp (pointE1 z α) = pointW z α • freeGreenLp z := Lp.ext <| by
  filter_upwards [(pointE1_memLp z α).coeFn_toLp, Lp.coeFn_smul (pointW z α) (freeGreenLp z),
    coeFn_freeGreenLp z] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, pointE1_def]; ring

/-- For nonreal `z`, the `L²` class of `pointE1 z α` belongs to `H¹(ℝ \ {0})`. -/
theorem pointE1_mem_h1Split {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    (pointE1_memLp z α).toLp (pointE1 z α) ∈ h1SplitSubmodule := by
  rw [pointE1_toLp_eq z α]; exact h1SplitSubmodule.smul_mem _ (freeGreenLp_mem_h1Split hz)

private lemma pointE1_traces {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    splitTraceMinus ⟨(pointE1_memLp z α).toLp (pointE1 z α), pointE1_mem_h1Split hz α⟩ =
        (if 0 < z.im then I else 0) ∧
      splitTracePlus ⟨(pointE1_memLp z α).toLp (pointE1 z α), pointE1_mem_h1Split hz α⟩ =
        (if z.im < 0 then -I * Complex.exp (I * α) else 0) := by
  rw [show (⟨(pointE1_memLp z α).toLp (pointE1 z α), pointE1_mem_h1Split hz α⟩ :
      h1SplitSubmodule) = pointW z α • ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ from
      Subtype.ext (pointE1_toLp_eq z α),
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, freeGreenLp_traceMinus hz,
    freeGreenLp_tracePlus hz]
  rcases hz.lt_or_gt with hneg | hpos
  · simp [hneg, not_lt.2 hneg.le, mul_comm]
  · simp [hpos, not_lt.2 hpos.le]

/-- Jump relation `E₁(-0, z) - e^{-iα} E₁(+0, z) = i` for `pointE1 z α`. -/
theorem pointE1_jump {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    splitTraceMinus ⟨(pointE1_memLp z α).toLp (pointE1 z α), pointE1_mem_h1Split hz α⟩ -
      Complex.exp (-I * α) * splitTracePlus ⟨(pointE1_memLp z α).toLp (pointE1 z α),
        pointE1_mem_h1Split hz α⟩ = I := by
  obtain ⟨hm, hp⟩ := pointE1_traces hz α; rw [hm, hp]; rcases hz.lt_or_gt with hneg | hpos
  · simp only [not_lt.2 hneg.le, hneg, ↓reduceIte, zero_sub, show Complex.exp (-I * α) *
      (-I * Complex.exp (I * α)) = -(Complex.exp (-I * α) * Complex.exp (I * α)) * I by ring,
      ← Complex.exp_add]; simp
  · simp [hpos, not_lt.2 hpos.le]

/-- Weighted trace average `(1/2)(E₁(-0, z) + e^{-iα} E₁(+0, z)) = (i/2) sign(Im z)`. -/
theorem pointE1_avg_trace {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) : (1 / 2 : ℂ) *
    (splitTraceMinus ⟨(pointE1_memLp z α).toLp (pointE1 z α), pointE1_mem_h1Split hz α⟩ +
      Complex.exp (-I * α) * splitTracePlus ⟨(pointE1_memLp z α).toLp (pointE1 z α),
        pointE1_mem_h1Split hz α⟩) = (I / 2) * (if 0 < z.im then 1 else -1) := by
  obtain ⟨hm, hp⟩ := pointE1_traces hz α; rw [hm, hp]; rcases hz.lt_or_gt with hneg | hpos
  · simp only [not_lt.2 hneg.le, hneg, ↓reduceIte, zero_add, show Complex.exp (-I * α) *
      (-I * Complex.exp (I * α)) = (Complex.exp (-I * α) * Complex.exp (I * α)) * (-I) by ring,
      ← Complex.exp_add]; simp; ring
  · simp [hpos, not_lt.2 hpos.le]; ring

private lemma tendsto_freeGreen_sub_zero {z : ℂ} (hz : z.im ≠ 0) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun x : ℝ ↦ freeGreen z (x - y)) (𝓝 0) (𝓝 (freeGreen z (-y))) := by
  have hcont : ContinuousAt (freeGreen z) (-y) := by
    rcases hz.lt_or_gt with hneg | hpos <;> rcases hy.lt_or_gt with hlt | hgt
    · exact ((continuous_mul_cexp_neg_I (-I) z).continuousAt).congr (Filter.Eventually.mono
        (Ioi_mem_nhds (by linarith : 0 < -y)) fun s hs ↦ by simp [freeGreen_apply_neg hneg,
          mem_Ioi.1 hs])
    · exact (continuousAt_const (y := 0)).congr (Filter.Eventually.mono (Iio_mem_nhds
        (by linarith : -y < 0)) fun s hs ↦ by simp [freeGreen_apply_neg hneg, not_lt.2
        (mem_Iio.1 hs).le])
    · exact (continuousAt_const (y := 0)).congr (Filter.Eventually.mono (Ioi_mem_nhds
        (by linarith : 0 < -y)) fun s hs ↦ by simp [freeGreen_apply_pos hpos, not_lt.2
        (mem_Ioi.1 hs).le])
    · exact ((continuous_mul_cexp_neg_I I z).continuousAt).congr (Filter.Eventually.mono
        (Iio_mem_nhds (by linarith : -y < 0)) fun s hs ↦ by simp [freeGreen_apply_pos hpos,
          mem_Iio.1 hs])
  exact hcont.tendsto.comp (by simpa using (by fun_prop : Continuous fun x : ℝ ↦ x - y).tendsto 0)

/-- Left-hand limit `G_z(-0, y; α)` of `pointGreen z α · y` for `y ≠ 0`. -/
theorem tendsto_pointGreen_nhdsLT_zero {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun x : ℝ ↦ pointGreen z α x y) (𝓝[<] 0) (𝓝 (freeGreen z (-y) +
      (if 0 < z.im then I else 0) * pointBeta z α * star (freeGreen (star z) y))) := by
  simpa only [pointGreen_def] using ((tendsto_freeGreen_sub_zero hz hy).mono_left
    (nhdsWithin_le_nhds (s := Iio 0))).add (((tendsto_freeGreen_nhdsLT_zero hz).mul_const
      (pointBeta z α)).mul_const _)

/-- Right-hand limit `G_z(+0, y; α)` of `pointGreen z α · y` for `y ≠ 0`. -/
theorem tendsto_pointGreen_nhdsGT_zero {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun x : ℝ ↦ pointGreen z α x y) (𝓝[>] 0) (𝓝 (freeGreen z (-y) +
      (if z.im < 0 then -I else 0) * pointBeta z α * star (freeGreen (star z) y))) := by
  simpa only [pointGreen_def] using ((tendsto_freeGreen_sub_zero hz hy).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).add (((tendsto_freeGreen_nhdsGT_zero hz).mul_const
      (pointBeta z α)).mul_const _)

/-- Limiting boundary traces of `pointGreen z α · y` at `0±` and weighted average
`(1/2)(G_z(-0, y; α) + e^{-iα} G_z(+0, y; α)) = G_z(-0, y; α)` for `y ≠ 0` and nonreal `z`. -/
theorem pointGreen_avg_trace {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) {y : ℝ} (hy : y ≠ 0) :
    let gMinus := freeGreen z (-y) +
      (if 0 < z.im then I else 0) * pointBeta z α * star (freeGreen (star z) y)
    let gPlus := freeGreen z (-y) +
      (if z.im < 0 then -I else 0) * pointBeta z α * star (freeGreen (star z) y)
    Tendsto (fun x : ℝ ↦ pointGreen z α x y) (𝓝[<] 0) (𝓝 gMinus) ∧
      Tendsto (fun x : ℝ ↦ pointGreen z α x y) (𝓝[>] 0) (𝓝 gPlus) ∧
      (1 / 2 : ℂ) * (gMinus + Complex.exp (-I * α) * gPlus) = gMinus := by
  intro gMinus gPlus
  refine ⟨tendsto_pointGreen_nhdsLT_zero hz α hy, tendsto_pointGreen_nhdsGT_zero hz α hy, ?_⟩
  have hbc : Complex.exp (-I * α) * gPlus = gMinus := by
    dsimp only [gMinus, gPlus]; rw [star_freeGreen_conj z y]; rcases hz.lt_or_gt with hneg | hpos
    · simp only [hneg, not_lt.2 hneg.le, ↓reduceIte, zero_mul, add_zero, pointBeta_apply_neg hneg]
      calc _ = (Complex.exp (-I * α) * Complex.exp (I * α)) * freeGreen z (-y) + Complex.exp
            (-I * α) * (-(I * I + 1) * (Complex.exp (I * α) - 1)) * freeGreen z (-y) := by ring
        _ = _ := by rw [Complex.I_mul_I, ← Complex.exp_add]; simp
    · simp only [hpos, not_lt.2 hpos.le, ↓reduceIte, zero_mul, add_zero, pointBeta_apply_pos hpos]
      rw [show Complex.exp (-I * α) * freeGreen z (-y) = (1 + (I * I) * (1 - Complex.exp (-I * α)))
        * freeGreen z (-y) by rw [Complex.I_mul_I]; ring]; ring
  rw [hbc]; ring

end PointGreenTraces

/-! ### Unitary equivalence of `pointMomentum α` with `freeMomentum` (Remark 2.2) -/

section PointUnitaryEquivalence

private def pointPhase (α : ℝ) (x : ℝ) : ℂ := if 0 < x then 1 else Complex.exp (I * α)

private lemma norm_pointPhase (α : ℝ) (x : ℝ) : ‖pointPhase α x‖ = 1 := by
  unfold pointPhase; split_ifs; all_goals simp [Complex.norm_exp]

private lemma pointPhase_neg_mul (α : ℝ) (x : ℝ) : pointPhase (-α) x * pointPhase α x = 1 := by
  unfold pointPhase; split_ifs; all_goals simp [← Complex.exp_add]

private lemma memLp_pointPhase_mul (α : ℝ) (ψ : L2Real) :
    MemLp (fun x : ℝ ↦ pointPhase α x * (ψ : ℝ → ℂ) x) 2 volume :=
  (Lp.memLp ψ).mono ((Measurable.ite measurableSet_Ioi measurable_const
    measurable_const).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
    (Eventually.of_forall fun x ↦ by rw [norm_mul, norm_pointPhase, one_mul])

/-- The unitary multiplication operator `U_α : L²(ℝ; ℂ) ≃ₗᵢ[ℂ] L²(ℝ; ℂ)` multiplying by `1` on
`(0, ∞)` and by the constant phase `exp(i α)` on `(-∞, 0]`. -/
def pointPhaseUnitary (α : ℝ) : L2Real ≃ₗᵢ[ℂ] L2Real where
  toFun ψ := (memLp_pointPhase_mul α ψ).toLp (fun x : ℝ ↦ pointPhase α x * (ψ : ℝ → ℂ) x)
  invFun ψ := (memLp_pointPhase_mul (-α) ψ).toLp (fun x : ℝ ↦ pointPhase (-α) x * (ψ : ℝ → ℂ) x)
  left_inv ψ := Lp.ext <| by
    filter_upwards [(memLp_pointPhase_mul (-α) _).coeFn_toLp,
      (memLp_pointPhase_mul α ψ).coeFn_toLp] with x h1 h2
    rw [h1, h2, ← mul_assoc, pointPhase_neg_mul, one_mul]
  right_inv ψ := Lp.ext <| by
    filter_upwards [(memLp_pointPhase_mul α _).coeFn_toLp,
      (memLp_pointPhase_mul (-α) ψ).coeFn_toLp] with x h1 h2
    rw [h1, h2, ← mul_assoc, mul_comm (pointPhase α x), pointPhase_neg_mul, one_mul]
  map_add' ψ₁ ψ₂ := Lp.ext <| by
    filter_upwards [(memLp_pointPhase_mul α (ψ₁ + ψ₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_pointPhase_mul α ψ₁).toLp _) ((memLp_pointPhase_mul α ψ₂).toLp _),
      (memLp_pointPhase_mul α ψ₁).coeFn_toLp, (memLp_pointPhase_mul α ψ₂).coeFn_toLp,
      Lp.coeFn_add ψ₁ ψ₂] with x h12 hadd h1 h2 hsum
    rw [h12, hadd, Pi.add_apply, h1, h2, hsum, Pi.add_apply, mul_add]
  map_smul' c ψ := Lp.ext <| by
    filter_upwards [(memLp_pointPhase_mul α (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_pointPhase_mul α ψ).toLp _),
      (memLp_pointPhase_mul α ψ).coeFn_toLp, Lp.coeFn_smul c ψ] with x h1 hsmul h2 h3
    simp only [RingHom.id_apply] at hsmul ⊢
    rw [h1, hsmul, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' ψ := by
    change ‖(memLp_pointPhase_mul α ψ).toLp _‖ = ‖ψ‖; rw [Lp.norm_toLp, Lp.norm_def]; congr 1
    exact eLpNorm_congr_norm_ae (memLp_pointPhase_mul α ψ).aestronglyMeasurable
      (Lp.aestronglyMeasurable ψ) (Eventually.of_forall fun x ↦ by
        rw [norm_mul, norm_pointPhase, one_mul])

/-- Almost-everywhere action of `pointPhaseUnitary α`. -/
theorem coeFn_pointPhaseUnitary (α : ℝ) (ψ : L2Real) : (pointPhaseUnitary α ψ : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (if 0 < x then 1 else Complex.exp (I * α)) * (ψ : ℝ → ℂ) x := by
  exact (memLp_pointPhase_mul α ψ).coeFn_toLp

@[simp, grind =] theorem pointPhaseUnitary_symm (α : ℝ) :
    (pointPhaseUnitary α).symm = pointPhaseUnitary (-α) := by
  exact LinearIsometryEquiv.ext fun _ ↦ rfl

private lemma hasWeakLineDerivOn_pointPhaseUnitary_iff (α : ℝ) (ψ g : L2Real) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) splitOpens
        (⇑(pointPhaseUnitary α ψ)) (⇑(pointPhaseUnitary α g)) 1 ↔
      TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) splitOpens (⇑ψ) (⇑g) 1 := by
  let VL : Opens ℝ := ⟨Iio 0, isOpen_Iio⟩; let VR : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
  have hsplit : ∀ u u' : L2Real, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) (VL ⊔ VR)
      (⇑u) (⇑u') 1 ↔ TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) VL (⇑u) (⇑u') 1 ∧
        TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) VR (⇑u) (⇑u') 1 := fun u u' ↦ by
    rw [show VL ⊔ VR = ⨆ b : Bool, cond b VL VR from SetLike.coe_injective (by
      ext x; simp [Bool.exists_bool]; tauto), TauCeti.hasWeakLineDerivOn_iSup_iff, Bool.forall_bool]
    exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
  rw [← show VL ⊔ VR = splitOpens from SetLike.coe_injective (by ext x; exact ne_iff_lt_or_gt.symm),
    hsplit, hsplit]
  have hL_ae (u : L2Real) : (⇑(pointPhaseUnitary α u) : ℝ → ℂ) =ᵐ[volume.restrict (VL : Set ℝ)]
      fun x ↦ Complex.exp (I * α) * (⇑u : ℝ → ℂ) x := by
    filter_upwards [ae_restrict_of_ae (coeFn_pointPhaseUnitary α u),
      ae_restrict_mem VL.isOpen.measurableSet] with x hx (hlt : x < 0)
    simpa [not_lt.2 hlt.le] using hx
  have hR_ae (u : L2Real) : (⇑(pointPhaseUnitary α u) : ℝ → ℂ) =ᵐ[volume.restrict (VR : Set ℝ)]
      ⇑u := by
    filter_upwards [ae_restrict_of_ae (coeFn_pointPhaseUnitary α u),
      ae_restrict_mem VR.isOpen.measurableSet] with x hx (hgt : 0 < x); simpa [hgt] using hx
  refine and_congr ⟨fun h ↦ ((((h.congr_ae (hL_ae ψ)).congr_ae_deriv (hL_ae g)).clm_comp
      ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (-I * α)))).congr_ae (Eventually.of_forall fun x ↦
        by simp only [ContinuousLinearMap.mul_apply']; rw [← mul_assoc, ← Complex.exp_add]; simp))
      |>.congr_ae_deriv (Eventually.of_forall fun x ↦ by
        simp only [ContinuousLinearMap.mul_apply']; rw [← mul_assoc, ← Complex.exp_add]; simp),
      fun h ↦ ((h.clm_comp ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (I * α)))).congr_ae
        (hL_ae ψ).symm).congr_ae_deriv (hL_ae g).symm⟩
    ⟨fun h ↦ (h.congr_ae (hR_ae ψ)).congr_ae_deriv (hR_ae g),
      fun h ↦ (h.congr_ae (hR_ae ψ).symm).congr_ae_deriv (hR_ae g).symm⟩

private lemma pointPhaseUnitary_h1Split_iff (α : ℝ) (ψ : L2Real) :
    pointPhaseUnitary α ψ ∈ h1SplitSubmodule ↔ ψ ∈ h1SplitSubmodule := by
  rw [mem_h1SplitSubmodule_iff, isInH1Split_iff, mem_h1SplitSubmodule_iff, isInH1Split_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨(pointPhaseUnitary α).symm g, ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨pointPhaseUnitary α g, (hasWeakLineDerivOn_pointPhaseUnitary_iff α ψ g).2 hg⟩⟩
  rw [← hasWeakLineDerivOn_pointPhaseUnitary_iff α ψ ((pointPhaseUnitary α).symm g),
    LinearIsometryEquiv.apply_symm_apply]; exact hg

private lemma splitWeakDeriv_pointPhaseUnitary (α : ℝ) (ψ : h1SplitSubmodule) :
    splitWeakDeriv ⟨pointPhaseUnitary α (ψ : L2Real),
        (pointPhaseUnitary_h1Split_iff α (ψ : L2Real)).2 ψ.2⟩ =
      pointPhaseUnitary α (splitWeakDeriv ψ) :=
  splitWeakDeriv_eq_of_hasWeakLineDerivOn ((hasWeakLineDerivOn_pointPhaseUnitary_iff α (ψ : L2Real)
    (splitWeakDeriv ψ)).2 (splitWeakDeriv_hasWeakLineDerivOn ψ))

private lemma splitTraceMinus_pointPhaseUnitary (α : ℝ) (ψ : h1SplitSubmodule) :
    splitTraceMinus ⟨pointPhaseUnitary α (ψ : L2Real),
        (pointPhaseUnitary_h1Split_iff α (ψ : L2Real)).2 ψ.2⟩ =
      Complex.exp (I * α) * splitTraceMinus ψ := by
  have hres := splitTraceMinus_eq_of_continuousOn_ae_eq
    ⟨pointPhaseUnitary α (ψ : L2Real), (pointPhaseUnitary_h1Split_iff α (ψ : L2Real)).2 ψ.2⟩
    (continuous_const.mul (continuous_splitLeftRep ψ)).continuousOn (by
      filter_upwards [ae_restrict_of_ae (coeFn_pointPhaseUnitary α (ψ : L2Real)),
        splitLeftRep_ae_eq ψ, ae_restrict_mem measurableSet_Iio] with x hx1 hx2 (hlt : x < 0)
      change (⇑(pointPhaseUnitary α (ψ : L2Real)) : ℝ → ℂ) x =
        Complex.exp (I * α) * splitLeftRep ψ x
      rw [hx1, ite_eq_right (not_lt.2 hlt.le), hx2])
  exact hres.trans (by simp [splitTraceMinus_def])

private lemma splitTracePlus_pointPhaseUnitary (α : ℝ) (ψ : h1SplitSubmodule) :
    splitTracePlus ⟨pointPhaseUnitary α (ψ : L2Real),
        (pointPhaseUnitary_h1Split_iff α (ψ : L2Real)).2 ψ.2⟩ = splitTracePlus ψ := by
  have hres := splitTracePlus_eq_of_continuousOn_ae_eq
    ⟨pointPhaseUnitary α (ψ : L2Real), (pointPhaseUnitary_h1Split_iff α (ψ : L2Real)).2 ψ.2⟩
    (continuous_splitRightRep ψ).continuousOn (by
      filter_upwards [ae_restrict_of_ae (coeFn_pointPhaseUnitary α (ψ : L2Real)),
        splitRightRep_ae_eq ψ, ae_restrict_mem measurableSet_Ioi] with x hx1 hx2 (hgt : 0 < x)
      rw [hx1, ite_eq_left hgt, one_mul, hx2])
  exact hres.trans (by simp [splitTracePlus_def])

private lemma splitMk_eq_pointPhaseUnitary (α : ℝ) {φ : L2Real} (h1 : φ ∈ h1SplitSubmodule)
    (h2 : (pointPhaseUnitary α).symm φ ∈ h1SplitSubmodule) : (⟨φ, h1⟩ : h1SplitSubmodule) =
      ⟨pointPhaseUnitary α ((pointPhaseUnitary α).symm φ),
        (pointPhaseUnitary_h1Split_iff α _).2 h2⟩ :=
  Subtype.ext ((pointPhaseUnitary α).apply_symm_apply φ).symm

/-- **Unitary equivalence `U_α D_α U_α^* = D`** (`pointPhaseUnitary α` conjugates `pointMomentum α`
to `freeMomentum`). -/
theorem unitaryConj_pointPhaseUnitary_pointMomentum (α : ℝ) :
    LinearPMap.unitaryConj (pointPhaseUnitary α) (pointMomentum α) = freeMomentum := by
  refine LinearPMap.ext ?_ fun φ hφ1 hφ2 ↦ ?_
  · ext φ; rw [LinearPMap.mem_unitaryConj_domain_iff, mem_pointMomentum_domain_iff,
      mem_freeMomentum_domain_iff, mem_h1RealSubmodule_iff_trace_eq]; constructor
    · rintro ⟨hψ, htr⟩; have hφ_split : φ ∈ h1SplitSubmodule := by
        simpa only [LinearIsometryEquiv.apply_symm_apply] using
          (pointPhaseUnitary_h1Split_iff α ((pointPhaseUnitary α).symm φ)).2 hψ
      refine ⟨hφ_split, ?_⟩
      rw [splitMk_eq_pointPhaseUnitary α hφ_split hψ, splitTraceMinus_pointPhaseUnitary α ⟨_, hψ⟩,
        splitTracePlus_pointPhaseUnitary α ⟨_, hψ⟩, htr]
    · rintro ⟨hφ_split, htr⟩; have hψ_split : (pointPhaseUnitary α).symm φ ∈ h1SplitSubmodule := by
        rw [pointPhaseUnitary_symm, pointPhaseUnitary_h1Split_iff]; exact hφ_split
      refine ⟨hψ_split, ?_⟩; have hm := splitTraceMinus_pointPhaseUnitary α ⟨_, hψ_split⟩
      have hp := splitTracePlus_pointPhaseUnitary α ⟨_, hψ_split⟩
      rw [← splitMk_eq_pointPhaseUnitary α hφ_split hψ_split] at hm hp
      exact hp.symm.trans (htr.symm.trans hm)
  · have hφ' : φ ∈ h1RealSubmodule := mem_freeMomentum_domain_iff.1 hφ2
    have hψ_mem := (mem_pointMomentum_domain_iff α).1 (LinearPMap.mem_unitaryConj_domain_iff.1 hφ1)
    rw [LinearPMap.unitaryConj_apply]; change pointPhaseUnitary α (pointMomentum α
      ⟨(pointPhaseUnitary α).symm φ, (mem_pointMomentum_domain_iff α).2 hψ_mem⟩) =
        freeMomentum ⟨φ, hφ'⟩
    rw [pointMomentum_apply_h1 α _ hψ_mem.1, freeMomentum_apply_mk hφ',
      LinearIsometryEquiv.map_smul, realWeakDeriv_eq_splitWeakDeriv ⟨φ, hφ'⟩,
      splitMk_eq_pointPhaseUnitary α (h1RealSubmodule_le_h1SplitSubmodule hφ') hψ_mem.1,
      splitWeakDeriv_pointPhaseUnitary α ⟨_, hψ_mem.1⟩]

/-- All self-adjoint point-interaction operators `pointMomentum α` (`α : ℝ`) are mutually
unitarily equivalent. -/
theorem unitaryEquivalent_pointMomentum (α β : ℝ) :
    ∃ U : L2Real ≃ₗᵢ[ℂ] L2Real, LinearPMap.unitaryConj U (pointMomentum α) = pointMomentum β := by
  refine ⟨(pointPhaseUnitary α).trans (pointPhaseUnitary β).symm, ?_⟩
  rw [show LinearPMap.unitaryConj ((pointPhaseUnitary α).trans (pointPhaseUnitary β).symm)
      (pointMomentum α) = LinearPMap.unitaryConj (pointPhaseUnitary β).symm
        (LinearPMap.unitaryConj (pointPhaseUnitary α) (pointMomentum α)) from LinearPMap.ext
      (by ext x; simp) fun x _ _ ↦ by simp [LinearPMap.unitaryConj_apply],
    unitaryConj_pointPhaseUnitary_pointMomentum α, ← unitaryConj_pointPhaseUnitary_pointMomentum β,
    LinearPMap.unitaryConj_symm_unitaryConj]

/-- The spectrum of `pointMomentum α` is the entire real line embedded in `ℂ`. -/
theorem spectrum_pointMomentum_eq_real (α : ℝ) :
    (pointMomentum α).spectrum = Complex.ofReal '' Set.univ := by
  rw [← LinearPMap.spectrum_unitaryConj (pointPhaseUnitary α) (pointMomentum α),
    unitaryConj_pointPhaseUnitary_pointMomentum, spectrum_freeMomentum_eq_real]

/-- `pointMomentum α` has empty discrete spectrum (`σ_disc(pointMomentum α) = ∅`). -/
theorem discreteSpectrum_pointMomentum_eq_empty (α : ℝ) :
    (pointMomentum α).discreteSpectrum = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  obtain ⟨hz_spec, ⟨r, hr, hiso⟩, _, _⟩ := LinearPMap.mem_discreteSpectrum_iff.mp hz
  rw [spectrum_pointMomentum_eq_real] at hz_spec hiso
  rcases hz_spec with ⟨x, -, rfl⟩
  let y : ℝ := x + r / 2
  have hy_mem : (y : ℂ) ∈ Metric.ball (x : ℂ) r ∩ Complex.ofReal '' Set.univ := by
    refine ⟨?_, ⟨y, mem_univ y, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [y]
    rw [show x + r / 2 - x = r / 2 by ring, abs_of_pos (half_pos hr)]
    linarith
  have hy_eq : (y : ℂ) = (x : ℂ) := Set.mem_singleton_iff.mp (hiso ▸ hy_mem)
  have hxy : y = x := Complex.ofReal_injective hy_eq
  dsimp [y] at hxy
  linarith

/-- The non-discrete (essential) spectrum of `pointMomentum α` equals `ℝ`. -/
theorem nonDiscreteSpectrum_pointMomentum_eq_real (α : ℝ) :
    (pointMomentum α).nonDiscreteSpectrum = Complex.ofReal '' Set.univ := by
  rw [LinearPMap.nonDiscreteSpectrum_def, discreteSpectrum_pointMomentum_eq_empty, Set.sdiff_empty,
    spectrum_pointMomentum_eq_real]

private lemma realSpectralPVM_pointMomentum_unitaryConj (α : ℝ) :
    ((pointMomentum α).realSpectralPVM (isSelfAdjoint_pointMomentum α)).unitaryConj
        (pointPhaseUnitary α) = freeMomentum.realSpectralPVM isSelfAdjoint_freeMomentum := by
  rw [← LinearPMap.realSpectralPVM_unitaryConj (pointPhaseUnitary α)
    (isSelfAdjoint_pointMomentum α)]
  exact realSpectralPVM_congr (unitaryConj_pointPhaseUnitary_pointMomentum α) _
    isSelfAdjoint_freeMomentum

/-- `pointMomentum α` has trivial pure-point spectral subspace (`⊥`). -/
theorem purePointSubspace_realSpectralPVM_pointMomentum_eq_bot (α : ℝ) :
    ((pointMomentum α).realSpectralPVM (isSelfAdjoint_pointMomentum α)).purePointSubspace = ⊥ :=
  (TauCeti.ProjValMeasure.purePointSubspace_unitaryConj_eq_bot_iff
    ((pointMomentum α).realSpectralPVM _) (pointPhaseUnitary α)).1 <| by
    rw [realSpectralPVM_pointMomentum_unitaryConj]
    exact purePointSubspace_realSpectralPVM_freeMomentum_eq_bot

/-- The absolutely continuous spectral subspace of `pointMomentum α` is the whole Hilbert space. -/
theorem absolutelyContinuousSubspace_realSpectralPVM_pointMomentum_eq_top (α : ℝ) :
    ((pointMomentum α).realSpectralPVM
        (isSelfAdjoint_pointMomentum α)).absolutelyContinuousSubspace = ⊤ :=
  (TauCeti.ProjValMeasure.absolutelyContinuousSubspace_unitaryConj_eq_top_iff
    ((pointMomentum α).realSpectralPVM _) (pointPhaseUnitary α)).1 <| by
    rw [realSpectralPVM_pointMomentum_unitaryConj]
    exact absolutelyContinuousSubspace_realSpectralPVM_freeMomentum_eq_top

/-- The spectral PVM of `pointMomentum α` is purely absolutely continuous on every subset of `ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_realSpectralPVM_pointMomentum (α : ℝ) (U : Set ℝ) :
    ((pointMomentum α).realSpectralPVM
        (isSelfAdjoint_pointMomentum α)).IsPurelyAbsolutelyContinuousOn U :=
  (TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_unitaryConj_iff
    ((pointMomentum α).realSpectralPVM _) (pointPhaseUnitary α) U).1 <| by
    rw [realSpectralPVM_pointMomentum_unitaryConj]
    exact isPurelyAbsolutelyContinuousOn_realSpectralPVM_freeMomentum U

/-! ### Erratum E1 counterexample (Remark 2.2 printed variable-phase multiplier `e^{-i α x}`) -/

private def printedVarPhase (α x : ℝ) : ℂ := if 0 < x then 1 else Complex.exp (-I * α * x)

private lemma norm_printedVarPhase (α x : ℝ) : ‖printedVarPhase α x‖ = 1 := by
  unfold printedVarPhase; split_ifs
  · simp
  · rw [Complex.norm_exp, show (-I * (α : ℂ) * (x : ℂ)).re = 0 by simp]; simp

private lemma memLp_printedVarPhase_mul (α : ℝ) (ψ : L2Real) :
    MemLp (fun x : ℝ ↦ printedVarPhase α x * (ψ : ℝ → ℂ) x) 2 volume :=
  (Lp.memLp ψ).mono ((Measurable.ite measurableSet_Ioi measurable_const
    (by fun_prop)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
    (Eventually.of_forall fun x ↦ by rw [norm_mul, norm_printedVarPhase, one_mul])

/-- The literal unitary multiplication operator printed in Remark 2.2 (`paper_DN_en_05.tex` L202),
multiplying by `1` on `(0, ∞)` and by `exp(-i α x)` on `(-∞, 0]`. -/
def printedVarPhaseMul (α : ℝ) (ψ : L2Real) : L2Real :=
  (memLp_printedVarPhase_mul α ψ).toLp (fun x : ℝ ↦ printedVarPhase α x * (ψ : ℝ → ℂ) x)

/-- **Erratum E1 refutation**: for `α = π`, there exists `ψ ∈ (pointMomentum π).domain` (namely
`ψ = (pointPhaseUnitary π).symm (I • freeGreenLp (-I) - I • freeGreenLp I)`) such that the
printed multiplier `printedVarPhaseMul π ψ` does **not** belong to `freeMomentum.domain = H¹(ℝ)`. -/
theorem printedVarPhase_not_map_pointMomentum_to_freeMomentum :
    ∃ ψ ∈ (pointMomentum Real.pi).domain,
      printedVarPhaseMul Real.pi ψ ∉ freeMomentum.domain := by
  have hI : (I : ℂ).im ≠ 0 := by simp
  have hmI : (-I : ℂ).im ≠ 0 := by simp
  let φ : L2Real := I • freeGreenLp (-I) - I • freeGreenLp I
  have hφ_split : φ ∈ h1SplitSubmodule :=
    h1SplitSubmodule.sub_mem (h1SplitSubmodule.smul_mem I (freeGreenLp_mem_h1Split hmI))
      (h1SplitSubmodule.smul_mem I (freeGreenLp_mem_h1Split hI))
  have hφ_trM : splitTraceMinus ⟨φ, hφ_split⟩ = 1 := by
    rw [show (⟨φ, hφ_split⟩ : h1SplitSubmodule) =
        I • ⟨freeGreenLp (-I), freeGreenLp_mem_h1Split hmI⟩ -
          I • ⟨freeGreenLp I, freeGreenLp_mem_h1Split hI⟩ from rfl,
      map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      freeGreenLp_traceMinus hmI, freeGreenLp_traceMinus hI]
    simp
  have hφ_trP : splitTracePlus ⟨φ, hφ_split⟩ = 1 := by
    rw [show (⟨φ, hφ_split⟩ : h1SplitSubmodule) =
        I • ⟨freeGreenLp (-I), freeGreenLp_mem_h1Split hmI⟩ -
          I • ⟨freeGreenLp I, freeGreenLp_mem_h1Split hI⟩ from rfl,
      map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      freeGreenLp_tracePlus hmI, freeGreenLp_tracePlus hI]
    norm_num
  have hφ_real : φ ∈ freeMomentum.domain :=
    mem_freeMomentum_domain_iff.2 (mem_h1RealSubmodule_iff_trace_eq.2 ⟨hφ_split,
      hφ_trM.trans hφ_trP.symm⟩)
  let ψ : L2Real := (pointPhaseUnitary Real.pi).symm φ
  have hψ_dom : ψ ∈ (pointMomentum Real.pi).domain := by
    have hconj := unitaryConj_pointPhaseUnitary_pointMomentum Real.pi
    have hmem : φ ∈ (LinearPMap.unitaryConj (pointPhaseUnitary Real.pi)
        (pointMomentum Real.pi)).domain := by
      rwa [hconj]
    exact LinearPMap.mem_unitaryConj_domain_iff.1 hmem
  refine ⟨ψ, hψ_dom, fun hbad ↦ ?_⟩
  have hbad_split := h1RealSubmodule_le_h1SplitSubmodule (mem_freeMomentum_domain_iff.1 hbad)
  have hbad_eq := (mem_h1RealSubmodule_iff_trace_eq.1 (mem_freeMomentum_domain_iff.1 hbad)).2
  have hexp_pi : Complex.exp (I * (Real.pi : ℂ)) = -1 := by
    simpa [mul_comm] using Complex.exp_pi_mul_I
  have hexp_neg_pi : Complex.exp (I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    have h1 : Complex.exp (I * (Real.pi : ℂ)) * Complex.exp (-I * (Real.pi : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hexp_pi] at h1
    simpa [Complex.ofReal_neg, mul_neg] using (show Complex.exp (-I * (Real.pi : ℂ)) = -1 by
      linear_combination -h1)
  have htrM : splitTraceMinus ⟨printedVarPhaseMul Real.pi ψ, hbad_split⟩ = -1 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ Complex.exp (-I * (Real.pi : ℂ) * x) *
        (-1 : ℂ) * splitLeftRep ⟨φ, hφ_split⟩ x) (Iic 0) :=
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-I * (Real.pi : ℂ) * x) * (-1 : ℂ)).mul
        (continuous_splitLeftRep ⟨φ, hφ_split⟩)).continuousOn
    have hae : (⇑(printedVarPhaseMul Real.pi ψ) : ℝ → ℂ) =ᵐ[volume.restrict (Iio 0)]
        fun x : ℝ ↦ Complex.exp (-I * (Real.pi : ℂ) * x) * (-1 : ℂ) *
          splitLeftRep ⟨φ, hφ_split⟩ x := by
      filter_upwards [ae_restrict_of_ae (memLp_printedVarPhase_mul Real.pi ψ).coeFn_toLp,
        ae_restrict_of_ae (coeFn_pointPhaseUnitary (-Real.pi) φ),
        splitLeftRep_ae_eq ⟨φ, hφ_split⟩, ae_restrict_mem measurableSet_Iio]
        with x hx1 hx2 hx3 (hlt : x < 0)
      have hψ_eq : ψ = pointPhaseUnitary (-Real.pi) φ := by simp [ψ]
      unfold printedVarPhaseMul
      rw [hx1]
      dsimp only [printedVarPhase]
      simp only [not_lt.2 hlt.le, ↓reduceIte]
      rw [hψ_eq, hx2]
      simp only [not_lt.2 hlt.le, ↓reduceIte, hexp_neg_pi, hx3]
      ring
    rw [splitTraceMinus_eq_of_continuousOn_ae_eq _ hcont hae]
    simp [← splitTraceMinus_def, hφ_trM]
  have htrP : splitTracePlus ⟨printedVarPhaseMul Real.pi ψ, hbad_split⟩ = 1 := by
    have hcont : ContinuousOn (splitRightRep ⟨φ, hφ_split⟩) (Ici 0) :=
      (continuous_splitRightRep ⟨φ, hφ_split⟩).continuousOn
    have hae : (⇑(printedVarPhaseMul Real.pi ψ) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
        splitRightRep ⟨φ, hφ_split⟩ := by
      filter_upwards [ae_restrict_of_ae (memLp_printedVarPhase_mul Real.pi ψ).coeFn_toLp,
        ae_restrict_of_ae (coeFn_pointPhaseUnitary (-Real.pi) φ),
        splitRightRep_ae_eq ⟨φ, hφ_split⟩, ae_restrict_mem measurableSet_Ioi]
        with x hx1 hx2 hx3 (hgt : 0 < x)
      have hψ_eq : ψ = pointPhaseUnitary (-Real.pi) φ := by simp [ψ]
      unfold printedVarPhaseMul
      rw [hx1]
      dsimp only [printedVarPhase]
      simp only [hgt, ↓reduceIte, one_mul]
      rw [hψ_eq, hx2]
      simp only [hgt, ↓reduceIte, one_mul, hx3]
    rw [splitTracePlus_eq_of_continuousOn_ae_eq _ hcont hae]
    simp [← splitTracePlus_def, hφ_trP]
  rw [htrM, htrP] at hbad_eq
  norm_num at hbad_eq

end PointUnitaryEquivalence

end

end Papers.arxiv_2312_15775
