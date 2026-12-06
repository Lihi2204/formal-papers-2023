module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13308.Defs
public import Papers.arxiv_2308_13308.FieldEquations
public import Papers.arxiv_2308_13308.Minkowski

import Papers.arxiv_2308_13308.AdaptedCalculus
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Auxiliary Separated Ansatz and Thermodynamic Metric Law

Formalizes the auxiliary separated conformal-factor ansatz and thermodynamic metric law from
Section 4 (lines 417--443 of `apssamp.tex`) under standard Lean axioms from
*Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime*
(`arXiv:2308.13308v1`).

## Main declarations and source correspondence

* **Logarithmic conformal-factor identities (`f = -2 ln F`)**: `contDiffAt_neg_two_log`,
  `horizPartial_neg_two_log`, `vertPartial_neg_two_log`, `horizPartial2_neg_two_log`,
  `vertPartial2_neg_two_log`.
* **Additive separated ansatz (lines 417--421)**:
  `horizPartial2_separatedAnsatz`, `horizPartial2_separatedAnsatz_of_ne`,
  `vertPartial2_separatedAnsatz`, `vertPartial2_separatedAnsatz_of_ne`,
  `neg_two_log_separatedAnsatz_satisfies_offdiag`.
* **Spatial difference reduction and ratio identity (lines 422--438)**:
  `F_spatial_eq_of_spatial_diff`, `satisfiesBundleFieldEqs_F_spatial_eq`,
  `paperFlatFieldEquations_F_spatial_eq`, `paperFlatFieldEquations_F_diff_ratio`.
* **Domain constancy and thermodynamic metric law (lines 439--443)**:
  `separatedAnsatz_secondDeriv_sub_eq_on`, `separatedAnsatz_secondDeriv_sub_const_on`,
  `conformal_metric_thermodynamic_law`, `separated_ansatz_quadratic_witness`, and
  `eq441_thermodynamic_law_trueFieldEqs_counterexample`.

See `README.md#formalization-notes` for discrepancies in the paper's stated diagonal flat-base
field equations (`paperFlatFieldEquations`) used to derive the thermodynamic metric law.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology

/-! ### 1. Logarithmic Conformal Factor `f = -2 ln F` and Separated Ansatz -/

section AuxiliarySeparatedFunction

/-- Smoothness of `f = -2 ln F` at `p` when `F` is `C²` and strictly positive at `p`. -/
theorem contDiffAt_neg_two_log {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F p) (hF_pos : 0 < F p) :
    ContDiffAt ℝ 2 (fun q ↦ -2 * Real.log (F q)) p :=
  contDiffAt_const.mul (hF.log hF_pos.ne')

/-- First horizontal partial derivative of `f = -2 ln F`. -/
theorem horizPartial_neg_two_log {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F p) (hF_pos : 0 < F p) (mu : Fin n) :
    horizPartial (fun q ↦ -2 * Real.log (F q)) mu p = -2 * horizPartial F mu p / F p := by
  have hFl : DifferentiableAt ℝ (fun z ↦ F (z, p.2)) p.1 :=
    hF.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hlog : HasFDerivAt (Real.log ∘ fun z ↦ F (z, p.2))
      ((F p)⁻¹ • fderiv ℝ (fun z ↦ F (z, p.2)) p.1) p.1 :=
    (Real.hasDerivAt_log hF_pos.ne').comp_hasFDerivAt p.1 hFl.hasFDerivAt
  rw [horizPartial_apply, horizPartial_apply]
  change fderiv ℝ (fun z ↦ (-2 : ℝ) * (Real.log ∘ fun w ↦ F (w, p.2)) z) p.1
      (EuclideanSpace.single mu 1) = _
  rw [(hlog.const_mul (-2 : ℝ)).fderiv]; simp only [smul_apply, smul_eq_mul]; ring

/-- First vertical partial derivative of `f = -2 ln F`. -/
theorem vertPartial_neg_two_log {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F p) (hF_pos : 0 < F p) (a : Fin n) :
    vertPartial (fun q ↦ -2 * Real.log (F q)) a p = -2 * vertPartial F a p / F p := by
  have hFr : DifferentiableAt ℝ (fun w ↦ F (p.1, w)) p.2 :=
    hF.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have hlog : HasFDerivAt (Real.log ∘ fun w ↦ F (p.1, w))
      ((F p)⁻¹ • fderiv ℝ (fun w ↦ F (p.1, w)) p.2) p.2 :=
    (Real.hasDerivAt_log hF_pos.ne').comp_hasFDerivAt p.2 hFr.hasFDerivAt
  rw [vertPartial_apply, vertPartial_apply]
  change fderiv ℝ (fun w ↦ (-2 : ℝ) * (Real.log ∘ fun u ↦ F (p.1, u)) w) p.2
      (EuclideanSpace.single a 1) = _
  rw [(hlog.const_mul (-2 : ℝ)).fderiv]; simp only [smul_apply, smul_eq_mul]; ring

/-- Second-partial horizontal identity `2 f_{μν} - f_μ f_ν = -4 F_{μν} / F` for
`f = -2 ln F`. -/
theorem horizPartial2_neg_two_log {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F p) (hF_pos : 0 < F p) (mu nu : Fin n) :
    2 * horizPartial (horizPartial (fun q ↦ -2 * Real.log (F q)) mu) nu p -
        horizPartial (fun q ↦ -2 * Real.log (F q)) mu p *
          horizPartial (fun q ↦ -2 * Real.log (F q)) nu p =
      -4 * horizPartial (horizPartial F mu) nu p / F p := by
  have hF_diff : DifferentiableAt ℝ F p := hF.differentiableAt (by norm_num)
  have hF_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q ∧ 0 < F q :=
    (hF.eventually_differentiableAt one_le_two).and
      (continuousAt_const.eventually_lt hF_diff.continuousAt hF_pos)
  have hp_tend : Tendsto (fun z ↦ (z, p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuousAt_id.prodMk (continuousAt_const (y := p.2))).tendsto
  have h_left : (fun z ↦ horizPartial (fun q ↦ -2 * Real.log (F q)) mu (z, p.2)) =ᶠ[𝓝 p.1]
      fun z ↦ (-2 * horizPartial F mu (z, p.2)) * (F (z, p.2))⁻¹ :=
    (hp_tend.eventually hF_nhds).mono fun z ⟨hdz, hposz⟩ ↦ by
      dsimp only; rw [horizPartial_neg_two_log hdz hposz mu, div_eq_mul_inv]
  have hd_H : DifferentiableAt ℝ (fun z ↦ horizPartial F mu (z, p.2)) p.1 :=
    (differentiableAt_horizPartial hF mu).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hd_F : DifferentiableAt ℝ (fun z ↦ F (z, p.2)) p.1 :=
    hF_diff.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hinv : HasFDerivAt (fun z ↦ (F (z, p.2))⁻¹)
      ((-(F p ^ 2)⁻¹) • fderiv ℝ (fun z ↦ F (z, p.2)) p.1) p.1 :=
    (hasDerivAt_inv hF_pos.ne').comp_hasFDerivAt p.1 hd_F.hasFDerivAt
  have hmul : HasFDerivAt (fun z ↦ (-2 * horizPartial F mu (z, p.2)) * (F (z, p.2))⁻¹)
      ((-2 * horizPartial F mu p) • ((-(F p ^ 2)⁻¹) • fderiv ℝ (fun z ↦ F (z, p.2)) p.1) +
        (F p)⁻¹ • ((-2 : ℝ) • fderiv ℝ (fun z ↦ horizPartial F mu (z, p.2)) p.1)) p.1 :=
    (hd_H.hasFDerivAt.const_mul (-2 : ℝ)).fun_mul hinv
  have h2nd : horizPartial (horizPartial (fun q ↦ -2 * Real.log (F q)) mu) nu p =
      (-2 * horizPartial (horizPartial F mu) nu p * F p +
        2 * horizPartial F mu p * horizPartial F nu p) / F p ^ 2 := by
    rw [horizPartial_apply, h_left.fderiv_eq, hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← horizPartial_apply]
    field_simp [hF_pos.ne']; ring
  rw [h2nd, horizPartial_neg_two_log hF_diff hF_pos mu, horizPartial_neg_two_log hF_diff hF_pos nu]
  field_simp [hF_pos.ne']; ring

/-- Second-partial vertical identity `2 ∂̄_a ∂̄_b f - ∂̄_a f ∂̄_b f = -4 ∂̄_a ∂̄_b F / F` for
`f = -2 ln F`. -/
theorem vertPartial2_neg_two_log {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F p) (hF_pos : 0 < F p) (a b : Fin n) :
    2 * vertPartial (vertPartial (fun q ↦ -2 * Real.log (F q)) a) b p -
        vertPartial (fun q ↦ -2 * Real.log (F q)) a p *
          vertPartial (fun q ↦ -2 * Real.log (F q)) b p =
      -4 * vertPartial (vertPartial F a) b p / F p := by
  have hF_diff : DifferentiableAt ℝ F p := hF.differentiableAt (by norm_num)
  have hF_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q ∧ 0 < F q :=
    (hF.eventually_differentiableAt one_le_two).and
      (continuousAt_const.eventually_lt hF_diff.continuousAt hF_pos)
  have hp_tend : Tendsto (fun w ↦ (p.1, w)) (𝓝 p.2) (𝓝 p) :=
    ((continuousAt_const (y := p.1)).prodMk continuousAt_id).tendsto
  have h_right : (fun w ↦ vertPartial (fun q ↦ -2 * Real.log (F q)) a (p.1, w)) =ᶠ[𝓝 p.2]
      fun w ↦ (-2 * vertPartial F a (p.1, w)) * (F (p.1, w))⁻¹ :=
    (hp_tend.eventually hF_nhds).mono fun w ⟨hdw, hposw⟩ ↦ by
      dsimp only; rw [vertPartial_neg_two_log hdw hposw a, div_eq_mul_inv]
  have hd_V : DifferentiableAt ℝ (fun w ↦ vertPartial F a (p.1, w)) p.2 :=
    (differentiableAt_vertPartial hF a).comp p.2
      ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have hd_F : DifferentiableAt ℝ (fun w ↦ F (p.1, w)) p.2 :=
    hF_diff.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have hinv : HasFDerivAt (fun w ↦ (F (p.1, w))⁻¹)
      ((-(F p ^ 2)⁻¹) • fderiv ℝ (fun w ↦ F (p.1, w)) p.2) p.2 :=
    (hasDerivAt_inv hF_pos.ne').comp_hasFDerivAt p.2 hd_F.hasFDerivAt
  have hmul : HasFDerivAt (fun w ↦ (-2 * vertPartial F a (p.1, w)) * (F (p.1, w))⁻¹)
      ((-2 * vertPartial F a p) • ((-(F p ^ 2)⁻¹) • fderiv ℝ (fun w ↦ F (p.1, w)) p.2) +
        (F p)⁻¹ • ((-2 : ℝ) • fderiv ℝ (fun w ↦ vertPartial F a (p.1, w)) p.2)) p.2 :=
    (hd_V.hasFDerivAt.const_mul (-2 : ℝ)).fun_mul hinv
  have h2nd : vertPartial (vertPartial (fun q ↦ -2 * Real.log (F q)) a) b p =
      (-2 * vertPartial (vertPartial F a) b p * F p +
        2 * vertPartial F a p * vertPartial F b p) / F p ^ 2 := by
    rw [vertPartial_apply, h_right.fderiv_eq, hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← vertPartial_apply]
    field_simp [hF_pos.ne']; ring
  rw [h2nd, vertPartial_neg_two_log hF_diff hF_pos a, vertPartial_neg_two_log hF_diff hF_pos b]
  field_simp [hF_pos.ne']; ring

private lemma contDiffAt_separatedAnsatz {n : ℕ}
    {lam mu : Fin n → ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hlam : ∀ i, ContDiffAt ℝ 2 (lam i) (p.1 i))
    (hmu : ∀ j, ContDiffAt ℝ 2 (mu j) (p.2 j)) :
    ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, lam i (q.1 i) + ∑ j : Fin n, mu j (q.2 j)) p := by
  refine (ContDiffAt.sum fun i _ ↦ ?_).add (ContDiffAt.sum fun j _ ↦ ?_)
  · exact (hlam i).comp p
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p contDiffAt_fst)
  · exact (hmu j).comp p
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp p contDiffAt_snd)

private lemma hasFDerivAt_coord_fn {n : ℕ} {φ : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (i : Fin n) (hφ : DifferentiableAt ℝ φ (z i)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ φ (w i))
      ((deriv φ (z i)) • EuclideanSpace.proj (𝕜 := ℝ) i) z :=
  hφ.hasDerivAt.comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma horizPartial_separatedAnsatz_nhds {n : ℕ}
    {lam mu : Fin n → ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hlam : ∀ i, ContDiffAt ℝ 2 (lam i) (p.1 i)) (a : Fin n) :
    (fun z ↦ horizPartial (fun q ↦ ∑ i : Fin n, lam i (q.1 i) +
        ∑ j : Fin n, mu j (q.2 j)) a (z, p.2)) =ᶠ[𝓝 p.1]
      fun z ↦ deriv (lam a) (z a) := by
  have hdiff_all : ∀ᶠ z in 𝓝 p.1, ∀ i : Fin n, DifferentiableAt ℝ (lam i) (z i) :=
    Filter.eventually_all.mpr fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.eventually
        ((hlam i).eventually_differentiableAt one_le_two)
  refine hdiff_all.mono fun z hz ↦ ?_
  have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, lam i (w i) + ∑ j : Fin n, mu j (p.2 j))
      (∑ i : Fin n, (deriv (lam i) (z i)) • EuclideanSpace.proj (𝕜 := ℝ) i) z :=
    (HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_coord_fn i (hz i)).add_const _
  dsimp only
  rw [horizPartial_apply, hsum.fderiv]
  simp [EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]

private lemma vertPartial_separatedAnsatz_nhds {n : ℕ}
    {lam mu : Fin n → ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hmu : ∀ j, ContDiffAt ℝ 2 (mu j) (p.2 j)) (a : Fin n) :
    (fun w ↦ vertPartial (fun q ↦ ∑ i : Fin n, lam i (q.1 i) +
        ∑ j : Fin n, mu j (q.2 j)) a (p.1, w)) =ᶠ[𝓝 p.2]
      fun w ↦ deriv (mu a) (w a) := by
  have hdiff_all : ∀ᶠ w in 𝓝 p.2, ∀ j : Fin n, DifferentiableAt ℝ (mu j) (w j) :=
    Filter.eventually_all.mpr fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.eventually
        ((hmu j).eventually_differentiableAt one_le_two)
  refine hdiff_all.mono fun w hw ↦ ?_
  have hsum : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, lam i (p.1 i) + ∑ j : Fin n, mu j (u j))
      (∑ j : Fin n, (deriv (mu j) (w j)) • EuclideanSpace.proj (𝕜 := ℝ) j) w :=
    (HasFDerivAt.fun_sum fun j _ ↦ hasFDerivAt_coord_fn j (hw j)).const_add _
  dsimp only
  rw [vertPartial_apply, hsum.fderiv]
  simp [EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]

/-- Second horizontal partial derivative of an additive separated function
`F(x, y) = ∑ i, λ_i(x^i) + ∑ j, μ_j(y^j)`. -/
theorem horizPartial2_separatedAnsatz {n : ℕ}
    {lam mu : Fin n → ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hlam : ∀ i, ContDiffAt ℝ 2 (lam i) (p.1 i)) (a b : Fin n) :
    horizPartial (horizPartial (fun q ↦ ∑ i : Fin n, lam i (q.1 i) +
        ∑ j : Fin n, mu j (q.2 j)) a) b p =
      if b = a then deriv (deriv (lam a)) (p.1 a) else 0 := by
  have hderiv_diff : DifferentiableAt ℝ (deriv (lam a)) (p.1 a) :=
    ((hlam a).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero |>.clm_apply
      (differentiableAt_const (1 : ℝ))
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ deriv (lam a) (z a))
      ((deriv (deriv (lam a)) (p.1 a)) • EuclideanSpace.proj (𝕜 := ℝ) a) p.1 :=
    hasFDerivAt_coord_fn a hderiv_diff
  rw [horizPartial_apply, (horizPartial_separatedAnsatz_nhds (mu := mu) hlam a).fderiv_eq,
    hfd.fderiv]
  simp [EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply, eq_comm]

/-- Off-diagonal mixed second horizontal partial derivatives vanish for an additive separated
function. -/
theorem horizPartial2_separatedAnsatz_of_ne {n : ℕ}
    {lam mu : Fin n → ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hlam : ∀ i, ContDiffAt ℝ 2 (lam i) (p.1 i)) {a b : Fin n} (hne : a ≠ b) :
    horizPartial (horizPartial (fun q ↦ ∑ i : Fin n, lam i (q.1 i) +
        ∑ j : Fin n, mu j (q.2 j)) a) b p = 0 := by
  rw [horizPartial2_separatedAnsatz hlam a b, ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm]

/-- Second vertical partial derivative of an additive separated function
`F(x, y) = ∑ i, λ_i(x^i) + ∑ j, μ_j(y^j)`. -/
theorem vertPartial2_separatedAnsatz {n : ℕ}
    {lam mu : Fin n → ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hmu : ∀ j, ContDiffAt ℝ 2 (mu j) (p.2 j)) (a b : Fin n) :
    vertPartial (vertPartial (fun q ↦ ∑ i : Fin n, lam i (q.1 i) +
        ∑ j : Fin n, mu j (q.2 j)) a) b p =
      if b = a then deriv (deriv (mu a)) (p.2 a) else 0 := by
  have hderiv_diff : DifferentiableAt ℝ (deriv (mu a)) (p.2 a) :=
    ((hmu a).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero |>.clm_apply
      (differentiableAt_const (1 : ℝ))
  have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ deriv (mu a) (w a))
      ((deriv (deriv (mu a)) (p.2 a)) • EuclideanSpace.proj (𝕜 := ℝ) a) p.2 :=
    hasFDerivAt_coord_fn a hderiv_diff
  rw [vertPartial_apply, (vertPartial_separatedAnsatz_nhds (lam := lam) hmu a).fderiv_eq,
    hfd.fderiv]
  simp [EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply, eq_comm]

/-- Off-diagonal mixed second vertical partial derivatives vanish for an additive separated
function. -/
theorem vertPartial2_separatedAnsatz_of_ne {n : ℕ}
    {lam mu : Fin n → ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hmu : ∀ j, ContDiffAt ℝ 2 (mu j) (p.2 j)) {a b : Fin n} (hne : a ≠ b) :
    vertPartial (vertPartial (fun q ↦ ∑ i : Fin n, lam i (q.1 i) +
        ∑ j : Fin n, mu j (q.2 j)) a) b p = 0 := by
  rw [vertPartial2_separatedAnsatz hmu a b, ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm]

/-- If `F(x, y) = ∑ i, λ_i(x^i) + ∑ j, μ_j(y^j)` is `C²` and strictly positive at `p`, then
`f = -2 ln F` satisfies all off-diagonal field equations `2 f_{μν} = f_μ f_ν` (`μ ≠ ν`) and
`2 ∂̄_a ∂̄_b f = ∂̄_a f ∂̄_b f` (`a ≠ b`). -/
theorem neg_two_log_separatedAnsatz_satisfies_offdiag {n : ℕ}
    {lam mu : Fin n → ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hlam : ∀ i, ContDiffAt ℝ 2 (lam i) (p.1 i))
    (hmu : ∀ j, ContDiffAt ℝ 2 (mu j) (p.2 j))
    (hF_pos : 0 < ∑ i : Fin n, lam i (p.1 i) + ∑ j : Fin n, mu j (p.2 j)) :
    let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun q ↦ ∑ i : Fin n, lam i (q.1 i) + ∑ j : Fin n, mu j (q.2 j)
    let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun q ↦ -2 * Real.log (F q)
    (∀ ⦃a b : Fin n⦄, a ≠ b →
      2 * horizPartial (horizPartial f a) b p = horizPartial f a p * horizPartial f b p) ∧
    (∀ ⦃a b : Fin n⦄, a ≠ b →
      2 * vertPartial (vertPartial f a) b p = vertPartial f a p * vertPartial f b p) := by
  intro F f
  have hF : ContDiffAt ℝ 2 F p := contDiffAt_separatedAnsatz hlam hmu
  refine ⟨fun a b hne ↦ ?_, fun a b hne ↦ ?_⟩
  · have h2 := horizPartial2_neg_two_log hF hF_pos a b
    rw [horizPartial2_separatedAnsatz_of_ne hlam hne, mul_zero, zero_div] at h2
    exact sub_eq_zero.mp h2
  · have h2 := vertPartial2_neg_two_log hF hF_pos a b
    rw [vertPartial2_separatedAnsatz_of_ne hmu hne, mul_zero, zero_div] at h2
    exact sub_eq_zero.mp h2

end AuxiliarySeparatedFunction

/-! ### 2. Spatial Difference Reduction, Domain Constancy, and Thermodynamic Law -/

section ThermodynamicMetricLaw

/-- Under the spatial difference equations for `f = -2 ln F` with `F > 0`, the spatial diagonal
second partial derivatives of `F` coincide: `F_{11} = F_{22} = F_{33}` and
`F_{55} = F_{66} = F_{77}`. -/
theorem F_spatial_eq_of_spatial_diff
    {F : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiffAt ℝ 2 F p) (hF_pos : 0 < F p)
    (hdiffH : ∀ ⦃i j : Fin 4⦄, i ≠ 0 → j ≠ 0 →
      2 * (horizPartial (horizPartial (fun q ↦ -2 * Real.log (F q)) i) i p -
          horizPartial (horizPartial (fun q ↦ -2 * Real.log (F q)) j) j p) =
        horizPartial (fun q ↦ -2 * Real.log (F q)) i p ^ 2 -
          horizPartial (fun q ↦ -2 * Real.log (F q)) j p ^ 2)
    (hdiffV : ∀ ⦃i j : Fin 4⦄, i ≠ 0 → j ≠ 0 →
      2 * (vertPartial (vertPartial (fun q ↦ -2 * Real.log (F q)) i) i p -
          vertPartial (vertPartial (fun q ↦ -2 * Real.log (F q)) j) j p) =
        vertPartial (fun q ↦ -2 * Real.log (F q)) i p ^ 2 -
          vertPartial (fun q ↦ -2 * Real.log (F q)) j p ^ 2) :
    (horizPartial (horizPartial F 1) 1 p = horizPartial (horizPartial F 2) 2 p ∧
      horizPartial (horizPartial F 2) 2 p = horizPartial (horizPartial F 3) 3 p) ∧
    (vertPartial (vertPartial F 1) 1 p = vertPartial (vertPartial F 2) 2 p ∧
      vertPartial (vertPartial F 2) 2 p = vertPartial (vertPartial F 3) 3 p) := by
  have hF_ne : F p ≠ 0 := hF_pos.ne'
  have hH_eq (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
      horizPartial (horizPartial F i) i p = horizPartial (horizPartial F j) j p := by
    have hi2 := horizPartial2_neg_two_log hF hF_pos i i
    have hj2 := horizPartial2_neg_two_log hF hF_pos j j
    have hd := hdiffH hi hj
    have hdiv : -4 * horizPartial (horizPartial F i) i p / F p =
        -4 * horizPartial (horizPartial F j) j p / F p := by
      rw [← hi2, ← hj2]; linarith [sq (horizPartial (fun q ↦ -2 * Real.log (F q)) i p),
        sq (horizPartial (fun q ↦ -2 * Real.log (F q)) j p)]
    field_simp [hF_pos.ne'] at hdiv; linarith
  have hV_eq (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
      vertPartial (vertPartial F i) i p = vertPartial (vertPartial F j) j p := by
    have hi2 := vertPartial2_neg_two_log hF hF_pos i i
    have hj2 := vertPartial2_neg_two_log hF hF_pos j j
    have hd := hdiffV hi hj
    have hdiv : -4 * vertPartial (vertPartial F i) i p / F p =
        -4 * vertPartial (vertPartial F j) j p / F p := by
      rw [← hi2, ← hj2]; linarith [sq (vertPartial (fun q ↦ -2 * Real.log (F q)) i p),
        sq (vertPartial (fun q ↦ -2 * Real.log (F q)) j p)]
    field_simp [hF_pos.ne'] at hdiv; linarith
  exact ⟨⟨hH_eq 1 2 (by decide) (by decide), hH_eq 2 3 (by decide) (by decide)⟩,
    ⟨hV_eq 1 2 (by decide) (by decide), hV_eq 2 3 (by decide) (by decide)⟩⟩

/-- Spatial second-derivative equalities `F_{11} = F_{22} = F_{33}` and `F_{55} = F_{66} = F_{77}`
deduced directly from the bundle Einstein field equations for `f = -2 ln F`. -/
theorem satisfiesBundleFieldEqs_F_spatial_eq
    {F : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {ρ pH φ pV : ℝ} (hF : ContDiffAt ℝ 2 F p) (hF_pos : 0 < F p)
    (hfe : SatisfiesBundleFieldEqs (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0)
      (fun q ↦ -2 * Real.log (F q)) p (diagFluidStress ρ pH) (diagFluidStress φ pV)) :
    (horizPartial (horizPartial F 1) 1 p = horizPartial (horizPartial F 2) 2 p ∧
      horizPartial (horizPartial F 2) 2 p = horizPartial (horizPartial F 3) 3 p) ∧
    (vertPartial (vertPartial F 1) 1 p = vertPartial (vertPartial F 2) 2 p ∧
      vertPartial (vertPartial F 2) 2 p = vertPartial (vertPartial F 3) 3 p) :=
  have hd := satisfiesBundleFieldEqs_minkowski_spatial_diff (contDiffAt_neg_two_log hF hF_pos) hfe
  F_spatial_eq_of_spatial_diff hF hF_pos hd.1 hd.2

/-- Spatial second-derivative equalities `F_{11} = F_{22} = F_{33}` and `F_{55} = F_{66} = F_{77}`
deduced directly from `paperFlatFieldEquations` for `f = -2 ln F`. -/
theorem paperFlatFieldEquations_F_spatial_eq
    {F : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {ρ pH φ pV : ℝ} (hF : ContDiffAt ℝ 2 F p) (hF_pos : 0 < F p)
    (hfe : paperFlatFieldEquations (fun q ↦ -2 * Real.log (F q)) p ρ pH φ pV) :
    (horizPartial (horizPartial F 1) 1 p = horizPartial (horizPartial F 2) 2 p ∧
      horizPartial (horizPartial F 2) 2 p = horizPartial (horizPartial F 3) 3 p) ∧
    (vertPartial (vertPartial F 1) 1 p = vertPartial (vertPartial F 2) 2 p ∧
      vertPartial (vertPartial F 2) 2 p = vertPartial (vertPartial F 3) 3 p) :=
  have hd := paperFlatFieldEquations_spatial_diff hfe
  F_spatial_eq_of_spatial_diff hF hF_pos hd.1 hd.2

/-- Ratio identity `(F_{11} - F_{55}) / F = -(ρ - φ) / 3` deduced from the paper's stated
diagonal flat-base field equations for `f = -2 ln F`. -/
theorem paperFlatFieldEquations_F_diff_ratio
    {F : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {ρ pH φ pV : ℝ} (hF : ContDiffAt ℝ 2 F p) (hF_pos : 0 < F p)
    (hfe : paperFlatFieldEquations (fun q ↦ -2 * Real.log (F q)) p ρ pH φ pV)
    (hEqH : horizPartial (horizPartial F 1) 1 p = horizPartial (horizPartial F 2) 2 p ∧
      horizPartial (horizPartial F 2) 2 p = horizPartial (horizPartial F 3) 3 p)
    (hEqV : vertPartial (vertPartial F 1) 1 p = vertPartial (vertPartial F 2) 2 p ∧
      vertPartial (vertPartial F 2) 2 p = vertPartial (vertPartial F 3) 3 p) :
    (horizPartial (horizPartial F 1) 1 p - vertPartial (vertPartial F 1) 1 p) / F p =
      -(ρ - φ) / 3 := by
  have heq0 := (paperFlatFieldEquations_iff _ _ _ _ _ _).mp hfe 0
  have heq4 := (paperFlatFieldEquations_iff _ _ _ _ _ _).mp hfe 4
  rw [paperFlatFieldLHS_apply, paperFlatFieldRHS_apply] at heq0 heq4
  dsimp only at heq0 heq4
  have hh (i : Fin 4) : 2 * horizPartial (horizPartial (fun q ↦ -2 * Real.log (F q)) i) i p -
      horizPartial (fun q ↦ -2 * Real.log (F q)) i p ^ 2 =
      -4 * horizPartial (horizPartial F i) i p / F p := by
    rw [sq]; exact horizPartial2_neg_two_log hF hF_pos i i
  have hv (i : Fin 4) : 2 * vertPartial (vertPartial (fun q ↦ -2 * Real.log (F q)) i) i p -
      vertPartial (fun q ↦ -2 * Real.log (F q)) i p ^ 2 =
      -4 * vertPartial (vertPartial F i) i p / F p := by
    rw [sq]; exact vertPartial2_neg_two_log hF hF_pos i i
  have hsub : 3 * (-4 * horizPartial (horizPartial F 1) 1 p / F p +
        (-4 * horizPartial (horizPartial F 2) 2 p / F p) +
        (-4 * horizPartial (horizPartial F 3) 3 p / F p)) -
      3 * (-4 * vertPartial (vertPartial F 1) 1 p / F p +
        (-4 * vertPartial (vertPartial F 2) 2 p / F p) +
        (-4 * vertPartial (vertPartial F 3) 3 p / F p)) = 12 * (ρ - φ) := by
    rw [← hh 1, ← hh 2, ← hh 3, ← hv 1, ← hv 2, ← hv 3]; linarith
  rw [← hEqH.2, ← hEqH.1, ← hEqV.2, ← hEqV.1] at hsub
  field_simp [hF_pos.ne'] at hsub ⊢; linarith

/-- On an open product domain `U`, if an additive `C²` separated function `F` satisfies
`F_{11} = F_{22}` and `F_{55} = F_{66}` everywhere on `U`, then `F_{11} - F_{55}` takes the same
value at any two points `q₁, q₂ ∈ U` (comparing both to the mixed swap point in `U`). -/
theorem separatedAnsatz_secondDeriv_sub_eq_on
    {I J : Fin 4 → Set ℝ} {lam mu : Fin 4 → ℝ → ℝ}
    (hI : ∀ i, IsOpen (I i)) (hJ : ∀ j, IsOpen (J j))
    (hlam : ∀ i, ContDiffOn ℝ 2 (lam i) (I i))
    (hmu : ∀ j, ContDiffOn ℝ 2 (mu j) (J j)) :
    let U : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
      {q | (∀ i, q.1 i ∈ I i) ∧ (∀ j, q.2 j ∈ J j)}
    let F : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ ∑ i : Fin 4, lam i (q.1 i) + ∑ j : Fin 4, mu j (q.2 j)
    (∀ q ∈ U, horizPartial (horizPartial F 1) 1 q = horizPartial (horizPartial F 2) 2 q) →
    (∀ q ∈ U, vertPartial (vertPartial F 1) 1 q = vertPartial (vertPartial F 2) 2 q) →
    ∀ q₁ ∈ U, ∀ q₂ ∈ U,
      horizPartial (horizPartial F 1) 1 q₁ - vertPartial (vertPartial F 1) 1 q₁ =
        horizPartial (horizPartial F 1) 1 q₂ - vertPartial (vertPartial F 1) 1 q₂ := by
  intro U F h12 h56 q₁ hq₁ q₂ hq₂
  let q_mix : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (WithLp.toLp 2 (fun i ↦ if i = 2 then q₂.1 2 else q₁.1 i),
      WithLp.toLp 2 (fun j ↦ if j = 2 then q₂.2 2 else q₁.2 j))
  have hq_mix : q_mix ∈ U := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hi : i = 2
      · simpa [q_mix, hi] using hq₂.1 2
      · simpa [q_mix, hi] using hq₁.1 i
    · by_cases hj : j = 2
      · simpa [q_mix, hj] using hq₂.2 2
      · simpa [q_mix, hj] using hq₁.2 j
  have hlam_at {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
      (hq : q ∈ U) (i : Fin 4) : ContDiffAt ℝ 2 (lam i) (q.1 i) :=
    (hlam i).contDiffAt ((hI i).mem_nhds (hq.1 i))
  have hmu_at {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
      (hq : q ∈ U) (j : Fin 4) : ContDiffAt ℝ 2 (mu j) (q.2 j) :=
    (hmu j).contDiffAt ((hJ j).mem_nhds (hq.2 j))
  have hH₁ : horizPartial (horizPartial F 1) 1 q₁ =
      horizPartial (horizPartial F 1) 1 q_mix := by
    rw [horizPartial2_separatedAnsatz (mu := mu) (hlam_at hq₁) 1 1,
      horizPartial2_separatedAnsatz (mu := mu) (hlam_at hq_mix) 1 1]
    simp [q_mix]
  have hH₂ : horizPartial (horizPartial F 2) 2 q_mix =
      horizPartial (horizPartial F 2) 2 q₂ := by
    rw [horizPartial2_separatedAnsatz (mu := mu) (hlam_at hq_mix) 2 2,
      horizPartial2_separatedAnsatz (mu := mu) (hlam_at hq₂) 2 2]
    simp [q_mix]
  have hHeq : horizPartial (horizPartial F 1) 1 q₁ = horizPartial (horizPartial F 1) 1 q₂ :=
    hH₁.trans ((h12 q_mix hq_mix).trans (hH₂.trans (h12 q₂ hq₂).symm))
  have hV₁ : vertPartial (vertPartial F 1) 1 q₁ = vertPartial (vertPartial F 1) 1 q_mix := by
    rw [vertPartial2_separatedAnsatz (lam := lam) (hmu_at hq₁) 1 1,
      vertPartial2_separatedAnsatz (lam := lam) (hmu_at hq_mix) 1 1]
    simp [q_mix]
  have hV₂ : vertPartial (vertPartial F 2) 2 q_mix = vertPartial (vertPartial F 2) 2 q₂ := by
    rw [vertPartial2_separatedAnsatz (lam := lam) (hmu_at hq_mix) 2 2,
      vertPartial2_separatedAnsatz (lam := lam) (hmu_at hq₂) 2 2]
    simp [q_mix]
  have hVeq : vertPartial (vertPartial F 1) 1 q₁ = vertPartial (vertPartial F 1) 1 q₂ :=
    hV₁.trans ((h56 q_mix hq_mix).trans (hV₂.trans (h56 q₂ hq₂).symm))
  rw [hHeq, hVeq]

/-- On an open product domain `U`, if an additive `C²` separated function `F` satisfies
`F_{11} = F_{22}` and `F_{55} = F_{66}` everywhere on `U`, then `F_{11} - F_{55}` is constant on
`U`. -/
theorem separatedAnsatz_secondDeriv_sub_const_on
    {I J : Fin 4 → Set ℝ} {lam mu : Fin 4 → ℝ → ℝ}
    (hI : ∀ i, IsOpen (I i)) (hJ : ∀ j, IsOpen (J j))
    (hlam : ∀ i, ContDiffOn ℝ 2 (lam i) (I i))
    (hmu : ∀ j, ContDiffOn ℝ 2 (mu j) (J j)) :
    let U : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
      {q | (∀ i, q.1 i ∈ I i) ∧ (∀ j, q.2 j ∈ J j)}
    let F : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ ∑ i : Fin 4, lam i (q.1 i) + ∑ j : Fin 4, mu j (q.2 j)
    (∀ q ∈ U, horizPartial (horizPartial F 1) 1 q = horizPartial (horizPartial F 2) 2 q) →
    (∀ q ∈ U, vertPartial (vertPartial F 1) 1 q = vertPartial (vertPartial F 2) 2 q) →
    ∃ c : ℝ, ∀ q ∈ U,
      horizPartial (horizPartial F 1) 1 q - vertPartial (vertPartial F 1) 1 q = c := by
  intro U F h12 h56
  rcases Set.eq_empty_or_nonempty U with hU | ⟨q₀, hq₀⟩
  · exact ⟨0, fun q hq ↦ absurd hq (by rw [hU]; exact Set.notMem_empty q)⟩
  · exact ⟨horizPartial (horizPartial F 1) 1 q₀ - vertPartial (vertPartial F 1) 1 q₀,
      fun q hq ↦ separatedAnsatz_secondDeriv_sub_eq_on hI hJ hlam hmu h12 h56 q hq q₀ hq₀⟩

/-- Conformal thermodynamic metric law (Sec. 4.1, lines 439--443 of `apssamp.tex`):
for an additive `C²` separated function `F(x, y) = ∑ i, λ_i(x^i) + ∑ j, μ_j(y^j) > 0` on an open
product domain `U`, if `f = -2 ln F` satisfies the paper's stated diagonal flat-base field
equations everywhere on `U` and `ρ q₀ ≠ φ q₀` at some `q₀ ∈ U`, then there is a positive constant
`χ > 0` such that `exp (-2 ln F(q)) = χ (ρ(q) - φ(q))²` and `g(q) = χ (ρ(q) - φ(q))² η` on all
of `U`. -/
theorem conformal_metric_thermodynamic_law
    {I J : Fin 4 → Set ℝ} {lam mu : Fin 4 → ℝ → ℝ}
    {ρ pH φ pV : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    (hI : ∀ i, IsOpen (I i)) (hJ : ∀ j, IsOpen (J j))
    (hlam : ∀ i, ContDiffOn ℝ 2 (lam i) (I i))
    (hmu : ∀ j, ContDiffOn ℝ 2 (mu j) (J j)) :
    let U : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
      {q | (∀ i, q.1 i ∈ I i) ∧ (∀ j, q.2 j ∈ J j)}
    let F : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ ∑ i : Fin 4, lam i (q.1 i) + ∑ j : Fin 4, mu j (q.2 j)
    (∀ q ∈ U, 0 < F q) →
    (∀ q ∈ U, paperFlatFieldEquations (fun r ↦ -2 * Real.log (F r)) q
      (ρ q) (pH q) (φ q) (pV q)) →
    (∃ q₀ ∈ U, ρ q₀ ≠ φ q₀) →
    ∃ χ : ℝ, 0 < χ ∧ ∀ q ∈ U,
      Real.exp (-2 * Real.log (F q)) = χ * (ρ q - φ q) ^ 2 ∧
      conformalMetricMatrix (fun _ ↦ minkowskiPlusMinus)
          (fun r ↦ -2 * Real.log (F r)) q =
        (χ * (ρ q - φ q) ^ 2) • metricMatrix (fun _ ↦ minkowskiPlusMinus) q.1 := by
  intro U F hF_pos hfe hne
  have hF_cd : ∀ q ∈ U, ContDiffAt ℝ 2 F q := fun q hq ↦
    contDiffAt_separatedAnsatz
      (fun i ↦ (hlam i).contDiffAt ((hI i).mem_nhds (hq.1 i)))
      (fun j ↦ (hmu j).contDiffAt ((hJ j).mem_nhds (hq.2 j)))
  have hEq : ∀ q ∈ U,
      (horizPartial (horizPartial F 1) 1 q = horizPartial (horizPartial F 2) 2 q ∧
        horizPartial (horizPartial F 2) 2 q = horizPartial (horizPartial F 3) 3 q) ∧
      (vertPartial (vertPartial F 1) 1 q = vertPartial (vertPartial F 2) 2 q ∧
        vertPartial (vertPartial F 2) 2 q = vertPartial (vertPartial F 3) 3 q) :=
    fun q hq ↦ paperFlatFieldEquations_F_spatial_eq (hF_cd q hq) (hF_pos q hq) (hfe q hq)
  obtain ⟨c, hc_eq⟩ := separatedAnsatz_secondDeriv_sub_const_on hI hJ hlam hmu
    (fun q hq ↦ (hEq q hq).1.1) (fun q hq ↦ (hEq q hq).2.1)
  obtain ⟨q₀, hq₀, hne₀⟩ := hne
  have hratio₀ := paperFlatFieldEquations_F_diff_ratio (hF_cd q₀ hq₀) (hF_pos q₀ hq₀)
    (hfe q₀ hq₀) (hEq q₀ hq₀).1 (hEq q₀ hq₀).2
  rw [hc_eq q₀ hq₀] at hratio₀
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_div] at hratio₀
    exact hne₀ (sub_eq_zero.mp (by linarith))
  refine ⟨(9 * c ^ 2)⁻¹, by positivity, fun q hq ↦ ?_⟩
  have hratio := paperFlatFieldEquations_F_diff_ratio (hF_cd q hq) (hF_pos q hq)
    (hfe q hq) (hEq q hq).1 (hEq q hq).2
  rw [hc_eq q hq] at hratio
  have hFinv : (F q)⁻¹ = -(ρ q - φ q) / (3 * c) := by
    have hmul := congrArg (· / c) hratio
    field_simp [hc_ne, (hF_pos q hq).ne'] at hmul ⊢
    linarith
  have hexp : Real.exp (-2 * Real.log (F q)) = (9 * c ^ 2)⁻¹ * (ρ q - φ q) ^ 2 := by
    have h1 : Real.exp (-2 * Real.log (F q)) = (Real.exp (Real.log (F q)) ^ 2)⁻¹ := by
      rw [show (-2 * Real.log (F q) : ℝ) = -(2 * Real.log (F q)) by ring, Real.exp_neg,
        show (2 * Real.log (F q) : ℝ) = Real.log (F q) + Real.log (F q) by ring,
        Real.exp_add, sq]
    rw [h1, Real.exp_log (hF_pos q hq), ← inv_pow, hFinv]
    field_simp [hc_ne]
    ring
  refine ⟨hexp, ?_⟩
  rw [conformalMetricMatrix_def, hexp]

/-- Global non-vacuous quadratic witness verifying all separated-ansatz hypotheses, the stated
diagonal flat-base field equations, the spatial second-derivative equalities, constant
`F_{11} - F_{55} = 1`, `ρ 0 ≠ φ 0`, and the conformal thermodynamic metric law
`g = χ (ρ - φ)² η` across all `q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)`. -/
theorem separated_ansatz_quadratic_witness :
    let lam : Fin 4 → ℝ → ℝ := fun i t ↦ if i = 0 then 2 else t ^ 2
    let mu : Fin 4 → ℝ → ℝ := fun j t ↦ if j = 0 then 0 else 2⁻¹ * t ^ 2
    let F : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ ∑ i : Fin 4, lam i (q.1 i) + ∑ j : Fin 4, mu j (q.2 j)
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ -2 * Real.log (F q)
    let ρ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ 15 / (2 * F q)
    let pH : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ -(23 / 2) * F q
    let φ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ 21 / (2 * F q)
    let pV : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ -(19 / 2) * F q
    (∀ q, 0 < F q) ∧
      (∀ q, ContDiffAt ℝ 2 F q) ∧
      (∀ q,
        (∀ ⦃a b : Fin 4⦄, a ≠ b →
          2 * horizPartial (horizPartial f a) b q = horizPartial f a q * horizPartial f b q) ∧
        (∀ ⦃a b : Fin 4⦄, a ≠ b →
          2 * vertPartial (vertPartial f a) b q = vertPartial f a q * vertPartial f b q)) ∧
      (∀ q, paperFlatFieldEquations f q (ρ q) (pH q) (φ q) (pV q)) ∧
      (∀ q,
        (horizPartial (horizPartial F 1) 1 q = horizPartial (horizPartial F 2) 2 q ∧
          horizPartial (horizPartial F 2) 2 q = horizPartial (horizPartial F 3) 3 q) ∧
        (vertPartial (vertPartial F 1) 1 q = vertPartial (vertPartial F 2) 2 q ∧
          vertPartial (vertPartial F 2) 2 q = vertPartial (vertPartial F 3) 3 q)) ∧
      (∀ q, horizPartial (horizPartial F 1) 1 q - vertPartial (vertPartial F 1) 1 q = 1) ∧
      ρ 0 ≠ φ 0 ∧
      (∀ q,
        Real.exp (f q) = (9 * (1 : ℝ) ^ 2)⁻¹ * (ρ q - φ q) ^ 2 ∧
        conformalMetricMatrix (fun _ ↦ minkowskiPlusMinus) f q =
          ((9 * (1 : ℝ) ^ 2)⁻¹ * (ρ q - φ q) ^ 2) •
            metricMatrix (fun _ ↦ minkowskiPlusMinus) q.1) := by
  intro lam mu F f ρ pH φ pV
  have hlam0 : lam 0 = fun _ ↦ 2 := funext fun t ↦ by simp [lam]
  have hlam_ne {i : Fin 4} (hi : i ≠ 0) : lam i = fun t ↦ t ^ 2 :=
    funext fun t ↦ by simp [lam, hi]
  have hmu0 : mu 0 = fun _ ↦ 0 := funext fun t ↦ by simp [mu]
  have hmu_ne {j : Fin 4} (hj : j ≠ 0) : mu j = fun t ↦ 2⁻¹ * t ^ 2 :=
    funext fun t ↦ by simp [mu, hj]
  have hlam_cd : ∀ i, ContDiff ℝ 2 (lam i) := fun i ↦ by
    by_cases hi : i = 0
    · rw [hi, hlam0]; exact contDiff_const
    · rw [hlam_ne hi]; exact contDiff_id.pow 2
  have hmu_cd : ∀ j, ContDiff ℝ 2 (mu j) := fun j ↦ by
    by_cases hj : j = 0
    · rw [hj, hmu0]; exact contDiff_const
    · rw [hmu_ne hj]; exact contDiff_const.mul (contDiff_id.pow 2)
  have hF_val (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      F q = 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 +
        2⁻¹ * (q.2 1 ^ 2 + q.2 2 ^ 2 + q.2 3 ^ 2) := by
    simp only [F, lam, mu, Fin.sum_univ_four, Fin.isValue]
    norm_num
    ring
  have hF_pos (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : 0 < F q := by
    rw [hF_val q]
    positivity
  have hF_cd (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ContDiffAt ℝ 2 F q :=
    contDiffAt_separatedAnsatz (fun i ↦ (hlam_cd i).contDiffAt)
      (fun j ↦ (hmu_cd j).contDiffAt)
  have hoff (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
    neg_two_log_separatedAnsatz_satisfies_offdiag
      (fun i ↦ (hlam_cd i).contDiffAt) (fun j ↦ (hmu_cd j).contDiffAt) (hF_pos q)
  have h_d2_sq (t : ℝ) : deriv (deriv fun s : ℝ ↦ s ^ 2) t = 2 := by
    have h1 : deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s := by
      ext s; simp [(hasDerivAt_pow 2 s).deriv]
    rw [h1]
    exact (by simpa using (hasDerivAt_id t).const_mul 2 :
      HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t).deriv
  have h_d2_half_sq (t : ℝ) : deriv (deriv fun s : ℝ ↦ 2⁻¹ * s ^ 2) t = 1 := by
    have h1 : deriv (fun s : ℝ ↦ 2⁻¹ * s ^ 2) = fun s : ℝ ↦ s := by
      ext s; have hd := (hasDerivAt_pow 2 s).const_mul (2⁻¹ : ℝ); simp [hd.deriv]
    rw [h1]
    exact (hasDerivAt_id t).deriv
  have h_F_h2 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a : Fin 4) :
      horizPartial (horizPartial F a) a q = if a = 0 then 0 else 2 := by
    rw [horizPartial2_separatedAnsatz (mu := mu) (fun i ↦ (hlam_cd i).contDiffAt) a a]
    simp only [↓reduceIte]
    by_cases ha : a = 0
    · rw [ha, hlam0, deriv_const']; simp
    · rw [hlam_ne ha, h_d2_sq]; simp [ha]
  have h_F_v2 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a : Fin 4) :
      vertPartial (vertPartial F a) a q = if a = 0 then 0 else 1 := by
    rw [vertPartial2_separatedAnsatz (lam := lam) (fun j ↦ (hmu_cd j).contDiffAt) a a]
    simp only [↓reduceIte]
    by_cases ha : a = 0
    · rw [ha, hmu0, deriv_const']; simp
    · rw [hmu_ne ha, h_d2_half_sq]; simp [ha]
  have hh2 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
      2 * horizPartial (horizPartial f i) i q - horizPartial f i q ^ 2 =
        if i = 0 then 0 else -8 / F q := by
    have h2 := horizPartial2_neg_two_log (hF_cd q) (hF_pos q) i i
    change 2 * horizPartial (horizPartial f i) i q - horizPartial f i q * horizPartial f i q =
      -4 * horizPartial (horizPartial F i) i q / F q at h2
    rw [← sq, h_F_h2 q i] at h2
    rw [h2]
    split_ifs <;> ring
  have hv2 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a : Fin 4) :
      2 * vertPartial (vertPartial f a) a q - vertPartial f a q ^ 2 =
        if a = 0 then 0 else -4 / F q := by
    have h2 := vertPartial2_neg_two_log (hF_cd q) (hF_pos q) a a
    change 2 * vertPartial (vertPartial f a) a q - vertPartial f a q * vertPartial f a q =
      -4 * vertPartial (vertPartial F a) a q / F q at h2
    rw [← sq, h_F_v2 q a] at h2
    rw [h2]
    split_ifs <;> ring
  have hexp (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      Real.exp (f q) = (F q ^ 2)⁻¹ := by
    have h1 : Real.exp (-2 * Real.log (F q)) = (Real.exp (Real.log (F q)) ^ 2)⁻¹ := by
      rw [show (-2 * Real.log (F q) : ℝ) = -(2 * Real.log (F q)) by ring, Real.exp_neg,
        show (2 * Real.log (F q) : ℝ) = Real.log (F q) + Real.log (F q) by ring,
        Real.exp_add, sq]
    change Real.exp (-2 * Real.log (F q)) = (F q ^ 2)⁻¹
    rw [h1, Real.exp_log (hF_pos q)]
  have hflat (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      paperFlatFieldEquations f q (ρ q) (pH q) (φ q) (pV q) :=
    (paperFlatFieldEquations_iff _ _ _ _ _ _).mpr fun k ↦ by
      have hFne : F q ≠ 0 := (hF_pos q).ne'
      have h0 := hh2 q 0; have h1 := hh2 q 1; have h2 := hh2 q 2; have h3 := hh2 q 3
      have v0 := hv2 q 0; have v1 := hv2 q 1; have v2 := hv2 q 2; have v3 := hv2 q 3
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, div_eq_mul_inv] at h0 h1 h2 h3 v0 v1 v2 v3
      let target : Fin 8 → ℝ
        | 0 => -72 * (F q)⁻¹
        | 1 | 2 | 3 => 48 * (F q)⁻¹
        | 4 => -36 * (F q)⁻¹
        | 5 | 6 | 7 => 24 * (F q)⁻¹
      have hLHS : paperFlatFieldLHS f q k = target k := by
        fin_cases k <;> rw [paperFlatFieldLHS_apply] <;> dsimp only [target] <;> linarith
      have hRHS : paperFlatFieldRHS f q (ρ q) (pH q) (φ q) (pV q) k = target k := by
        fin_cases k <;> rw [paperFlatFieldRHS_apply] <;> dsimp only [target, ρ, pH, φ, pV] <;>
          rw [hexp q] <;> field_simp [hFne] <;> ring
      exact hLHS.trans hRHS.symm
  have hEq (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      (horizPartial (horizPartial F 1) 1 q = horizPartial (horizPartial F 2) 2 q ∧
        horizPartial (horizPartial F 2) 2 q = horizPartial (horizPartial F 3) 3 q) ∧
      (vertPartial (vertPartial F 1) 1 q = vertPartial (vertPartial F 2) 2 q ∧
        vertPartial (vertPartial F 2) 2 q = vertPartial (vertPartial F 3) 3 q) := by
    simp only [h_F_h2 q, h_F_v2 q]; norm_num
  have hconst (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      horizPartial (horizPartial F 1) 1 q - vertPartial (vertPartial F 1) 1 q = 1 := by
    simp only [h_F_h2 q, h_F_v2 q]; norm_num
  have hF0 : F 0 = 2 := by simp [F, lam, mu, Fin.sum_univ_four]
  have hne0 : ρ 0 ≠ φ 0 := by
    dsimp only [ρ, φ]
    rw [hF0]
    norm_num
  have hmemU (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      q ∈ ({r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
        (∀ i, r.1 i ∈ (Set.univ : Set ℝ)) ∧ (∀ j, r.2 j ∈ (Set.univ : Set ℝ))}) :=
    ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩
  obtain ⟨χ, _, hχ⟩ := conformal_metric_thermodynamic_law
    (fun _ ↦ isOpen_univ) (fun _ ↦ isOpen_univ)
    (fun i ↦ (hlam_cd i).contDiffOn) (fun j ↦ (hmu_cd j).contDiffOn)
    (fun q _ ↦ hF_pos q) (fun q _ ↦ hflat q) ⟨0, hmemU 0, hne0⟩
  have hχ_eq : χ = (9 * (1 : ℝ) ^ 2)⁻¹ := by
    have h0 := (hχ 0 (hmemU 0)).1
    have hexp0 : Real.exp (f 0) = 4⁻¹ := by
      change Real.exp (-2 * Real.log (F 0)) = 4⁻¹
      rw [hexp 0, hF0]
      norm_num
    change Real.exp (f 0) = χ * (ρ 0 - φ 0) ^ 2 at h0
    rw [hexp0] at h0
    dsimp only [ρ, φ] at h0
    rw [hF0] at h0
    linarith
  refine ⟨hF_pos, hF_cd, hoff, hflat, hEq, hconst, hne0, fun q ↦ ?_⟩
  have hq := hχ q (hmemU q)
  rw [hχ_eq] at hq
  exact hq

/-- Counterexample showing that the thermodynamic metric law Eq. (441) (`g = χ (ρ - φ)² η`), which
holds under `paperFlatFieldEquations` (`conformal_metric_thermodynamic_law`), fails under the
true bundle Einstein field equations `SatisfiesBundleFieldEqs`: the separated ansatz
`F(x, y) = 2 + (x¹)² + (x²)² + (x³)²` (`μ_j = 0`) with `f = -2 ln F` satisfies all standing
separated-ansatz assumptions (`0 < F`, `C²`, `F_{11} = F_{22} = F_{33} = 2`,
`F_{55} = F_{66} = F_{77} = 0`), `ρ(x), p(x) : M → ℝ` depending solely on base coordinates `x`,
`ρ 0 ≠ φ 0`, and `SatisfiesBundleFieldEqs` globally on
`EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)` with exact diagonal fluid stress-energy
tensors, yet `exp(f 0) / (ρ 0 - φ 0)² = 1/36 ≠ 1/4 = exp(f (e₁, 0)) / (ρ e₁ - φ (e₁, 0))²`,
so no constant `χ : ℝ` satisfies `∀ q, exp (f q) = χ * (ρ q.1 - φ q) ^ 2`. -/
theorem eq441_thermodynamic_law_trueFieldEqs_counterexample :
    let lam : Fin 4 → ℝ → ℝ := fun i t ↦ if i = 0 then 2 else t ^ 2
    let mu : Fin 4 → ℝ → ℝ := fun _ _ ↦ 0
    let F : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ ∑ i : Fin 4, lam i (q.1 i) + ∑ j : Fin 4, mu j (q.2 j)
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ -2 * Real.log (F q)
    let X2 : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
    let ρ : EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun x ↦ 12 / (2 + X2 x) - 12 * X2 x / (2 + X2 x) ^ 2
    let pH : EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun x ↦ 8 * (2 + X2 x) - 12 * X2 x
    let φ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ 18 / F q - 24 * X2 q.1 / F q ^ 2
    let pV : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ 18 * F q - 24 * X2 q.1
    (∀ q, 0 < F q) ∧
      (∀ q, ContDiffAt ℝ 2 F q) ∧
      (∀ q, ContDiffAt ℝ 2 f q) ∧
      (∀ q,
        (horizPartial (horizPartial F 1) 1 q = horizPartial (horizPartial F 2) 2 q ∧
          horizPartial (horizPartial F 2) 2 q = horizPartial (horizPartial F 3) 3 q) ∧
        (vertPartial (vertPartial F 1) 1 q = vertPartial (vertPartial F 2) 2 q ∧
          vertPartial (vertPartial F 2) 2 q = vertPartial (vertPartial F 3) 3 q)) ∧
      (∀ q, SatisfiesBundleFieldEqs (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f q
        (diagFluidStress (ρ q.1) (-Real.exp (f q) * pH q.1))
        (diagFluidStress (φ q) (-Real.exp (f q) * pV q))) ∧
      ρ 0 ≠ φ 0 ∧
      ¬ ∃ χ : ℝ, ∀ q, Real.exp (f q) = χ * (ρ q.1 - φ q) ^ 2 := by
  intro lam mu F f X2 ρ pH φ pV
  have hlam0 : lam 0 = fun _ ↦ 2 := funext fun t ↦ by simp [lam]
  have hlam_ne {i : Fin 4} (hi : i ≠ 0) : lam i = fun t ↦ t ^ 2 :=
    funext fun t ↦ by simp [lam, hi]
  have hlam_cd : ∀ i, ContDiff ℝ 2 (lam i) := fun i ↦ by
    by_cases hi : i = 0
    · rw [hi, hlam0]; exact contDiff_const
    · rw [hlam_ne hi]; exact contDiff_id.pow 2
  have hmu_cd : ∀ j, ContDiff ℝ 2 (mu j) := fun _ ↦ contDiff_const
  have hF_val (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      F q = 2 + X2 q.1 := by
    simp only [F, X2, lam, mu, Fin.sum_univ_four, Fin.isValue]
    norm_num; ring
  have hF_pos (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : 0 < F q := by
    rw [hF_val q]; dsimp only [X2]; positivity
  have hF_cd (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ContDiffAt ℝ 2 F q :=
    contDiffAt_separatedAnsatz (fun i ↦ (hlam_cd i).contDiffAt)
      (fun j ↦ (hmu_cd j).contDiffAt)
  have hf_cd (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ContDiffAt ℝ 2 f q :=
    contDiffAt_neg_two_log (hF_cd q) (hF_pos q)
  have hoff (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
    neg_two_log_separatedAnsatz_satisfies_offdiag
      (fun i ↦ (hlam_cd i).contDiffAt) (fun j ↦ (hmu_cd j).contDiffAt) (hF_pos q)
  have hF_h1 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a : Fin 4) :
      horizPartial F a q = if a = 0 then 0 else 2 * q.1 a := by
    have h_nhds := (horizPartial_separatedAnsatz_nhds (mu := mu)
      (fun i ↦ (hlam_cd i).contDiffAt) (p := q) a).self_of_nhds
    change horizPartial F a (q.1, q.2) = _
    rw [show horizPartial F a (q.1, q.2) = deriv (lam a) (q.1 a) from h_nhds]
    by_cases ha : a = 0
    · rw [ha, hlam0, deriv_const']; simp
    · rw [hlam_ne ha]; simp [ha, (hasDerivAt_pow 2 (q.1 a)).deriv]
  have hF_v1 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a : Fin 4) :
      vertPartial F a q = 0 := by
    have h_nhds := (vertPartial_separatedAnsatz_nhds (lam := lam)
      (fun j ↦ (hmu_cd j).contDiffAt) (p := q) a).self_of_nhds
    change vertPartial F a (q.1, q.2) = 0
    rw [show vertPartial F a (q.1, q.2) = deriv (mu a) (q.2 a) from h_nhds]
    simp [mu]
  have h_d2_sq (t : ℝ) : deriv (deriv fun s : ℝ ↦ s ^ 2) t = 2 := by
    have h1 : deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s := by
      ext s; simp [(hasDerivAt_pow 2 s).deriv]
    rw [h1]
    exact (by simpa using (hasDerivAt_id t).const_mul 2 :
      HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t).deriv
  have h_F_h2 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a : Fin 4) :
      horizPartial (horizPartial F a) a q = if a = 0 then 0 else 2 := by
    rw [horizPartial2_separatedAnsatz (mu := mu) (fun i ↦ (hlam_cd i).contDiffAt) a a]
    simp only [↓reduceIte]
    by_cases ha : a = 0
    · rw [ha, hlam0, deriv_const']; simp
    · rw [hlam_ne ha, h_d2_sq]; simp [ha]
  have h_F_v2 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a : Fin 4) :
      vertPartial (vertPartial F a) a q = 0 := by
    rw [vertPartial2_separatedAnsatz (lam := lam) (fun j ↦ (hmu_cd j).contDiffAt) a a]
    simp [mu]
  have hf_h1 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a : Fin 4) :
      horizPartial f a q = if a = 0 then 0 else -4 * q.1 a / F q := by
    dsimp only [f]
    rw [horizPartial_neg_two_log ((hF_cd q).differentiableAt (by norm_num)) (hF_pos q) a,
      hF_h1 q a]
    by_cases ha : a = 0 <;> simp [ha]; ring
  have hf_v1 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a : Fin 4) :
      vertPartial f a q = 0 := by
    dsimp only [f]
    rw [vertPartial_neg_two_log ((hF_cd q).differentiableAt (by norm_num)) (hF_pos q) a,
      hF_v1 q a]
    simp
  have hf_h2 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a : Fin 4) :
      horizPartial (horizPartial f a) a q =
        if a = 0 then 0 else -4 / F q + 8 * q.1 a ^ 2 / F q ^ 2 := by
    have hFne := (hF_pos q).ne'
    have h2 := horizPartial2_neg_two_log (hF_cd q) (hF_pos q) a a
    change 2 * horizPartial (horizPartial f a) a q - horizPartial f a q * horizPartial f a q =
      -4 * horizPartial (horizPartial F a) a q / F q at h2
    rw [h_F_h2 q a, hf_h1 q a] at h2
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte, mul_zero, zero_div, sub_zero] at h2 ⊢; linarith
    · simp only [ha, ↓reduceIte] at h2 ⊢; field_simp [hFne] at h2 ⊢; linarith
  have hf_v2 (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (a : Fin 4) :
      vertPartial (vertPartial f a) a q = 0 := by
    have h2 := vertPartial2_neg_two_log (hF_cd q) (hF_pos q) a a
    change 2 * vertPartial (vertPartial f a) a q - vertPartial f a q * vertPartial f a q =
      -4 * vertPartial (vertPartial F a) a q / F q at h2
    rw [h_F_v2 q a, hf_v1 q a] at h2
    simp only [mul_zero, zero_div, sub_zero] at h2
    linarith
  have hexp (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      Real.exp (f q) = (F q ^ 2)⁻¹ := by
    have h1 : Real.exp (-2 * Real.log (F q)) = (Real.exp (Real.log (F q)) ^ 2)⁻¹ := by
      rw [show (-2 * Real.log (F q) : ℝ) = -(2 * Real.log (F q)) by ring, Real.exp_neg,
        show (2 * Real.log (F q) : ℝ) = Real.log (F q) + Real.log (F q) by ring,
        Real.exp_add, sq]
    change Real.exp (-2 * Real.log (F q)) = (F q ^ 2)⁻¹
    rw [h1, Real.exp_log (hF_pos q)]
  have hexp_neg (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      Real.exp (-f q) = F q ^ 2 := by
    rw [Real.exp_neg, hexp q, inv_inv]
  have hLapH (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      horizLaplacianF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f q =
        12 / F q - 8 * X2 q.1 / F q ^ 2 := by
    have hFne := (hF_pos q).ne'
    rw [horizLaplacianF_minkowskiPlusMinus, hf_h2 q 0, hf_h2 q 1, hf_h2 q 2, hf_h2 q 3]
    dsimp only [X2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hFne]; ring
  have hGradH (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      horizGradSqF (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f q =
        -16 * X2 q.1 / F q ^ 2 := by
    have hFne := (hF_pos q).ne'
    rw [horizGradSqF_minkowskiPlusMinus, hf_h1 q 0, hf_h1 q 1, hf_h1 q 2, hf_h1 q 3]
    dsimp only [X2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hFne]; ring
  have hLapV (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      vertLaplacianF (fun _ ↦ minkowskiPlusMinus) f q = 0 := by
    rw [vertLaplacianF_minkowskiPlusMinus, hf_v2 q 0, hf_v2 q 1, hf_v2 q 2, hf_v2 q 3]
    ring
  have hGradV (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      vertGradSqF (fun _ ↦ minkowskiPlusMinus) f q = 0 := by
    rw [vertGradSqF_minkowskiPlusMinus, hf_v1 q 0, hf_v1 q 1, hf_v1 q 2, hf_v1 q 3]
    ring
  have hfe (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      SatisfiesBundleFieldEqs (fun _ ↦ minkowskiPlusMinus) (fun _ _ _ ↦ 0) f q
        (diagFluidStress (ρ q.1) (-Real.exp (f q) * pH q.1))
        (diagFluidStress (φ q) (-Real.exp (f q) * pV q)) := by
    have hFne := (hF_pos q).ne'
    refine (satisfiesBundleFieldEqs_iff _ _ _ _ _ _).mpr ⟨fun mu nu ↦ ?_, fun a b ↦ ?_⟩
    · by_cases hne : mu = nu
      · subst hne
        dsimp only [ρ, pH]
        rw [horizEinsteinTensor_def, horizRicci_minkowskiPlusMinus (hf_cd q) mu mu,
          bundleScalarR_minkowskiPlusMinus (hf_cd q), hLapH q, hGradH q, hLapV q, hGradV q,
          conformalMetricMatrix_apply, metricMatrix_minkowskiPlusMinus_apply,
          hexp q, hexp_neg q, hf_h2 q mu, hf_h1 q mu, ← hF_val q]
        fin_cases mu <;> simp [diagFluidStress_def] <;> field_simp [hFne] <;> ring
      · rw [horizEinsteinTensor_minkowskiPlusMinus_of_ne (hf_cd q) hne,
          diagFluidStress_of_ne _ _ hne]
        linarith [(hoff q).1 hne]
    · by_cases hne : a = b
      · subst hne
        rw [vertEinsteinTensor_def, vertRicci_minkowskiPlusMinus (hf_cd q) a a,
          bundleScalarR_minkowskiPlusMinus (hf_cd q), hLapH q, hGradH q, hLapV q, hGradV q,
          conformalMetricMatrix_apply, metricMatrix_minkowskiPlusMinus_apply,
          hexp q, hexp_neg q, hf_v2 q a, hf_v1 q a]
        fin_cases a <;> simp [diagFluidStress_def] <;> dsimp only [φ, pV] <;>
          field_simp [hFne] <;> ring
      · rw [vertEinsteinTensor_minkowskiPlusMinus_of_ne (hf_cd q) hne,
          diagFluidStress_of_ne _ _ hne]
        linarith [(hoff q).2 hne]
  have hEq (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      (horizPartial (horizPartial F 1) 1 q = horizPartial (horizPartial F 2) 2 q ∧
        horizPartial (horizPartial F 2) 2 q = horizPartial (horizPartial F 3) 3 q) ∧
      (vertPartial (vertPartial F 1) 1 q = vertPartial (vertPartial F 2) 2 q ∧
        vertPartial (vertPartial F 2) 2 q = vertPartial (vertPartial F 3) 3 q) := by
    simp only [h_F_h2 q, h_F_v2 q]; norm_num
  have hF0 : F 0 = 2 := by rw [hF_val 0]; simp [X2]
  have hX0 : X2 0 = 0 := by simp [X2]
  have hne0 : ρ 0 ≠ φ 0 := by
    dsimp only [ρ, φ]; change 12 / (2 + X2 0) - 12 * X2 0 / (2 + X2 0) ^ 2 ≠
      18 / F 0 - 24 * X2 0 / F 0 ^ 2
    rw [hF0, hX0]; norm_num
  have hno_law : ¬ ∃ χ : ℝ, ∀ q, Real.exp (f q) = χ * (ρ q.1 - φ q) ^ 2 := by
    rintro ⟨χ, hχ⟩
    let q₁ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (EuclideanSpace.single (1 : Fin 4) 1, 0)
    have hχ0 := hχ 0
    have hχ1 := hχ q₁
    have hX1 : X2 q₁.1 = 1 := by simp [X2, q₁]
    have hF1 : F q₁ = 3 := by rw [hF_val q₁, hX1]; norm_num
    dsimp only [ρ, φ] at hχ0 hχ1
    change Real.exp (f 0) = χ * (12 / (2 + X2 0) - 12 * X2 0 / (2 + X2 0) ^ 2 -
      (18 / F 0 - 24 * X2 0 / F 0 ^ 2)) ^ 2 at hχ0
    change Real.exp (f q₁) = χ * (12 / (2 + X2 q₁.1) - 12 * X2 q₁.1 / (2 + X2 q₁.1) ^ 2 -
      (18 / F q₁ - 24 * X2 q₁.1 / F q₁ ^ 2)) ^ 2 at hχ1
    rw [hexp 0, hF0, hX0] at hχ0
    rw [hexp q₁, hF1, hX1] at hχ1
    norm_num at hχ0 hχ1
    linarith
  exact ⟨hF_pos, hF_cd, hf_cd, hEq, hfe, hne0, hno_law⟩

end ThermodynamicMetricLaw

end Papers.arxiv_2308_13308
