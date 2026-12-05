module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Zhang, Mingjie Shao, Qiang Li, Ju Liu,
   "An efficient algorithm for multiuser sum-rate maximization of large-scale active RIS-aided
   MIMO system", arXiv:2312.07941 (v1), https://arxiv.org/abs/2312.07941. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_07941/README.md.
-/

public import Papers.arxiv_2312_07941.PrecoderSubproblem

/-!
# Section 3.2: Closed-Form Precoder Update, Algorithm 1 (`Alg:BCD`), and Intended-Domain Non-Vacuity

This module formalizes the majorized proximal-distance `w`-subproblem (Equations (10)–(11),
lines 280–290), the closed-form precoder update
`w_k^{ℓ+1} = (2 μ I_M + A)⁻¹ (b_k + μ [\tilde{w}_BS]_k^ℓ + μ [\tilde{w}_BR]_k^ℓ)` (line 309),
the complete BSUM homotopy algorithm (Algorithm 1, lines 316–336), and
intended-domain non-vacuity checks for Qian Zhang, Mingjie Shao, Qiang Li, and Ju Liu, *"An
efficient algorithm for multiuser sum-rate maximization of large-scale active RIS-aided MIMO
system"* (`arXiv:2312.07941v1`).

## Main declarations

* `Papers.arxiv_2312_07941.precoderSetDist`,
  `Papers.arxiv_2312_07941.precoderSetDist_le_of_mem`,
  `Papers.arxiv_2312_07941.precoderSetDist_sq_le_precoderNormSq_sub_of_mem`,
  `Papers.arxiv_2312_07941.precoderSetDist_bsConstraintSet_eq`,
  `Papers.arxiv_2312_07941.precoderSetDist_brConstraintSet_eq`: Euclidean distance
  `dist(w, X)` on `(ℂ^M)^K`, distance majorization inequalities of Equation (11) (lines 286–290),
  and distance attainment at `projBs` and `projBrW`.
* `Papers.arxiv_2312_07941.precoderPDAObjective`,
  `Papers.arxiv_2312_07941.precoderMajorizedObjective`,
  `Papers.arxiv_2312_07941.precoderPDAObjective_le_precoderMajorizedObjective`,
  `Papers.arxiv_2312_07941.precoderMajorizedObjective_self_eq_precoderPDAObjective`,
  `Papers.arxiv_2312_07941.precoderPDAObjective_precoderUpdateW_le`: Proximal-distance
  objective of Equation (10), majorized objective of Equations (10)–(11)
  (lines 280–290), MM tightness, and monotone PDA descent.
* `Papers.arxiv_2312_07941.precoderUpdateW`,
  `Papers.arxiv_2312_07941.precoderMajorizedObjective_sub_precoderUpdateW`,
  `Papers.arxiv_2312_07941.isMinOn_precoderMajorizedObjective`,
  `Papers.arxiv_2312_07941.precoderMajorizedObjective_eq_min_iff`: Closed-form precoder update
  (line 309), exact completion of the square, global optimality, and strict uniqueness.
* `Papers.arxiv_2312_07941.bsumStep`, `Papers.arxiv_2312_07941.bsumStep_optimality`,
  `Papers.arxiv_2312_07941.bsumMu`, `Papers.arxiv_2312_07941.bsumMu_strictMono`:
  One full iteration of Algorithm 1 (`\label{Alg:BCD}`, lines 316–336), combined block-update
  optimality and PDA descent, homotopy penalty sequence `μ^ℓ = μ_0 γ^ℓ`, and strict monotonicity.
* `Papers.arxiv_2312_07941.intended_domain_nonvacuity`: Joint intended-domain non-vacuity
  verification on a concrete non-real complex multi-antenna, multi-element active-RIS, multiuser
  MISO downlink system including active-boundary witnesses for all three projections.
-/

@[expose] public section

namespace Papers.arxiv_2312_07941

open Matrix Complex
open scoped BigOperators Matrix ComplexOrder

/-! ## Majorized `w`-subproblem and closed-form update `w_k^{ℓ+1}` (Equations (10)–(11)) -/

/-- The Euclidean `ℓ₂` distance `dist(w, X) = inf_{w' ∈ X} ‖w - w'‖₂` from a precoder tuple
`w : Fin K → Fin M → ℂ` to a constraint set `X` (Equations (10)–(11), lines 280–290). -/
noncomputable def precoderSetDist {M K : ℕ} (w : Fin K → Fin M → ℂ)
    (X : Set (Fin K → Fin M → ℂ)) : ℝ :=
  sInf ((fun y => precoderNorm (w - y)) '' X)

theorem precoderSetDist_def {M K : ℕ} (w : Fin K → Fin M → ℂ)
    (X : Set (Fin K → Fin M → ℂ)) :
    precoderSetDist w X = sInf ((fun y => precoderNorm (w - y)) '' X) := rfl

theorem precoderNormSq_sub_comm {M K : ℕ} (x y : Fin K → Fin M → ℂ) :
    precoderNormSq (x - y) = precoderNormSq (y - x) := by
  simp only [precoderNormSq_def, Pi.sub_apply]
  refine Finset.sum_congr rfl fun k _ => l2NormSq_sub_comm (x k) (y k)

theorem bddBelow_image_precoderNorm_sub {M K : ℕ} (w : Fin K → Fin M → ℂ)
    (X : Set (Fin K → Fin M → ℂ)) :
    BddBelow ((fun y => precoderNorm (w - y)) '' X) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  exact precoderNorm_nonneg (w - y)

@[simp]
theorem precoderSetDist_nonneg {M K : ℕ} (w : Fin K → Fin M → ℂ)
    (X : Set (Fin K → Fin M → ℂ)) :
    0 ≤ precoderSetDist w X := by
  rw [precoderSetDist_def]
  exact Real.sInf_nonneg (by rintro _ ⟨y, _, rfl⟩; exact precoderNorm_nonneg (w - y))

/-- For any feasible point `\tilde{w} ∈ X`, `dist(w, X) ≤ ‖w - \tilde{w}‖₂`
(Equation (11), lines 286–290). -/
theorem precoderSetDist_le_of_mem {M K : ℕ} (w : Fin K → Fin M → ℂ)
    {X : Set (Fin K → Fin M → ℂ)} {w_tilde : Fin K → Fin M → ℂ} (hw : w_tilde ∈ X) :
    precoderSetDist w X ≤ precoderNorm (w - w_tilde) :=
  csInf_le (bddBelow_image_precoderNorm_sub w X) ⟨w_tilde, hw, rfl⟩

/-- Distance majorization inequality of Equation (11) (lines 286–290): for any feasible
`\tilde{w} ∈ X`, `dist²(w, X) ≤ ‖w - \tilde{w}‖₂²`. -/
theorem precoderSetDist_sq_le_precoderNormSq_sub_of_mem {M K : ℕ}
    (w : Fin K → Fin M → ℂ) {X : Set (Fin K → Fin M → ℂ)}
    {w_tilde : Fin K → Fin M → ℂ} (hw : w_tilde ∈ X) :
    (precoderSetDist w X) ^ 2 ≤ precoderNormSq (w - w_tilde) := by
  rw [← precoderNorm_sq (w - w_tilde)]
  exact sq_le_sq₀ (precoderSetDist_nonneg w X) (precoderNorm_nonneg (w - w_tilde)) |>.mpr
    (precoderSetDist_le_of_mem w hw)

/-- Distance attainment for `C_BS`: `dist(w, C_BS) = ‖w - projBs w PB‖₂` whenever `P_B ≥ 0`. -/
theorem precoderSetDist_bsConstraintSet_eq {M K : ℕ} (w : Fin K → Fin M → ℂ) {PB : ℝ}
    (hPB : 0 ≤ PB) :
    precoderSetDist w (bsConstraintSet PB) = precoderNorm (w - projBs w PB) := by
  apply le_antisymm
  · exact precoderSetDist_le_of_mem w (projBs_mem_bsConstraintSet w hPB)
  · rw [precoderSetDist_def]
    refine le_csInf ⟨_, ⟨projBs w PB, projBs_mem_bsConstraintSet w hPB, rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [precoderNorm_def, precoderNorm_def, precoderNormSq_sub_comm w (projBs w PB),
      precoderNormSq_sub_comm w v]
    exact Real.sqrt_le_sqrt (isMinOn_projBs w hPB hv)

/-- Distance attainment for the active-RIS ellipsoid `C_BR(ϕ)`:
`dist(w, {v | ∑_k v_k^H Ψ v_k ≤ P}) = ‖w - projBrW Ψ w P‖₂` whenever `Ψ ≽ 0` and `P > 0`. -/
theorem precoderSetDist_brConstraintSet_eq {M K : ℕ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hΨ : Ψ.PosSemidef) (w : Fin K → Fin M → ℂ) {P : ℝ} (hP : 0 < P) :
    precoderSetDist w {v | ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re ≤ P} =
      precoderNorm (w - projBrW Ψ w P) := by
  apply le_antisymm
  · exact precoderSetDist_le_of_mem w (projBrW_mem hΨ w hP)
  · rw [precoderSetDist_def]
    refine le_csInf ⟨_, ⟨projBrW Ψ w P, projBrW_mem hΨ w hP, rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [precoderNorm_def, precoderNorm_def, precoderNormSq_sub_comm w (projBrW Ψ w P),
      precoderNormSq_sub_comm w v]
    exact Real.sqrt_le_sqrt (isMinOn_projBrW hΨ w hP hv)

/-- The proximal-distance objective of Equation (10) (`\label{eq:PDA1}`, line 280):
`∑_{k=1}^K w_k^H A w_k - ∑_{k=1}^K Re(2 b_k^H w_k) + μ dist²(w, C_BS) + μ dist²(w, C_BR)`. -/
noncomputable def precoderPDAObjective {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b : Fin K → Fin M → ℂ) (μ : ℝ) (X_bs X_br : Set (Fin K → Fin M → ℂ))
    (w : Fin K → Fin M → ℂ) : ℝ :=
  precoderQuadObjective A b w + μ * (precoderSetDist w X_bs) ^ 2 +
    μ * (precoderSetDist w X_br) ^ 2

theorem precoderPDAObjective_def {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b : Fin K → Fin M → ℂ) (μ : ℝ) (X_bs X_br : Set (Fin K → Fin M → ℂ))
    (w : Fin K → Fin M → ℂ) :
    precoderPDAObjective A b μ X_bs X_br w =
      precoderQuadObjective A b w + μ * (precoderSetDist w X_bs) ^ 2 +
        μ * (precoderSetDist w X_br) ^ 2 := rfl

/-- On doubly feasible precoders `w ∈ X_bs ∩ X_br`, the PDA objective (10) coincides with the
quadratic objective (9). -/
theorem precoderPDAObjective_eq_precoderQuadObjective_of_mem {M K : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (b : Fin K → Fin M → ℂ) (μ : ℝ)
    {X_bs X_br : Set (Fin K → Fin M → ℂ)} {w : Fin K → Fin M → ℂ}
    (hbs : w ∈ X_bs) (hbr : w ∈ X_br) :
    precoderPDAObjective A b μ X_bs X_br w = precoderQuadObjective A b w := by
  have hd1 : precoderSetDist w X_bs = 0 := by
    apply le_antisymm _ (precoderSetDist_nonneg w X_bs)
    calc
      precoderSetDist w X_bs ≤ precoderNorm (w - w) := precoderSetDist_le_of_mem w hbs
      _ = 0 := by simp [precoderNorm_def]
  have hd2 : precoderSetDist w X_br = 0 := by
    apply le_antisymm _ (precoderSetDist_nonneg w X_br)
    calc
      precoderSetDist w X_br ≤ precoderNorm (w - w) := precoderSetDist_le_of_mem w hbr
      _ = 0 := by simp [precoderNorm_def]
  rw [precoderPDAObjective_def, hd1, hd2]
  ring

/-- The majorized proximal-distance objective of Equations (10)–(11) (lines 280–290):
`∑_{k=1}^K w_k^H A w_k - ∑_{k=1}^K Re(2 b_k^H w_k) + μ ‖w - \tilde{w}_BS‖₂²
  + μ ‖w - \tilde{w}_BR‖₂²`. -/
noncomputable def precoderMajorizedObjective {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b : Fin K → Fin M → ℂ) (μ : ℝ) (w_bs w_br w : Fin K → Fin M → ℂ) : ℝ :=
  precoderQuadObjective A b w + μ * precoderNormSq (w - w_bs) +
    μ * precoderNormSq (w - w_br)

theorem precoderMajorizedObjective_def {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b : Fin K → Fin M → ℂ) (μ : ℝ) (w_bs w_br w : Fin K → Fin M → ℂ) :
    precoderMajorizedObjective A b μ w_bs w_br w =
      precoderQuadObjective A b w + μ * precoderNormSq (w - w_bs) +
        μ * precoderNormSq (w - w_br) := rfl

/-- The majorized objective of Equations (10)–(11) upper-bounds the PDA objective of
Equation (10) for any feasible projections `\tilde{w}_BS ∈ X_bs` and
`\tilde{w}_BR ∈ X_br` when `μ ≥ 0` (lines 280–290). -/
theorem precoderPDAObjective_le_precoderMajorizedObjective {M K : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (b : Fin K → Fin M → ℂ) {μ : ℝ} (hμ : 0 ≤ μ)
    {X_bs X_br : Set (Fin K → Fin M → ℂ)} {w_bs w_br : Fin K → Fin M → ℂ}
    (hbs : w_bs ∈ X_bs) (hbr : w_br ∈ X_br) (w : Fin K → Fin M → ℂ) :
    precoderPDAObjective A b μ X_bs X_br w ≤
      precoderMajorizedObjective A b μ w_bs w_br w := by
  rw [precoderPDAObjective_def, precoderMajorizedObjective_def]
  have h1 := mul_le_mul_of_nonneg_left
    (precoderSetDist_sq_le_precoderNormSq_sub_of_mem w hbs) hμ
  have h2 := mul_le_mul_of_nonneg_left
    (precoderSetDist_sq_le_precoderNormSq_sub_of_mem w hbr) hμ
  linarith

/-- Majorization tightness of Equation (11) at the current iterate `w`: when the anchors are the
canonical projections `projBs w PB` and `projBrW Ψ w P`, the majorized objective equals the PDA
objective (10) at `w`. -/
theorem precoderMajorizedObjective_self_eq_precoderPDAObjective {M K : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (b : Fin K → Fin M → ℂ) (μ : ℝ)
    {Ψ : Matrix (Fin M) (Fin M) ℂ} (hΨ : Ψ.PosSemidef)
    (w : Fin K → Fin M → ℂ) {PB P : ℝ} (hPB : 0 ≤ PB) (hP : 0 < P) :
    precoderMajorizedObjective A b μ (projBs w PB) (projBrW Ψ w P) w =
      precoderPDAObjective A b μ (bsConstraintSet PB)
        {v | ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re ≤ P} w := by
  rw [precoderMajorizedObjective_def, precoderPDAObjective_def,
    precoderSetDist_bsConstraintSet_eq w hPB,
    precoderSetDist_brConstraintSet_eq hΨ w hP,
    precoderNorm_sq, precoderNorm_sq]

/-- The closed-form precoder update
`w_k^{ℓ+1} = (2 μ I_M + A)⁻¹ (b_k + μ [\tilde{w}_BS]_k^ℓ + μ [\tilde{w}_BR]_k^ℓ)`
(Section 3.2, line 309 & Algorithm 1, line 327). -/
noncomputable def precoderUpdateW {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b : Fin K → Fin M → ℂ) (μ : ℝ) (w_bs w_br : Fin K → Fin M → ℂ)
    (k : Fin K) : Fin M → ℂ :=
  ((((2 * μ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) + A)⁻¹) *ᵥ
    (b k + (μ : ℂ) • w_bs k + (μ : ℂ) • w_br k)

theorem precoderUpdateW_def {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b : Fin K → Fin M → ℂ) (μ : ℝ) (w_bs w_br : Fin K → Fin M → ℂ)
    (k : Fin K) :
    precoderUpdateW A b μ w_bs w_br k =
      ((((2 * μ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) + A)⁻¹) *ᵥ
        (b k + (μ : ℂ) • w_bs k + (μ : ℂ) • w_br k) := rfl

theorem mulVec_precoderUpdateW {M K : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (b : Fin K → Fin M → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (w_bs w_br : Fin K → Fin M → ℂ) (k : Fin K) :
    (((2 * μ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) + A) *ᵥ
      precoderUpdateW A b μ w_bs w_br k =
      b k + (μ : ℂ) • w_bs k + (μ : ℂ) • w_br k := by
  rw [precoderUpdateW_def, add_comm (((2 * μ : ℝ) : ℂ) • 1) A]
  exact mulVec_inv_add_smul_one hA (by linarith : 0 < 2 * μ)
    (b k + (μ : ℂ) • w_bs k + (μ : ℂ) • w_br k)

/-- Exact completion of the square for the majorized `w`-subproblem around `precoderUpdateW`:
`J_w(w) - J_w(w^{ℓ+1}) = ∑_{k=1}^K (w_k - w_k^{ℓ+1})^H A (w_k - w_k^{ℓ+1})
  + 2 μ ‖w - w^{ℓ+1}‖₂²`. -/
theorem precoderMajorizedObjective_sub_precoderUpdateW {M K : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef)
    (b : Fin K → Fin M → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (w_bs w_br w : Fin K → Fin M → ℂ) :
    precoderMajorizedObjective A b μ w_bs w_br w -
        precoderMajorizedObjective A b μ w_bs w_br (precoderUpdateW A b μ w_bs w_br) =
      (∑ k : Fin K, (star (w k - precoderUpdateW A b μ w_bs w_br k) ⬝ᵥ
        (A *ᵥ (w k - precoderUpdateW A b μ w_bs w_br k))).re) +
        2 * μ * precoderNormSq (w - precoderUpdateW A b μ w_bs w_br) := by
  set w_next := precoderUpdateW A b μ w_bs w_br
  rw [precoderMajorizedObjective_def, precoderMajorizedObjective_def,
    precoderQuadObjective_def, precoderQuadObjective_def,
    precoderNormSq_def, precoderNormSq_def, precoderNormSq_def,
    precoderNormSq_def, precoderNormSq_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hstat := mulVec_precoderUpdateW hA b hμ w_bs w_br k
  have hb_eq : b k = A *ᵥ w_next k + (μ : ℂ) • (w_next k - w_bs k) +
      (μ : ℂ) • (w_next k - w_br k) := by
    have h1 : (((2 * μ : ℝ) : ℂ) • w_next k) + A *ᵥ w_next k =
        b k + (μ : ℂ) • w_bs k + (μ : ℂ) • w_br k := by
      simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using hstat
    ext m
    have hm := congrFun h1 m
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat] at hm ⊢
    linear_combination -hm
  have hA_sub := isHermitian_quadForm_sub_re hA.isHermitian (w k) (w_next k)
  have hnorm_bs : l2NormSq (w k - w_bs k) - l2NormSq (w_next k - w_bs k) =
      l2NormSq (w k - w_next k) +
        2 * (star (w k - w_next k) ⬝ᵥ (w_next k - w_bs k)).re := by
    have hdecomp : w k - w_bs k = (w k - w_next k) - (w_bs k - w_next k) := by abel
    rw [hdecomp, l2NormSq_sub (w k - w_next k) (w_bs k - w_next k),
      l2NormSq_sub_comm (w_bs k) (w_next k)]
    have hneg : -(w_bs k - w_next k) = w_next k - w_bs k := by abel
    have hdot : (star (w k - w_next k) ⬝ᵥ (w_next k - w_bs k)).re =
        -(star (w k - w_next k) ⬝ᵥ (w_bs k - w_next k)).re := by
      rw [← hneg, dotProduct_neg, Complex.neg_re]
    linarith
  have hnorm_br : l2NormSq (w k - w_br k) - l2NormSq (w_next k - w_br k) =
      l2NormSq (w k - w_next k) +
        2 * (star (w k - w_next k) ⬝ᵥ (w_next k - w_br k)).re := by
    have hdecomp : w k - w_br k = (w k - w_next k) - (w_br k - w_next k) := by abel
    rw [hdecomp, l2NormSq_sub (w k - w_next k) (w_br k - w_next k),
      l2NormSq_sub_comm (w_br k) (w_next k)]
    have hneg : -(w_br k - w_next k) = w_next k - w_br k := by abel
    have hdot : (star (w k - w_next k) ⬝ᵥ (w_next k - w_br k)).re =
        -(star (w k - w_next k) ⬝ᵥ (w_br k - w_next k)).re := by
      rw [← hneg, dotProduct_neg, Complex.neg_re]
    linarith
  have hlin_sub : (2 * (star (b k) ⬝ᵥ w k)).re - (2 * (star (b k) ⬝ᵥ w_next k)).re =
      2 * (star (w k - w_next k) ⬝ᵥ (A *ᵥ w_next k)).re +
        2 * μ * (star (w k - w_next k) ⬝ᵥ (w_next k - w_bs k)).re +
        2 * μ * (star (w k - w_next k) ⬝ᵥ (w_next k - w_br k)).re := by
    have h1 : (2 * (star (b k) ⬝ᵥ w k)).re - (2 * (star (b k) ⬝ᵥ w_next k)).re =
        2 * (star (w k - w_next k) ⬝ᵥ b k).re := by
      have hconj : (star (b k) ⬝ᵥ (w k - w_next k)).re =
          (star (w k - w_next k) ⬝ᵥ b k).re := by
        rw [star_dotProduct_star (b k) (w k - w_next k), Complex.star_def, Complex.conj_re]
      rw [← hconj, dotProduct_sub]
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [h1, hb_eq, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.add_re,
      ofReal_mul_re_complex, ofReal_mul_re_complex]
    ring
  have hA_lin : (star (w k - w_next k) ⬝ᵥ (A *ᵥ w_next k)).re =
      (star (w k) ⬝ᵥ (A *ᵥ w_next k)).re - (star (w_next k) ⬝ᵥ (A *ᵥ w_next k)).re := by
    rw [star_sub, sub_dotProduct, Complex.sub_re]
  simp only [Pi.sub_apply]
  nlinarith

/-- Global optimality of the closed-form precoder update `precoderUpdateW` for the majorized
`w`-subproblem (line 309 & Algorithm 1, line 327). -/
theorem isMinOn_precoderMajorizedObjective {M K : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef)
    (b : Fin K → Fin M → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (w_bs w_br : Fin K → Fin M → ℂ) :
    IsMinOn (precoderMajorizedObjective A b μ w_bs w_br) Set.univ
      (precoderUpdateW A b μ w_bs w_br) := by
  rw [isMinOn_iff]
  intro w _
  have hsub := precoderMajorizedObjective_sub_precoderUpdateW hA b hμ w_bs w_br w
  have hA_nonneg : 0 ≤ ∑ k : Fin K,
      (star (w k - precoderUpdateW A b μ w_bs w_br k) ⬝ᵥ
        (A *ᵥ (w k - precoderUpdateW A b μ w_bs w_br k))).re :=
    Finset.sum_nonneg fun k _ => hA.re_dotProduct_nonneg _
  have hnorm_nonneg : 0 ≤ 2 * μ * precoderNormSq (w - precoderUpdateW A b μ w_bs w_br) :=
    mul_nonneg (by linarith) (precoderNormSq_nonneg _)
  linarith

/-- Strict uniqueness of the closed-form precoder update `precoderUpdateW` (line 309). -/
theorem precoderMajorizedObjective_eq_min_iff {M K : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef)
    (b : Fin K → Fin M → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (w_bs w_br w : Fin K → Fin M → ℂ) :
    precoderMajorizedObjective A b μ w_bs w_br w ≤
        precoderMajorizedObjective A b μ w_bs w_br (precoderUpdateW A b μ w_bs w_br) ↔
      w = precoderUpdateW A b μ w_bs w_br := by
  constructor
  · intro hle
    have hsub := precoderMajorizedObjective_sub_precoderUpdateW hA b hμ w_bs w_br w
    have hA_nonneg : 0 ≤ ∑ k : Fin K,
        (star (w k - precoderUpdateW A b μ w_bs w_br k) ⬝ᵥ
          (A *ᵥ (w k - precoderUpdateW A b μ w_bs w_br k))).re :=
      Finset.sum_nonneg fun k _ => hA.re_dotProduct_nonneg _
    have hnorm_nonneg : 0 ≤ precoderNormSq (w - precoderUpdateW A b μ w_bs w_br) :=
      precoderNormSq_nonneg _
    have hnorm_zero : precoderNormSq (w - precoderUpdateW A b μ w_bs w_br) = 0 := by
      nlinarith
    exact sub_eq_zero.mp (precoderNormSq_eq_zero_iff.mp hnorm_zero)
  · rintro rfl
    exact le_rfl

/-- Monotone descent of the `w`-PDA objective (Equation (10)) under one closed-form update
(line 309): `PDA(w^{ℓ+1}) ≤ PDA(w^ℓ)`. -/
theorem precoderPDAObjective_precoderUpdateW_le {M K : ℕ}
    {A Ψ : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) (hΨ : Ψ.PosSemidef)
    (b : Fin K → Fin M → ℂ) {μ PB P : ℝ} (hμ : 0 < μ) (hPB : 0 ≤ PB) (hP : 0 < P)
    (w : Fin K → Fin M → ℂ) :
    let X_br := {v : Fin K → Fin M → ℂ | ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re ≤ P}
    precoderPDAObjective A b μ (bsConstraintSet PB) X_br
        (precoderUpdateW A b μ (projBs w PB) (projBrW Ψ w P)) ≤
      precoderPDAObjective A b μ (bsConstraintSet PB) X_br w := by
  intro X_br
  have hbs := projBs_mem_bsConstraintSet w hPB
  have hbr : projBrW Ψ w P ∈ X_br := projBrW_mem hΨ w hP
  calc
    precoderPDAObjective A b μ (bsConstraintSet PB) X_br
        (precoderUpdateW A b μ (projBs w PB) (projBrW Ψ w P))
      ≤ precoderMajorizedObjective A b μ (projBs w PB) (projBrW Ψ w P)
          (precoderUpdateW A b μ (projBs w PB) (projBrW Ψ w P)) :=
        precoderPDAObjective_le_precoderMajorizedObjective A b hμ.le hbs hbr _
    _ ≤ precoderMajorizedObjective A b μ (projBs w PB) (projBrW Ψ w P) w :=
        isMinOn_precoderMajorizedObjective hA b hμ (projBs w PB) (projBrW Ψ w P) (Set.mem_univ w)
    _ = precoderPDAObjective A b μ (bsConstraintSet PB) X_br w :=
        precoderMajorizedObjective_self_eq_precoderPDAObjective A b μ hΨ w hPB hP

/-! ## Algorithm 1 (`\label{Alg:BCD}`, lines 316–336) and homotopy penalty schedule -/

/-- One full BSUM homotopy iteration of Algorithm 1 (`\label{Alg:BCD}`, lines 321–334):
given current iterate `(w^ℓ, ϕ^ℓ, μ^ℓ)` and homotopy growth rate `γ > 1`, returns
`(u^{ℓ+1}, ρ^{ℓ+1}, w^{ℓ+1}, ϕ^{ℓ+1}, μ^{ℓ+1})`, using canonical ellipsoid projection `projBrW`
and the conjugate-consistent update `risUpdatePhiConj` matching `Φ = Diag(ϕ)` (line 108). -/
noncomputable def bsumStep {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (σv PB PA : ℝ) (σ : Fin K → ℝ) (η : Fin N → ℝ)
    (γ_homotopy : ℝ) (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (μ : ℝ) :
    (Fin K → ℂ) × (Fin K → ℝ) × (Fin K → Fin M → ℂ) × (Fin N → ℂ) × ℝ :=
  let u_next := optimalU hbar f G σv σ w ϕ
  let ρ_next := optimalRho hbar f G σv σ w ϕ
  let A := precoderAMatrix hbar f G ϕ u_next ρ_next
  let b := precoderBVec hbar f G ϕ u_next ρ_next
  let w_bs := projBs w PB
  let w_br := projBrW (precoderPsiMatrix G ϕ) w (residualRisPower PA σv ϕ)
  let w_next := precoderUpdateW A b μ w_bs w_br
  let Q := risQMatrix f G σv w_next u_next ρ_next
  let z := risZVec hbar f G w_next u_next ρ_next
  let ϕ_proj := projRisBr ϕ (risLambdaDiag G σv w_next) η PA
  let ϕ_next := risUpdatePhiConj Q z μ ϕ_proj
  (u_next, ρ_next, w_next, ϕ_next, μ * γ_homotopy)

/-- Combined block-update optimality and PDA descent theorem for one iteration of Algorithm 1
(`bsumStep`, lines 321–334): every step (`u`, `ρ`, `w`, `ϕ`, `μ`) satisfies
its global subproblem optimality and monotone PDA descent property. -/
theorem bsumStep_optimality {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (σv PB PA : ℝ) (σ : Fin K → ℝ) (η : Fin N → ℝ)
    (γ_homotopy : ℝ) (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (μ : ℝ)
    (hσv : σv ≠ 0) (hσ : ∀ k, σ k ≠ 0) (hη : ∀ n, 0 ≤ η n)
    (hPB : 0 ≤ PB) (hPA : 0 < PA) (hP : 0 < residualRisPower PA σv ϕ) (hμ : 0 < μ) :
    let step := bsumStep hbar f G σv PB PA σ η γ_homotopy w ϕ μ
    let u_next := step.1
    let ρ_next := step.2.1
    let w_next := step.2.2.1
    let ϕ_next := step.2.2.2.1
    let μ_next := step.2.2.2.2
    let A := precoderAMatrix hbar f G ϕ u_next ρ_next
    let b := precoderBVec hbar f G ϕ u_next ρ_next
    let Ψ := precoderPsiMatrix G ϕ
    let X_br := {v : Fin K → Fin M → ℂ |
      ∑ k : Fin K, (star (v k) ⬝ᵥ (Ψ *ᵥ v k)).re ≤ residualRisPower PA σv ϕ}
    let Q := risQMatrix f G σv w_next u_next ρ_next
    let z := risZVec hbar f G w_next u_next ρ_next
    let X_ris := risBrSliceSet (risLambdaDiag G σv w_next) η PA
    (∀ ρ ∈ posOrthant K,
      IsMinOn (fun u => wmmseObjective hbar f G σv σ w ϕ u ρ) Set.univ u_next) ∧
    (ρ_next ∈ posOrthant K ∧
      IsMinOn (fun ρ => wmmseObjective hbar f G σv σ w ϕ u_next ρ) (posOrthant K) ρ_next) ∧
    precoderPDAObjective A b μ (bsConstraintSet PB) X_br w_next ≤
      precoderPDAObjective A b μ (bsConstraintSet PB) X_br w ∧
    risPDAObjective (Q.map star) (star z) μ X_ris ϕ_next ≤
      risPDAObjective (Q.map star) (star z) μ X_ris ϕ ∧
    μ_next = μ * γ_homotopy := by
  dsimp only [bsumStep]
  have hρ_mem : optimalRho hbar f G σv σ w ϕ ∈ posOrthant K :=
    optimalRho_mem_posOrthant hbar f G σv σ w ϕ hσ
  have hρ_nn : ∀ k, 0 ≤ optimalRho hbar f G σv σ w ϕ k := fun k => (hρ_mem k).le
  have hA : (precoderAMatrix hbar f G ϕ (optimalU hbar f G σv σ w ϕ)
      (optimalRho hbar f G σv σ w ϕ)).PosSemidef :=
    posSemidef_precoderAMatrix hbar f G ϕ _ _ hρ_nn
  have hΨ : (precoderPsiMatrix G ϕ).PosSemidef := posSemidef_precoderPsiMatrix G ϕ
  have hQ : (risQMatrix f G σv
      (precoderUpdateW (precoderAMatrix hbar f G ϕ (optimalU hbar f G σv σ w ϕ)
        (optimalRho hbar f G σv σ w ϕ))
        (precoderBVec hbar f G ϕ (optimalU hbar f G σv σ w ϕ)
          (optimalRho hbar f G σv σ w ϕ))
        μ (projBs w PB) (projBrW (precoderPsiMatrix G ϕ) w (residualRisPower PA σv ϕ)))
      (optimalU hbar f G σv σ w ϕ) (optimalRho hbar f G σv σ w ϕ)).PosSemidef :=
    posSemidef_risQMatrix f G σv _ _ _ hρ_nn
  have hlam : ∀ i, 0 < risLambdaDiag G σv
      (precoderUpdateW (precoderAMatrix hbar f G ϕ (optimalU hbar f G σv σ w ϕ)
        (optimalRho hbar f G σv σ w ϕ))
        (precoderBVec hbar f G ϕ (optimalU hbar f G σv σ w ϕ)
          (optimalRho hbar f G σv σ w ϕ))
        μ (projBs w PB) (projBrW (precoderPsiMatrix G ϕ) w (residualRisPower PA σv ϕ))) i :=
    fun i => risLambdaDiag_pos G σv _ i hσv
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro ρ hρ
    exact isMinOn_wmmseObjective_u hbar f G σv σ w ϕ ρ hσ hρ
  · exact ⟨hρ_mem, isMinOn_wmmseObjective_rho hbar f G σv σ w ϕ hσ⟩
  · exact precoderPDAObjective_precoderUpdateW_le hA hΨ _ hμ hPB hP w
  · exact risPDAObjective_risUpdatePhiConj_le hQ _ hμ ϕ _ η PA hlam hη hPA

/-- The homotopy penalty sequence `μ^ℓ = μ_0 γ^ℓ` generated by line 7 (`μ = μ · γ`) of
Algorithm 1 (line 331). -/
def bsumMu (μ0 γ_homotopy : ℝ) (ℓ : ℕ) : ℝ :=
  μ0 * γ_homotopy ^ ℓ

@[simp, grind =]
theorem bsumMu_zero (μ0 γ_homotopy : ℝ) : bsumMu μ0 γ_homotopy 0 = μ0 := by
  simp [bsumMu]

@[simp, grind =]
theorem bsumMu_succ (μ0 γ_homotopy : ℝ) (ℓ : ℕ) :
    bsumMu μ0 γ_homotopy (ℓ + 1) = bsumMu μ0 γ_homotopy ℓ * γ_homotopy := by
  simp [bsumMu, pow_succ, mul_assoc]

theorem bsumMu_pos {μ0 γ_homotopy : ℝ} (hμ0 : 0 < μ0) (hγ : 0 < γ_homotopy) (ℓ : ℕ) :
    0 < bsumMu μ0 γ_homotopy ℓ :=
  mul_pos hμ0 (pow_pos hγ ℓ)

/-- When `μ_0 > 0` and `γ > 1` (Algorithm 1, line 319), the homotopy penalty sequence
`ℓ ↦ μ^ℓ = μ_0 γ^ℓ` is strictly increasing (lines 314, 331). -/
theorem bsumMu_strictMono {μ0 γ_homotopy : ℝ} (hμ0 : 0 < μ0) (hγ : 1 < γ_homotopy) :
    StrictMono (bsumMu μ0 γ_homotopy) :=
  fun _ _ hlt => mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hγ hlt) hμ0

/-! ## Joint intended-domain non-vacuity verification -/

/-- Intended-domain non-vacuity check on a concrete non-real complex multi-antenna (`M = 2`),
multi-element active-RIS (`N = 2`, with active amplification `|ϕ_n| = 2 > 1` and nonzero imaginary
part `ϕ_n = 2 i`), multiuser (`K = 2`) MISO downlink system satisfying:
1. All joint feasibility constraints `(w, ϕ) ∈ feasibleSet`, positive residual active-RIS power
   `P = P_A - ‖ϕ‖₂² σ_v² > 0`, positive SINRs, positive user rates, and `optimalRho ∈ posOrthant`;
2. Non-degenerate active-boundary branches for all three metric projections: Fact 2
   (`projGamma > 0`), BS power-ball projection `projBs` (`PB < ‖w_out‖₂²`), and active-RIS
   ellipsoid projection `projBrW` (`projBrWNu > 0`). -/
theorem intended_domain_nonvacuity :
    ∃ (hbar : Fin 2 → Fin 2 → ℂ) (f : Fin 2 → Fin 2 → ℂ)
      (G : Matrix (Fin 2) (Fin 2) ℂ) (σv PB PA : ℝ) (σ : Fin 2 → ℝ) (η : Fin 2 → ℝ)
      (w w_out : Fin 2 → Fin 2 → ℂ) (ϕ ϕ_out : Fin 2 → ℂ),
      0 < σv ∧ (∀ k, 0 < σ k) ∧ (∀ n, 1 < η n) ∧ 0 < PB ∧ 0 < PA ∧
      (w, ϕ) ∈ feasibleSet G σv PB PA η ∧
      (∀ n, 1 < ‖ϕ n‖) ∧ (∀ n, (ϕ n).im ≠ 0) ∧
      0 < residualRisPower PA σv ϕ ∧
      (∀ k, 0 < sinr hbar f G σv σ w ϕ k) ∧
      (∀ k, 0 < userRate hbar f G σv σ w ϕ k) ∧
      optimalRho hbar f G σv σ w ϕ ∈ posOrthant 2 ∧
      0 < projGamma ϕ_out (risLambdaDiag G σv w) η PA ∧
      PB < precoderNormSq w_out ∧
      0 < projBrWNu (precoderPsiMatrix G ϕ) w_out (residualRisPower PA σv ϕ) := by
  let hbar : Fin 2 → Fin 2 → ℂ := fun _ _ => 1
  let f : Fin 2 → Fin 2 → ℂ := fun _ _ => Complex.I
  let G : Matrix (Fin 2) (Fin 2) ℂ := 1
  let w : Fin 2 → Fin 2 → ℂ := fun _ _ => 1
  let w_out : Fin 2 → Fin 2 → ℂ := fun _ _ => 3
  let ϕ : Fin 2 → ℂ := fun _ => (2 : ℂ) * Complex.I
  let ϕ_out : Fin 2 → ℂ := fun _ => (6 : ℂ) * Complex.I
  have heff : ∀ k : Fin 2, effectiveChannel (hbar k) (f k) G ϕ = fun _ => (3 : ℂ) := by
    intro k
    ext m
    fin_cases m <;>
      simp [effectiveChannel_def, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
        hbar, f, G, ϕ] <;>
      · ring_nf
        norm_num [Complex.I_sq]
  refine ⟨hbar, f, G, 1, 10, 100, fun _ => 1, fun _ => 8, w, w_out, ϕ, ϕ_out,
    by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp [mem_bsConstraintSet_iff, l2NormSq_eq_sum, w]
      norm_num
    · intro n
      simp [ϕ]
      norm_num
    · simp [mem_brConstraintSet_iff, l2NormSq_eq_sum, G, w, ϕ]
      norm_num
  · intro n
    simp [ϕ]
  · intro n
    simp [ϕ]
  · simp [residualRisPower_def, l2NormSq_eq_sum, ϕ]
    norm_num
  · intro k
    have hsig : 0 < signalPower (hbar k) (f k) G (w k) ϕ := by
      simp [signalPower_def, heff k, dotProduct, w]
    exact div_pos hsig (interferencePlusNoise_pos hbar f G 1 (fun _ => 1) w ϕ k (by norm_num))
  · intro k
    have hsig : 0 < signalPower (hbar k) (f k) G (w k) ϕ := by
      simp [signalPower_def, heff k, dotProduct, w]
    have hsinr : 0 < sinr hbar f G 1 (fun _ => 1) w ϕ k :=
      div_pos hsig (interferencePlusNoise_pos hbar f G 1 (fun _ => 1) w ϕ k (by norm_num))
    rw [userRate_def]
    exact Real.logb_pos (by norm_num) (by linarith)
  · exact optimalRho_mem_posOrthant hbar f G 1 (fun _ => 1) w ϕ (fun _ => by norm_num)
  · have hlam : ∀ i : Fin 2, 0 < risLambdaDiag G 1 w i :=
      fun i => risLambdaDiag_pos G 1 w i (by norm_num)
    have hgt : (100 : ℝ) < ∑ i : Fin 2,
        risLambdaDiag G 1 w i * (min ‖ϕ_out i‖ ((fun _ : Fin 2 => (8 : ℝ)) i)) ^ 2 := by
      simp [risLambdaDiag_def, G, w, ϕ_out]
      norm_num
    exact projGamma_pos_of_gt ϕ_out (risLambdaDiag G 1 w) (fun _ => 8) 100
      hlam (fun _ => by norm_num) (by norm_num) hgt
  · simp [precoderNormSq_def, l2NormSq_eq_sum, w_out]
    norm_num
  · have hP : 0 < residualRisPower 100 1 ϕ := by
      simp [residualRisPower_def, l2NormSq_eq_sum, ϕ]
      norm_num
    have hgt : residualRisPower 100 1 ϕ <
        ∑ k : Fin 2, (star (w_out k) ⬝ᵥ (precoderPsiMatrix G ϕ *ᵥ w_out k)).re := by
      simp_rw [quadForm_precoderPsiMatrix_re]
      simp [residualRisPower_def, l2NormSq_eq_sum, G, w_out, ϕ]
      norm_num
    exact (projBrWNu_spec (posSemidef_precoderPsiMatrix G ϕ) w_out hP hgt).1

end Papers.arxiv_2312_07941
