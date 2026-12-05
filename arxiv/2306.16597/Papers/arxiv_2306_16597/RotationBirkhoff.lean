module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Blessing, J. D. Mireles James,
   "Weighted Birkhoff Averages and the Parameterization Method", arXiv:2306.16597 (v1),
   https://arxiv.org/abs/2306.16597, DOI: https://doi.org/10.1137/23m1579546. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Dynamics.Birkhoff.BochnerErgodic
public import PaperLib.Dynamics.Birkhoff.WeightedAverage
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2306_16597.MultipleShootingUnfolding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
/-!
# Circle Maps, Rotation Numbers, Weighted Birkhoff Averages, and Defect Bounds

Formalization under standard Lean axioms of Sections 2.1–2.3.1 and 3 of *Weighted Birkhoff Averages
and the Parameterization Method* (`invCirclesSubmission.tex`,
`arXiv:2306.16597v1`).

## Main declarations
- `continuous_isCircleMapLift_iff`, `exists_periodic_pt_of_circleRotationNumber_eq_div`,
  `denseRange_iterate_of_semiconj_circleRotation`, `circleLiftDispObs`,
  `abs_birkhoffAverage_circleLiftDispObs_sub_le`.
- `ergodic_circleRotation`, `ergodic_map_of_semiconj`,
  `paperDiophantine_iff_exists_isDiophantineWith`, `norm_expWeightedBirkhoffAvg_angularLift_sub_le`,
  `norm_weightedFourierCoeffEst_sub_le`, `sup_conjugacyDefect_le_wienerNorm`.

## Source correspondence
`invCirclesSubmission.tex` (`arXiv:2306.16597v1`): Sections 2.1–2.3.1 (`\label{sec:circleMaps}`,
`\label{sec:rotationNumbers}`, `\label{sec:rotNumMaps}`, `\label{sec:weightsFourier}`, lines
381–877) and Section 3 (`\label{sec:numericalRecipe}`, lines 1646–1669).

## Formalization notes
`erratum_circlePosDiff_rotationNumber`, `erratum_ergodic_comp_homeo`, and
`erratum_ergodicRotationNum_lebesgue_vs_pushforward` (`README.md#formalization-notes` Items 1–3).
-/
@[expose] public section
namespace Papers.arxiv_2306_16597
open Dynamics Filter Function MeasureTheory Set
open scoped ContDiff Topology
/-- Characterization of real lifts of continuous circle self-maps. -/
theorem continuous_isCircleMapLift_iff (G : ℝ → ℝ) :
    (∃ T : UnitAddCircle → UnitAddCircle, Continuous T ∧ IsCircleMapLift G T) ↔
      Continuous G ∧ ∃ mBar : ℤ, ∀ x : ℝ, G (x + 1) = G x + mBar := by
  refine ⟨fun ⟨_, _, hG⟩ ↦ ⟨hG.continuous_lift, hG.exists_int_add_one⟩, fun ⟨hG, m, hm⟩ ↦ ?_⟩
  have hp : Periodic (fun x : ℝ ↦ (G x : UnitAddCircle)) 1 := fun x ↦
    (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (G (x + 1)) (G x)).mpr ⟨m, by rw [hm x]; ring⟩
  exact ⟨hp.lift, continuous_coinduced_dom.mpr (continuous_quotient_mk'.comp hG), hG,
    fun x ↦ (hp.lift_coe x).symm⟩
/-- Integer translation equivariance: $G(x+1)=G(x)+\bar{m} \implies G(x+m)=G(x)+\bar{m}m$. -/
theorem map_add_int_of_map_add_one {G : ℝ → ℝ} {mBar : ℤ} (hG : ∀ x : ℝ, G (x + 1) = G x + mBar)
    (x : ℝ) (m : ℤ) : G (x + m) = G x + (mBar : ℝ) * (m : ℝ) := by
  induction m using Int.induction_on with
  | zero => simp | succ k ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hG, ih]; ring
  | pred k ih => have hs := hG (x + ((-k : ℤ) : ℝ) - 1); rw [sub_add_cancel] at hs
                 rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc]; linarith [ih]
private lemma lift_coe_iterate {F : CircleDeg1Lift} {G : ℝ → ℝ} (hFG : ⇑F = G) :
    ∀ (n : ℕ) (x : ℝ), F^[n] x = G^[n] x
  | 0, _ => rfl | k + 1, x => by
    rw [iterate_succ_apply', iterate_succ_apply', lift_coe_iterate hFG k x, hFG]
private noncomputable def deg1LiftOfHomeo {T : UnitAddCircle → UnitAddCircle}
    (hT : IsOrientationPreservingCircleHomeo T) {G : ℝ → ℝ} (hG : IsCircleDeg1MapLift G T) :
    CircleDeg1Lift := ⟨⟨G, (hG.toIsCircleMapLift.strictMono_of_injective_of_degree_eq_one
  hT.toHomeomorph.injective hG.circleLiftDegree_eq_one).monotone⟩, hG.map_add_one⟩
/-- **Poincaré rotation number limit**: $(G^{[n]}(x) - x)/n \to \tau$,
$\mathrm{fract}(\tau) = \mathrm{circleRotationNumber}(T)$. -/
theorem tendsto_rotationNumber_of_isCircleDeg1MapLift {T : UnitAddCircle → UnitAddCircle}
    (hT : IsOrientationPreservingCircleHomeo T) {G : ℝ → ℝ} (hG : IsCircleDeg1MapLift G T) :
    ∃ τ : ℝ, (∀ x : ℝ, Tendsto (fun n : ℕ ↦ (G^[n] x - x) / (n : ℝ)) atTop (𝓝 τ)) ∧
      Int.fract τ = circleRotationNumber T := by
  let gL := deg1LiftOfHomeo hT hG
  have hb : Bijective gL := ⟨(hG.toIsCircleMapLift.strictMono_of_injective_of_degree_eq_one
      hT.toHomeomorph.injective hG.circleLiftDegree_eq_one).injective,
    hG.toIsCircleMapLift.surjective_of_degree_eq_one hG.circleLiftDegree_eq_one⟩
  exact ⟨gL.translationNumber, fun x ↦ by
      simpa only [CircleDeg1Lift.coe_pow, lift_coe_iterate (F := gL) (G := G) rfl] using
        gL.tendsto_translationNumber x,
    by rw [← gL.circleRotationNumber_toCircle hb, show gL.toCircle = T from funext fun z ↦
        QuotientAddGroup.induction_on z fun x ↦ hG.toIsCircleMapLift.semiconj x]⟩
/-- **Base-point and lift independence modulo $\mathbb{Z}$**. -/
theorem fract_rotationLimit_eq_of_isCircleDeg1MapLift {T : UnitAddCircle → UnitAddCircle}
    (hT : IsOrientationPreservingCircleHomeo T) {G₁ G₂ : ℝ → ℝ} (hG₁ : IsCircleDeg1MapLift G₁ T)
    (hG₂ : IsCircleDeg1MapLift G₂ T) {τ₁ τ₂ x₁ x₂ : ℝ}
    (h1 : Tendsto (fun n : ℕ ↦ (G₁^[n] x₁ - x₁) / (n : ℝ)) atTop (𝓝 τ₁))
    (h2 : Tendsto (fun n : ℕ ↦ (G₂^[n] x₂ - x₂) / (n : ℝ)) atTop (𝓝 τ₂)) :
    Int.fract τ₁ = Int.fract τ₂ ∧ Int.fract τ₁ = circleRotationNumber T := by
  obtain ⟨_, hτ₁, hf₁⟩ := tendsto_rotationNumber_of_isCircleDeg1MapLift hT hG₁
  obtain ⟨_, hτ₂, hf₂⟩ := tendsto_rotationNumber_of_isCircleDeg1MapLift hT hG₂
  rw [tendsto_nhds_unique h1 (hτ₁ x₁), tendsto_nhds_unique h2 (hτ₂ x₂), hf₁, hf₂]; exact ⟨rfl, rfl⟩
/-- Orientation reversal $z \mapsto -z$ conjugates `circleRotation ρ` to `circleRotation (-ρ)`. -/
theorem semiconj_neg_circleRotation (ρ : ℝ) :
    Semiconj (fun z : UnitAddCircle ↦ -z) (circleRotation ρ) (circleRotation (-ρ)) := fun z ↦
  QuotientAddGroup.induction_on z fun x ↦ by
    dsimp only; rw [circleRotation_coe, ← AddCircle.coe_neg, ← AddCircle.coe_neg,
      circleRotation_coe]; congr 1; ring
/-- Orientation reversal alters rotation numbers: $\rho(R_{1/4}) = 1/4 \ne 3/4 = \rho(R_{-1/4})$. -/
theorem circleRotationNumber_neg_quarter_ne :
    circleRotationNumber (circleRotation (1 / 4)) = 1 / 4 ∧
      circleRotationNumber (circleRotation (-1 / 4)) = 3 / 4 ∧
      circleRotationNumber (circleRotation (1 / 4)) ≠
        circleRotationNumber (circleRotation (-1 / 4)) := by
  rw [circleRotationNumber_circleRotation, circleRotationNumber_circleRotation,
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩, show (-1 / 4 : ℝ) = (3 / 4 : ℝ) +
      ((-1 : ℤ) : ℝ) by norm_num, Int.fract_add_intCast, Int.fract_eq_self.mpr
      ⟨by norm_num, by norm_num⟩]; norm_num
/-- **Rational rotation number gives a periodic point**: $\rho(T) = p/q \implies T^{[q]}z = z$. -/
theorem exists_periodic_pt_of_circleRotationNumber_eq_div {T : UnitAddCircle → UnitAddCircle}
    (hT : IsOrientationPreservingCircleHomeo T) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hrot : circleRotationNumber T = (p : ℝ) / (q : ℝ)) : ∃ z : UnitAddCircle, T^[q] z = z := by
  let m : ℤ := ⌊hT.lift.translationNumber⌋ * (q : ℤ) + p
  obtain ⟨x, hx⟩ := (hT.lift.translationNumber_eq_rat_iff (m := m)
    (hT.lift.continuous_iff_surjective.mpr hT.bijective_lift.2) hq).mp (by
    have h := hT.lift.circleRotationNumber_toCircle hT.bijective_lift; rw [hT.toCircle_lift] at h
    rw [← Int.floor_add_fract hT.lift.translationNumber, h.symm.trans hrot]; dsimp [m]; push_cast
    field_simp [Nat.cast_ne_zero.mpr hq.ne'])
  refine ⟨(x : UnitAddCircle), ?_⟩
  rw [← hT.toCircle_lift, CircleDeg1Lift.toCircle_iterate_coe, ← CircleDeg1Lift.coe_pow, hx]
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (x + m) x).mpr ⟨m, by ring⟩
private lemma isNonResonantModZ_fin_one {ρ : ℝ} (hirr : Irrational ρ) :
    UnitAddTorus.IsNonResonantModZ (fun _ : Fin 1 ↦ ρ) := fun γ hγ m hm ↦ by
  simp only [Fin.sum_univ_one] at hm; exact hirr.ne_rational m (γ 0) (eq_div_of_mul_eq
    (Int.cast_ne_zero.mpr fun h0 ↦ hγ (by ext i; rw [Fin.eq_zero i, h0]; rfl)) (by linarith))
private lemma unitAddCircle_add_nsmul_eq (θ₀ ρ : ℝ) : ∀ n : ℕ,
    (θ₀ : UnitAddCircle) + n • (ρ : UnitAddCircle) = (((θ₀ + (n : ℝ) * ρ : ℝ)) : UnitAddCircle)
  | 0 => by simp | k + 1 => by
    rw [succ_nsmul, ← add_assoc, unitAddCircle_add_nsmul_eq θ₀ ρ k, ← QuotientAddGroup.mk_add]
    congr 1; push_cast; ring
/-- **Dense forward orbits under irrational conjugacy**: every forward orbit of $T$ is dense. -/
theorem denseRange_iterate_of_semiconj_circleRotation {T : UnitAddCircle → UnitAddCircle}
    {h : UnitAddCircle ≃ₜ UnitAddCircle} {ρ : ℝ} (hirr : Irrational ρ)
    (hsemi : Semiconj h (circleRotation ρ) T) (z₀ : UnitAddCircle) :
    DenseRange (fun n : ℕ ↦ T^[n] z₀) := by
  obtain ⟨θ₀, hθ₀⟩ := QuotientAddGroup.mk_surjective (h.symm z₀)
  let g : UnitAddTorus (Fin 1) → UnitAddCircle := fun w ↦ h (w 0)
  have heq : (fun n : ℕ ↦ T^[n] z₀) = g ∘ fun n : ℕ ↦ UnitAddTorus.torusMk (fun _ : Fin 1 ↦ θ₀) +
      n • UnitAddTorus.torusMk (fun _ : Fin 1 ↦ ρ) := funext fun n ↦ by
    change T^[n] z₀ = h ((θ₀ : UnitAddCircle) + n • (ρ : UnitAddCircle))
    rw [unitAddCircle_add_nsmul_eq, add_comm θ₀, ← circleRotation_iterate_coe, hθ₀,
      (hsemi.iterate_right n).eq, h.apply_symm_apply]
  rw [heq]; exact (show Surjective g from fun y ↦ ⟨fun _ ↦ h.symm y, by simp [g]⟩).denseRange.comp
    (UnitAddTorus.denseRange_add_nsmul_torusMk_of_isNonResonantModZ
      (isNonResonantModZ_fin_one hirr) _) (h.continuous.comp (continuous_apply 0))
/-- Symmetric nonnegative difference $\min(|\theta-\sigma|, |1+\sigma-\theta|)$ on $[0, 1)$. -/
def paperCirclePosDiff (θ σ : ℝ) : ℝ := min |θ - σ| |1 + σ - θ|
lemma paperCirclePosDiff_def (θ σ : ℝ) : paperCirclePosDiff θ σ = min |θ - σ| |1 + σ - θ| := rfl
@[simp, grind =] lemma paperCirclePosDiff_apply (θ σ : ℝ) :
    paperCirclePosDiff θ σ = min |θ - σ| |1 + σ - θ| := rfl
private lemma tendsto_of_norm_sub_le_div {E : Type*} [NormedAddCommGroup E] {a : ℕ → E} {L : E}
    {C : ℝ} {N₀ : ℕ} (hbd : ∀ N : ℕ, N₀ ≤ N → ‖a N - L‖ ≤ C / (N : ℝ)) : Tendsto a atTop (𝓝 L) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop N₀).mono hbd)
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
private lemma sqrt_two_sub_one_bounds : 0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 / 2 :=
  ⟨by linarith [Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)],
   by linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)]⟩
private lemma paperCirclePosDiff_fract_eval {ρ x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    paperCirclePosDiff (Int.fract (x + ρ)) (Int.fract x) =
      if Int.fract x < 1 - ρ then ρ else 1 - ρ := by
  have hmod : Int.fract (x + ρ) = Int.fract (Int.fract x + ρ) := by
    have h := Int.fract_add_intCast (Int.fract x + ρ) ⌊x⌋
    rwa [show Int.fract x + ρ + (⌊x⌋ : ℝ) = x + ρ by rw [Int.fract]; ring] at h
  rw [paperCirclePosDiff_apply, hmod]
  have hx0 := Int.fract_nonneg x; have hx1 := Int.fract_lt_one x; split_ifs with hlt
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, show Int.fract x + ρ - Int.fract x = ρ by
      ring, show 1 + Int.fract x - (Int.fract x + ρ) = 1 - ρ by ring, abs_of_pos hρ0,
      abs_of_pos (by linarith)]; exact min_eq_left (by linarith)
  · have hge := le_of_not_gt hlt; have hs := Int.fract_sub_intCast (Int.fract x + ρ - 1) (-1)
    rw [show Int.fract x + ρ - 1 - ((-1 : ℤ) : ℝ) = Int.fract x + ρ by push_cast; ring] at hs
    rw [hs, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, show Int.fract x + ρ - 1 -
      Int.fract x = -(1 - ρ) by ring, show 1 + Int.fract x - (Int.fract x + ρ - 1) = 2 - ρ by ring,
      abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith)]; exact min_eq_left (by linarith)
private lemma quarter_cesaro_posDiff : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    paperCirclePosDiff (Int.fract (((n + 1 : ℕ) : ℝ) * (1 / 4)))
      (Int.fract ((n : ℝ) * (1 / 4)))) atTop (𝓝 (3 / 8 : ℝ)) := by
  let f : ℕ → ℝ := fun n ↦
    paperCirclePosDiff (Int.fract (((n + 1 : ℕ) : ℝ) * (1 / 4))) (Int.fract ((n : ℝ) * (1 / 4)))
  have hpm (k i : ℕ) : f (4 * k + i) = f i := by simp only [f, show ((4 * k + i + 1 : ℕ) : ℝ) *
    (1 / 4) = ((i + 1 : ℕ) : ℝ) * (1 / 4) + (k : ℤ) by push_cast; ring, show ((4 * k + i : ℕ) : ℝ) *
    (1 / 4) = (i : ℝ) * (1 / 4) + (k : ℤ) by push_cast; ring, Int.fract_add_intCast]
  have hf4 : ∑ i ∈ Finset.range 4, f i = 3 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, f, paperCirclePosDiff_apply]
    norm_num [Int.fract]
  have hsum4 (k : ℕ) : ∑ n ∈ Finset.range (4 * k), f n = (3 / 2 : ℝ) * (k : ℝ) := Nat.rec (by simp)
    (fun k ih ↦ by rw [Nat.mul_succ, Finset.sum_range_add, ih,
      Finset.sum_congr rfl fun i _ ↦ hpm k i, hf4, Nat.cast_succ]; ring) k
  refine tendsto_of_norm_sub_le_div (N₀ := 1) (C := 3) fun N hN ↦ ?_
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN; let k := N / 4; let r := N % 4
  have hNe : (N : ℝ) = 4 * (k : ℝ) + (r : ℝ) := by exact_mod_cast (Nat.div_add_mod N 4).symm
  have hs : ∑ n ∈ Finset.range N, f n = (3 / 2 : ℝ) * k + ∑ i ∈ Finset.range r, f i := by
    rw [← Nat.div_add_mod N 4, Finset.sum_range_add, hsum4 k]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ hpm k i)
  have hfb : 0 ≤ ∑ i ∈ Finset.range r, f i ∧ ∑ i ∈ Finset.range r, f i ≤ 3 / 2 :=
    ⟨Finset.sum_nonneg fun _ _ ↦ by dsimp [f]; positivity, (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.mod_lt N (by omega)).le) fun _ _ _ ↦ by dsimp [f]; positivity).trans
      hf4.le⟩
  rw [Real.norm_eq_abs, show (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f n - 3 / 8 =
    ((∑ i ∈ Finset.range r, f i) - 3 / 8 * r) / (N : ℝ) by rw [hs]; field_simp [hNp.ne']; linarith,
    abs_div, abs_of_pos hNp]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hfb.1, (show (r : ℝ) ≤ 4 by
    exact_mod_cast (Nat.mod_lt N (by omega)).le)], by linarith [hfb.2, Nat.cast_nonneg (α := ℝ) r]⟩)
    hNp.le
/-- **Counterexample for nonnegative circle difference averages**: `paperCirclePosDiff` yields
$3/8 \ne 1/4$ on $R_{1/4}$ and strictly exceeds $\rho = \sqrt{2} - 1$ on $R_{\sqrt{2}-1}$
(both Cesàro and `expWeightedBirkhoffAvg` fail to converge to $\rho$). -/
theorem erratum_circlePosDiff_rotationNumber :
    (Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      paperCirclePosDiff (Int.fract (((n + 1 : ℕ) : ℝ) * (1 / 4)))
        (Int.fract ((n : ℝ) * (1 / 4)))) atTop (𝓝 (3 / 8 : ℝ)) ∧
      (3 / 8 : ℝ) ≠ circleRotationNumber (circleRotation (1 / 4))) ∧
    (let ρ : ℝ := Real.sqrt 2 - 1
     Real.IsDiophantineWith (2 / 7) 2 ρ ∧ Irrational ρ ∧
       circleRotationNumber (circleRotation ρ) = ρ ∧
       2 * ρ * (1 - ρ) = 6 * Real.sqrt 2 - 8 ∧ 2 * ρ * (1 - ρ) ≠ ρ ∧ ∀ θ₀ : ℝ,
         ¬ Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
           paperCirclePosDiff (Int.fract (θ₀ + ((n + 1 : ℕ) : ℝ) * ρ))
             (Int.fract (θ₀ + (n : ℝ) * ρ))) atTop (𝓝 ρ) ∧
         ¬ Tendsto (fun N : ℕ ↦ expWeightedBirkhoffAvg N (fun x ↦ x + ρ)
           (fun x ↦ paperCirclePosDiff (Int.fract (x + ρ)) (Int.fract x)) θ₀) atTop (𝓝 ρ)) := by
  refine ⟨⟨quarter_cesaro_posDiff, by rw [circleRotationNumber_circleRotation,
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]; norm_num⟩, ?_⟩; intro ρ
  have hdio := Real.isDiophantineWith_sqrt_two_sub_one (τ := 2) (by norm_num)
  have hbd := sqrt_two_sub_one_bounds; have h12 : 0 < 1 - 2 * ρ := by linarith [hbd.2]
  let c : ℝ := 1 - ρ / 2; let d : ℝ := 1 - Real.cos (Real.pi * ρ)
  have hd_pos : 0 < d := sub_pos.mpr <| Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl,
    Real.pi_pos.le⟩ ⟨by nlinarith [Real.pi_pos, hbd.1], by nlinarith [Real.pi_pos, hbd.2]⟩
    (mul_pos Real.pi_pos hbd.1)
  let b₁ : ℝ → ℝ := fun x ↦ Real.smoothTransition ((Real.cos (2 * Real.pi * (x - c)) -
    Real.cos (Real.pi * ρ)) / d)
  let ψ : ℝ → ℝ := fun x ↦ ρ + (1 - 2 * ρ) * b₁ x
  have hψ_per : Periodic ψ 1 := fun x ↦ by simp only [ψ, b₁, show 2 * Real.pi * (x + 1 - c) =
    2 * Real.pi * (x - c) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hψ_cd : ContDiff ℝ ∞ ψ := by dsimp [ψ, b₁]; fun_prop
  have hψ_le (x : ℝ) : ψ x ≤ paperCirclePosDiff (Int.fract (x + ρ)) (Int.fract x) := by
    rw [paperCirclePosDiff_fract_eval hbd.1 hbd.2]; split_ifs with hlt
    · have hcos : Real.cos (2 * Real.pi * (x - c)) ≤ Real.cos (Real.pi * ρ) := by
        rw [show 2 * Real.pi * (x - c) = 2 * Real.pi * (Int.fract x - c) + (⌊x⌋ : ℤ) * (2 * Real.pi)
          by rw [Int.fract]; ring, Real.cos_add_int_mul_two_pi, show 2 * Real.pi * (Int.fract x - c)
          = (2 * Real.pi * (Int.fract x - c) + Real.pi) - Real.pi by ring, Real.cos_sub_pi,
          show Real.cos (Real.pi * ρ) = -Real.cos (Real.pi * (1 - ρ)) by
            rw [show Real.pi * (1 - ρ) = Real.pi - Real.pi * ρ by ring, Real.cos_pi_sub, neg_neg],
          ← Real.cos_abs]
        exact neg_le_neg <| Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by nlinarith [Real.pi_pos, hbd.1]) (abs_le.mpr (by dsimp [c]; exact
            ⟨by nlinarith [Real.pi_pos, Int.fract_nonneg x], by nlinarith [Real.pi_pos, hlt]⟩))
      dsimp [ψ, b₁]; rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le)]; linarith
    · dsimp [ψ, b₁]; linarith [mul_le_of_le_one_right h12.le (Real.smoothTransition.le_one
        ((Real.cos (2 * Real.pi * (x - c)) - Real.cos (Real.pi * ρ)) / d))]
  have hint_gt : ρ < ∫ t in (0 : ℝ)..1, ψ t := by
    have hc_b : Continuous fun t ↦ (1 - 2 * ρ) * b₁ t := by dsimp [b₁]; fun_prop
    have hpos : 0 < ∫ t in (0 : ℝ)..1, (1 - 2 * ρ) * b₁ t := intervalIntegral.integral_pos
      zero_lt_one hc_b.continuousOn (fun t _ ↦ mul_nonneg h12.le (Real.smoothTransition.nonneg _))
      ⟨c, by dsimp [c]; exact ⟨by linarith [hbd.2], by linarith [hbd.1]⟩, by
        dsimp [b₁]; rw [sub_self, mul_zero, Real.cos_zero, div_self hd_pos.ne',
          Real.smoothTransition.one_of_one_le le_rfl, mul_one]; exact h12⟩
    have heq : (∫ t in (0 : ℝ)..1, ψ t) = ρ + ∫ t in (0 : ℝ)..1, (1 - 2 * ρ) * b₁ t := by
      dsimp [ψ]; rw [intervalIntegral.integral_add intervalIntegrable_const
        (hc_b.intervalIntegrable 0 1), intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have hsq : 2 * ρ * (1 - ρ) = 6 * Real.sqrt 2 - 8 := by
    dsimp [ρ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hdio, hdio.irrational, by rw [circleRotationNumber_circleRotation,
    Int.fract_eq_self.mpr ⟨hbd.1.le, by linarith [hbd.2]⟩], hsq, by nlinarith [hbd.1, hbd.2],
    fun θ₀ ↦ ⟨?_, ?_⟩⟩
  · intro hces; let Fc : C(UnitAddTorus (Fin 1), ℂ) := ⟨fun w ↦ (hψ_per.lift (w 0) : ℂ),
      Complex.continuous_ofReal.comp ((show Continuous hψ_per.lift from
        continuous_coinduced_dom.mpr hψ_cd.continuous).comp (continuous_apply 0))⟩
    have hc : ∫ y : UnitAddTorus (Fin 1), Fc y = ((∫ t in (0 : ℝ)..1, ψ t : ℝ) : ℂ) := by
      have h1 := (volume_preserving_funUnique (Fin 1) UnitAddCircle).integral_comp'
        (g := fun z : UnitAddCircle ↦ ((hψ_per.lift z : ℝ) : ℂ))
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h1
      exact h1.trans <| (integral_ofReal (f := hψ_per.lift)).trans <| congrArg Complex.ofReal <| by
        rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
          ← AddCircle.intervalIntegral_preimage 1 0 hψ_per.lift, zero_add]; rfl
    have hψ_ces : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ψ (θ₀ + (n : ℝ) * ρ))
        atTop (𝓝 (∫ t in (0 : ℝ)..1, ψ t)) := (Complex.continuous_re.continuousAt.tendsto.comp
      (hc ▸ UnitAddTorus.tendsto_cesaro_add_nsmul_continuousMap_complex_of_isNonResonantModZ
        (isNonResonantModZ_fin_one hdio.irrational) (UnitAddTorus.torusMk (fun _ ↦ θ₀)) Fc)).congr
      fun N ↦ by
        have ht (n : ℕ) : Fc (UnitAddTorus.torusMk (fun _ : Fin 1 ↦ θ₀) +
            n • UnitAddTorus.torusMk (fun _ : Fin 1 ↦ ρ)) = (ψ (θ₀ + (n : ℝ) * ρ) : ℂ) := by
          dsimp [Fc]; rw [unitAddCircle_add_nsmul_eq, Periodic.lift_coe]
        change (((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, Fc (UnitAddTorus.torusMk (fun _ : Fin 1 ↦ θ₀) +
          n • UnitAddTorus.torusMk (fun _ : Fin 1 ↦ ρ)))).re = _
        simp only [ht, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, Complex.ofReal_re]
    exact hint_gt.not_ge <| le_of_tendsto_of_tendsto hψ_ces hces <| Eventually.of_forall fun N ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ by
        rw [show θ₀ + ((n + 1 : ℕ) : ℝ) * ρ = (θ₀ + (n : ℝ) * ρ) + ρ by push_cast; ring]
        exact hψ_le _) (inv_nonneg.mpr (Nat.cast_nonneg N))
  · intro hw; exact hint_gt.not_ge <| le_of_tendsto_of_tendsto
      (tendsto_expWeightedBirkhoffAvg_periodic hψ_per hψ_cd hdio θ₀) hw <|
      Eventually.of_forall fun N ↦ by
        simp_rw [expWeightedBirkhoffAvg_def, smul_eq_mul]
        exact Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_left (hψ_le _) (birkhoffNormWeight_nonneg N n)
/-- Canonical $1$-periodic degree-$1$ lift displacement observable $f_G(x \bmod 1) = G(x) - x$. -/
noncomputable def circleLiftDispObs (G : ℝ → ℝ) : UnitAddCircle → ℝ :=
  @dite _ (∀ x : ℝ, G (x + 1) = G x + 1) (Classical.propDecidable _)
    (fun h ↦ Periodic.lift (f := fun x : ℝ ↦ G x - x) fun x ↦ by dsimp only; linarith [h x])
    (fun _ ↦ 0)
lemma circleLiftDispObs_def (G : ℝ → ℝ) : circleLiftDispObs G =
    @dite _ (∀ x : ℝ, G (x + 1) = G x + 1) (Classical.propDecidable _)
      (fun h ↦ Periodic.lift (f := fun x : ℝ ↦ G x - x) fun x ↦ by dsimp only; linarith [h x])
      (fun _ ↦ 0) := rfl
/-- Evaluation of `circleLiftDispObs G` on real representatives. -/
theorem circleLiftDispObs_coe {G : ℝ → ℝ} (hG : ∀ x : ℝ, G (x + 1) = G x + 1) (x : ℝ) :
    circleLiftDispObs G (x : UnitAddCircle) = G x - x := by
  classical rw [circleLiftDispObs_def, dite_eq_left hG]; exact Periodic.lift_coe _ x
/-- Continuity of `circleLiftDispObs G` for continuous degree-$1$ lifts. -/
theorem continuous_circleLiftDispObs {G : ℝ → ℝ} (hG : ∀ x : ℝ, G (x + 1) = G x + 1)
    (hcont : Continuous G) : Continuous (circleLiftDispObs G) := by
  classical rw [circleLiftDispObs_def, dite_eq_left hG]
  exact continuous_coinduced_dom.mpr (hcont.sub continuous_id)
/-- **Exact telescoping of `circleLiftDispObs`**: Birkhoff average equals $(G^{[N]}(x_0)-x_0)/N$. -/
theorem birkhoffAverage_circleLiftDispObs_eq {T : UnitAddCircle → UnitAddCircle} {G : ℝ → ℝ}
    (hG : IsCircleDeg1MapLift G T) (N : ℕ) (x₀ : ℝ) :
    birkhoffAverage ℝ T (circleLiftDispObs G) N (x₀ : UnitAddCircle) =
      (G^[N] x₀ - x₀) / (N : ℝ) := by
  have ht (n : ℕ) : circleLiftDispObs G (T^[n] (x₀ : UnitAddCircle)) = G^[n + 1] x₀ - G^[n] x₀ := by
    rw [((hG.toIsCircleMapLift.iterate n).semiconj x₀).symm,
      circleLiftDispObs_coe hG.map_add_one, iterate_succ_apply']
  rw [birkhoffAverage, birkhoffSum]
  simp_rw [ht, Finset.sum_range_sub (fun n ↦ G^[n] x₀) N, smul_eq_mul, div_eq_inv_mul]; rfl
/-- **Uniform $O(1/N)$ discrepancy bound for degree-$1$ lift displacement Birkhoff averages**. -/
theorem abs_birkhoffAverage_circleLiftDispObs_sub_le {T : UnitAddCircle → UnitAddCircle}
    (hT : IsOrientationPreservingCircleHomeo T) {G : ℝ → ℝ} (hG : IsCircleDeg1MapLift G T)
    {τ : ℝ} (hτ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ (G^[n] x - x) / (n : ℝ)) atTop (𝓝 τ))
    {N : ℕ} (hN : 1 ≤ N) (z : UnitAddCircle) :
    |birkhoffAverage ℝ T (circleLiftDispObs G) N z - τ| ≤ 1 / (N : ℝ) := by
  induction z using QuotientAddGroup.induction_on with | H x₀ =>
  rw [birkhoffAverage_circleLiftDispObs_eq hG N x₀]; let gL := deg1LiftOfHomeo hT hG
  have hc := lift_coe_iterate (F := gL) (G := G) rfl
  have hτ_eq : τ = gL.translationNumber := tendsto_nhds_unique (hτ x₀)
    (by simpa only [CircleDeg1Lift.coe_pow, hc] using gL.tendsto_translationNumber x₀)
  let Tx := (CircleDeg1Lift.translate (Multiplicative.ofAdd x₀) : CircleDeg1Liftˣ)
  let H : CircleDeg1Lift := (Tx⁻¹ : CircleDeg1Liftˣ) * gL * Tx
  have hdist := H.dist_pow_map_zero_mul_translationNumber_le N
  rw [show (H ^ N) 0 = G^[N] x₀ - x₀ by
      rw [show (H ^ N : CircleDeg1Lift) = (Tx⁻¹ : CircleDeg1Liftˣ) * gL ^ N * Tx by
          simp [H, Units.conj_pow'], CircleDeg1Lift.mul_apply, CircleDeg1Lift.mul_apply,
        CircleDeg1Lift.coe_pow, hc]; change -x₀ + G^[N] (x₀ + 0) = _; rw [add_zero]; ring,
    CircleDeg1Lift.translationNumber_conj_eq' Tx gL, ← hτ_eq, Real.dist_eq] at hdist
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show (G^[N] x₀ - x₀) / (N : ℝ) - τ = (G^[N] x₀ - x₀ - (N : ℝ) * τ) / (N : ℝ) by
      field_simp [hNp.ne'], abs_div, abs_of_pos hNp]; exact div_le_div_of_nonneg_right hdist hNp.le
/-- **Sharp displacement formula for rigid rotation**: $(x+\rho)-x = \rho$. -/
theorem circleLiftDispObs_add_const_eq_fract_sub {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (x : ℝ) :
    (x + ρ) - x = ρ ∧ Int.fract (Int.fract (x + ρ) - Int.fract x) = ρ :=
  ⟨by ring, by rw [show Int.fract (x + ρ) - Int.fract x = ρ + ((⌊x⌋ - ⌊x + ρ⌋ : ℤ) : ℝ) by
    simp only [Int.fract]; push_cast; ring, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨hρ₀, hρ₁⟩]⟩
/-- **Ergodicity of irrational circle rotations** with respect to `AddCircle.haarAddCircle`. -/
theorem ergodic_circleRotation {ρ : ℝ} (hirr : Irrational ρ) :
    Ergodic (circleRotation ρ) AddCircle.haarAddCircle := by
  rw [show (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul],
    show circleRotation ρ = ((ρ : UnitAddCircle) + ·) from funext fun z ↦
      QuotientAddGroup.induction_on z fun x ↦ by rw [circleRotation_coe, QuotientAddGroup.mk_add]]
  refine AddCircle.ergodic_add_left.mpr ?_; by_contra hne
  obtain ⟨n, hn0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (addOrderOf_pos_iff.mp (Nat.pos_of_ne_zero hne))
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (show (((n : ℝ) * ρ : ℝ) : UnitAddCircle)
    = 0 by simpa [zero_add] using (unitAddCircle_add_nsmul_eq 0 ρ n).symm.trans (by simpa using hn))
  simp only [zsmul_one] at hm; exact hirr.ne_rational m (n : ℤ)
    (eq_div_of_mul_eq (Int.cast_ne_zero.mpr (by exact_mod_cast hn0.ne')) (by push_cast; linarith))
/-- **Ergodic pushforward invariance under conjugation**. -/
theorem ergodic_map_of_semiconj {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {T : α → α} {S : β → β} (hT : Ergodic T μ) (h : α ≃ᵐ β)
    (hsemi : Semiconj h T S) : Ergodic S (Measure.map h μ) :=
  (h.measurable.measurePreserving μ).ergodic_of_ergodic_semiconj hT
    ((show S = h ∘ T ∘ h.symm from funext fun y ↦ by
      nth_rw 1 [← h.apply_symm_apply y]; exact (hsemi.eq (h.symm y)).symm) ▸
      h.measurable.comp (hT.toMeasurePreserving.measurable.comp h.symm.measurable)) hsemi
/-- **Counterexample showing right composition $T \circ h$ need not preserve ergodicity**. -/
theorem erratum_ergodic_comp_homeo :
    let ρ : ℝ := Real.sqrt 2 - 1; let T : UnitAddCircle → UnitAddCircle := circleRotation ρ
    let h := (isOrientationPreservingCircleHomeo_circleRotation (-ρ)).toHomeomorph
    Ergodic T AddCircle.haarAddCircle ∧ T ∘ h = id ∧ ¬ Ergodic (T ∘ h) AddCircle.haarAddCircle := by
  intro ρ T h; have hcomp : T ∘ h = id := funext fun z ↦ QuotientAddGroup.induction_on z fun x ↦ by
    change T (h (x : UnitAddCircle)) = (x : UnitAddCircle); dsimp only [T, h]
    rw [(isOrientationPreservingCircleHomeo_circleRotation (-ρ)).coe_toHomeomorph,
      circleRotation_coe, circleRotation_coe]; congr 1; ring
  refine ⟨ergodic_circleRotation
    (Real.isDiophantineWith_sqrt_two_sub_one (τ := 2) (by norm_num)).irrational, hcomp, ?_⟩
  rw [hcomp]; intro hid
  have hpos (z : UnitAddCircle) {r : ℝ} (hr : 0 < r) : 0 < AddCircle.haarAddCircle (Metric.ball z r)
    := Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr hr)
  have hVU : Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8) ⊆
      (Metric.ball (0 : UnitAddCircle) (1 / 4))ᶜ := fun z hz hzu ↦ by
    rw [Metric.mem_ball] at hz hzu; have htri := dist_triangle ((1 / 2 : ℝ) : UnitAddCircle) z 0
    rw [dist_comm ((1 / 2 : ℝ) : UnitAddCircle) z, show dist ((1 / 2 : ℝ) : UnitAddCircle) 0 =
      1 / 2 by rw [dist_zero_right, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
        (by norm_num)]; norm_num] at htri; linarith
  rcases hid.measure_self_or_compl_eq_zero (s := Metric.ball (0 : UnitAddCircle) (1 / 4))
      Metric.isOpen_ball.measurableSet.nullMeasurableSet (by simp) with h0 | h0
  · exact (hpos 0 (r := 1 / 4) (by norm_num)).ne' h0
  · exact ((hpos _ (r := 1 / 8) (by norm_num)).trans_le (measure_mono hVU)).ne' h0
private lemma integral_deg1_diff_eq {G : ℝ → ℝ} (hG : Continuous G)
    (hper : ∀ θ : ℝ, G (θ + 1) = G θ + 1) (ρ : ℝ) : ∫ θ in (0 : ℝ)..1, (G (θ + ρ) - G θ) = ρ := by
  let h : ℝ → ℝ := fun θ ↦ G θ - θ; have hc : Continuous h := hG.sub continuous_id
  have h1 : IntervalIntegrable (fun θ ↦ h (θ + ρ)) volume 0 1 :=
    (hc.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable h volume 0 1 := hc.intervalIntegrable 0 1
  rw [intervalIntegral.integral_congr (fun θ _ ↦ show G (θ + ρ) - G θ = ρ + (h (θ + ρ) - h θ) by
      dsimp [h]; ring), intervalIntegral.integral_add intervalIntegrable_const (h1.sub h2),
    intervalIntegral.integral_sub h1 h2, show (∫ x in (0 : ℝ)..1, h (x + ρ)) = ∫ x in (0 : ℝ)..1,
      h x by rw [intervalIntegral.integral_comp_add_right h ρ, zero_add, add_comm 1 ρ]; simpa using
        (Periodic.intervalIntegral_add_eq (f := h) (fun θ ↦ by dsimp [h]; rw [hper]; ring)
          0 ρ).symm, sub_self, add_zero, intervalIntegral.integral_const]; norm_num
private lemma integral_sin_cos_twist (ρ : ℝ) :
    ∫ t in (0 : ℝ)..1, (ρ + (4 * Real.pi)⁻¹ * (Real.sin (2 * Real.pi * (t + ρ)) -
      Real.sin (2 * Real.pi * t))) * (1 + 2⁻¹ * Real.cos (2 * Real.pi * t)) =
      ρ + (16 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * ρ) := by
  let c := ρ + (16 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * ρ)
  let Q : ℝ → ℝ := fun x ↦ c * x + (4 * Real.pi)⁻¹ * ρ * Real.sin (2 * Real.pi * x) -
    (8 * Real.pi ^ 2)⁻¹ * (Real.cos (2 * Real.pi * (x + ρ)) - Real.cos (2 * Real.pi * x)) -
    (64 * Real.pi ^ 2)⁻¹ * (Real.cos (4 * Real.pi * x + 2 * Real.pi * ρ) -
      Real.cos (4 * Real.pi * x))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Q ((ρ + (4 * Real.pi)⁻¹ *
      (Real.sin (2 * Real.pi * (t + ρ)) - Real.sin (2 * Real.pi * t))) *
      (1 + 2⁻¹ * Real.cos (2 * Real.pi * t))) t := fun t _ ↦ by
    have h2 := (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h4 := (hasDerivAt_id t).const_mul (4 * Real.pi)
    refine (((((hasDerivAt_id t).const_mul c).add
      (((Real.hasDerivAt_sin _).comp t h2).const_mul ((4 * Real.pi)⁻¹ * ρ))).sub
      ((((Real.hasDerivAt_cos _).comp t (((hasDerivAt_id t).add_const ρ).const_mul (2 * Real.pi)))
        |>.sub ((Real.hasDerivAt_cos _).comp t h2)).const_mul (8 * Real.pi ^ 2)⁻¹)).sub
      ((((Real.hasDerivAt_cos _).comp t (h4.add_const (2 * Real.pi * ρ))).sub
        ((Real.hasDerivAt_cos _).comp t h4)).const_mul (64 * Real.pi ^ 2)⁻¹)).congr_deriv ?_
    have ht1 := Real.two_mul_sin_mul_cos (2 * Real.pi * (t + ρ)) (2 * Real.pi * t)
    have ht0 := Real.two_mul_sin_mul_cos (2 * Real.pi * t) (2 * Real.pi * t)
    rw [show 2 * Real.pi * (t + ρ) + 2 * Real.pi * t = 4 * Real.pi * t + 2 * Real.pi * ρ by ring,
      show 2 * Real.pi * (t + ρ) - 2 * Real.pi * t = 2 * Real.pi * ρ by ring] at ht1
    rw [show 2 * Real.pi * t + 2 * Real.pi * t = 4 * Real.pi * t by ring,
      sub_self, Real.sin_zero, zero_add] at ht0
    rw [show (ρ + (4 * Real.pi)⁻¹ * (Real.sin (2 * Real.pi * (t + ρ)) - Real.sin (2 * Real.pi * t)))
        * (1 + 2⁻¹ * Real.cos (2 * Real.pi * t)) = (ρ + (4 * Real.pi)⁻¹ * (Real.sin (2 * Real.pi *
        (t + ρ)) - Real.sin (2 * Real.pi * t))) + 2⁻¹ * ρ * Real.cos (2 * Real.pi * t) +
        (16 * Real.pi)⁻¹ * (2 * Real.sin (2 * Real.pi * (t + ρ)) * Real.cos (2 * Real.pi * t) -
        2 * Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t)) by ring, ht1, ht0]
    have hpi := Real.pi_ne_zero; dsimp [c]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun x ↦
    (ρ + (4 * Real.pi)⁻¹ * (Real.sin (2 * Real.pi * (x + ρ)) - Real.sin (2 * Real.pi * x))) *
      (1 + 2⁻¹ * Real.cos (2 * Real.pi * x))).intervalIntegrable 0 1)]
  dsimp [Q, c]; rw [show 2 * Real.pi * (1 + ρ) = 2 * Real.pi * ρ + 2 * Real.pi by ring,
    show 4 * Real.pi * 1 + 2 * Real.pi * ρ = 2 * Real.pi * ρ + (2 : ℤ) * (2 * Real.pi) by
      push_cast; ring, show 4 * Real.pi * 1 = (2 : ℤ) * (2 * Real.pi) by push_cast; ring]
  simp only [mul_one, mul_zero, zero_add, Real.sin_two_pi, Real.sin_zero, Real.cos_add_two_pi,
    Real.cos_two_pi, Real.cos_zero, Real.cos_add_int_mul_two_pi, Real.cos_int_mul_two_pi]; ring
/-- **Counterexample distinguishing Haar/Lebesgue mean from pushforward invariant mean**: for
$H(x) = x + \frac{1}{4\pi}\sin(2\pi x)$ and $G = H \circ (\cdot+\rho) \circ H^{-1}$,
Birkhoff averages converge everywhere to $\int f_G\,\mathrm{d}(h_*\mu) = \rho \ne
\int f_G\,\mathrm{d}\mu = \rho + \frac{1}{16\pi}\sin(2\pi\rho)$. -/
theorem erratum_ergodicRotationNum_lebesgue_vs_pushforward :
    let ρ : ℝ := Real.sqrt 2 - 1
    ∃ (H G : ℝ → ℝ) (h : UnitAddCircle ≃ₜ UnitAddCircle) (T : UnitAddCircle → UnitAddCircle),
      Real.IsDiophantineWith (2 / 7) 2 ρ ∧ ContDiff ℝ ∞ H ∧ Bijective H ∧
      (∀ x : ℝ, H (x + 1) = H x + 1) ∧ ContDiff ℝ ∞ G ∧ Bijective G ∧ IsCircleDeg1MapLift G T ∧
      IsOrientationPreservingCircleHomeo T ∧ Semiconj h (circleRotation ρ) T ∧
      circleRotationNumber T = ρ ∧
      ContDiff ℝ ∞ (fun t : ℝ ↦ circleLiftDispObs G (t : UnitAddCircle)) ∧
      Ergodic T (Measure.map h AddCircle.haarAddCircle) ∧
      (∫ w : UnitAddCircle, circleLiftDispObs G w ∂(Measure.map h AddCircle.haarAddCircle)) = ρ ∧
      (∫ w : UnitAddCircle, circleLiftDispObs G w ∂AddCircle.haarAddCircle) =
        ρ + (16 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * ρ) ∧
      (∫ w : UnitAddCircle, circleLiftDispObs G w ∂AddCircle.haarAddCircle) ≠ ρ ∧
      (∀ M : ℕ, ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ z : UnitAddCircle,
        |expWeightedBirkhoffAvg N T (circleLiftDispObs G) z - ρ| ≤ C_M / (N : ℝ) ^ M) ∧
      (∀ z : UnitAddCircle,
        Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ T (circleLiftDispObs G) N z) atTop (𝓝 ρ) ∧
        ¬ Tendsto (fun N : ℕ ↦ expWeightedBirkhoffAvg N T (circleLiftDispObs G) z) atTop
          (𝓝 (∫ w : UnitAddCircle, circleLiftDispObs G w ∂AddCircle.haarAddCircle))) := by
  intro ρ; have hρ_dio := Real.isDiophantineWith_sqrt_two_sub_one (τ := 2) (by norm_num)
  have hρ_bd := sqrt_two_sub_one_bounds
  let H : ℝ → ℝ := fun x ↦ x + (4 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * x)
  have hH_add (x : ℝ) : H (x + 1) = H x + 1 := by
    simp only [H, mul_add, mul_one, Real.sin_add_two_pi]; ring
  have hH_der (x : ℝ) : HasDerivAt H (1 + 2⁻¹ * Real.cos (2 * Real.pi * x)) x :=
    ((hasDerivAt_id x).add (((Real.hasDerivAt_sin _).comp x
      (by simpa using (hasDerivAt_id x).const_mul (2 * Real.pi))).const_mul
      (4 * Real.pi)⁻¹)).congr_deriv (by have := Real.pi_ne_zero; field_simp; ring)
  have hH_cd : ContDiff ℝ ∞ H := by dsimp [H]; fun_prop
  have hH_sm : StrictMono H := strictMono_of_deriv_pos fun t ↦ by
    rw [(hH_der t).deriv]; linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
  let hLift : CircleDeg1Lift := ⟨⟨H, hH_sm.monotone⟩, hH_add⟩
  have hH_bij : Bijective H :=
    ⟨hH_sm.injective, hLift.continuous_iff_surjective.mp hH_cd.continuous⟩
  let eO := hH_sm.orderIsoOfSurjective H hH_bij.2; let eH : ℝ ≃ₜ ℝ := eO.toHomeomorph
  have hsh (x : ℝ) : eH.symm (H x) = x := eH.symm_apply_apply x
  have hsw (y : ℝ) : H (eH.symm y) = y := eH.apply_symm_apply y
  let G : ℝ → ℝ := fun y ↦ H (eH.symm y + ρ)
  have hG_cd : ContDiff ℝ ∞ G := hH_cd.comp ((eH.contDiff_symm_deriv
    (fun x ↦ ne_of_gt (by linarith [Real.neg_one_le_cos (2 * Real.pi * x)])) hH_der hH_cd).add
    contDiff_const)
  have hG_add (y : ℝ) : G (y + 1) = G y + 1 := by dsimp [G]; rw [show eH.symm (y + 1) =
    eH.symm y + 1 from hH_sm.injective (by rw [hsw, hH_add, hsw]), add_right_comm, hH_add]
  have hG_bij := hH_bij.comp ((Equiv.addRight ρ).bijective.comp eH.symm.bijective)
  let gLift : CircleDeg1Lift := ⟨⟨G, fun _ _ hy ↦
    hH_sm.monotone (add_le_add_left (eO.symm.monotone hy) ρ)⟩, hG_add⟩
  let h := hLift.toHomeomorphOfBijective hH_bij; let T := gLift.toCircle
  have hgLift : IsCircleDeg1MapLift G T := gLift.isCircleDeg1MapLift hG_cd.continuous
  have hT_homeo := gLift.isOrientationPreservingCircleHomeo_toCircle hG_bij
  have h_coe (x : ℝ) : h (x : UnitAddCircle) = ((H x : ℝ) : UnitAddCircle) := by
    change (hLift.toHomeomorphOfBijective hH_bij) (x : UnitAddCircle) = _
    rw [CircleDeg1Lift.coe_toHomeomorphOfBijective, CircleDeg1Lift.toCircle_coe]; rfl
  have hsemi : Semiconj h (circleRotation ρ) T := fun z ↦ QuotientAddGroup.induction_on z fun x ↦ by
    rw [circleRotation_coe, h_coe, h_coe]; change ((H (ρ + x) : ℝ) : UnitAddCircle) =
      ((G (H x) : ℝ) : UnitAddCircle); dsimp [G]; rw [hsh, add_comm]
  let fG := circleLiftDispObs G
  have hfG_coe (y : ℝ) : fG (y : UnitAddCircle) = G y - y := circleLiftDispObs_coe hG_add y
  have hfGh (x : ℝ) : fG (h (x : UnitAddCircle)) = H (x + ρ) - H x := by
    rw [h_coe, hfG_coe]; dsimp [G]; rw [hsh]
  have hfGh_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ fG (h (t : UnitAddCircle))) :=
    (funext hfGh : (fun t : ℝ ↦ fG (h (t : UnitAddCircle))) = fun t ↦ H (t + ρ) - H t) ▸
      (hH_cd.comp (contDiff_id.add contDiff_const)).sub hH_cd
  have hint_push : ∫ w : UnitAddCircle, fG w ∂(Measure.map h AddCircle.haarAddCircle) = ρ := by
    rw [integral_map h.continuous.aemeasurable
        (continuous_circleLiftDispObs hG_add hG_cd.continuous).aestronglyMeasurable,
      AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← AddCircle.intervalIntegral_preimage 1 0 (fun u ↦ fG (h u)), zero_add]; simp_rw [hfGh]
    exact integral_deg1_diff_eq hH_cd.continuous hH_add ρ
  have hint_haar : ∫ w : UnitAddCircle, fG w ∂AddCircle.haarAddCircle =
      ρ + (16 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * ρ) := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← AddCircle.intervalIntegral_preimage 1 0 fG, zero_add]; simp_rw [hfG_coe]
    have hsub := intervalIntegral.integral_comp_mul_deriv (f := H)
      (f' := fun x ↦ 1 + 2⁻¹ * Real.cos (2 * Real.pi * x)) (g := fun y ↦ G y - y) (a := 0) (b := 1)
      (fun x _ ↦ hH_der x) ((by fun_prop : Continuous fun x ↦ 1 + 2⁻¹ * Real.cos (2 * Real.pi * x))
      |>.continuousOn) (hG_cd.continuous.sub continuous_id)
    rw [show H 0 = 0 by simp [H], show H 1 = 1 by simp [H]] at hsub; dsimp only [comp_apply] at hsub
    rw [← hsub, show (fun x ↦ (G (H x) - H x) * (1 + 2⁻¹ * Real.cos (2 * Real.pi * x))) = fun t ↦
      (ρ + (4 * Real.pi)⁻¹ * (Real.sin (2 * Real.pi * (t + ρ)) - Real.sin (2 * Real.pi * t))) *
        (1 + 2⁻¹ * Real.cos (2 * Real.pi * t)) from funext fun x ↦ by dsimp [G, H]; rw [hsh]; ring]
    exact integral_sin_cos_twist ρ
  have hint_ne : ∫ w : UnitAddCircle, fG w ∂AddCircle.haarAddCircle ≠ ρ := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos hρ_bd.1)
      (by linarith [mul_lt_mul_of_pos_left hρ_bd.2 Real.two_pi_pos]); rw [hint_haar]
    linarith [mul_pos (inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos)) hsin]
  have hwb : ∀ M : ℕ, ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ z : UnitAddCircle,
      |expWeightedBirkhoffAvg N T fG z - ρ| ≤ C_M / (N : ℝ) ^ M := fun M ↦ by
    simpa only [hint_push, Real.norm_eq_abs] using
      norm_expWeightedBirkhoffAvg_semiconj_circleRotation_sub_integral_le hsemi hρ_dio hfGh_cd M
  have hτ_lim (x : ℝ) : Tendsto (fun n : ℕ ↦ (G^[n] x - x) / (n : ℝ)) atTop (𝓝 ρ) := by
    have hs : Semiconj hLift (CircleDeg1Lift.translate (Multiplicative.ofAdd ρ)) gLift := fun x ↦ by
      change H (ρ + x) = G (H x); dsimp [G]; rw [hsh, add_comm]
    simpa only [CircleDeg1Lift.coe_pow, lift_coe_iterate (F := gLift) (G := G) rfl,
      ← CircleDeg1Lift.translationNumber_eq_of_semiconj hs,
      CircleDeg1Lift.translationNumber_translate] using gLift.tendsto_translationNumber x
  refine ⟨H, G, h, T, hρ_dio, hH_cd, hH_bij, hH_add, hG_cd, hG_bij, hgLift, hT_homeo, hsemi, by
      have hr := circleRotationNumber_eq_of_semiconj
        (isOrientationPreservingCircleHomeo_circleRotation ρ) hT_homeo
        (hLift.isOrientationPreservingCircleHomeo_toCircle hH_bij) hsemi
      rw [← hr, circleRotationNumber_circleRotation,
        Int.fract_eq_self.mpr ⟨hρ_bd.1.le, by linarith [hρ_bd.2]⟩],
    (funext hfG_coe : (fun t : ℝ ↦ fG (t : UnitAddCircle)) = fun t ↦ G t - t) ▸
      hG_cd.sub contDiff_id,
    ergodic_map_of_semiconj (ergodic_circleRotation hρ_dio.irrational) h.toMeasurableEquiv hsemi,
    hint_push, hint_haar, hint_ne, hwb, fun z ↦ ⟨tendsto_of_norm_sub_le_div (N₀ := 1) (C := 1)
      fun N hN ↦ by simpa [Real.norm_eq_abs] using
        abs_birkhoffAverage_circleLiftDispObs_sub_le hT_homeo hgLift hτ_lim hN z,
      fun hbad ↦ by obtain ⟨C₁, -, hC₁⟩ := hwb 1; exact hint_ne (tendsto_nhds_unique hbad
        (tendsto_of_norm_sub_le_div (N₀ := 2) (C := C₁) fun N hN ↦ by
          simpa [Real.norm_eq_abs] using hC₁ N hN z))⟩⟩
/-- **Equivalence of positive-integer and bilateral Diophantine conditions** for $\rho \ge 0$. -/
theorem paperDiophantine_iff_exists_isDiophantineWith {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    (∃ C : ℝ, 0 < C ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ m n : ℕ, n ≠ 0 →
        C / (n : ℝ) ^ (1 + τ) ≤ |(n : ℝ) * ρ - (m : ℝ)|) ↔
      ∃ γ > 0, ∃ τ' > 1, Real.IsDiophantineWith γ τ' ρ := by
  refine ⟨fun ⟨C, hC, τ, hτ, hbd⟩ ↦ ⟨C, hC, 1 + τ, by linarith,
      Real.isDiophantineWith_iff_natCast.mpr ⟨hC, by linarith, fun k hk ↦ ?_⟩⟩,
    fun ⟨γ, hγ, τ', hτ', hdio⟩ ↦ ⟨γ, hγ, τ' - 1, by linarith, fun m n hn ↦ by
      rw [show 1 + (τ' - 1) = τ' by ring]
      exact ((Real.isDiophantineWith_iff_natCast.mp hdio).2.2 n (Nat.pos_of_ne_zero hn)).trans
        (by simpa using Real.distInt_le_abs_sub_int ((n : ℝ) * ρ) (m : ℤ))⟩⟩
  let m : ℤ := round ((k : ℝ) * ρ)
  have hm0 : 0 ≤ m := by
    by_contra! h; have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    linarith [(abs_le.mp (abs_sub_round ((k : ℝ) * ρ))).2, mul_nonneg (Nat.cast_nonneg k) hρ0]
  rw [Real.distInt_def]; simpa [show ((m.natAbs : ℕ) : ℝ) = (m : ℝ) by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm0]] using hbd m.natAbs k (by omega)
/-- Four-quadrant arctangent returning the polar angle in $[0, 2\pi)$. -/
noncomputable def atanFour (y x : ℝ) : ℝ :=
  let θ := Complex.arg ⟨x, y⟩; if θ < 0 then θ + 2 * Real.pi else θ
lemma atanFour_def (y x : ℝ) :
    atanFour y x = let θ := Complex.arg ⟨x, y⟩; if θ < 0 then θ + 2 * Real.pi else θ := rfl
/-- `atanFour y x` always lies in $[0, 2\pi)$. -/
theorem atanFour_mem_Ico (y x : ℝ) : atanFour y x ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  dsimp [atanFour]; have h1 := Complex.neg_pi_lt_arg ⟨x, y⟩; have h2 := Complex.arg_le_pi ⟨x, y⟩
  split_ifs <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
/-- Polar recovery: `(‖⟨x, y⟩‖ * cos(atanFour y x), ‖⟨x, y⟩‖ * sin(atanFour y x)) = (x, y)`. -/
theorem norm_mul_cos_sin_atanFour (x y : ℝ) :
    (‖(⟨x, y⟩ : ℂ)‖ * Real.cos (atanFour y x), ‖(⟨x, y⟩ : ℂ)‖ * Real.sin (atanFour y x)) =
      (x, y) := by
  rw [show Real.cos (atanFour y x) = Real.cos (Complex.arg ⟨x, y⟩) by
      dsimp [atanFour]; split_ifs <;> [exact Real.cos_add_two_pi _; rfl],
    show Real.sin (atanFour y x) = Real.sin (Complex.arg ⟨x, y⟩) by
      dsimp [atanFour]; split_ifs <;> [exact Real.sin_add_two_pi _; rfl],
    Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
/-- Normalized orbit angle $\mathrm{atan4}(p_y - q_{0,y}, p_x - q_{0,x}) / (2\pi) \in [0, 1)$. -/
noncomputable def normalizedOrbitAngle (q₀ p : ℝ × ℝ) : ℝ :=
  atanFour (p.2 - q₀.2) (p.1 - q₀.1) / (2 * Real.pi)
lemma normalizedOrbitAngle_def (q₀ p : ℝ × ℝ) :
    normalizedOrbitAngle q₀ p = atanFour (p.2 - q₀.2) (p.1 - q₀.1) / (2 * Real.pi) := rfl
/-- `normalizedOrbitAngle q₀ p` always lies in $[0, 1)$. -/
theorem normalizedOrbitAngle_mem_Ico (q₀ p : ℝ × ℝ) : normalizedOrbitAngle q₀ p ∈ Ico (0 : ℝ) 1 :=
  ⟨div_nonneg (atanFour_mem_Ico _ _).1 Real.two_pi_pos.le,
    (div_lt_one Real.two_pi_pos).mpr (atanFour_mem_Ico _ _).2⟩
/-- Polar evaluation: if $p - q_0 = (r\cos(2\pi\alpha), r\sin(2\pi\alpha))$ with $r > 0$, then
`normalizedOrbitAngle q₀ p = Int.fract α`. -/
theorem normalizedOrbitAngle_eq_fract_of_polar {q₀ p : ℝ × ℝ} {r α : ℝ} (hr : 0 < r)
    (hp : p - q₀ = (r * Real.cos (2 * Real.pi * α), r * Real.sin (2 * Real.pi * α))) :
    normalizedOrbitAngle q₀ p = Int.fract α := by
  let t := Int.fract α; have ht0 := Int.fract_nonneg α; have ht1 := Int.fract_lt_one α
  have hper : 2 * Real.pi * α = 2 * Real.pi * t + (⌊α⌋ : ℤ) * (2 * Real.pi) := by
    dsimp [t]; rw [Int.fract]; ring
  let θ' := if t ≤ 1 / 2 then 2 * Real.pi * t else 2 * Real.pi * t - 2 * Real.pi
  have hc : (⟨p.1 - q₀.1, p.2 - q₀.2⟩ : ℂ) =
      (r : ℂ) * (Complex.cos (θ' : ℂ) + Complex.sin (θ' : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show Real.cos θ' = Real.cos (2 * Real.pi * t) by
        dsimp [θ']; split_ifs <;> [rfl; exact Real.cos_sub_two_pi _],
      show Real.sin θ' = Real.sin (2 * Real.pi * t) by
        dsimp [θ']; split_ifs <;> [rfl; exact Real.sin_sub_two_pi _],
      (by simpa [hper, Real.cos_add_int_mul_two_pi] using congrArg Prod.fst hp :
        p.1 - q₀.1 = r * Real.cos (2 * Real.pi * t)),
      (by simpa [hper, Real.sin_add_int_mul_two_pi] using congrArg Prod.snd hp :
        p.2 - q₀.2 = r * Real.sin (2 * Real.pi * t))]
    refine Complex.ext ?_ ?_ <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have harg : Complex.arg ⟨p.1 - q₀.1, p.2 - q₀.2⟩ = θ' := hc ▸ Complex.arg_mul_cos_add_sin_mul_I
    hr (by dsimp [θ']; split_ifs <;> constructor <;> nlinarith [Real.pi_pos])
  rw [normalizedOrbitAngle_def, atanFour_def]; dsimp only; rw [harg]
  have hpi := Real.pi_ne_zero; dsimp [θ']; split_ifs with ht hlt hlt
  · exfalso; linarith [show 0 ≤ 2 * Real.pi * t by positivity]
  · dsimp [t]; field_simp
  · rw [show 2 * Real.pi * t - 2 * Real.pi + 2 * Real.pi = 2 * Real.pi * t by ring]
    dsimp [t]; field_simp
  · exfalso; nlinarith [Real.pi_pos]
private lemma iterate_add_right (θ₀ ρ : ℝ) : ∀ k : ℕ, (fun x : ℝ ↦ x + ρ)^[k] θ₀ = θ₀ + (k : ℝ) * ρ
  | 0 => by simp | k + 1 => by rw [iterate_succ_apply', iterate_add_right θ₀ ρ k]; push_cast; ring
private lemma iterate_semiconj_add {F : ℝ × ℝ → ℝ × ℝ} {K : ℝ → ℝ × ℝ} {ρ : ℝ}
    (hconj : ∀ θ : ℝ, F (K θ) = K (θ + ρ)) (θ₀ : ℝ) : ∀ k : ℕ, F^[k] (K θ₀) = K (θ₀ + (k : ℝ) * ρ)
  | 0 => by simp | k + 1 => by
    rw [iterate_succ_apply', iterate_semiconj_add hconj θ₀ k, hconj]; congr 1; push_cast; ring
/-- **Super-polynomial convergence of the lifted angular rotation-number estimator**. -/
theorem norm_expWeightedBirkhoffAvg_angularLift_sub_le {G : ℝ → ℝ} {γ τ ρ : ℝ}
    (hG : ContDiff ℝ ∞ G) (hper : ∀ θ : ℝ, G (θ + 1) = G θ + 1)
    (hρ : Real.IsDiophantineWith γ τ ρ) (M : ℕ) : ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ θ₀ : ℝ,
      |∑ n ∈ Finset.range N, birkhoffNormWeight N n *
        (G (θ₀ + ((n + 1 : ℕ) : ℝ) * ρ) - G (θ₀ + (n : ℝ) * ρ)) - ρ| ≤ C_M / (N : ℝ) ^ M := by
  let ΔG : ℝ → ℝ := fun θ ↦ G (θ + ρ) - G θ
  have hΔ_per : Periodic ΔG 1 := fun θ ↦ by dsimp [ΔG]; rw [add_right_comm, hper, hper]; ring
  obtain ⟨C_M, hC_pos, hC⟩ := norm_expWeightedBirkhoffAvg_periodic_real_sub_integral_le hΔ_per
    ((hG.comp (contDiff_id.add contDiff_const)).sub hG) hρ M; refine ⟨C_M, hC_pos, fun N hN θ₀ ↦ ?_⟩
  have h := hC N hN θ₀; rw [integral_deg1_diff_eq hG.continuous hper ρ, Real.norm_eq_abs,
    show expWeightedBirkhoffAvg N (fun x ↦ x + ρ) ΔG θ₀ = ∑ n ∈ Finset.range N,
      birkhoffNormWeight N n * (G (θ₀ + ((n + 1 : ℕ) : ℝ) * ρ) - G (θ₀ + (n : ℝ) * ρ)) by
      rw [expWeightedBirkhoffAvg_def]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_eq_mul, iterate_add_right]; dsimp [ΔG]
      rw [show θ₀ + (n : ℝ) * ρ + ρ = θ₀ + ((n + 1 : ℕ) : ℝ) * ρ by push_cast; ring]] at h
  exact h
/-- **Super-polynomial convergence of the projected orbit-angle estimator**. -/
theorem norm_expWeightedBirkhoffAvg_orbitAngle_sub_le {F : ℝ × ℝ → ℝ × ℝ} {K : ℝ → ℝ × ℝ}
    {q₀ : ℝ × ℝ} {G r : ℝ → ℝ} {γ τ ρ : ℝ}
    (hconj : ∀ θ : ℝ, F (K θ) = K (θ + ρ)) (hG : ContDiff ℝ ∞ G) (hG_mono : StrictMono G)
    (hper : ∀ θ : ℝ, G (θ + 1) = G θ + 1) (hr : ∀ θ : ℝ, 0 < r θ)
    (hpolar : ∀ θ : ℝ, K θ - q₀ = (r θ * Real.cos (2 * Real.pi * G θ),
      r θ * Real.sin (2 * Real.pi * G θ)))
    (hρ : Real.IsDiophantineWith γ τ ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (M : ℕ) :
    ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ θ₀ : ℝ,
      |∑ n ∈ Finset.range N, birkhoffNormWeight N n *
        Int.fract (normalizedOrbitAngle q₀ (F^[n + 1] (K θ₀)) -
          normalizedOrbitAngle q₀ (F^[n] (K θ₀))) - ρ| ≤ C_M / (N : ℝ) ^ M := by
  obtain ⟨C_M, hC_pos, hC⟩ := norm_expWeightedBirkhoffAvg_angularLift_sub_le hG hper hρ M
  refine ⟨C_M, hC_pos, fun N hN θ₀ ↦ ?_⟩
  have ht (n : ℕ) : Int.fract (normalizedOrbitAngle q₀ (F^[n + 1] (K θ₀)) -
        normalizedOrbitAngle q₀ (F^[n] (K θ₀))) =
      G (θ₀ + ((n + 1 : ℕ) : ℝ) * ρ) - G (θ₀ + (n : ℝ) * ρ) := by
    rw [iterate_semiconj_add hconj θ₀ (n + 1), iterate_semiconj_add hconj θ₀ n,
      normalizedOrbitAngle_eq_fract_of_polar (hr _) (hpolar _),
      normalizedOrbitAngle_eq_fract_of_polar (hr _) (hpolar _),
      show Int.fract (G (θ₀ + ((n + 1 : ℕ) : ℝ) * ρ)) - Int.fract (G (θ₀ + (n : ℝ) * ρ)) =
        (G (θ₀ + ((n + 1 : ℕ) : ℝ) * ρ) - G (θ₀ + (n : ℝ) * ρ)) +
          ((⌊G (θ₀ + (n : ℝ) * ρ)⌋ - ⌊G (θ₀ + ((n + 1 : ℕ) : ℝ) * ρ)⌋ : ℤ) : ℝ) by
        simp only [Int.fract]; push_cast; ring, Int.fract_add_intCast, Int.fract_eq_self.mpr
      ⟨sub_nonneg.mpr (hG_mono.monotone (by push_cast; linarith)), by
        linarith [hG_mono (show θ₀ + ((n + 1 : ℕ) : ℝ) * ρ < θ₀ + (n : ℝ) * ρ + 1 by
          push_cast; linarith), hper (θ₀ + n * ρ)]⟩]
  simp_rw [ht]; exact hC N hN θ₀
/-- Planar complex Fourier coefficient $\int_0^1 K(\theta) e^{-2\pi i n\theta}\,\mathrm{d}\theta$.
-/
noncomputable def planarFourierCoeff (K : ℝ → ℝ × ℝ) (n : ℤ) : ℂ × ℂ :=
  (∫ θ in (0 : ℝ)..1, ((K θ).1 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * θ),
   ∫ θ in (0 : ℝ)..1, ((K θ).2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * θ))
lemma planarFourierCoeff_def (K : ℝ → ℝ × ℝ) (n : ℤ) : planarFourierCoeff K n =
    (∫ θ in (0 : ℝ)..1, ((K θ).1 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * θ),
     ∫ θ in (0 : ℝ)..1, ((K θ).2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * θ)) := rfl
/-- Orbit-based weighted Birkhoff Fourier-coefficient estimator along a quasiperiodic curve. -/
noncomputable def weightedFourierCoeffEst (N : ℕ) (F : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ)
    (θ₀ ρ : ℝ) (n : ℤ) : ℂ × ℂ := let ph : ℂ := Complex.exp (-2 * Real.pi * Complex.I * n * θ₀)
  (ph * ∑ k ∈ Finset.range N, birkhoffNormWeight N k •
      (((F^[k] p₀).1 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * (k : ℝ) * ρ)),
   ph * ∑ k ∈ Finset.range N, birkhoffNormWeight N k •
      (((F^[k] p₀).2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * (k : ℝ) * ρ)))
lemma weightedFourierCoeffEst_def (N : ℕ) (F : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) (θ₀ ρ : ℝ) (n : ℤ) :
    weightedFourierCoeffEst N F p₀ θ₀ ρ n =
      let ph : ℂ := Complex.exp (-2 * Real.pi * Complex.I * n * θ₀)
      (ph * ∑ k ∈ Finset.range N, birkhoffNormWeight N k •
          (((F^[k] p₀).1 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * (k : ℝ) * ρ)),
       ph * ∑ k ∈ Finset.range N, birkhoffNormWeight N k •
          (((F^[k] p₀).2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * (k : ℝ) * ρ))) := rfl
private lemma norm_expWeightedBirkhoffAvg_fourierMode_sub_le {f : ℝ → ℝ} {γ τ ρ : ℝ}
    (hper : Periodic f 1) (hf : ContDiff ℝ ∞ f) (hρ : Real.IsDiophantineWith γ τ ρ) (n : ℤ)
    (M : ℕ) : ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ θ₀ : ℝ,
      ‖Complex.exp (-2 * Real.pi * Complex.I * n * θ₀) * ∑ k ∈ Finset.range N,
          birkhoffNormWeight N k • ((f (θ₀ + (k : ℝ) * ρ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * n * (k : ℝ) * ρ)) -
        ∫ θ in (0 : ℝ)..1, (f θ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * θ)‖ ≤
        C_M / (N : ℝ) ^ M := by
  let g : ℝ → ℂ := fun θ ↦ (f θ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * θ)
  have hg_per : Periodic g 1 := fun θ ↦ by dsimp [g]; rw [hper θ]; congr 1; rw [show
    -2 * Real.pi * Complex.I * (n : ℂ) * ((θ + 1 : ℝ) : ℂ) = -2 * Real.pi * Complex.I * (n : ℂ) *
      (θ : ℂ) + (-n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨C_M, hC_pos, hC⟩ := norm_expWeightedBirkhoffAvg_periodic_complex_sub_integral_le hg_per
    ((Complex.ofRealCLM.contDiff.comp hf).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))) hρ M
  refine ⟨C_M, hC_pos, fun N hN θ₀ ↦ ?_⟩; have h := hC N hN θ₀
  rwa [show expWeightedBirkhoffAvg N (fun x ↦ x + ρ) g θ₀ =
      Complex.exp (-2 * Real.pi * Complex.I * n * θ₀) * ∑ k ∈ Finset.range N,
        birkhoffNormWeight N k • ((f (θ₀ + (k : ℝ) * ρ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * n * (k : ℝ) * ρ)) by
      rw [expWeightedBirkhoffAvg_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iterate_add_right, Complex.real_smul, Complex.real_smul]; dsimp [g]
      rw [show Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((θ₀ + (k : ℝ) * ρ : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ₀ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) * (ρ : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring] at h
/-- **Super-polynomial convergence of the weighted Birkhoff Fourier-coefficient estimator**. -/
theorem norm_weightedFourierCoeffEst_sub_le {F : ℝ × ℝ → ℝ × ℝ} {K : ℝ → ℝ × ℝ} {γ τ ρ : ℝ}
    (hper : Periodic K 1) (hK : ContDiff ℝ ∞ K) (hconj : ∀ θ : ℝ, F (K θ) = K (θ + ρ))
    (hρ : Real.IsDiophantineWith γ τ ρ) (n : ℤ) (M : ℕ) : ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ θ₀ : ℝ,
      ‖weightedFourierCoeffEst N F (K θ₀) θ₀ ρ n - planarFourierCoeff K n‖ ≤ C_M / (N : ℝ) ^ M := by
  obtain ⟨C₁, hC₁, h1⟩ := norm_expWeightedBirkhoffAvg_fourierMode_sub_le
    (fun θ ↦ congrArg Prod.fst (hper θ)) (contDiff_fst.comp hK) hρ n M
  obtain ⟨C₂, _, h2⟩ := norm_expWeightedBirkhoffAvg_fourierMode_sub_le
    (fun θ ↦ congrArg Prod.snd (hper θ)) (contDiff_snd.comp hK) hρ n M
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun N hN θ₀ ↦ ?_⟩
  rw [weightedFourierCoeffEst_def, planarFourierCoeff_def]; simp_rw [iterate_semiconj_add hconj θ₀]
  exact max_le ((h1 N hN θ₀).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((h2 N hN θ₀).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
/-- Pointwise convergence of `weightedFourierCoeffEst` to `planarFourierCoeff K n`. -/
theorem tendsto_weightedFourierCoeffEst {F : ℝ × ℝ → ℝ × ℝ} {K : ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    {γ τ ρ θ₀ : ℝ} (hper : Periodic K 1) (hK : ContDiff ℝ ∞ K)
    (hconj : ∀ θ : ℝ, F (K θ) = K (θ + ρ)) (hp₀ : p₀ = K θ₀)
    (hρ : Real.IsDiophantineWith γ τ ρ) (n : ℤ) :
    Tendsto (fun N : ℕ ↦ weightedFourierCoeffEst N F p₀ θ₀ ρ n) atTop
      (𝓝 (planarFourierCoeff K n)) := by
  obtain ⟨C₁, -, hC₁⟩ := norm_weightedFourierCoeffEst_sub_le hper hK hconj hρ n 1
  rw [hp₀]; exact tendsto_of_norm_sub_le_div (N₀ := 2) (C := C₁) fun N hN ↦
    by simpa using hC₁ N hN θ₀
/-- **Wiener $\ell^1(\mathbb{Z})$ bound on the uniform conjugacy defect**: the $C^0$ supremum
defect on $[0, 1]$ is bounded by
$\max(\|r_1\|_{\ell^1}, \|r_2\|_{\ell^1})$ and $\|r_1\|_{\ell^1} + \|r_2\|_{\ell^1}$. -/
theorem sup_conjugacyDefect_le_wienerNorm (F : ℝ × ℝ → ℝ × ℝ) (ρ : ℝ)
    (a b r₁ r₂ : DiscreteConvolution.AddLpOneAlgebra ℤ) (hdef : ∀ θ : ℝ, paramConjDefect F ρ 0
      (fun t ↦ ((AddCircle.fourierSynthesis 1 a (t : UnitAddCircle)).re,
        (AddCircle.fourierSynthesis 1 b (t : UnitAddCircle)).re)) θ =
      ((AddCircle.fourierSynthesis 1 r₁ (θ : UnitAddCircle)).re,
        (AddCircle.fourierSynthesis 1 r₂ (θ : UnitAddCircle)).re)) :
    sSup ((fun θ : ℝ ↦ ‖paramConjDefect F ρ 0
      (fun t ↦ ((AddCircle.fourierSynthesis 1 a (t : UnitAddCircle)).re,
        (AddCircle.fourierSynthesis 1 b (t : UnitAddCircle)).re)) θ‖) '' Icc 0 1) ≤ max ‖r₁‖ ‖r₂‖ ∧
    sSup ((fun θ : ℝ ↦ ‖paramConjDefect F ρ 0
      (fun t ↦ ((AddCircle.fourierSynthesis 1 a (t : UnitAddCircle)).re,
        (AddCircle.fourierSynthesis 1 b (t : UnitAddCircle)).re)) θ‖) '' Icc 0 1) ≤
      ‖r₁‖ + ‖r₂‖ := by
  have hcomp (r : DiscreteConvolution.AddLpOneAlgebra ℤ) (θ : ℝ) :
      ‖(AddCircle.fourierSynthesis 1 r (θ : UnitAddCircle)).re‖ ≤ ‖r‖ := by
    simpa [Real.norm_eq_abs] using ((Complex.abs_re_le_norm _).trans
      ((AddCircle.fourierSynthesis 1 r).norm_coe_le_norm (θ : UnitAddCircle))).trans
      (AddCircle.norm_fourierSynthesis_le r)
  have hsup : sSup ((fun θ : ℝ ↦ ‖paramConjDefect F ρ 0 (fun t ↦
      ((AddCircle.fourierSynthesis 1 a (t : UnitAddCircle)).re,
        (AddCircle.fourierSynthesis 1 b (t : UnitAddCircle)).re)) θ‖) '' Icc 0 1) ≤ max ‖r₁‖ ‖r₂‖ :=
    csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩ fun _ ⟨θ, _, hy⟩ ↦ by
      subst hy; dsimp only; rw [hdef θ]
      exact max_le ((hcomp r₁ θ).trans (le_max_left _ _)) ((hcomp r₂ θ).trans (le_max_right _ _))
  exact ⟨hsup, hsup.trans (max_le (le_add_of_nonneg_right (norm_nonneg r₂))
    (le_add_of_nonneg_left (norm_nonneg r₁)))⟩
end Papers.arxiv_2306_16597
