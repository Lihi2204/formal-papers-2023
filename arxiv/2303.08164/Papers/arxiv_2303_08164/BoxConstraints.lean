module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import PaperLib.Optimization.BoxProjection.ExtendedBox

/-!
# Reactive Power Box Constraints and Euclidean Projections

Box constraints and coordinatewise Euclidean box projections for reactive power setpoints in
`EuclideanSpace ℝ (Fin m)`, formalized via `BoxProjection.extendedBox` and
`BoxProjection.extendedEuclideanBoxProj` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2303_08164.reactivePowerBox`: compact convex hyperrectangle `{q | ∀ i, l i ≤ q i
  ∧ q i ≤ u i}` backed by `BoxProjection.extendedBox`.
- `Papers.arxiv_2303_08164.reactivePowerBox_def`, `mem_reactivePowerBox_iff`,
  `nonempty_reactivePowerBox_iff`, `convex_reactivePowerBox`, `isClosed_reactivePowerBox`,
  `isCompact_reactivePowerBox`, `add_mem_reactivePowerBox_iff_mem_sub`.
- `Papers.arxiv_2303_08164.boxClamp`: coordinatewise Euclidean box projection backed by
  `BoxProjection.extendedEuclideanBoxProj`.
- `Papers.arxiv_2303_08164.boxClamp_def`, `boxClamp_apply`, `boxClamp_apply_of_le`,
  `boxClamp_mem`, `boxClamp_eq_self`, `norm_boxClamp_sub_le`, `inner_sub_boxClamp_le_zero`,
  `boxClamp_add_eq_add_boxClamp`, `norm_boxClamp_sub_sq_le_of_shrunk`.

## Source correspondence

Anchored to `ACC_2023_Extended_Voltage_control.tex` (`v1`):

- Section III (`\label{MBFO}`,
  eqs (7b), (13)): `reactivePowerBox`, `boxClamp`, `boxClamp_mem`, `boxClamp_eq_self`.
- Section V (`\label{modified_online_based_controller_1}`, eq (25)):
  `boxClamp_add_eq_add_boxClamp`.
- Section VI (shrunk-box quadratic projection bound repairing
  eq (39) (\label{main_ineq1}, line 496)): `norm_boxClamp_sub_sq_le_of_shrunk`.

## Formalization notes

- **Box membership in eq (25)**: The source introduces eq (25) assuming
  $q_{k-1} \in [\underline{q}_{k-1}, \overline{q}_{k-1}]$; `boxClamp_add_eq_add_boxClamp` holds
  unconditionally for all `l u x δ`.
- **Shrunk-box non-expansiveness in the convergence argument**: Applying non-expansiveness of
  projection onto $[\underline{q} + \underline{\eta}, \overline{q} - \overline{\eta}]$ directly to
  an arbitrary optimal point $q^* \in [\underline{q}, \overline{q}]$ requires
  $q^* \in [\underline{q} + \underline{\eta}, \overline{q} - \overline{\eta}]$, which may fail
  near the boundary. Lemma `norm_boxClamp_sub_sq_le_of_shrunk` proves the sharp quadratic bound
  with multiplier `1 + 2 / (1 - a₂)` on `‖Δ‖ ^ 2` for all `a₂ < 1` and
  `q, qStar ∈ reactivePowerBox l u`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2303_08164

section BoxConstraints

variable {m : ℕ}

/-- Reactive power box constraint `{q | ∀ i, l i ≤ q i ∧ q i ≤ u i}` in
`EuclideanSpace ℝ (Fin m)`, backed by `BoxProjection.extendedBox`. -/
public abbrev reactivePowerBox {m : ℕ} (l u : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  BoxProjection.extendedBox (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal))

/-- Definitional unfolding of `reactivePowerBox` as a coordinatewise box. -/
theorem reactivePowerBox_def (l u : EuclideanSpace ℝ (Fin m)) :
    reactivePowerBox l u = {q | ∀ i, l i ≤ q i ∧ q i ≤ u i} := by
  ext q
  simp only [BoxProjection.mem_extendedBox_iff, BoxProjection.mem_extendedScalarInterval_iff,
    EReal.coe_le_coe_iff]
  rfl

/-- Membership characterization for `reactivePowerBox l u`. -/
theorem mem_reactivePowerBox_iff {l u q : EuclideanSpace ℝ (Fin m)} :
    q ∈ reactivePowerBox l u ↔ ∀ i, l i ≤ q i ∧ q i ≤ u i := by
  simp only [BoxProjection.mem_extendedBox_iff, BoxProjection.mem_extendedScalarInterval_iff,
    EReal.coe_le_coe_iff]

/-- Nonemptiness characterization of `reactivePowerBox l u`. -/
theorem nonempty_reactivePowerBox_iff {l u : EuclideanSpace ℝ (Fin m)} :
    (reactivePowerBox l u).Nonempty ↔ ∀ i, l i ≤ u i := by
  rw [reactivePowerBox, BoxProjection.nonempty_extendedBox_iff, BoxProjection.isExtendedBox_iff]
  refine forall_congr' fun i ↦ ?_
  simp [EReal.coe_ne_top, EReal.coe_ne_bot]

/-- Convexity of `reactivePowerBox l u` in `EuclideanSpace ℝ (Fin m)`. -/
theorem convex_reactivePowerBox (l u : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (reactivePowerBox l u) :=
  BoxProjection.convex_extendedBox _ _

/-- Closedness of `reactivePowerBox l u` in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_reactivePowerBox (l u : EuclideanSpace ℝ (Fin m)) :
    IsClosed (reactivePowerBox l u) :=
  BoxProjection.isClosed_extendedBox _ _

/-- Compactness of `reactivePowerBox l u` in `EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_reactivePowerBox (l u : EuclideanSpace ℝ (Fin m)) :
    IsCompact (reactivePowerBox l u) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_reactivePowerBox l u) ?_
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin m)))
    (r := √(∑ i : Fin m, (max |l i| |u i|) ^ 2))).subset fun x hx ↦ ?_
  rw [mem_reactivePowerBox_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi : |x i| ≤ max |l i| |u i| := abs_le.mpr
    ⟨by linarith [(hx i).1, neg_abs_le (l i), le_max_left |l i| |u i|],
      (hx i).2.trans ((le_abs_self (u i)).trans (le_max_right _ _))⟩
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxi 2

/-- Equivalence between shifted membership `qPrev + d ∈ reactivePowerBox l u` and incremental box
membership `d ∈ reactivePowerBox (l - qPrev) (u - qPrev)`. -/
theorem add_mem_reactivePowerBox_iff_mem_sub (qPrev d l u : EuclideanSpace ℝ (Fin m)) :
    qPrev + d ∈ reactivePowerBox l u ↔ d ∈ reactivePowerBox (l - qPrev) (u - qPrev) := by
  simp only [mem_reactivePowerBox_iff, PiLp.add_apply, PiLp.sub_apply]
  constructor <;> intro h i <;> constructor <;> linarith [(h i).1, (h i).2]

/-- Coordinatewise Euclidean projection `boxClamp l u x` clamping each coordinate `x i` onto
`[l i, u i]`, backed by `BoxProjection.extendedEuclideanBoxProj`. -/
public noncomputable abbrev boxClamp {m : ℕ} (l u x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  BoxProjection.extendedEuclideanBoxProj (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) x

/-- Definitional unfolding of `boxClamp`. -/
theorem boxClamp_def (l u x : EuclideanSpace ℝ (Fin m)) :
    boxClamp l u x = WithLp.toLp 2 fun i ↦ max (min (x i) (u i)) (l i) := by
  ext i
  rw [boxClamp, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe]

/-- Coordinatewise evaluation of `boxClamp l u x`. -/
theorem boxClamp_apply (l u x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    boxClamp l u x i = max (min (x i) (u i)) (l i) := by
  rw [boxClamp, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe]

/-- When `l i ≤ u i`, `boxClamp l u x i` equals `min (u i) (max (l i) (x i))`. -/
theorem boxClamp_apply_of_le {l u : EuclideanSpace ℝ (Fin m)} {i : Fin m} (hlu : l i ≤ u i)
    (x : EuclideanSpace ℝ (Fin m)) :
    boxClamp l u x i = min (u i) (max (l i) (x i)) := by
  rw [boxClamp_apply, max_min_distrib_right, max_eq_left hlu, min_comm, max_comm (x i) (l i)]

/-- Under `∀ i, l i ≤ u i`, `boxClamp l u x` lies in `reactivePowerBox l u`. -/
theorem boxClamp_mem {l u : EuclideanSpace ℝ (Fin m)} (hlu : ∀ i, l i ≤ u i)
    (x : EuclideanSpace ℝ (Fin m)) : boxClamp l u x ∈ reactivePowerBox l u :=
  BoxProjection.extendedEuclideanBoxProj_mem
    (BoxProjection.isExtendedBox_iff.mpr fun i ↦
      ⟨EReal.coe_le_coe_iff.mpr (hlu i), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)
    x

/-- Every point of `reactivePowerBox l u` is fixed by `boxClamp l u`. -/
theorem boxClamp_eq_self {l u x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ reactivePowerBox l u) :
    boxClamp l u x = x :=
  BoxProjection.extendedEuclideanBoxProj_eq_self hx

/-- Norm non-expansiveness of `boxClamp l u`. -/
theorem norm_boxClamp_sub_le (l u x y : EuclideanSpace ℝ (Fin m)) :
    ‖boxClamp l u x - boxClamp l u y‖ ≤ ‖x - y‖ :=
  BoxProjection.norm_extendedEuclideanBoxProj_sub_le _ _ x y

/-- Variational inequality for `boxClamp`: for any `x` and `y ∈ reactivePowerBox l u`,
`⟪x - boxClamp l u x, y - boxClamp l u x⟫_ℝ ≤ 0`. -/
theorem inner_sub_boxClamp_le_zero (l u x : EuclideanSpace ℝ (Fin m))
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ reactivePowerBox l u) :
    ⟪x - boxClamp l u x, y - boxClamp l u x⟫_ℝ ≤ 0 := by
  have hlu : ∀ i, l i ≤ u i := fun i ↦
    ((mem_reactivePowerBox_iff.mp hy i).1).trans (mem_reactivePowerBox_iff.mp hy i).2
  have hvi := (BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj
    (BoxProjection.isExtendedBox_iff.mpr fun i ↦
      ⟨EReal.coe_le_coe_iff.mpr (hlu i), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)
    x).inner_nonneg hy
  rw [← neg_sub (boxClamp l u x) x, inner_neg_left]
  exact neg_nonpos.mpr hvi

/-- Unconditional shift identity `boxClamp l u (x + δ) = x + boxClamp (l - x) (u - x) δ`. -/
theorem boxClamp_add_eq_add_boxClamp (l u x δ : EuclideanSpace ℝ (Fin m)) :
    boxClamp l u (x + δ) = x + boxClamp (l - x) (u - x) δ := by
  ext i
  simp only [boxClamp_apply, PiLp.add_apply, PiLp.sub_apply, add_max, add_min,
    add_sub_cancel]

private lemma scalar_boxClamp_sub_sq_le_of_shrunk {l u q qStar ηLo ηHi Δ a₂ : ℝ}
    (hq : l ≤ q ∧ q ≤ u) (hqStar : l ≤ qStar ∧ qStar ≤ u) (ha₂ : a₂ < 1)
    (hηLo : 0 ≤ ηLo ∧ ηLo ≤ a₂ * (q - l)) (hηHi : 0 ≤ ηHi ∧ ηHi ≤ a₂ * (u - q)) :
    (max (min (q + Δ) (u - ηHi)) (l + ηLo) - qStar) ^ 2 ≤
      (q - qStar) ^ 2 + 2 * Δ * (q - qStar) + (1 + 2 / (1 - a₂)) * Δ ^ 2 := by
  set l' := l + ηLo
  set u' := u - ηHi
  set p := max (min (q + Δ) u') l'
  have h1a : 0 < 1 - a₂ := sub_pos.mpr ha₂
  have hql' : (1 - a₂) * (q - l) ≤ q - l' := by
    have hsub : q - l' = (q - l) - ηLo := by simp [l']; ring
    linarith [hηLo.2]
  have hqu' : (1 - a₂) * (u - q) ≤ u' - q := by
    have hsub : u' - q = (u - q) - ηHi := by simp [u']; ring
    linarith [hηHi.2]
  have hl'q : l' ≤ q := by
    have hnn : 0 ≤ (1 - a₂) * (q - l) := mul_nonneg h1a.le (sub_nonneg.mpr hq.1)
    linarith
  have hqu'' : q ≤ u' := by
    have hnn : 0 ≤ (1 - a₂) * (u - q) := mul_nonneg h1a.le (sub_nonneg.mpr hq.2)
    linarith
  have hl'u' : l' ≤ u' := hl'q.trans hqu''
  have hsq : (q - qStar) ^ 2 + 2 * Δ * (q - qStar) + (1 + 2 / (1 - a₂)) * Δ ^ 2 =
      (q + Δ - qStar) ^ 2 + (2 / (1 - a₂)) * Δ ^ 2 := by ring
  rw [hsq, ← sub_le_iff_le_add']
  rcases le_total (q + Δ) l' with hlow | hlow
  · have hp : p = l' := by simp [p, min_eq_left (hlow.trans hl'u'), max_eq_right hlow]
    rw [hp]
    rcases le_total l' qStar with hqs | hqs
    · have hle : (l' - qStar) ^ 2 ≤ (q + Δ - qStar) ^ 2 := by nlinarith
      have hrhs : 0 ≤ (2 / (1 - a₂)) * Δ ^ 2 := by positivity
      linarith
    · set r := l' - (q + Δ)
      have hr0 : 0 ≤ r := sub_nonneg.mpr hlow
      have hrΔ : r ≤ -Δ := by simp only [r]; linarith
      have hdiff : (1 - a₂) * (l' - qStar) ≤ -Δ := by
        have h1 : l' - qStar ≤ q - l := by linarith [hqStar.1]
        have h2 : (1 - a₂) * (l' - qStar) ≤ (1 - a₂) * (q - l) :=
          mul_le_mul_of_nonneg_left h1 h1a.le
        linarith
      have hquad : (l' - qStar) ^ 2 - (q + Δ - qStar) ^ 2 = 2 * r * (l' - qStar) - r ^ 2 := by
        have hqΔ : q + Δ = l' - r := by simp [r]
        rw [hqΔ]
        ring
      have hmul : (1 - a₂) * ((l' - qStar) ^ 2 - (q + Δ - qStar) ^ 2) ≤ 2 * Δ ^ 2 := by
        rw [hquad, mul_sub]
        have hterm1 :
            (1 - a₂) * (2 * r * (l' - qStar)) = 2 * r * ((1 - a₂) * (l' - qStar)) := by
          ring
        have hterm2 : 0 ≤ (1 - a₂) * r ^ 2 := by positivity
        have hbound : 2 * r * ((1 - a₂) * (l' - qStar)) ≤ 2 * (-Δ) * (-Δ) :=
          mul_le_mul (by linarith) hdiff (mul_nonneg h1a.le (sub_nonneg.mpr hqs)) (by linarith)
        nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ h1a]
      linarith
  · rcases le_total (q + Δ) u' with hupp | hupp
    · have hp : p = q + Δ := by simp [p, min_eq_left hupp, max_eq_left hlow]
      rw [hp, sub_self]
      positivity
    · have hp : p = u' := by simp [p, min_eq_right hupp, max_eq_left hl'u']
      rw [hp]
      rcases le_total qStar u' with hqs | hqs
      · have hle : (u' - qStar) ^ 2 ≤ (q + Δ - qStar) ^ 2 := by nlinarith
        have hrhs : 0 ≤ (2 / (1 - a₂)) * Δ ^ 2 := by positivity
        linarith
      · set r := (q + Δ) - u'
        have hr0 : 0 ≤ r := sub_nonneg.mpr hupp
        have hrΔ : r ≤ Δ := by simp only [r]; linarith
        have hdiff : (1 - a₂) * (qStar - u') ≤ Δ := by
          have h1 : qStar - u' ≤ u - q := by linarith [hqStar.2]
          have h2 : (1 - a₂) * (qStar - u') ≤ (1 - a₂) * (u - q) :=
            mul_le_mul_of_nonneg_left h1 h1a.le
          linarith
        have hquad : (u' - qStar) ^ 2 - (q + Δ - qStar) ^ 2 = 2 * r * (qStar - u') - r ^ 2 := by
          have hqΔ : q + Δ = u' + r := by simp [r]
          rw [hqΔ]
          ring
        have hmul : (1 - a₂) * ((u' - qStar) ^ 2 - (q + Δ - qStar) ^ 2) ≤ 2 * Δ ^ 2 := by
          rw [hquad, mul_sub]
          have hterm1 : (1 - a₂) * (2 * r * (qStar - u')) =
              2 * r * ((1 - a₂) * (qStar - u')) := by ring
          have hterm2 : 0 ≤ (1 - a₂) * r ^ 2 := by positivity
          have hbound : 2 * r * ((1 - a₂) * (qStar - u')) ≤ 2 * Δ * Δ :=
            mul_le_mul (by linarith) hdiff (mul_nonneg h1a.le (sub_nonneg.mpr hqs)) (by linarith)
          nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ h1a]
        linarith

/-- Shrinking-box coordinatewise quadratic projection inequality: if `q` and `qStar` lie in
`reactivePowerBox l u`, `a₂ < 1`, and the shrink perturbations satisfy
`0 ≤ ηLo i ≤ a₂ * (q i - l i)` and `0 ≤ ηHi i ≤ a₂ * (u i - q i)` for every coordinate `i`, then
projecting `q + Δ` onto the shrunk box `[l + ηLo, u - ηHi]` satisfies the quadratic bound with
step-norm multiplier `1 + 2 / (1 - a₂)`. -/
theorem norm_boxClamp_sub_sq_le_of_shrunk
    {l u q qStar ηLo ηHi Δ : EuclideanSpace ℝ (Fin m)}
    {a₂ : ℝ} (hq : q ∈ reactivePowerBox l u) (hqStar : qStar ∈ reactivePowerBox l u)
    (ha₂ : a₂ < 1) (hηLo : ∀ i, 0 ≤ ηLo i ∧ ηLo i ≤ a₂ * (q i - l i))
    (hηHi : ∀ i, 0 ≤ ηHi i ∧ ηHi i ≤ a₂ * (u i - q i)) :
    ‖boxClamp (l + ηLo) (u - ηHi) (q + Δ) - qStar‖ ^ 2 ≤
      ‖q - qStar‖ ^ 2 + 2 * ⟪Δ, q - qStar⟫_ℝ + (1 + 2 / (1 - a₂)) * ‖Δ‖ ^ 2 := by
  rw [mem_reactivePowerBox_iff] at hq hqStar
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.sub_apply, boxClamp_apply, PiLp.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := scalar_boxClamp_sub_sq_le_of_shrunk (Δ := Δ i) (hq i) (hqStar i) ha₂
    (hηLo i) (hηHi i)
  linarith

end BoxConstraints

end Papers.arxiv_2303_08164
