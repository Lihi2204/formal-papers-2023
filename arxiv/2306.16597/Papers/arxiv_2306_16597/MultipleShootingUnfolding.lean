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

public import Papers.arxiv_2306_16597.LinearizedUnfolding

/-!
# Multiple-Shooting Unfolding for Period-$d$ Invariant Circle Cycles

Formalization under standard Lean axioms of Sections 2.6 and 4.2.1 of *Weighted Birkhoff Averages
and the Parameterization Method* (`invCirclesSubmission.tex`,
`arXiv:2306.16597v1`, `\label{sec:multShoot}`, `\label{eq:sysInvEq}`), building on
`Papers.«arxiv-2306.16597».LinearizedUnfolding`:

- **Conjugacy invariance of Poincaré rotation numbers**: `circleRotationNumber_eq_of_semiconj` and
  `circleRotationNumber_cycle_eq`.
- **Multiple-shooting unfolded operators and unfolding theorems**: `multiShootUnfoldedOp`,
  `multiShootUnfoldedOp_eq_zero_iff`, `irrational_circle_orbit_closure`,
  `multiShoot_unfolding_of_starConvex`, `IsAreaPreserving.multiShoot_unfolding`,
  `multiShootShiftedUnfoldedOp`, `multiShootShiftedUnfoldedOp_eq_zero_iff`, and
  `IsAreaPreserving.multiShootShifted_unfolding`.

## Main declarations

- `Papers.«arxiv-2306.16597».circleRotationNumber_eq_of_semiconj`,
  `Papers.«arxiv-2306.16597».circleRotationNumber_cycle_eq`.
- `Papers.«arxiv-2306.16597».multiShootUnfoldedOp`,
  `Papers.«arxiv-2306.16597».multiShootUnfoldedOp_eq_zero_iff`,
  `Papers.«arxiv-2306.16597».irrational_circle_orbit_closure`,
  `Papers.«arxiv-2306.16597».multiShoot_unfolding_of_starConvex`,
  `Papers.«arxiv-2306.16597».IsAreaPreserving.multiShoot_unfolding`.
- `Papers.«arxiv-2306.16597».multiShootShiftedUnfoldedOp`,
  `Papers.«arxiv-2306.16597».multiShootShiftedUnfoldedOp_eq_zero_iff`,
  `Papers.«arxiv-2306.16597».IsAreaPreserving.multiShootShifted_unfolding`.

## Source correspondence

Corresponds to `invCirclesSubmission.tex`, Section 2.6
(`\label{sec:multShoot}`, `\label{eq:sysInvEq}`, lines 1380–1506) and Section 4.2.1
(lines 2235–2265).

## Formalization notes

Inherits the sharp unfolding hypotheses $A_1(K_0) \ne 0$, $\beta \ne -2$, and star-convexity of
$\Omega$ from `Papers.«arxiv-2306.16597».ParameterizationUnfolding`.
-/

@[expose] public section

namespace Papers.arxiv_2306_16597

open Dynamics Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology


section MultipleShooting

/-- **Conjugacy invariance of Poincaré rotation numbers**: if $T_1, T_2, h$ are
orientation-preserving circle homeomorphisms satisfying $h \circ T_1 = T_2 \circ h$, then
$\rho(T_1) = \rho(T_2)$. -/
theorem circleRotationNumber_eq_of_semiconj
    {T₁ T₂ h : UnitAddCircle → UnitAddCircle}
    (hT₁ : IsOrientationPreservingCircleHomeo T₁)
    (hT₂ : IsOrientationPreservingCircleHomeo T₂)
    (hh : IsOrientationPreservingCircleHomeo h) (hconj : Semiconj h T₁ T₂) :
    circleRotationNumber T₁ = circleRotationNumber T₂ := by
  have hF₁ := hT₁.bijective_lift; have hF₂ := hT₂.bijective_lift; have hFh := hh.bijective_lift
  have hlift_semiconj : ∃ k : ℤ, ∀ x : ℝ, hh.lift (hT₁.lift x) = hT₂.lift (hh.lift x) + k := by
    have hz : ∀ x : ℝ, ((hh.lift (hT₁.lift x) - hT₂.lift (hh.lift x) : ℝ) : UnitAddCircle) = 0 := by
      intro x; rw [AddCircle.coe_sub, sub_eq_zero]
      have h1 : ((hh.lift (hT₁.lift x) : ℝ) : UnitAddCircle) = h (T₁ (x : UnitAddCircle)) := by
        rw [← hh.lift.toCircle_coe, hh.toCircle_lift, ← hT₁.lift.toCircle_coe, hT₁.toCircle_lift]
      have h2 : ((hT₂.lift (hh.lift x) : ℝ) : UnitAddCircle) = T₂ (h (x : UnitAddCircle)) := by
        rw [← hT₂.lift.toCircle_coe, hT₂.toCircle_lift, ← hh.lift.toCircle_coe, hh.toCircle_lift]
      rw [h1, h2, hconj (x : UnitAddCircle)]
    obtain ⟨k, hk⟩ := CircleDeg1Lift.exists_int_of_continuous_of_forall_mem_zmultiples
      (((hh.lift.continuous_iff_surjective.mpr hFh.2).comp
        (hT₁.lift.continuous_iff_surjective.mpr hF₁.2)).sub
        ((hT₂.lift.continuous_iff_surjective.mpr hF₂.2).comp
          (hh.lift.continuous_iff_surjective.mpr hFh.2))) hz
    refine ⟨k, fun x ↦ ?_⟩; have hkx : hh.lift (hT₁.lift x) - hT₂.lift (hh.lift x) = k := hk x
    linarith
  obtain ⟨k, hk⟩ := hlift_semiconj
  let T₂' : CircleDeg1Lift :=
    (CircleDeg1Lift.translate (Multiplicative.ofAdd (k : ℝ)) : CircleDeg1Lift) * hT₂.lift
  have hsem : Semiconj (⇑hh.lift) (⇑hT₁.lift) (⇑T₂') := fun x ↦ by
    rw [show T₂' (hh.lift x) = (k : ℝ) + hT₂.lift (hh.lift x) from rfl, hk x, add_comm]
  have hτ_eq : hT₁.lift.translationNumber = T₂'.translationNumber :=
    CircleDeg1Lift.translationNumber_eq_of_semiconj hsem
  have hcomm : Commute (CircleDeg1Lift.translate (Multiplicative.ofAdd (k : ℝ)) : CircleDeg1Lift)
      hT₂.lift := by
    ext x
    simp [CircleDeg1Lift.mul_apply, CircleDeg1Lift.translate_apply, hT₂.lift.map_add_int, add_comm]
  have hτ_shift : T₂'.translationNumber = (k : ℝ) + hT₂.lift.translationNumber := by
    rw [CircleDeg1Lift.translationNumber_mul_of_commute hcomm,
      CircleDeg1Lift.translationNumber_translate]
  have hrot₁ : circleRotationNumber T₁ = Int.fract hT₁.lift.translationNumber := by
    nth_rw 1 [← hT₁.toCircle_lift]; exact hT₁.lift.circleRotationNumber_toCircle hF₁
  have hrot₂ : circleRotationNumber T₂ = Int.fract hT₂.lift.translationNumber := by
    nth_rw 1 [← hT₂.toCircle_lift]; exact hT₂.lift.circleRotationNumber_toCircle hF₂
  rw [hrot₁, hrot₂, hτ_eq, hτ_shift, add_comm, Int.fract_add_intCast]

/-- **Common rotation number across a period-$d$ circle cycle**: if $h_j$ are orientation-preserving
circle homeomorphisms conjugating $T_j$ to $T_{j+1}$, then all $T_j$ share the same rotation
number. -/
theorem circleRotationNumber_cycle_eq (d : ℕ) [NeZero d]
    (T h : Fin d → UnitAddCircle → UnitAddCircle)
    (hT : ∀ j : Fin d, IsOrientationPreservingCircleHomeo (T j))
    (hh : ∀ j : Fin d, IsOrientationPreservingCircleHomeo (h j))
    (hconj : ∀ j : Fin d, Semiconj (h j) (T j) (T (j + 1))) (i j : Fin d) :
    circleRotationNumber (T i) = circleRotationNumber (T j) := by
  have h0 : ∀ k : Fin d, circleRotationNumber (T 0) = circleRotationNumber (T k) := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk0 : k < d := Nat.lt_of_succ_lt hk
      have heq : (⟨k, hk0⟩ : Fin d) + 1 = ⟨k + 1, hk⟩ := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt hk]
      exact (ih hk0).trans (circleRotationNumber_eq_of_semiconj (hT ⟨k, hk0⟩) (hT ⟨k + 1, hk⟩)
        (hh ⟨k, hk0⟩) (by simpa only [heq] using hconj ⟨k, hk0⟩))
  exact (h0 i).symm.trans (h0 j)

/-- Unshifted period-$d$ multiple-shooting unfolded operator $\Psi_d$. -/
def multiShootUnfoldedOp (d : ℕ) [NeZero d] (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ) (ρ β : ℝ)
    (K : Fin d → ℝ → ℝ × ℝ) : ℝ × (Fin d → ℝ → ℝ × ℝ) :=
  (planarDot (K 0 0 - pBar) η, fun j θ ↦
    if h : j.val + 1 < d then F (K j θ) - K ⟨j.val + 1, h⟩ θ
    else F (K j θ) - (1 + β) • K 0 (θ + ρ))

lemma multiShootUnfoldedOp_def (d : ℕ) [NeZero d] (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ)
    (ρ β : ℝ) (K : Fin d → ℝ → ℝ × ℝ) :
    multiShootUnfoldedOp d F pBar η ρ β K =
      (planarDot (K 0 0 - pBar) η, fun j θ ↦
        if h : j.val + 1 < d then F (K j θ) - K ⟨j.val + 1, h⟩ θ
        else F (K j θ) - (1 + β) • K 0 (θ + ρ)) := rfl

@[simp, grind =]
lemma multiShootUnfoldedOp_fst (d : ℕ) [NeZero d] (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ)
    (ρ β : ℝ) (K : Fin d → ℝ → ℝ × ℝ) :
    (multiShootUnfoldedOp d F pBar η ρ β K).1 = planarDot (K 0 0 - pBar) η := rfl

@[simp, grind =]
lemma multiShootUnfoldedOp_snd_lt (d : ℕ) [NeZero d] (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ)
    (ρ β : ℝ) (K : Fin d → ℝ → ℝ × ℝ) {j : Fin d} (hj : j.val + 1 < d) (θ : ℝ) :
    (multiShootUnfoldedOp d F pBar η ρ β K).2 j θ = F (K j θ) - K ⟨j.val + 1, hj⟩ θ := by
  simp [multiShootUnfoldedOp, hj]

@[simp, grind =]
lemma multiShootUnfoldedOp_snd_last (d : ℕ) [NeZero d] (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ)
    (ρ β : ℝ) (K : Fin d → ℝ → ℝ × ℝ) (θ : ℝ) :
    (multiShootUnfoldedOp d F pBar η ρ β K).2 ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ θ =
      F (K ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ θ) - (1 + β) • K 0 (θ + ρ) := by
  have hnot : ¬ (d - 1 + 1 < d) := by have := NeZero.pos d; omega
  simp [multiShootUnfoldedOp, hnot]

/-- Characterization of zeros of `multiShootUnfoldedOp`. -/
theorem multiShootUnfoldedOp_eq_zero_iff (d : ℕ) [NeZero d] {F : ℝ × ℝ → ℝ × ℝ}
    {pBar η : ℝ × ℝ} {ρ β : ℝ} {K : Fin d → ℝ → ℝ × ℝ} :
    multiShootUnfoldedOp d F pBar η ρ β K = (0, 0) ↔
      planarDot (K 0 0 - pBar) η = 0 ∧
      (∀ (j : Fin d) (hj : j.val + 1 < d) (θ : ℝ), F (K j θ) = K ⟨j.val + 1, hj⟩ θ) ∧
      (∀ θ : ℝ,
        F (K ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ θ) = (1 + β) • K 0 (θ + ρ)) := by
  rw [multiShootUnfoldedOp_def, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hf⟩
    refine ⟨hp, fun j hj θ ↦ ?_, fun θ ↦ ?_⟩
    · have h0 : (multiShootUnfoldedOp d F pBar η ρ β K).2 j θ = 0 := by
        simpa [multiShootUnfoldedOp_def] using congrFun (congrFun hf j) θ
      rwa [multiShootUnfoldedOp_snd_lt d F pBar η ρ β K hj θ, sub_eq_zero] at h0
    · have h0 : (multiShootUnfoldedOp d F pBar η ρ β K).2
          ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ θ = 0 := by
        simpa [multiShootUnfoldedOp_def] using
          congrFun (congrFun hf ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩) θ
      rwa [multiShootUnfoldedOp_snd_last d F pBar η ρ β K θ, sub_eq_zero] at h0
  · rintro ⟨hp, hstep, hlast⟩
    refine ⟨hp, funext fun j ↦ funext fun θ ↦ ?_⟩
    by_cases hj : j.val + 1 < d
    · simp only [hj, ↓reduceDIte, Pi.zero_apply, sub_eq_zero]; exact hstep j hj θ
    · have hj_last : j = ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ := by
        ext; have hlt : j.val < d := j.isLt; have hpos : 0 < d := NeZero.pos d
        exact Nat.le_antisymm (Nat.le_sub_one_of_lt hlt)
          (Nat.le_of_not_lt (fun hlt' ↦ hj (Nat.add_lt_of_lt_sub hlt')))
      subst hj_last; simp only [hj, ↓reduceDIte, Pi.zero_apply, sub_eq_zero]; exact hlast θ

/-- **Orbit closure under irrational circle conjugacy**: if $K$ is continuous and $1$-periodic,
$\rho$ is irrational, and $G(K(\theta)) = K(\theta + \rho)$, then every forward $G$-orbit on
$\mathrm{range}(K)$ is dense in $\mathrm{range}(K)$. -/
theorem irrational_circle_orbit_closure
    {G : ℝ × ℝ → ℝ × ℝ} {K : ℝ → ℝ × ℝ} {ρ : ℝ}
    (hper : Periodic K 1) (hcontK : Continuous K) (hirr : Irrational ρ)
    (hconj : ∀ θ : ℝ, G (K θ) = K (θ + ρ)) (θ₀ : ℝ) :
    closure (range fun n : ℕ ↦ G^[n] (K θ₀)) = range K := by
  have hG_iter (n : ℕ) : G^[n] (K θ₀) = K (θ₀ + n * ρ) := by
    induction n with
    | zero => simp
    | succ n ihn => rw [Function.iterate_succ_apply', ihn, hconj, Nat.cast_add_one]; ring_nf
  have hcoe_add (n : ℕ) : (θ₀ : UnitAddCircle) + n • (ρ : UnitAddCircle) =
      ((θ₀ + (n : ℝ) * ρ : ℝ) : UnitAddCircle) := by
    have hns : n • (ρ : UnitAddCircle) = (((n : ℝ) * ρ : ℝ) : UnitAddCircle) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul, ih, ← QuotientAddGroup.mk_add, Nat.cast_add_one, add_mul, one_mul]
    rw [hns, ← QuotientAddGroup.mk_add]
  have horb : (range fun n : ℕ ↦ G^[n] (K θ₀)) =
      circleParam K '' range fun n : ℕ ↦ (θ₀ : UnitAddCircle) + n • (ρ : UnitAddCircle) := by
    ext y
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨(θ₀ : UnitAddCircle) + n • (ρ : UnitAddCircle), ⟨n, rfl⟩, ?_⟩,
      fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, ?_⟩⟩
    · dsimp only at hn ⊢; rw [← hn, hG_iter n, hcoe_add n, circleParam_coe hper]
    · dsimp only at hn ⊢; rw [← hn, hG_iter n, hcoe_add n, circleParam_coe hper]
  have hnonres : UnitAddTorus.IsNonResonantModZ (fun _ : Fin 1 ↦ ρ) := by
    intro γ hγ m hm; simp only [Fin.sum_univ_one] at hm
    have hγ0 : γ 0 ≠ 0 := fun h0 ↦ hγ (by ext i; rw [Fin.eq_zero i, h0]; rfl)
    exact hirr.ne_rational m (γ 0) (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hγ0) (by linarith))
  have hdense_torus := UnitAddTorus.denseRange_add_nsmul_torusMk_of_isNonResonantModZ hnonres
    (UnitAddTorus.torusMk (fun _ : Fin 1 ↦ θ₀))
  have hdense : DenseRange fun n : ℕ ↦ (θ₀ : UnitAddCircle) + n • (ρ : UnitAddCircle) := by
    rw [denseRange_iff_closure_range] at hdense_torus ⊢; ext z; simp only [mem_univ, iff_true]
    have hz_mem : (fun _ : Fin 1 ↦ z) ∈ closure (range fun n : ℕ ↦
        UnitAddTorus.torusMk (fun _ : Fin 1 ↦ θ₀) +
          n • UnitAddTorus.torusMk (fun _ : Fin 1 ↦ ρ)) := by rw [hdense_torus]; exact mem_univ _
    have himg := image_closure_subset_closure_image (continuous_apply (0 : Fin 1)) ⟨_, hz_mem, rfl⟩
    rwa [show (fun w : UnitAddTorus (Fin 1) ↦ w 0) ''
        range (fun n : ℕ ↦ UnitAddTorus.torusMk (fun _ : Fin 1 ↦ θ₀) +
          n • UnitAddTorus.torusMk (fun _ : Fin 1 ↦ ρ)) =
        range fun n : ℕ ↦ (θ₀ : UnitAddCircle) + n • (ρ : UnitAddCircle) from by
      ext w; simp [UnitAddTorus.torusMk_apply]] at himg
  have hc_K := continuous_circleParam hper hcontK
  have hsub : closure (range fun n : ℕ ↦ G^[n] (K θ₀)) ⊆ range (circleParam K) := by
    rw [horb]; exact closure_minimal (image_subset_range _ _) (isCompact_range hc_K).isClosed
  have hsup : range (circleParam K) ⊆ closure (range fun n : ℕ ↦ G^[n] (K θ₀)) := by
    rw [horb, ← image_univ, ← hdense.closure_range]; exact image_closure_subset_closure_image hc_K
  exact (le_antisymm hsub hsup).trans (range_circleParam hper)

/-- **Multiple-Shooting Unfolding & Orbit-Density Theorem on Star-Convex Open Domains**:
for an $F$-invariant star-convex open domain $\Omega$ where $F$ is area-preserving, any zero
$(\beta, K)$ of `multiShootUnfoldedOp` with $K_j$ $1$-periodic $C^2$, $A_1(K_0) \ne 0$, and
$\beta \ne -2$ satisfies $\beta = 0$, $K_j(\theta) = F^{[j]}(K_0(\theta))$, $F^{[d]}(K_j(\theta)) =
K_j(\theta + \rho)$, $F$-invariance of $\bigcup_j \mathrm{range}(K_j)$, and when $\rho \notin
\mathbb{Q}$, density of every forward orbit $\{F^{[m]}(K_0(\theta_0))\}_{m \in \mathbb{N}}$ in
$\bigcup_j \mathrm{range}(K_j)$. -/
theorem multiShoot_unfolding_of_starConvex
    (d : ℕ) [NeZero d] {F : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {p₀ pBar η : ℝ × ℝ}
    {ρ β : ℝ} {K : Fin d → ℝ → ℝ × ℝ}
    (hΩ : IsOpen Ω) (hstar : StarConvex ℝ p₀ Ω) (hF : IsAreaPreservingOn F Ω)
    (hmaps : MapsTo F Ω Ω)
    (hper : ∀ j : Fin d, Periodic (K j) 1) (hK : ∀ j : Fin d, ContDiff ℝ 2 (K j))
    (hK_mem : ∀ (j : Fin d) (θ : ℝ), K j θ ∈ Ω)
    (harea : signedLoopArea (K 0) ≠ 0) (hβ : β ≠ -2)
    (hzero : multiShootUnfoldedOp d F pBar η ρ β K = (0, 0)) :
    β = 0 ∧ planarDot (K 0 0 - pBar) η = 0 ∧
      (∀ (j : Fin d) (θ : ℝ), K j θ = F^[j.val] (K 0 θ)) ∧
      (∀ (j : Fin d) (θ : ℝ), F^[d] (K j θ) = K j (θ + ρ)) ∧
      F '' (⋃ j : Fin d, range (K j)) = ⋃ j : Fin d, range (K j) ∧
      (Irrational ρ → ∀ θ₀ : ℝ,
        closure (range fun m : ℕ ↦ F^[m] (K 0 θ₀)) = ⋃ j : Fin d, range (K j)) := by
  obtain ⟨hphase, hstep, hlast⟩ := (multiShootUnfoldedOp_eq_zero_iff d).mp hzero
  have hKj_eq : ∀ (k : ℕ) (hk : k < d) (θ : ℝ), K ⟨k, hk⟩ θ = F^[k] (K 0 θ) := by
    intro k; induction k with
    | zero => intro hk θ; rfl
    | succ k ih =>
      intro hk θ; have hk0 : k < d := Nat.lt_of_succ_lt hk
      rw [Function.iterate_succ_apply', ← ih hk0 θ, hstep ⟨k, hk0⟩ hk θ]
  have hK_iter (j : Fin d) (θ : ℝ) : K j θ = F^[j.val] (K 0 θ) := hKj_eq j.val j.isLt θ
  have hFd_zero (θ : ℝ) : F^[d] (K 0 θ) = (1 + β) • K 0 (θ + ρ) := by
    have hd_pos : 0 < d := NeZero.pos d
    have hd1 : d - 1 < d := Nat.sub_lt hd_pos zero_lt_one
    have hsucc : d - 1 + 1 = d := by omega
    rw [show F^[d] (K 0 θ) = F^[d - 1 + 1] (K 0 θ) by rw [hsucc], Function.iterate_succ_apply',
      ← hKj_eq (d - 1) hd1 θ]
    exact hlast θ
  have h1 := mappedLoopArea_eq_sq_mul_shiftedLoopArea ((hK 0).of_le one_le_two) hFd_zero
  rw [shiftedLoopArea_eq_signedLoopArea (hper 0) ((hK 0).of_le one_le_two) ρ,
    mappedLoopArea_eq_signedLoopArea_of_starConvex hΩ hstar (hF.iterate hΩ hmaps d) (hper 0)
      (hK 0) (hK_mem 0)] at h1
  have hsq : (1 + β) ^ 2 = 1 ^ 2 := mul_right_cancel₀ harea (by linarith)
  have hβ0 : β = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · linarith
    · exact False.elim (hβ (by linarith))
  have hFd_conj : ∀ j : Fin d, ∀ θ : ℝ, F^[d] (K j θ) = K j (θ + ρ) := fun j θ ↦ by
    rw [hK_iter j θ, hK_iter j (θ + ρ), ← Function.iterate_add_apply F d j.val,
      add_comm d j.val, Function.iterate_add_apply F j.val d, hFd_zero θ, hβ0, add_zero, one_smul]
  have hF_img : F '' (⋃ j : Fin d, range (K j)) = ⋃ j : Fin d, range (K j) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [mem_iUnion] at hx; rcases hx with ⟨j, θ, rfl⟩
      by_cases hj : j.val + 1 < d
      · exact mem_iUnion.mpr ⟨⟨j.val + 1, hj⟩, θ, (hstep j hj θ).symm⟩
      · have hj_last : j = ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ := by
          ext; have hlt : j.val < d := j.isLt; have hpos : 0 < d := NeZero.pos d
          exact Nat.le_antisymm (Nat.le_sub_one_of_lt hlt)
            (Nat.le_of_not_lt (fun hlt' ↦ hj (Nat.add_lt_of_lt_sub hlt')))
        subst hj_last; refine mem_iUnion.mpr ⟨0, θ + ρ, ?_⟩; rw [hlast θ, hβ0, add_zero, one_smul]
    · intro hy; rw [mem_iUnion] at hy; rcases hy with ⟨j, θ, rfl⟩
      by_cases hj0 : j.val = 0
      · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
        refine ⟨K ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ (θ - ρ),
          mem_iUnion.mpr ⟨⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩, θ - ρ, rfl⟩, ?_⟩
        rw [hlast (θ - ρ), hβ0, add_zero, one_smul, sub_add_cancel]
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
        have hk_lt : j.val - 1 < d := by omega
        have hk1 : (⟨j.val - 1, hk_lt⟩ : Fin d).val + 1 < d := by
          change j.val - 1 + 1 < d; omega
        have hj_eq : (⟨(⟨j.val - 1, hk_lt⟩ : Fin d).val + 1, hk1⟩ : Fin d) = j := by
          ext; dsimp only; omega
        refine ⟨K ⟨j.val - 1, hk_lt⟩ θ, mem_iUnion.mpr ⟨⟨j.val - 1, hk_lt⟩, θ, rfl⟩, ?_⟩
        rw [hstep ⟨j.val - 1, hk_lt⟩ hk1 θ, hj_eq]
  refine ⟨hβ0, hphase, hK_iter, hFd_conj, hF_img, fun hirr θ₀ ↦ ?_⟩
  have horb_sub_union : (range fun m : ℕ ↦ F^[m] (K 0 θ₀)) ⊆ ⋃ j : Fin d, range (K j) := by
    rintro _ ⟨m, rfl⟩
    have hmul : ∀ n : ℕ, F^[d * n] (K 0 θ₀) = K 0 (θ₀ + (n : ℝ) * ρ) := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [mul_add, mul_one, add_comm (d * n) d, Function.iterate_add_apply F d (d * n), ihn,
          hFd_conj 0, Nat.cast_add_one]; ring_nf
    have hm_decomp : F^[m] (K 0 θ₀) = K ⟨m % d, Nat.mod_lt m (NeZero.pos d)⟩
        (θ₀ + ((m / d : ℕ) : ℝ) * ρ) := by
      conv_lhs => rw [(Nat.div_add_mod m d).symm, add_comm (d * (m / d)) (m % d)]
      rw [Function.iterate_add_apply F (m % d) (d * (m / d)), hmul (m / d),
        ← hK_iter ⟨m % d, Nat.mod_lt m (NeZero.pos d)⟩]
    exact mem_iUnion.mpr ⟨⟨m % d, Nat.mod_lt m (NeZero.pos d)⟩,
      θ₀ + ((m / d : ℕ) : ℝ) * ρ, hm_decomp.symm⟩
  have hclosed_union : IsClosed (⋃ j : Fin d, range (K j)) := by
    refine (isCompact_iUnion fun j ↦ ?_).isClosed
    rw [← range_circleParam (hper j)]
    exact isCompact_range (continuous_circleParam (hper j) (hK j).continuous)
  refine le_antisymm (closure_minimal horb_sub_union hclosed_union) (iUnion_subset fun j ↦ ?_)
  have hsub_0 : range (K 0) ⊆ closure (range fun m : ℕ ↦ F^[m] (K 0 θ₀)) := by
    rw [← irrational_circle_orbit_closure (hper 0) (hK 0).continuous hirr (hFd_conj 0) θ₀]
    exact closure_mono fun _ ⟨n, hn⟩ ↦
      ⟨d * n, by dsimp only; rw [Function.iterate_mul]; exact hn⟩
  rintro _ ⟨θ, rfl⟩; rw [hK_iter j θ]
  have hx0 : K 0 θ ∈ closure (range fun m : ℕ ↦ F^[m] (K 0 θ₀)) := hsub_0 ⟨θ, rfl⟩
  have hFk_contAt : ContinuousAt (F^[j.val]) (K 0 θ) :=
    ((hF.iterate hΩ hmaps j.val).1 (K 0 θ) (hK_mem 0 θ)).continuousWithinAt.continuousAt
      (hΩ.mem_nhds (hK_mem 0 θ))
  rw [mem_closure_iff_seq_limit] at hx0 ⊢
  rcases hx0 with ⟨x, hx_mem, hx_lim⟩
  refine ⟨fun n ↦ F^[j.val] (x n), fun n ↦ ?_, hFk_contAt.tendsto.comp hx_lim⟩
  rcases hx_mem n with ⟨m, hm⟩
  exact ⟨j.val + m, by dsimp only; rw [Function.iterate_add_apply, ← hm]⟩

/-- **Global Multiple-Shooting Unfolding & Orbit-Density Theorem**: for a globally area-preserving
planar map $F$, any zero $(\beta, K)$ of `multiShootUnfoldedOp` with $K_j$ $1$-periodic $C^2$,
$A_1(K_0) \ne 0$, and $\beta \ne -2$ satisfies $\beta = 0$, $K_j(\theta) = F^{[j]}(K_0(\theta))$,
$F^{[d]}(K_j(\theta)) = K_j(\theta + \rho)$, $F$-invariance of $\bigcup_j \mathrm{range}(K_j)$,
and irrational forward-orbit density of $K_0(\theta_0)$ in $\bigcup_j \mathrm{range}(K_j)$. -/
theorem IsAreaPreserving.multiShoot_unfolding
    (d : ℕ) [NeZero d] {F : ℝ × ℝ → ℝ × ℝ} {pBar η : ℝ × ℝ} {ρ β : ℝ}
    {K : Fin d → ℝ → ℝ × ℝ}
    (hF : IsAreaPreserving F)
    (hper : ∀ j : Fin d, Periodic (K j) 1) (hK : ∀ j : Fin d, ContDiff ℝ 2 (K j))
    (harea : signedLoopArea (K 0) ≠ 0) (hβ : β ≠ -2)
    (hzero : multiShootUnfoldedOp d F pBar η ρ β K = (0, 0)) :
    β = 0 ∧ planarDot (K 0 0 - pBar) η = 0 ∧
      (∀ (j : Fin d) (θ : ℝ), K j θ = F^[j.val] (K 0 θ)) ∧
      (∀ (j : Fin d) (θ : ℝ), F^[d] (K j θ) = K j (θ + ρ)) ∧
      F '' (⋃ j : Fin d, range (K j)) = ⋃ j : Fin d, range (K j) ∧
      (Irrational ρ → ∀ θ₀ : ℝ,
        closure (range fun m : ℕ ↦ F^[m] (K 0 θ₀)) = ⋃ j : Fin d, range (K j)) :=
  multiShoot_unfolding_of_starConvex d isOpen_univ (starConvex_univ (0 : ℝ × ℝ))
    (hF.isAreaPreservingOn univ) (mapsTo_univ F univ) hper hK (fun _ _ ↦ mem_univ _) harea hβ hzero

/-- Shifted period-$d$ multiple-shooting unfolded operator with intermediate step
$F(K_j(\theta)) - K_{j+1}(\theta + \rho)$ and closing step
$F(K_{d-1}(\theta)) - (1 + \beta) K_0(\theta + \rho)$. -/
def multiShootShiftedUnfoldedOp (d : ℕ) [NeZero d] (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ)
    (ρ β : ℝ) (K : Fin d → ℝ → ℝ × ℝ) : ℝ × (Fin d → ℝ → ℝ × ℝ) :=
  (planarDot (K 0 0 - pBar) η, fun j θ ↦
    if h : j.val + 1 < d then F (K j θ) - K ⟨j.val + 1, h⟩ (θ + ρ)
    else F (K j θ) - (1 + β) • K 0 (θ + ρ))

lemma multiShootShiftedUnfoldedOp_def (d : ℕ) [NeZero d] (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ)
    (ρ β : ℝ) (K : Fin d → ℝ → ℝ × ℝ) :
    multiShootShiftedUnfoldedOp d F pBar η ρ β K =
      (planarDot (K 0 0 - pBar) η, fun j θ ↦
        if h : j.val + 1 < d then F (K j θ) - K ⟨j.val + 1, h⟩ (θ + ρ)
        else F (K j θ) - (1 + β) • K 0 (θ + ρ)) := rfl

@[simp, grind =]
lemma multiShootShiftedUnfoldedOp_fst (d : ℕ) [NeZero d] (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ)
    (ρ β : ℝ) (K : Fin d → ℝ → ℝ × ℝ) :
    (multiShootShiftedUnfoldedOp d F pBar η ρ β K).1 = planarDot (K 0 0 - pBar) η := rfl

@[simp, grind =]
lemma multiShootShiftedUnfoldedOp_snd_lt (d : ℕ) [NeZero d] (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ)
    (ρ β : ℝ) (K : Fin d → ℝ → ℝ × ℝ) {j : Fin d} (hj : j.val + 1 < d) (θ : ℝ) :
    (multiShootShiftedUnfoldedOp d F pBar η ρ β K).2 j θ =
      F (K j θ) - K ⟨j.val + 1, hj⟩ (θ + ρ) := by simp [multiShootShiftedUnfoldedOp, hj]

@[simp, grind =]
lemma multiShootShiftedUnfoldedOp_snd_last (d : ℕ) [NeZero d] (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ)
    (ρ β : ℝ) (K : Fin d → ℝ → ℝ × ℝ) (θ : ℝ) :
    (multiShootShiftedUnfoldedOp d F pBar η ρ β K).2
        ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ θ =
      F (K ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ θ) - (1 + β) • K 0 (θ + ρ) := by
  have hnot : ¬ (d - 1 + 1 < d) := by have := NeZero.pos d; omega
  simp [multiShootShiftedUnfoldedOp, hnot]

/-- Characterization of zeros of `multiShootShiftedUnfoldedOp`. -/
theorem multiShootShiftedUnfoldedOp_eq_zero_iff (d : ℕ) [NeZero d] {F : ℝ × ℝ → ℝ × ℝ}
    {pBar η : ℝ × ℝ} {ρ β : ℝ} {K : Fin d → ℝ → ℝ × ℝ} :
    multiShootShiftedUnfoldedOp d F pBar η ρ β K = (0, 0) ↔
      planarDot (K 0 0 - pBar) η = 0 ∧
      (∀ (j : Fin d) (hj : j.val + 1 < d) (θ : ℝ), F (K j θ) = K ⟨j.val + 1, hj⟩ (θ + ρ)) ∧
      (∀ θ : ℝ,
        F (K ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ θ) = (1 + β) • K 0 (θ + ρ)) := by
  rw [multiShootShiftedUnfoldedOp_def, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hf⟩
    refine ⟨hp, fun j hj θ ↦ ?_, fun θ ↦ ?_⟩
    · have h0 : (multiShootShiftedUnfoldedOp d F pBar η ρ β K).2 j θ = 0 := by
        simpa [multiShootShiftedUnfoldedOp_def] using congrFun (congrFun hf j) θ
      rwa [multiShootShiftedUnfoldedOp_snd_lt d F pBar η ρ β K hj θ, sub_eq_zero] at h0
    · have h0 : (multiShootShiftedUnfoldedOp d F pBar η ρ β K).2
          ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ θ = 0 := by
        simpa [multiShootShiftedUnfoldedOp_def] using
          congrFun (congrFun hf ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩) θ
      rwa [multiShootShiftedUnfoldedOp_snd_last d F pBar η ρ β K θ, sub_eq_zero] at h0
  · rintro ⟨hp, hstep, hlast⟩
    refine ⟨hp, funext fun j ↦ funext fun θ ↦ ?_⟩
    by_cases hj : j.val + 1 < d
    · simp only [hj, ↓reduceDIte, Pi.zero_apply, sub_eq_zero]; exact hstep j hj θ
    · have hj_last : j = ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ := by
        ext; have hlt : j.val < d := j.isLt; have hpos : 0 < d := NeZero.pos d
        exact Nat.le_antisymm (Nat.le_sub_one_of_lt hlt)
          (Nat.le_of_not_lt (fun hlt' ↦ hj (Nat.add_lt_of_lt_sub hlt')))
      subst hj_last; simp only [hj, ↓reduceDIte, Pi.zero_apply, sub_eq_zero]; exact hlast θ

/-- **Shifted Multiple-Shooting Unfolding Theorem**: for a globally area-preserving
planar map $F$, any zero $(\beta, K)$ of `multiShootShiftedUnfoldedOp` with $K_j$ $1$-periodic
$C^2$, $A_1(K_0) \ne 0$, and $\beta \ne -2$ satisfies $\beta = 0$, the phase constraint,
$K_j(\theta + j\rho) = F^{[j]}(K_0(\theta))$, and $F^{[d]}(K_0(\theta)) = K_0(\theta + d\rho)$.
-/
theorem IsAreaPreserving.multiShootShifted_unfolding
    (d : ℕ) [NeZero d] {F : ℝ × ℝ → ℝ × ℝ} {pBar η : ℝ × ℝ} {ρ β : ℝ}
    {K : Fin d → ℝ → ℝ × ℝ}
    (hF : IsAreaPreserving F)
    (hper : ∀ j : Fin d, Periodic (K j) 1) (hK : ∀ j : Fin d, ContDiff ℝ 2 (K j))
    (harea : signedLoopArea (K 0) ≠ 0) (hβ : β ≠ -2)
    (hzero : multiShootShiftedUnfoldedOp d F pBar η ρ β K = (0, 0)) :
    β = 0 ∧ planarDot (K 0 0 - pBar) η = 0 ∧
      (∀ (j : Fin d) (θ : ℝ), K j (θ + (j.val : ℝ) * ρ) = F^[j.val] (K 0 θ)) ∧
      (∀ θ : ℝ, F^[d] (K 0 θ) = K 0 (θ + (d : ℝ) * ρ)) := by
  obtain ⟨hphase, hstep, hlast⟩ := (multiShootShiftedUnfoldedOp_eq_zero_iff d).mp hzero
  have hKj_eq : ∀ (k : ℕ) (hk : k < d) (θ : ℝ),
      K ⟨k, hk⟩ (θ + (k : ℝ) * ρ) = F^[k] (K 0 θ) := by
    intro k; induction k with
    | zero => intro hk θ; simp
    | succ k ih =>
      intro hk θ; have hk0 : k < d := Nat.lt_of_succ_lt hk
      rw [Function.iterate_succ_apply', ← ih hk0 θ, hstep ⟨k, hk0⟩ hk (θ + (k : ℝ) * ρ),
        Nat.cast_add_one]; ring_nf
  have hK_iter (j : Fin d) (θ : ℝ) : K j (θ + (j.val : ℝ) * ρ) = F^[j.val] (K 0 θ) :=
    hKj_eq j.val j.isLt θ
  have hFd_zero (θ : ℝ) : F^[d] (K 0 θ) = (1 + β) • K 0 (θ + (d : ℝ) * ρ) := by
    have hd_pos : 0 < d := NeZero.pos d
    have hd1 : d - 1 < d := Nat.sub_lt hd_pos zero_lt_one
    have hsucc : d - 1 + 1 = d := by omega
    rw [show F^[d] (K 0 θ) = F^[d - 1 + 1] (K 0 θ) by rw [hsucc], Function.iterate_succ_apply',
      ← hKj_eq (d - 1) hd1 θ, hlast (θ + ((d - 1 : ℕ) : ℝ) * ρ),
      show θ + ((d - 1 : ℕ) : ℝ) * ρ + ρ = θ + (((d - 1 + 1 : ℕ) : ℝ)) * ρ by push_cast; ring,
      hsucc]
  have h1 := mappedLoopArea_eq_sq_mul_shiftedLoopArea ((hK 0).of_le one_le_two) hFd_zero
  rw [shiftedLoopArea_eq_signedLoopArea (hper 0) ((hK 0).of_le one_le_two) ((d : ℝ) * ρ),
    (hF.iterate d).mappedLoopArea_eq_signedLoopArea (hper 0) (hK 0)] at h1
  have hsq : (1 + β) ^ 2 = 1 ^ 2 := mul_right_cancel₀ harea (by linarith)
  have hβ0 : β = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · linarith
    · exact False.elim (hβ (by linarith))
  refine ⟨hβ0, hphase, hK_iter, fun θ ↦ ?_⟩; rw [hFd_zero θ, hβ0, add_zero, one_smul]

end MultipleShooting

end Papers.arxiv_2306_16597
